// SPDX-License-Identifier: MIT OR Apache-2.0

//! Lockstep execution of one oracle of an equivalence (story 23), on either listing:
//! `domino debug --lockstep` on the Domino code, `domino easycrypt debug` (and
//! `prove`) on the EasyCrypt code.
//!
//! [`run_lockstep_on`] sets up what the engine ([`crate::debug::lockstep`])
//! needs and writes the artifacts ([`crate::debug::lockstep_report`]):
//!
//! - The oracle is lowered from the game instances of the listing
//!   ([`inline_oracle_ec`] for EasyCrypt) and **executed against the Domino
//!   (`DebugTransform`) game instances**, whose state places, sample ids and
//!   entry returns the claims are built from (story 08 §6).
//! - The solver's base frame is the sequential all-claim frame
//!   ([`shared_base_frame`]): the invariant on the old states (main, per game, per package),
//!   the randomness-mapping condition, and `emit_auto_randomness`; the arguments are the same
//!   constants on both sides. What a claim adds — its own declared dependencies — is asserted
//!   at the terminal pair.
//! - The claims checked ([`ClaimSet`]) differ by listing. **On the EasyCrypt listing** there
//!   are two, and no project lemma is assumed (EasyCrypt does not have them):
//!   *equal-output*, the conjunction of the `equal-aborts` and `same-output` goals — a
//!   grouping that only makes sense with the empty dependency set they share — and
//!   *invariant*, the `invariant` claim's goal on the new states, under `no-abort`. **On the Domino listing**
//!   the claims are the oracle's obligation set, each with its own declared dependencies, so a
//!   verdict is comparable to `domino prove`'s; `equal-aborts` and `same-output` are two claims,
//!   because under `prove` semantics their dependency sets differ.
//! - `smt_construct_abort` (`oracle.rs`) threads the game state through, so on a side that
//!   aborts the new state is the state reached at the abort. EasyCrypt's `inv` instead guards
//!   the relations under `!abort_flag`; the two differ at pairs where a side aborts, which is
//!   why `prove` and the EasyCrypt claim set (story 87) both give `invariant` the `no-abort`
//!   dependency.
//! - The per-relation sub-verdicts use the names of the `define-state-relation`s
//!   ([`EquivalenceContext::state_relation_names`]), the list the EasyCrypt
//!   `inv` operator conjoins (`writers::easycrypt::invariant`).

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::atomic::AtomicBool;
use std::time::{Duration, Instant};

use serde_derive::{Deserialize, Serialize};

use crate::debug::claims::ClaimSet;
use crate::debug::claims::{
    no_dependency_claim, state_relation_parts, ClaimGoalView, ClaimQuery, ResolvedClaims,
};
use crate::debug::driver::{
    equivalence_of, shared_base_frame, sites_view, ClaimInfo, DebugError, SiteView, StopReason,
    Unreachability, Verdict,
};
use crate::debug::exec::TerminalPath;
pub use crate::debug::fold::FoldedListing;
use crate::debug::index;
use crate::debug::ir::{count_terminals, inline_oracle, FrameSpan, Label, LineInfo};
use crate::debug::layout::{self, Layout, DOMINO_DEBUG_DIR};
use crate::debug::lockstep::{
    run_lockstep, ChildOutcome, LockstepObserver, LockstepOptions, LockstepOutcome, LockstepSide,
    LockstepTerms, PairRecord, Pairing, StuckPoint, EQUAL_OUTPUT,
};
use crate::debug::lockstep_report;
use crate::debug::lockstep_viewer;
use crate::debug::progress::{DebugEvent, DebugObserver};
use crate::debug::render;
use crate::debug::smtout::SmtOut;
use crate::debug::smtout::SmtWriter;
use crate::debug::sweep::{SweepEntry, Target};
use crate::project::Project;
use crate::theorem::{BuiltInFact, ClaimKind, ResolvedClaim, ResolvedDependency};
use crate::transforms::theorem_transforms::{
    DebugTransform, EasyCryptTransform, EquivalenceTransform,
};
use crate::transforms::TheoremTransform;
use crate::util::smtsolver::{RecordingSolver, SmtSolver, SmtSolverBackend};
use crate::writers::easycrypt::invariant::state_relation_op_name;
use crate::writers::easycrypt::lower::inline_oracle_ec;
use crate::writers::smt::contexts::EquivalenceContext;
use crate::writers::smt::exprs::{SmtAnd, SmtAssert, SmtExpr, SmtNot};

/// Schema version of a lockstep `trace.json`. Sequential traces keep
/// [`crate::debug::driver::TRACE_SCHEMA`].
pub const LOCKSTEP_TRACE_SCHEMA: u32 = 15;

/// The least time between two flushes of the partial artifacts while a run is
/// in progress: at most two a second (story 24). The page refreshes every two
/// seconds, and serialising a big trace is not free.
const FLUSH_GAP: Duration = Duration::from_millis(500);

/// Rate limit for the partial flushes.
struct FlushThrottle {
    gap: Duration,
    last: Instant,
}

impl FlushThrottle {
    fn new(gap: Duration, now: Instant) -> Self {
        Self { gap, last: now }
    }

    /// Whether a flush is due at `now`; if so, it counts as done.
    fn due(&mut self, now: Instant) -> bool {
        if now.saturating_duration_since(self.last) < self.gap {
            return false;
        }
        self.last = now;
        true
    }
}

/// The CLI knobs that have a meaning in lockstep mode.
#[derive(Debug, Clone, Copy)]
pub struct LockstepDebugOptions {
    /// Per-query solver timeout in milliseconds; a timeout counts as `unknown`.
    pub timeout_ms: Option<u64>,
    /// Stop after this many joint paths.
    pub max_paths: Option<usize>,
    pub smt_out: SmtOut,
    pub transcript: bool,
}

impl LockstepDebugOptions {
    /// The options of a lockstep run on the EasyCrypt listing, as `domino easycrypt debug` runs it:
    /// `prove` and `debug` both take them from here, so the two cannot drift. Nothing but
    /// the solver timeout is up to the caller; the paths are unbounded and only failures leave
    /// `smt/` files.
    pub fn easycrypt(timeout_ms: Option<u64>) -> Self {
        Self {
            timeout_ms,
            max_paths: None,
            smt_out: SmtOut::Failures,
            transcript: false,
        }
    }
}

impl Default for LockstepDebugOptions {
    fn default() -> Self {
        Self {
            timeout_ms: None,
            max_paths: None,
            smt_out: SmtOut::Failures,
            transcript: false,
        }
    }
}

#[derive(Debug, Clone, Copy, Serialize)]
pub struct LockstepOptionsView {
    pub timeout_ms: Option<u64>,
    pub max_paths: Option<usize>,
    pub smt: SmtOut,
    pub transcript: bool,
}

impl From<&LockstepDebugOptions> for LockstepOptionsView {
    fn from(o: &LockstepDebugOptions) -> Self {
        Self {
            timeout_ms: o.timeout_ms,
            max_paths: o.max_paths,
            smt: o.smt_out,
            transcript: o.transcript,
        }
    }
}

/// The negated goals the run asks about, rendered.
#[derive(Debug, Clone, Serialize)]
pub struct GoalsView {
    /// One per claim checked, in the order the engine checks them, each with its parts.
    pub claims: Vec<ClaimGoalView>,
}

/// The line of a hop of `eqctx` that assumes the invariants of its two compositions and does
/// not check them; empty when they have no invariant, or when an invariant file does not load
/// (the hop then fails on the same load error before it uses this line).
pub(crate) fn hop_unchecked_line<P: Project>(project: &P, eqctx: &EquivalenceContext<'_>) -> String {
    let mut compositions = vec![
        eqctx.left_game_inst_ctx().game().name.clone(),
        eqctx.right_game_inst_ctx().game().name.clone(),
    ];
    compositions.sort();
    compositions.dedup();
    crate::game_invariant::compositions_with_invariants(project, &compositions)
        .ok()
        .and_then(|(with, count)| crate::game_invariant::unchecked_line(count, &with))
        .unwrap_or_default()
}

/// What a lockstep run is about: its identity, options, goals and listings.
/// Everything here is known before the engine starts.
#[derive(Debug, Clone, Serialize)]
pub struct LockstepMeta {
    /// Always [`LOCKSTEP_TRACE_SCHEMA`].
    pub schema: u32,
    /// Always `lockstep`: the strategy, named in every summary header.
    pub mode: &'static str,
    /// The listing the engine walked: `domino` or `easycrypt`.
    pub listing: &'static str,
    pub theorem: String,
    pub proofstep: usize,
    pub left_game: String,
    pub right_game: String,
    pub oracle: String,
    /// `!all-claims!` when the run checks the oracle's whole obligation set.
    pub claim: String,
    /// The claims come from the core claim set (story 23), not the obligation set.
    #[serde(default)]
    pub core: bool,
    pub all_claims: bool,
    /// The claims of the run, in the order they are checked. An admitted claim is listed and
    /// never checked.
    pub claims: Vec<ClaimInfo>,
    /// The output directory. Absolute — kept out of `trace.json` so two runs of
    /// an unchanged project produce identical bytes.
    #[serde(skip)]
    pub out_dir: String,
    /// How the artifacts are named: prefixed with the strategy on the Domino listing, plain
    /// on the EasyCrypt one (story 19 §4.6).
    #[serde(skip)]
    pub layout: Layout,
    /// `smt/`, relative to the output directory: the page links `<J>/<claim>.smt2` under it.
    pub smt_dir: String,
    pub options: LockstepOptionsView,
    /// The assumptions and definitions asserted once at solver level 0.
    pub base_frame_smt: String,
    pub goals: GoalsView,
    pub left_listing: String,
    pub right_listing: String,
    /// The folded listings (symbolic-execution story 28): what the page shows when the reader
    /// hides trivial branches. Every folded line names its label; the paths keep labels of
    /// the full listing.
    pub left_folded: FoldedListing,
    pub right_folded: FoldedListing,
    pub left_sites: BTreeMap<Label, SiteView>,
    pub right_sites: BTreeMap<Label, SiteView>,
    /// The roles of the EasyCrypt lines the IR does not decide (story 49); empty on the
    /// Domino listing.
    pub left_lines: Vec<LineInfo>,
    pub right_lines: Vec<LineInfo>,
    /// The inlined calls of the EasyCrypt listing; empty on the Domino listing.
    pub left_frames: Vec<FrameSpan>,
    pub right_frames: Vec<FrameSpan>,
    /// Syntactic terminal counts of the two lowered oracles: what a sequential
    /// run would pair up (left times right).
    pub left_syntactic: u64,
    pub right_syntactic: u64,
    /// A side tree of one-sided execution (symbolic-execution story 25): the right column is
    /// absent, and the viewer shows one column.
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    pub one_sided: bool,
    /// What a one-sided tree checks, for the page header: `side invariants of <C>` or
    /// `package invariants of <P>`. Empty for a joint tree.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub subject: String,
    /// The fingerprint of the tree (ADR 0008): `all` and each part, by name. Written for a side
    /// tree; empty for a joint tree, whose fingerprint `prove` keeps with its saved tree.
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    pub fingerprint: BTreeMap<String, String>,
    /// The line of a game hop on the Domino listing that assumes invariants it does not check
    /// (ADR 0031 point 5); `summary.txt` prints it. Empty otherwise.
    #[serde(skip_serializing_if = "String::is_empty")]
    pub unchecked: String,
}

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerdictCounts {
    pub verified: usize,
    /// Unreachable for either reason.
    pub unreachable: usize,
    /// Of those, the ones whose reason is a false dependency of the claim, not an infeasible
    /// pair.
    pub unreachable_dependency: usize,
    pub goal_fails: usize,
    pub inconclusive: usize,
}

impl VerdictCounts {
    pub(crate) fn bump(&mut self, v: &Verdict) {
        match v {
            Verdict::Verified => self.verified += 1,
            Verdict::Unreachable { reason } => {
                self.unreachable += 1;
                if matches!(reason, Unreachability::DependencyFalse { .. }) {
                    self.unreachable_dependency += 1;
                }
            }
            Verdict::GoalFails { .. } => self.goal_fails += 1,
            Verdict::Inconclusive { .. } => self.inconclusive += 1,
        }
    }

    /// The worst verdict of the claim over the joint paths so far. An unreachable verdict
    /// does not refute the claim, so it counts as verified.
    pub fn status(&self) -> ClaimStatus {
        if self.goal_fails > 0 {
            ClaimStatus::GoalFails
        } else if self.inconclusive > 0 {
            ClaimStatus::Inconclusive
        } else if self.verified + self.unreachable > 0 {
            ClaimStatus::Verified
        } else {
            ClaimStatus::NoneYet
        }
    }
}

/// [`VerdictCounts::status`]: what the viewer header and the `claims` summary line count.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ClaimStatus {
    Verified,
    Inconclusive,
    GoalFails,
    /// No joint path has a verdict for the claim yet.
    NoneYet,
}

/// One claim's verdict counts over the joint paths. Serialised with its
/// [`status`](VerdictCounts::status), so the page counts statuses and calculates none.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(from = "ClaimCountsJson", into = "ClaimCountsJson")]
pub struct ClaimCounts {
    pub claim: String,
    pub counts: VerdictCounts,
}

#[derive(Serialize, Deserialize)]
struct ClaimCountsJson {
    claim: String,
    #[serde(flatten)]
    counts: VerdictCounts,
    /// Derived from `counts`; read back for nothing.
    #[serde(default, skip_deserializing)]
    status: Option<ClaimStatus>,
}

impl From<ClaimCounts> for ClaimCountsJson {
    fn from(c: ClaimCounts) -> Self {
        let status = Some(c.counts.status());
        ClaimCountsJson {
            claim: c.claim,
            counts: c.counts,
            status,
        }
    }
}

impl From<ClaimCountsJson> for ClaimCounts {
    fn from(c: ClaimCountsJson) -> Self {
        ClaimCounts {
            claim: c.claim,
            counts: c.counts,
        }
    }
}

/// How many joint paths got this combination of verdicts, one per claim in
/// [`LockstepSummary::claims`]' order.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct VerdictCombo {
    #[serde(deserialize_with = "verdict_slugs")]
    pub verdicts: Vec<crate::debug::lockstep::StaticStr>,
    pub count: usize,
}

/// A combination's slugs back as the static strings [`VerdictCombo::verdicts`] holds.
fn verdict_slugs<'de, D: serde::Deserializer<'de>>(d: D) -> Result<Vec<&'static str>, D::Error> {
    let slugs = <Vec<String> as serde::Deserialize>::deserialize(d)?;
    slugs
        .iter()
        .map(|slug| {
            RANKED
                .iter()
                .chain(&["not-checked"])
                .find(|r| **r == slug)
                .copied()
                .ok_or_else(|| serde::de::Error::unknown_variant(slug, &RANKED))
        })
        .collect()
}

#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct LockstepSummary {
    pub joint_paths: usize,
    pub nodes: usize,
    /// Children of a split the solver proved infeasible.
    pub pruned_children: usize,
    pub node_kinds: BTreeMap<String, usize>,
    /// Verdict counts per claim, in the order the claims are checked.
    pub claims: Vec<ClaimCounts>,
    /// Joint paths per combination of verdicts, one per claim.
    pub verdict_combos: Vec<VerdictCombo>,
    /// Joint paths on which a state relation failed or was inconclusive, per
    /// relation.
    pub relation_failures: BTreeMap<String, usize>,
    pub stuck_points: usize,
}

/// A finished (or stopped) lockstep run.
#[derive(Debug, Clone)]
pub struct LockstepRun {
    pub meta: LockstepMeta,
    pub outcome: LockstepOutcome,
    pub summary: LockstepSummary,
    /// Wall-clock time; never serialised.
    pub elapsed: Duration,
}

impl LockstepRun {
    /// Every joint path is equal-output and invariant-preserving (or
    /// unreachable) and the tree was explored to the end. Stuck points do not
    /// count against it: they are places a proof needs a human, not failures.
    /// This is the process exit-code criterion.
    pub fn is_ok(&self) -> bool {
        self.outcome.stop_reason == StopReason::Completed
            && !self.outcome.pairs.iter().any(PairRecord::has_failure)
    }
}

/// The counts of `outcome` so far. `claims` names the claims of the run, in order, so the
/// counts are there even before the first joint path.
pub fn summarize(outcome: &LockstepOutcome, claims: &[ClaimInfo]) -> LockstepSummary {
    let mut s = LockstepSummary {
        joint_paths: outcome.pairs.len(),
        nodes: outcome.tree.nodes.len(),
        stuck_points: outcome.stuck.len(),
        claims: claims
            .iter()
            .filter(|c| !c.admitted)
            .map(|c| ClaimCounts {
                claim: c.name.clone(),
                counts: VerdictCounts::default(),
            })
            .collect(),
        ..LockstepSummary::default()
    };
    for node in &outcome.tree.nodes {
        *s.node_kinds
            .entry(node.kind.as_str().to_string())
            .or_insert(0) += 1;
        s.pruned_children += node
            .children
            .iter()
            .filter(|c| matches!(c.outcome, ChildOutcome::Pruned { .. }))
            .count();
    }
    let mut combos: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for p in &outcome.pairs {
        let mut combo = Vec::with_capacity(s.claims.len());
        for counts in &mut s.claims {
            match p.verdict_of(&counts.claim) {
                Some(verdict) => {
                    counts.counts.bump(verdict);
                    combo.push(rank(verdict));
                }
                None => combo.push(RANKED.len()),
            }
        }
        *combos.entry(combo).or_insert(0) += 1;
        for r in p.parts() {
            if r.verdict.is_failure() {
                *s.relation_failures.entry(r.name.clone()).or_insert(0) += 1;
            }
        }
    }
    s.verdict_combos = combos
        .into_iter()
        .map(|(combo, count)| VerdictCombo {
            verdicts: combo
                .into_iter()
                .map(|r| RANKED.get(r).copied().unwrap_or("not-checked"))
                .collect(),
            count,
        })
        .collect();
    s
}

pub(crate) const RANKED: [&str; 4] = ["verified", "unreachable", "goal-fails", "inconclusive"];

pub(crate) fn rank(v: &Verdict) -> usize {
    match v {
        Verdict::Verified => 0,
        Verdict::Unreachable { .. } => 1,
        Verdict::GoalFails { .. } => 2,
        Verdict::Inconclusive { .. } => 3,
    }
}

// ---------------------------------------------------------------------------
// Terms
// ---------------------------------------------------------------------------

/// The checks of lockstep execution on the EasyCrypt listing ([`ClaimSet::EasyCrypt`]):
/// `equal-output`, the conjunction of the `equal-aborts` and `same-output` goals with no
/// dependency, and `invariant` under `no-abort`.
pub(crate) fn easycrypt_queries(eqctx: &EquivalenceContext<'_>, oracle: &str) -> Vec<ClaimQuery> {
    let goal_of = |fact: BuiltInFact| {
        let claim = no_dependency_claim(fact.name(), ClaimKind::BuiltIn(fact));
        eqctx.claim_assumptions_and_goal(&claim, oracle).1
    };
    let equal_output: SmtExpr = SmtAnd(vec![
        goal_of(BuiltInFact::EqualAborts),
        goal_of(BuiltInFact::SameOutput),
    ])
    .into();
    vec![
        ClaimQuery::without_dependencies(EQUAL_OUTPUT, SmtAssert(SmtNot(equal_output)).into()),
        easycrypt_invariant_query(eqctx, oracle),
    ]
}

/// The engine's solver vocabulary for `oracle`, from the equivalence context.
fn lockstep_terms(
    eqctx: &EquivalenceContext<'_>,
    oracle: &str,
    claims: Vec<ClaimQuery>,
) -> LockstepTerms {
    LockstepTerms {
        claims,
        pairings: eqctx
            .randomness_mapping_candidates(oracle)
            .iter()
            .map(|entry| Pairing {
                left_sample: entry.sample_left,
                right_sample: entry.sample_right,
                offset_left: entry.offset_left,
                offset_right: entry.offset_right,
                premise: eqctx.randomness_mapping_premise(oracle, entry),
            })
            .collect(),
    }
}

/// The `invariant` check of the EasyCrypt listing. Its goal is what `inv` says after story 69:
/// the invariant relation on the new states. The package and game invariants are not in `inv`
/// any more: the oracle lemma assumes them, and the side-invariant lemmas of the compositions
/// prove them (ADR 0014). Its parts are the state relations but `invariant`. It has the one
/// dependency `no-abort` (story 87), as `inv` guards its relations under `!abort_flag`: on a
/// pair where a side aborts, the check is `unreachable (dependency-false: no-abort)`.
pub(crate) fn easycrypt_invariant_query(
    eqctx: &EquivalenceContext<'_>,
    oracle: &str,
) -> ClaimQuery {
    let claim = ResolvedClaim {
        name: "invariant".to_string(),
        kind: ClaimKind::StateRelation,
        dependencies: vec![ResolvedDependency {
            name: BuiltInFact::NoAbort.name().to_string(),
            kind: ClaimKind::BuiltIn(BuiltInFact::NoAbort),
        }],
        admitted: false,
    };
    ClaimQuery {
        parts: state_relation_parts(eqctx, oracle, state_relation_op_name),
        ..ClaimQuery::of(eqctx, &claim, oracle)
    }
}

/// The checks that lockstep execution on the EasyCrypt listing makes for `oracle`, one line
/// each: `equal-output` and `invariant` with their dependencies (`invariant [no-abort]`), then
/// the parts of `invariant` in the order of [`easycrypt_invariant_query`]. The `claims` part
/// of the joint-tree fingerprint hashes these lines, so a change of a dependency makes a saved
/// tree stale.
pub(crate) fn easycrypt_checks(eqctx: &EquivalenceContext<'_>, oracle: &str) -> Vec<String> {
    let queries = easycrypt_queries(eqctx, oracle);
    let claims = queries.iter().map(|q| {
        let dependencies: Vec<&str> = q.dependencies.iter().map(|(d, _)| d.as_str()).collect();
        format!("{} [{}]", q.name, dependencies.join(", "))
    });
    let parts = queries
        .iter()
        .flat_map(|q| q.parts.iter().map(|(name, _)| name.clone()));
    claims.chain(parts).collect()
}

// ---------------------------------------------------------------------------
// The command
// ---------------------------------------------------------------------------

/// Bridges the engine's callbacks to progress events, `smt/` files and the
/// periodic flush.
struct RunObserver<'a, 'o> {
    progress: &'a RefCell<&'o mut dyn DebugObserver>,
    meta: &'a LockstepMeta,
    out_dir: &'a Path,
    claims: &'a [ClaimInfo],
    throttle: FlushThrottle,
}

impl RunObserver<'_, '_> {
    /// Rewrite the artifacts of the run so far, as the live page (it
    /// refreshes itself), if the throttle allows.
    fn flush_if_due(&mut self, outcome: &LockstepOutcome) -> Result<(), DebugError> {
        if self.throttle.due(Instant::now()) {
            let summary = summarize(outcome, self.claims);
            lockstep_report::flush(self.meta, outcome, &summary, self.out_dir, true)?;
        }
        Ok(())
    }
}

impl LockstepObserver for RunObserver<'_, '_> {
    fn node_entered(&mut self, outcome: &LockstepOutcome, node: usize) -> Result<(), DebugError> {
        self.progress.borrow_mut().on_event(&DebugEvent::JointNode {
            index: node,
            kind: outcome.tree.nodes[node].kind.as_str(),
        });
        self.flush_if_due(outcome)
    }

    fn pair_checked(
        &mut self,
        outcome: &LockstepOutcome,
        pair: &PairRecord,
        _left: &TerminalPath,
        _right: &TerminalPath,
        elapsed: Duration,
    ) -> Result<(), DebugError> {
        self.progress
            .borrow_mut()
            .on_event(&DebugEvent::JointPairChecked {
                id: &pair.id,
                claims: &pair.claims,
                elapsed,
            });
        self.flush_if_due(outcome)
    }

    fn stuck_found(&mut self, _outcome: &LockstepOutcome, stuck: &StuckPoint) {
        self.progress
            .borrow_mut()
            .on_event(&DebugEvent::StuckPointFound {
                id: &stuck.id,
                side: stuck.side,
                label: stuck.label,
                reason: stuck.reason.as_str(),
            });
    }
}

/// Drop the refresh tag from the page on disk, after a run that died without
/// its final write. Best effort: the run's own error is what gets reported.
fn settle_page(out_dir: &Path, layout: Layout) {
    let path = out_dir.join(layout.viewer());
    if let Ok(page) = std::fs::read_to_string(&path) {
        let _ = std::fs::write(&path, lockstep_viewer::without_refresh(&page));
    }
}

/// The code the engine walks: the Domino listing (`inline_oracle` on the `DebugTransform`
/// game instances, `domino debug --lockstep`) or the EasyCrypt one (`domino easycrypt debug`
/// and `prove`). The engine does not care which it is.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ListingKind {
    EasyCrypt,
    Domino,
}

impl ListingKind {
    pub(crate) fn as_str(self) -> &'static str {
        match self {
            ListingKind::EasyCrypt => "easycrypt",
            ListingKind::Domino => "domino",
        }
    }

    /// The EasyCrypt listing has one strategy, so its directory keeps the plain names
    /// (`prove` resolves `index.html` by relative href). The Domino listing shares its
    /// directory with the sequential strategy, and so prefixes its own.
    fn layout(self) -> Layout {
        match self {
            ListingKind::EasyCrypt => Layout::Plain,
            ListingKind::Domino => Layout::Strategy(LOCKSTEP),
        }
    }
}

/// The strategy name of lockstep execution, in [`LockstepMeta::mode`] and in every Domino
/// artifact name.
pub const LOCKSTEP: &str = "lockstep";

/// Run lockstep execution on the **EasyCrypt** listing for one oracle of the equivalence at
/// `req_proofstep` of `req_proof` — what `domino easycrypt debug` does, and the call
/// `prove` makes. The claims are the EasyCrypt claim set, with no dependencies. Writes the
/// artifacts under `out` (default
/// `_build/easycrypt/<theorem>/!debug!/<left>-<right>/<oracle>/`).
#[allow(clippy::too_many_arguments)]
pub fn run_lockstep_command<P, B>(
    project: &P,
    req_proof: &str,
    req_proofstep: usize,
    oracle: &str,
    opts: &LockstepDebugOptions,
    backend: &B,
    out: Option<PathBuf>,
    observer: &mut dyn DebugObserver,
    stop: Option<&AtomicBool>,
) -> Result<LockstepRun, DebugError>
where
    P: Project,
    B: SmtSolverBackend,
{
    run_lockstep_on(
        ListingKind::EasyCrypt,
        ClaimSet::EasyCrypt,
        project,
        req_proof,
        req_proofstep,
        oracle,
        opts,
        backend,
        out,
        observer,
        stop,
    )
}

/// Run lockstep execution on the **Domino** listing — `domino debug --lockstep`. The claims are
/// those of `claim_set` ([`ClaimSet::Obligations`] or [`ClaimSet::Core`]). Writes the lockstep
/// artifacts and the result record under `out` (default [`layout::run_dir`] under
/// `_build/debug`, in the directory [`ClaimSet::dir`] names).
#[allow(clippy::too_many_arguments)]
pub fn run_lockstep_domino<P, B>(
    project: &P,
    req_proof: &str,
    req_proofstep: usize,
    oracle: &str,
    claim_set: ClaimSet,
    opts: &LockstepDebugOptions,
    backend: &B,
    out: Option<PathBuf>,
    observer: &mut dyn DebugObserver,
    stop: Option<&AtomicBool>,
) -> Result<LockstepRun, DebugError>
where
    P: Project,
    B: SmtSolverBackend,
{
    run_lockstep_on(
        ListingKind::Domino,
        claim_set,
        project,
        req_proof,
        req_proofstep,
        oracle,
        opts,
        backend,
        out,
        observer,
        stop,
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn run_lockstep_on<P, B>(
    listing: ListingKind,
    claim_set: ClaimSet,
    project: &P,
    req_proof: &str,
    req_proofstep: usize,
    oracle: &str,
    opts: &LockstepDebugOptions,
    backend: &B,
    out: Option<PathBuf>,
    observer: &mut dyn DebugObserver,
    stop: Option<&AtomicBool>,
) -> Result<LockstepRun, DebugError>
where
    P: Project,
    B: SmtSolverBackend,
{
    let started = Instant::now();
    let layout = listing.layout();

    let theorem = project
        .get_theorem(req_proof)
        .ok_or_else(|| DebugError::TheoremNotFound {
            name: req_proof.to_string(),
        })?;
    let eq = equivalence_of(theorem, req_proofstep)?;

    // The same three transforms of the theorem as the sequential debugger, plus
    // the one `domino easycrypt export` exports: the base frame comes from the
    // treeified pipeline, the executed game instances from `DebugTransform`, and
    // the listing lowered from `EasyCryptTransform`.
    let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(theorem)?;
    let mut eqctx = EquivalenceContext::new(eq, &theorem_eq, &auxs_eq);
    eqctx.load_invariants(project)?;

    let (theorem_dbg, auxs_dbg) = DebugTransform.transform_theorem(theorem)?;
    let left_inst = theorem_dbg
        .find_game_instance(eq.left_name())
        .expect("left game instance exists");
    let right_inst = theorem_dbg
        .find_game_instance(eq.right_name())
        .expect("right game instance exists");
    let sample_info_of = |name: &str| {
        &auxs_dbg
            .iter()
            .find(|(n, _)| n == name)
            .expect("aux for game instance")
            .1
            .sample_info
    };

    if !eqctx
        .left_game_inst_ctx()
        .game()
        .exports
        .iter()
        .any(|export| export.name() == oracle)
    {
        return Err(DebugError::OracleNotExported {
            oracle: oracle.to_string(),
            game_inst: eq.left_name().to_string(),
        });
    }

    let (left_inl, right_inl) = match listing {
        ListingKind::EasyCrypt => {
            let (theorem_ec, _) = EasyCryptTransform.transform_theorem(theorem)?;
            (
                inline_oracle_ec(
                    theorem_ec
                        .find_game_instance(eq.left_name())
                        .expect("left game instance exists"),
                    oracle,
                )?,
                inline_oracle_ec(
                    theorem_ec
                        .find_game_instance(eq.right_name())
                        .expect("right game instance exists"),
                    oracle,
                )?,
            )
        }
        ListingKind::Domino => (
            inline_oracle(left_inst, oracle)?,
            inline_oracle(right_inst, oracle)?,
        ),
    };

    let ResolvedClaims {
        queries: claim_queries,
        infos: claim_infos,
        all: all_claims,
        label: claim_label,
        ..
    } = claim_set.resolve(&eqctx, oracle)?;

    observer.on_event(&DebugEvent::Started {
        oracle,
        claim: &claim_label,
        admitted: false,
    });

    let target = Target {
        theorem: eq.theorem_name().to_string(),
        proofstep: req_proofstep,
        left: eq.left_name().to_string(),
        right: eq.right_name().to_string(),
        oracle: oracle.to_string(),
    };
    let out_dir = out.unwrap_or_else(|| {
        let mut path = project.get_root_dir();
        match listing {
            ListingKind::EasyCrypt => {
                path.push("_build/easycrypt");
                path.push(eq.theorem_name());
                path.push("!debug!");
            }
            ListingKind::Domino => {
                return layout::run_dir(&path.join(DOMINO_DEBUG_DIR), &target, &claim_label);
            }
        }
        path.push(format!("{}-{}", eq.left_name(), eq.right_name()));
        path.push(oracle);
        path
    });
    std::fs::create_dir_all(layout.path(&out_dir, "models"))?;

    // The assumptions: what every claim shares. A claim's own dependencies wait for the
    // terminal pair.
    let base = shared_base_frame(&eqctx, oracle);
    let base_frame_smt = base
        .iter()
        .map(|e| e.to_string())
        .collect::<Vec<_>>()
        .join("\n");

    let goals_view = GoalsView {
        claims: claim_queries.iter().map(ClaimQuery::view).collect(),
    };
    let terms = lockstep_terms(&eqctx, oracle, claim_queries);

    let meta = LockstepMeta {
        schema: LOCKSTEP_TRACE_SCHEMA,
        mode: LOCKSTEP,
        listing: listing.as_str(),
        theorem: eq.theorem_name().to_string(),
        proofstep: req_proofstep,
        left_game: eq.left_name().to_string(),
        right_game: eq.right_name().to_string(),
        oracle: oracle.to_string(),
        claim: claim_label.clone(),
        core: claim_set.is_core(),
        all_claims,
        claims: claim_infos,
        out_dir: out_dir.display().to_string(),
        layout,
        smt_dir: layout.rel("smt"),
        options: LockstepOptionsView::from(opts),
        base_frame_smt,
        goals: goals_view,
        left_listing: left_inl.listing.text.clone(),
        right_listing: right_inl.listing.text.clone(),
        left_folded: FoldedListing::of(&left_inl),
        right_folded: FoldedListing::of(&right_inl),
        left_sites: sites_view(&left_inl.listing),
        right_sites: sites_view(&right_inl.listing),
        left_lines: left_inl.listing.lines.clone(),
        right_lines: right_inl.listing.lines.clone(),
        left_frames: left_inl.listing.frames.clone(),
        right_frames: right_inl.listing.frames.clone(),
        left_syntactic: count_terminals(&left_inl),
        right_syntactic: count_terminals(&right_inl),
        one_sided: false,
        subject: String::new(),
        fingerprint: BTreeMap::new(),
        unchecked: match listing {
            ListingKind::Domino => hop_unchecked_line(project, &eqctx),
            ListingKind::EasyCrypt => String::new(),
        },
    };

    let smt_header = format!(
        "; {} — theorem {}, game hop {}, {} == {}\n; oracle {}\n",
        match listing {
            ListingKind::EasyCrypt => "domino easycrypt debug",
            ListingKind::Domino => "domino debug --lockstep",
        },
        meta.theorem,
        meta.proofstep,
        meta.left_game,
        meta.right_game,
        meta.oracle
    );
    let smt_writer = SmtWriter::new(&out_dir, layout, opts.smt_out, smt_header)?;

    let mut solver = if opts.transcript {
        std::fs::create_dir_all(layout.path(&out_dir, ""))?;
        let transcript = std::fs::File::create(layout.path(&out_dir, "transcript.smt2"))?;
        RecordingSolver::with_transcript(backend, transcript)?
    } else {
        RecordingSolver::new(backend)?
    };
    if let Some(ms) = opts.timeout_ms {
        solver.set_option("tlimit-per", &ms.to_string())?;
    }
    for entry in &base {
        solver.write_smt(entry.clone())?;
    }

    // An empty trace first, so the directory is complete even if the run dies.
    let empty = LockstepOutcome {
        tree: Default::default(),
        pairs: Vec::new(),
        stuck: Vec::new(),
        stop_reason: StopReason::Completed,
    };
    lockstep_report::flush(
        &meta,
        &empty,
        &summarize(&empty, &meta.claims),
        &out_dir,
        true,
    )?;

    let progress = RefCell::new(observer);
    let engine_opts = LockstepOptions {
        max_paths: opts.max_paths,
        stop,
        out_dir: &out_dir,
        layout,
        smt: Some(&smt_writer),
    };
    let mut run_observer = RunObserver {
        progress: &progress,
        meta: &meta,
        out_dir: &out_dir,
        claims: &meta.claims,
        throttle: FlushThrottle::new(FLUSH_GAP, Instant::now()),
    };
    let outcome = run_lockstep(
        &mut solver,
        LockstepSide {
            inlined: &left_inl,
            game_inst: left_inst,
            sample_info: sample_info_of(eq.left_name()),
        },
        LockstepSide {
            inlined: &right_inl,
            game_inst: right_inst,
            sample_info: sample_info_of(eq.right_name()),
        },
        &terms,
        &engine_opts,
        &mut run_observer,
    );
    solver.close();
    let outcome = match outcome {
        Ok(outcome) => outcome,
        Err(e) => {
            // The run ended without a final write: the page must not keep
            // refreshing forever.
            settle_page(&out_dir, layout);
            return Err(e);
        }
    };

    let summary = summarize(&outcome, &meta.claims);
    let finish = || -> std::io::Result<()> {
        std::fs::write(
            out_dir.join("inlined.txt"),
            render::side_by_side(&meta.left_listing, &meta.right_listing),
        )?;
        lockstep_report::flush(&meta, &outcome, &summary, &out_dir, false)
    };
    if let Err(e) = finish() {
        settle_page(&out_dir, layout);
        return Err(e.into());
    }

    progress
        .borrow_mut()
        .on_event(&DebugEvent::LockstepFinished {
            pairs: outcome.pairs.len(),
            stuck: outcome.stuck.len(),
            stop_reason: outcome.stop_reason,
        });

    let run = LockstepRun {
        meta,
        outcome,
        summary,
        elapsed: started.elapsed(),
    };
    if listing == ListingKind::Domino {
        index::write_result(&SweepEntry::from_lockstep(target, &run))?;
    }
    Ok(run)
}

#[cfg(all(test, feature = "cvc5-lib"))]
mod tests {
    use super::*;
    use crate::debug::ir::inline_oracle;
    use crate::debug::lockstep::{ChildOutcome, NodeKind, StuckReason};
    use crate::debug::progress::NopObserver;
    use crate::project::{DirectoryFiles, DirectoryProject};
    use crate::util::smtsolver::cvc5lib::Cvc5LibBackend;

    fn counts(
        verified: usize,
        unreachable: usize,
        goal_fails: usize,
        inconclusive: usize,
    ) -> VerdictCounts {
        VerdictCounts {
            verified,
            unreachable,
            unreachable_dependency: 0,
            goal_fails,
            inconclusive,
        }
    }

    #[test]
    fn a_claim_status_is_its_worst_verdict_so_far() {
        assert_eq!(counts(3, 1, 1, 0).status(), ClaimStatus::GoalFails);
        assert_eq!(counts(3, 1, 0, 1).status(), ClaimStatus::Inconclusive);
        assert_eq!(counts(3, 0, 0, 0).status(), ClaimStatus::Verified);
        assert_eq!(counts(0, 0, 0, 0).status(), ClaimStatus::NoneYet);
    }

    #[test]
    fn a_goal_failure_outranks_an_inconclusive_verdict() {
        assert_eq!(counts(0, 0, 1, 1).status(), ClaimStatus::GoalFails);
    }

    #[test]
    fn a_claim_unreachable_on_every_path_is_verified() {
        assert_eq!(counts(0, 2, 0, 0).status(), ClaimStatus::Verified);
    }

    #[test]
    fn the_trace_gives_each_claim_its_status() {
        let claim = ClaimCounts {
            claim: "c".into(),
            counts: counts(0, 0, 0, 1),
        };
        let json = serde_json::to_value(&claim).unwrap();
        assert_eq!(json["status"], "inconclusive");
        assert_eq!(json["inconclusive"], 1);
        let back: ClaimCounts = serde_json::from_value(json).unwrap();
        assert_eq!(back, claim);
        assert_eq!(
            serde_json::to_value(ClaimStatus::NoneYet).unwrap(),
            "none-yet"
        );
    }

    #[test]
    fn the_claims_line_counts_claims_by_status() {
        let claim = |name: &str, c| ClaimCounts {
            claim: name.into(),
            counts: c,
        };
        let summary = LockstepSummary {
            claims: vec![
                claim("a", counts(2, 0, 0, 0)),
                claim("b", counts(1, 0, 1, 0)),
                claim("c", counts(1, 0, 0, 1)),
                claim("d", counts(0, 1, 0, 0)),
            ],
            ..LockstepSummary::default()
        };
        assert_eq!(
            lockstep_report::claims_line(&summary),
            "4 (2 verified, 1 inconclusive, 1 GOAL FAILS)"
        );
        let none = LockstepSummary {
            claims: vec![claim("a", counts(0, 0, 0, 0))],
            ..LockstepSummary::default()
        };
        assert_eq!(lockstep_report::claims_line(&none), "1 (1 pending)");
    }

    fn equal_output(p: &PairRecord) -> &Verdict {
        p.verdict_of(EQUAL_OUTPUT).expect("the EasyCrypt claim set")
    }

    fn invariant(p: &PairRecord) -> &Verdict {
        p.verdict_of("invariant").expect("the EasyCrypt claim set")
    }

    /// One oracle of `testdata/lockstep/rules`, whose two sides are built so that
    /// each rule of the story's §3.3 fires on its own oracle. The engine runs on
    /// the Domino listing: it is listing-agnostic, and that listing has no
    /// exit guards to get in the way of exact node sequences.
    fn run_rules(oracle: &str) -> LockstepRun {
        run_rules_with(oracle, LockstepDebugOptions::default(), None)
    }

    fn run_rules_with(
        oracle: &str,
        opts: LockstepDebugOptions,
        out: Option<PathBuf>,
    ) -> LockstepRun {
        let dir = "testdata/lockstep/rules";
        let files = DirectoryFiles::load(Path::new(dir)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(dir), &files).unwrap();
        let out = out.unwrap_or_else(|| tempfile::tempdir().unwrap().keep());
        run_lockstep_on(
            ListingKind::Domino,
            ClaimSet::EasyCrypt,
            &project,
            "T",
            0,
            oracle,
            &opts,
            &Cvc5LibBackend::new(true, opts.timeout_ms),
            Some(out),
            &mut NopObserver,
            None,
        )
        .unwrap()
    }

    fn kinds(run: &LockstepRun) -> Vec<NodeKind> {
        run.outcome.tree.nodes.iter().map(|n| n.kind).collect()
    }

    fn verdicts(run: &LockstepRun) -> Vec<(&'static str, &'static str)> {
        run.outcome
            .pairs
            .iter()
            .map(|p| (RANKED[rank(equal_output(p))], RANKED[rank(invariant(p))]))
            .collect()
    }

    #[test]
    fn a_condition_the_path_decides_is_a_determined_branch() {
        let run = run_rules("Determined");
        assert_eq!(
            kinds(&run),
            [
                NodeKind::Synchronized, // both asserts test `x >= 0`
                NodeKind::Determined,   // `x < 0` cannot hold once the assert held
                NodeKind::TerminalPair,
                NodeKind::TerminalPair, // both aborted
            ]
        );
        let node = &run.outcome.tree.nodes[1];
        assert_eq!(node.children.len(), 1);
        assert_eq!(node.children[0].left.as_ref().unwrap().decision, "else");
        assert!(node.children[0].right.is_none(), "the right side waited");
    }

    #[test]
    fn equivalent_conditions_are_a_synchronized_branch() {
        let run = run_rules("Synced");
        assert_eq!(
            kinds(&run),
            [
                NodeKind::Synchronized,
                NodeKind::TerminalPair,
                NodeKind::TerminalPair
            ]
        );
        // two children: both take then, both take else
        let root = &run.outcome.tree.nodes[0];
        let steps: Vec<_> = root
            .children
            .iter()
            .map(|c| {
                (
                    c.left.as_ref().unwrap().decision.clone(),
                    c.right.as_ref().unwrap().decision.clone(),
                )
            })
            .collect();
        assert_eq!(
            steps,
            [
                ("then".into(), "then".into()),
                ("else".into(), "else".into())
            ]
        );
        assert_eq!(verdicts(&run), [("verified", "verified"); 2]);
    }

    #[test]
    fn unrelated_conditions_split_into_every_combination() {
        let run = run_rules("Split");
        assert_eq!(kinds(&run)[0], NodeKind::Split);
        assert_eq!(run.outcome.tree.nodes[0].children.len(), 4);
        assert_eq!(run.summary.pruned_children, 0);
        // (then,then) and (else,else) agree; the mixed ones return 1 against 2
        assert_eq!(
            verdicts(&run),
            [
                ("verified", "verified"),
                ("goal-fails", "verified"),
                ("goal-fails", "verified"),
                ("verified", "verified"),
            ]
        );
        assert!(!run.is_ok());
    }

    #[test]
    fn a_split_prunes_the_combinations_the_solver_proves_infeasible() {
        let run = run_rules("SplitPruned");
        let root = &run.outcome.tree.nodes[0];
        assert_eq!(root.kind, NodeKind::Split);
        let pruned: Vec<bool> = root
            .children
            .iter()
            .map(|c| matches!(c.outcome, ChildOutcome::Pruned { .. }))
            .collect();
        // (b, not b) and (not b, b) are the only feasible ones
        assert_eq!(pruned, [true, false, false, true]);
        assert_eq!(run.outcome.pairs.len(), 2);
        assert_eq!(verdicts(&run), [("verified", "verified"); 2]);
    }

    #[test]
    fn a_branch_on_one_side_splits_that_side_alone() {
        let run = run_rules("OneSided");
        assert_eq!(
            kinds(&run),
            [
                NodeKind::Split,
                NodeKind::TerminalPair,
                NodeKind::TerminalPair
            ]
        );
        for child in &run.outcome.tree.nodes[0].children {
            assert!(child.left.is_some() && child.right.is_none());
        }
    }

    #[test]
    fn samplings_the_mapping_forces_equal_are_synchronized() {
        let run = run_rules("SyncSample");
        assert_eq!(
            kinds(&run),
            [NodeKind::SamplingSynchronized, NodeKind::TerminalPair]
        );
        assert_eq!(verdicts(&run), [("verified", "verified")]);
        assert!(run.outcome.stuck.is_empty());
    }

    #[test]
    fn a_sampling_the_mapping_relates_to_nothing_is_independent() {
        let run = run_rules("IndepSample");
        assert_eq!(
            kinds(&run),
            [
                NodeKind::SamplingIndependent,
                NodeKind::SamplingSynchronized,
                NodeKind::TerminalPair
            ]
        );
        assert!(run.outcome.tree.nodes[0].children[0].right.is_none());
        assert!(run.outcome.stuck.is_empty());
    }

    #[test]
    fn a_mapping_that_depends_on_an_argument_is_a_stuck_point() {
        let run = run_rules("StuckArg");
        assert_eq!(
            kinds(&run),
            [NodeKind::Stuck, NodeKind::Stuck, NodeKind::TerminalPair]
        );
        // the pairing holds only for x > 0, so neither draw can be handed to
        // EasyCrypt as paired: left first, then right
        let stuck: Vec<_> = run
            .outcome
            .stuck
            .iter()
            .map(|s| (s.id.as_str(), s.side, s.reason))
            .collect();
        assert_eq!(
            stuck,
            [
                ("S1", "left", StuckReason::PairingSatNotValid),
                ("S2", "right", StuckReason::PairingSatNotValid),
            ]
        );
        // the execution went on with Domino's semantics, so the path still got
        // a verdict: the draws are equal only for x > 0
        assert_eq!(verdicts(&run)[0].0, "goal-fails");
    }

    #[test]
    fn samplings_in_opposite_orders_are_stuck_with_the_reasons_of_their_places() {
        let run = run_rules("StuckOrder");
        let stuck: Vec<_> = run
            .outcome
            .stuck
            .iter()
            .map(|s| (s.id.as_str(), s.side, s.reason))
            .collect();
        assert_eq!(
            stuck,
            [
                // left draws s1 first; its partner is right's second draw
                ("S1", "left", StuckReason::PartnerNotAtHead),
                // right's s1 comes when left has ended
                ("S2", "right", StuckReason::NoPartnerReachable),
            ]
        );
        assert_eq!(
            kinds(&run),
            [
                NodeKind::Stuck,
                NodeKind::SamplingSynchronized,
                NodeKind::Stuck,
                NodeKind::TerminalPair
            ]
        );
    }

    #[test]
    fn both_sides_are_checked_for_equal_output_at_a_terminal_pair() {
        let run = run_rules("BadOutput");
        assert_eq!(verdicts(&run), [("goal-fails", "verified")]);
        let model = match equal_output(&run.outcome.pairs[0]) {
            Verdict::GoalFails { model } => model.clone(),
            other => panic!("expected a failure, got {other:?}"),
        };
        assert_eq!(model, "lockstep/models/J1.equal-output.smt2");
    }

    /// Story 21: `invariant` is never a part of itself, so a project whose only state
    /// relation is `invariant` has no parts.
    #[test]
    fn a_failing_invariant_is_not_a_part_of_itself() {
        let run = run_rules("BadState");
        assert_eq!(verdicts(&run), [("verified", "goal-fails")]);
        assert!(run.outcome.pairs[0].parts().is_empty());
        assert!(run.summary.relation_failures.is_empty());
    }

    /// Story 69: on the EasyCrypt listing, the `invariant` goal is the invariant relation only.
    /// The package and game invariants belong to the side-invariant lemmas of the composition
    /// (ADR 0014): they are neither in the goal nor parts of it.
    #[test]
    fn the_side_invariants_are_not_checked_by_lockstep_execution_on_the_easycrypt_listing() {
        let dir = "testdata/easycrypt/story58";
        let files = DirectoryFiles::load(Path::new(dir)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(dir), &files).unwrap();
        let opts = LockstepDebugOptions::default();
        let run = run_lockstep_on(
            ListingKind::EasyCrypt,
            ClaimSet::EasyCrypt,
            &project,
            "OneSided",
            0,
            "Inc",
            &opts,
            &Cvc5LibBackend::new(true, opts.timeout_ms),
            Some(tempfile::tempdir().unwrap().keep()),
            &mut NopObserver,
            None,
        )
        .unwrap();
        assert!(!run.outcome.pairs.is_empty());
        let invariant_goal = &run.meta.goals.claims[1];
        assert_eq!(invariant_goal.claim, "invariant");
        assert!(invariant_goal.parts.is_empty());
        for claim in [
            "package-invariant!main!L-C!",
            "package-invariant!main!R-C!",
            "game-invariant!main!L!",
            "game-invariant!main!R!",
        ] {
            assert!(
                !invariant_goal.smt.contains(claim),
                "{claim} in {}",
                invariant_goal.smt
            );
        }
        for pair in &run.outcome.pairs {
            assert!(
                matches!(
                    invariant(pair),
                    Verdict::Verified | Verdict::Unreachable { .. }
                ),
                "{}",
                pair.id
            );
            assert!(pair.parts().is_empty(), "{}", pair.id);
        }
    }

    /// Story 21: lockstep execution on the Domino listing gets the same breakdown from the
    /// claim checker, and its page names no EasyCrypt operator.
    #[test]
    fn a_lockstep_run_on_the_domino_listing_breaks_a_failing_invariant_down() {
        let dir = "testdata/debug/story21";
        let files = DirectoryFiles::load(Path::new(dir)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(dir), &files).unwrap();
        let opts = LockstepDebugOptions::default();
        let out = tempfile::tempdir().unwrap().keep();
        let run = run_lockstep_on(
            ListingKind::Domino,
            ClaimSet::Obligations { only: None },
            &project,
            "T",
            0,
            "Bump",
            &opts,
            &Cvc5LibBackend::new(true, opts.timeout_ms),
            Some(out.clone()),
            &mut NopObserver,
            None,
        )
        .unwrap();
        let parts: Vec<Vec<(&str, &str)>> = run
            .outcome
            .pairs
            .iter()
            .map(|p| {
                p.parts()
                    .iter()
                    .map(|r| (r.name.as_str(), r.verdict.slug()))
                    .collect()
            })
            .collect();
        assert!(parts.contains(&vec![
            ("state-relation rel_ctr", "goal-fails"),
            ("state-relation rel_seen", "verified"),
        ]));
        assert!(parts.contains(&Vec::new()));
        let pages = crate::debug::driver::story21_tests::viewers_under(&out);
        assert!(!pages.is_empty());
        for page in pages {
            assert!(!page.contains("StateRelation_"));
            assert!(page.contains("function verdictsList("));
        }
    }

    #[test]
    fn a_relation_breakdown_is_only_made_for_a_failing_invariant() {
        let run = run_rules("Synced");
        assert!(run.outcome.pairs.iter().all(|p| p.parts().is_empty()));
    }

    #[test]
    fn equal_output_fails_when_exactly_one_side_aborts() {
        let run = run_rules("AbortDiff");
        // the left assert holds: both return 1; it fails: left aborts, right returns
        let by_abort: Vec<_> = run
            .outcome
            .pairs
            .iter()
            .map(|p| {
                (
                    p.left.terminal.is_abort,
                    p.right.terminal.is_abort,
                    rank(equal_output(p)),
                )
            })
            .collect();
        assert_eq!(by_abort, [(false, false, 0), (true, false, 2)]);
    }

    #[test]
    fn equal_output_holds_when_both_sides_abort() {
        let run = run_rules("AbortBoth");
        let by_abort: Vec<_> = run
            .outcome
            .pairs
            .iter()
            .map(|p| {
                (
                    p.left.terminal.is_abort,
                    p.right.terminal.is_abort,
                    rank(equal_output(p)),
                )
            })
            .collect();
        assert_eq!(by_abort, [(false, false, 0), (true, true, 0)]);
    }

    #[test]
    fn the_invariant_is_not_asked_of_a_pair_that_aborts() {
        // EasyCrypt's `inv` guards its relations under `!abort_flag`, so the
        // EasyCrypt claim set checks `invariant` under `no-abort` (story 87).
        // Without an abort the counters differ, and the claim fails.
        let run = run_rules("AbortState");
        let by_abort: Vec<_> = run
            .outcome
            .pairs
            .iter()
            .map(|p| {
                (
                    p.left.terminal.is_abort,
                    p.right.terminal.is_abort,
                    rank(equal_output(p)),
                    rank(invariant(p)),
                )
            })
            .collect();
        assert_eq!(by_abort, [(false, false, 0, 2), (true, true, 0, 1)]);
        assert_no_abort_scope(invariant(&run.outcome.pairs[1]));
        assert!(run.outcome.pairs[1].parts().is_empty());
    }

    fn assert_no_abort_scope(v: &Verdict) {
        assert!(
            matches!(
                v,
                Verdict::Unreachable {
                    reason: Unreachability::DependencyFalse { dependency }
                } if dependency == "no-abort"
            ),
            "{v:?}"
        );
    }

    #[test]
    fn the_invariant_is_unreachable_where_exactly_one_side_aborts() {
        let run = run_rules("AbortDiff");
        let p = run
            .outcome
            .pairs
            .iter()
            .find(|p| p.left.terminal.is_abort != p.right.terminal.is_abort)
            .unwrap();
        assert_eq!(rank(equal_output(p)), 2);
        assert_no_abort_scope(invariant(p));
    }

    #[test]
    fn the_invariant_is_unreachable_where_both_sides_abort() {
        let run = run_rules("AbortBoth");
        let p = &run.outcome.pairs[1];
        assert_eq!(rank(equal_output(p)), 0);
        assert_no_abort_scope(invariant(p));
    }

    #[test]
    fn two_runs_give_identical_traces_and_ids() {
        for oracle in ["Split", "StuckOrder", "SplitPruned"] {
            let a = tempfile::tempdir().unwrap();
            let b = tempfile::tempdir().unwrap();
            run_rules_with(
                oracle,
                LockstepDebugOptions::default(),
                Some(a.path().to_path_buf()),
            );
            run_rules_with(
                oracle,
                LockstepDebugOptions::default(),
                Some(b.path().to_path_buf()),
            );
            for file in [
                "lockstep_trace.json",
                "lockstep_summary.txt",
                "lockstep_viewer.html",
            ] {
                assert_eq!(
                    std::fs::read_to_string(a.path().join(file)).unwrap(),
                    std::fs::read_to_string(b.path().join(file)).unwrap(),
                    "{oracle}: {file} differs between two runs"
                );
            }
        }
    }

    #[test]
    fn ids_follow_depth_first_order() {
        let run = run_rules("Split");
        let ids: Vec<_> = run.outcome.pairs.iter().map(|p| p.id.as_str()).collect();
        assert_eq!(ids, ["J1", "J2", "J3", "J4"]);
        // a pair's node is the terminal-pair node carrying its id, in pre-order
        let nodes: Vec<usize> = run.outcome.pairs.iter().map(|p| p.node).collect();
        assert!(nodes.windows(2).all(|w| w[0] < w[1]));
        for pair in &run.outcome.pairs {
            let node = &run.outcome.tree.nodes[pair.node];
            assert_eq!(node.pair.as_deref(), Some(pair.id.as_str()));
        }
    }

    #[test]
    fn max_paths_counts_joint_paths() {
        let run = run_rules_with(
            "Split",
            LockstepDebugOptions {
                max_paths: Some(2),
                ..LockstepDebugOptions::default()
            },
            None,
        );
        assert_eq!(run.outcome.pairs.len(), 2);
        assert_eq!(run.outcome.stop_reason, StopReason::MaxPaths { limit: 2 });
        assert!(!run.is_ok());
        // what the run did not reach stays visible in the tree
        assert!(run.outcome.tree.nodes[0]
            .children
            .iter()
            .any(|c| matches!(c.outcome, ChildOutcome::NotExplored)));
    }

    #[test]
    fn a_stop_request_ends_the_run_at_the_next_node() {
        let dir = "testdata/lockstep/rules";
        let files = DirectoryFiles::load(Path::new(dir)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(dir), &files).unwrap();
        let stop = AtomicBool::new(true);
        let run = run_lockstep_on(
            ListingKind::Domino,
            ClaimSet::EasyCrypt,
            &project,
            "T",
            0,
            "Split",
            &LockstepDebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(tempfile::tempdir().unwrap().keep()),
            &mut NopObserver,
            Some(&stop),
        )
        .unwrap();
        assert_eq!(run.outcome.stop_reason, StopReason::Interrupted);
        assert!(run.outcome.pairs.is_empty());
        // Story 22: the result record is written after an interrupt too.
        let record: serde_json::Value = serde_json::from_str(
            &std::fs::read_to_string(Path::new(&run.meta.out_dir).join("lockstep_result.json"))
                .unwrap(),
        )
        .unwrap();
        assert_eq!(record["stop_reason"], "interrupted");
        assert_eq!(record["strategy"], "lockstep");
    }

    /// Records the calls the engine makes to a `LockstepObserver`.
    #[derive(Default)]
    struct Recorder {
        entered: Vec<usize>,
        left: Vec<usize>,
        children: Vec<(usize, usize)>,
        pairs: Vec<String>,
        stuck: Vec<String>,
    }

    impl LockstepObserver for Recorder {
        fn node_entered(&mut self, _: &LockstepOutcome, node: usize) -> Result<(), DebugError> {
            self.entered.push(node);
            Ok(())
        }
        fn child_entered(
            &mut self,
            _: &LockstepOutcome,
            node: usize,
            child: usize,
        ) -> Result<(), DebugError> {
            self.children.push((node, child));
            Ok(())
        }
        fn pair_checked(
            &mut self,
            _: &LockstepOutcome,
            pair: &PairRecord,
            _: &TerminalPath,
            _: &TerminalPath,
            _: Duration,
        ) -> Result<(), DebugError> {
            self.pairs.push(pair.id.clone());
            Ok(())
        }
        fn stuck_found(&mut self, _: &LockstepOutcome, stuck: &StuckPoint) {
            self.stuck.push(stuck.id.clone());
        }
        fn node_left(&mut self, _: &LockstepOutcome, node: usize) {
            self.left.push(node);
        }
    }

    #[test]
    fn the_observer_walks_the_joint_tree_depth_first() {
        // what story 27 drives: every node entered once, in pre-order, every
        // child announced before its subtree, every node left after it
        let dir = "testdata/lockstep/rules";
        let files = DirectoryFiles::load(Path::new(dir)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(dir), &files).unwrap();
        let out = tempfile::tempdir().unwrap();

        // drive the engine directly, the way the command does
        let theorem = project.get_theorem("T").unwrap();
        let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(theorem).unwrap();
        let eq = equivalence_of(theorem, 0).unwrap();
        let mut eqctx = EquivalenceContext::new(eq, &theorem_eq, &auxs_eq);
        eqctx.load_invariants(&project).unwrap();
        let (theorem_dbg, auxs_dbg) = DebugTransform.transform_theorem(theorem).unwrap();
        let left_inst = theorem_dbg.find_game_instance("gl").unwrap();
        let right_inst = theorem_dbg.find_game_instance("gr").unwrap();
        let si = |name: &str| {
            &auxs_dbg
                .iter()
                .find(|(n, _)| n == name)
                .unwrap()
                .1
                .sample_info
        };
        let left_inl = inline_oracle(left_inst, "StuckOrder").unwrap();
        let right_inl = inline_oracle(right_inst, "StuckOrder").unwrap();
        let base = shared_base_frame(&eqctx, "StuckOrder");
        let terms = lockstep_terms(
            &eqctx,
            "StuckOrder",
            ClaimSet::EasyCrypt
                .resolve(&eqctx, "StuckOrder")
                .unwrap()
                .queries,
        );
        let backend = Cvc5LibBackend::new(true, None);
        let mut solver = RecordingSolver::new(&backend).unwrap();
        for e in &base {
            solver.write_smt(e.clone()).unwrap();
        }
        let mut recorder = Recorder::default();
        let outcome = run_lockstep(
            &mut solver,
            LockstepSide {
                inlined: &left_inl,
                game_inst: left_inst,
                sample_info: si("gl"),
            },
            LockstepSide {
                inlined: &right_inl,
                game_inst: right_inst,
                sample_info: si("gr"),
            },
            &terms,
            &LockstepOptions {
                max_paths: None,
                stop: None,
                out_dir: out.path(),
                layout: Layout::Plain,
                smt: None,
            },
            &mut recorder,
        )
        .unwrap();

        let all: Vec<usize> = (0..outcome.tree.nodes.len()).collect();
        assert_eq!(recorder.entered, all, "pre-order");
        let mut left = recorder.left.clone();
        left.sort_unstable();
        assert_eq!(left, all, "every node is left once");
        assert_eq!(recorder.pairs, ["J1"]);
        assert_eq!(recorder.stuck, ["S1", "S2"]);
        // a child is announced before the node it leads to is entered
        for &(parent, child) in &recorder.children {
            let ChildOutcome::Explored { node } =
                outcome.tree.nodes[parent].children[child].outcome
            else {
                panic!("an announced child is explored");
            };
            assert!(node > parent);
        }
    }

    // -- the real projects, on the EasyCrypt listing ----------------------------

    const HELLO: &str = "example-projects/hello-world";
    const KEM_DEM: &str = "example-projects/kem-dem/kem-dem-cca-ssp";

    /// `(project, theorem, oracle)` of the three acceptance cases.
    const CASES: [(&str, &str, &str); 3] = [
        (KEM_DEM, "kem_dem_cca_ssp", "PKENC"),
        (KEM_DEM, "kem_dem_cca_ssp", "PKDEC"),
        (HELLO, "Proof", "UsefulOracle"),
    ];

    fn lockstep_easycrypt(dir: &str, theorem: &str, oracle: &str) -> LockstepRun {
        let files = DirectoryFiles::load(Path::new(dir)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(dir), &files).unwrap();
        run_lockstep_command(
            &project,
            theorem,
            0,
            oracle,
            &LockstepDebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(tempfile::tempdir().unwrap().keep()),
            &mut NopObserver,
            None,
        )
        .unwrap()
    }

    /// Story SE 35: every terminal query of a lockstep run (the pair-vacuity check, each
    /// claim's goal, dependency check and parts) is the first and only `check-sat` on a fresh
    /// solver.
    #[test]
    fn every_terminal_query_of_a_lockstep_run_runs_on_a_fresh_solver() {
        use crate::util::smtsolver::recording::test::CountingBackend;
        let files = DirectoryFiles::load(Path::new(KEM_DEM)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(KEM_DEM), &files).unwrap();
        let backend = CountingBackend::new(Cvc5LibBackend::new(true, None));
        let run = run_lockstep_command(
            &project,
            "kem_dem_cca_ssp",
            0,
            "PKDEC",
            &LockstepDebugOptions::default(),
            &backend,
            Some(tempfile::tempdir().unwrap().keep()),
            &mut NopObserver,
            None,
        )
        .unwrap();
        backend.assert_terminal_queries_fresh();
        // at least the vacuity check and one goal for each joint path
        assert!(!run.outcome.pairs.is_empty());
        assert!(backend.fresh_solvers() >= 2 * run.outcome.pairs.len());
    }

    #[test]
    fn the_acceptance_cases_complete_and_write_their_artifacts() {
        for (dir, theorem, oracle) in CASES {
            let run = lockstep_easycrypt(dir, theorem, oracle);
            assert_eq!(run.outcome.stop_reason, StopReason::Completed, "{oracle}");
            assert!(!run.outcome.pairs.is_empty(), "{oracle}");
            assert_eq!(run.meta.listing, "easycrypt");
            let out = Path::new(&run.meta.out_dir);
            for file in [
                "trace.json",
                "summary.txt",
                "index.html",
                "inlined.txt",
                "smt/base.smt2",
            ] {
                assert!(out.join(file).is_file(), "{oracle}: {file} was not written");
            }
            let trace: serde_json::Value =
                serde_json::from_str(&std::fs::read_to_string(out.join("trace.json")).unwrap())
                    .unwrap();
            assert_eq!(trace["schema"], LOCKSTEP_TRACE_SCHEMA);
            assert_eq!(LOCKSTEP_TRACE_SCHEMA, 15);
            for claim in trace["summary"]["claims"].as_array().unwrap() {
                assert!(claim["status"].is_string(), "{oracle}: {claim}");
            }
            for key in ["left_lines", "right_lines", "left_frames", "right_frames"] {
                assert!(trace[key].is_array(), "{oracle}: {key}");
            }
            // story 28: each folded listing names a label of its full listing for every line
            for side in ["left", "right"] {
                let folded = &trace[format!("{side}_folded")];
                let full = trace[format!("{side}_listing")]
                    .as_str()
                    .unwrap()
                    .lines()
                    .count();
                let labels = folded["labels"].as_array().unwrap();
                assert_eq!(
                    labels.len(),
                    folded["text"].as_str().unwrap().lines().count(),
                    "{oracle}: {side}"
                );
                assert!(
                    !labels.is_empty() && labels.len() <= full,
                    "{oracle}: {side}"
                );
                assert!(labels
                    .iter()
                    .all(|l| (1..=full as u64).contains(&l.as_u64().unwrap())));
            }
            assert_eq!(trace["mode"], "lockstep");
            assert_eq!(trace["listing"], "easycrypt");
        }
    }

    #[test]
    fn every_exit_guard_is_a_determined_node() {
        let mut exit_guards_seen = 0;
        for (dir, theorem, oracle) in CASES {
            let run = lockstep_easycrypt(dir, theorem, oracle);
            for node in &run.outcome.tree.nodes {
                for side in [&node.left, &node.right] {
                    if side.exit_guard.is_some() {
                        exit_guards_seen += 1;
                        assert_eq!(
                            node.kind,
                            NodeKind::Determined,
                            "{oracle}: node {} stands at a exit guard",
                            node.index
                        );
                    }
                }
            }
        }
        assert!(exit_guards_seen > 0, "the cases have exit guards");
    }

    #[test]
    fn a_done_guard_takes_its_then_side_alone() {
        let run = lockstep_easycrypt(KEM_DEM, "kem_dem_cca_ssp", "PKENC");
        let guards: Vec<_> = run
            .outcome
            .tree
            .nodes
            .iter()
            .filter(|n| {
                [&n.left, &n.right]
                    .iter()
                    .any(|s| s.exit_guard == Some(crate::debug::lockstep::ExitGuardKind::DoneFlag))
            })
            .collect();
        assert!(!guards.is_empty());
        for node in guards {
            assert_eq!(node.children.len(), 1, "a determined branch has one child");
            let step = node.children[0]
                .left
                .as_ref()
                .or(node.children[0].right.as_ref())
                .unwrap();
            assert_eq!(step.decision, "then");
        }
    }

    #[test]
    fn two_runs_on_a_real_project_give_identical_traces() {
        let a = lockstep_easycrypt(KEM_DEM, "kem_dem_cca_ssp", "PKENC");
        let b = lockstep_easycrypt(KEM_DEM, "kem_dem_cca_ssp", "PKENC");
        for file in ["trace.json", "index.html"] {
            assert_eq!(
                std::fs::read_to_string(Path::new(&a.meta.out_dir).join(file)).unwrap(),
                std::fs::read_to_string(Path::new(&b.meta.out_dir).join(file)).unwrap(),
                "{file}"
            );
        }
    }

    // -- the viewer page (story 24) ---------------------------------------------

    /// The JSON of the `<script type="application/json" id=…>` block of a page.
    fn embedded(page: &str, id: &str) -> serde_json::Value {
        let open = format!("<script type=\"application/json\" id=\"{id}\">");
        let start = page.find(&open).expect("block present") + open.len();
        let end = start + page[start..].find("</script>").unwrap();
        serde_json::from_str(&page[start..end]).unwrap()
    }

    /// Verdict-slug counts of the joint paths below `node`, computed from the
    /// raw `trace.json` with a walk that shares nothing with the viewer's.
    fn below(trace: &serde_json::Value, node: u64) -> Vec<&serde_json::Value> {
        let nodes = trace["tree"]["nodes"].as_array().unwrap();
        // Parent of every explored node.
        let mut parent = std::collections::HashMap::new();
        for n in nodes {
            for c in n["children"].as_array().unwrap() {
                if let Some(child) = c["outcome"]["node"].as_u64() {
                    parent.insert(child, n["index"].as_u64().unwrap());
                }
            }
        }
        trace["pairs"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|p| {
                let mut at = p["node"].as_u64().unwrap();
                loop {
                    if at == node {
                        return true;
                    }
                    match parent.get(&at) {
                        Some(up) => at = *up,
                        None => return false,
                    }
                }
            })
            .collect()
    }

    #[test]
    fn each_stuck_points_rollup_matches_a_count_taken_from_trace_json() {
        let mut checked = 0;
        for oracle in ["StuckArg", "StuckOrder", "BadState", "Split"] {
            let out = tempfile::tempdir().unwrap();
            run_rules_with(
                oracle,
                LockstepDebugOptions::default(),
                Some(out.path().to_path_buf()),
            );
            let trace: serde_json::Value = serde_json::from_str(
                &std::fs::read_to_string(out.path().join("lockstep_trace.json")).unwrap(),
            )
            .unwrap();
            let page = std::fs::read_to_string(out.path().join("lockstep_viewer.html")).unwrap();
            let rollups = embedded(&page, "rollups");
            let rollups = rollups.as_array().unwrap();
            assert_eq!(
                rollups.len(),
                trace["stuck"].as_array().unwrap().len(),
                "{oracle}"
            );
            for (stuck, rollup) in trace["stuck"].as_array().unwrap().iter().zip(rollups) {
                let pairs = below(&trace, stuck["node"].as_u64().unwrap());
                assert_eq!(rollup["id"], stuck["id"], "{oracle}");
                assert_eq!(
                    rollup["pairs"].as_u64().unwrap() as usize,
                    pairs.len(),
                    "{oracle}"
                );
                for claim in ["equal-output", "invariant"] {
                    let count =
                        |slug: &str| {
                            pairs
                                .iter()
                                .filter(|p| {
                                    p["claims"].as_array().unwrap().iter().any(|c| {
                                        c["claim"] == claim && c["verdict"]["kind"] == slug
                                    })
                                })
                                .count() as u64
                        };
                    let rolled = rollup["claims"]
                        .as_array()
                        .unwrap()
                        .iter()
                        .find(|c| c["claim"] == claim)
                        .unwrap();
                    for (field, slug) in [
                        ("verified", "verified"),
                        ("unreachable", "unreachable"),
                        ("goal_fails", "goal-fails"),
                        ("inconclusive", "inconclusive"),
                    ] {
                        assert_eq!(
                            rolled[field].as_u64().unwrap(),
                            count(slug),
                            "{oracle} {} {claim} {field}",
                            stuck["id"]
                        );
                    }
                }
                let failing_relations: usize =
                    pairs
                        .iter()
                        .flat_map(|p| {
                            p["claims"].as_array().unwrap().iter().flat_map(|c| {
                                c["relations"].as_array().cloned().unwrap_or_default()
                            })
                        })
                        .filter(|r| {
                            matches!(
                                r["verdict"]["kind"].as_str(),
                                Some("goal-fails" | "inconclusive")
                            )
                        })
                        .count();
                let rolled: usize = rollup["relations"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(|r| r["failing"].as_array().unwrap().len())
                    .sum();
                assert_eq!(rolled, failing_relations, "{oracle}");
                checked += 1;
            }
        }
        assert!(checked >= 2, "the stuck oracles must have been exercised");
    }

    #[test]
    fn a_finished_page_does_not_refresh_and_a_live_one_does() {
        let run = lockstep_easycrypt(HELLO, "Proof", "UsefulOracle");
        let out = Path::new(&run.meta.out_dir);
        let page = std::fs::read_to_string(out.join("index.html")).unwrap();
        assert!(
            !page.contains("<meta http-equiv"),
            "the final page has no refresh tag"
        );
        lockstep_report::flush(&run.meta, &run.outcome, &run.summary, out, true).unwrap();
        let live = std::fs::read_to_string(out.join("index.html")).unwrap();
        assert!(live.contains("<meta http-equiv=\"refresh\" content=\"2\">"));
        settle_page(out, Layout::Plain);
        assert_eq!(
            std::fs::read_to_string(out.join("index.html")).unwrap(),
            page
        );
    }

    #[test]
    fn the_viewer_page_embeds_the_trace_and_needs_no_network() {
        let run = lockstep_easycrypt(HELLO, "Proof", "UsefulOracle");
        let out = Path::new(&run.meta.out_dir);
        let page = std::fs::read_to_string(out.join("index.html")).unwrap();
        let trace: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(out.join("trace.json")).unwrap())
                .unwrap();
        assert_eq!(embedded(&page, "trace"), trace);
        for needle in ["http://", "https://", "fetch(", "XMLHttpRequest"] {
            assert!(!page.contains(needle), "{needle}");
        }
        // story 28: the folded-listing choice is kept in local storage, and the page works
        // where the browser refuses it: every use is inside a `try`
        for line in page.lines().filter(|l| l.contains("localStorage")) {
            assert!(line.contains("try {"), "{line}");
        }
    }

    // -- one-directional consistency with the sequential debugger ---------------

    /// Sequential `domino debug` of `claim` on the Domino listing, and the claim's
    /// dependencies.
    fn sequential(
        dir: &str,
        theorem: &str,
        oracle: &str,
        claim: &str,
    ) -> (crate::debug::driver::DebugRun, usize) {
        let files = DirectoryFiles::load(Path::new(dir)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(dir), &files).unwrap();
        let deps = {
            let th = project.get_theorem(theorem).unwrap();
            let eq = equivalence_of(th, 0).unwrap();
            eq.trees()
                .iter()
                .find(|(name, _tree)| name == oracle)
                .expect("the oracle has a proof tree")
                .1
                .iter()
                .find(|c| c.name() == claim)
                .map(|c| c.dependencies().len())
                .expect("the claim is in the proof tree")
        };
        let run = crate::debug::driver::run_debug_command(
            &project,
            theorem,
            0,
            oracle,
            ClaimSet::of(false, Some(claim)),
            &crate::debug::driver::DebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(tempfile::tempdir().unwrap().keep()),
            &mut NopObserver,
            None,
        )
        .unwrap();
        (run, deps)
    }

    /// Story 23 §4: lockstep and sequential execution must agree in one
    /// direction. If lockstep verifies equal-output on every reachable joint
    /// path, sequential `equal-aborts` and `same-output` (which assume more)
    /// report no failure; if sequential `invariant` fails on a pair and the claim
    /// has no dependencies, lockstep reports an invariant failure somewhere. A
    /// violation is a lowering or engine bug.
    fn assert_consistent(dir: &str, theorem: &str, oracle: &str, lockstep: &LockstepRun) {
        let equal_output_everywhere = lockstep.outcome.pairs.iter().all(|p| {
            matches!(
                equal_output(p),
                Verdict::Verified | Verdict::Unreachable { .. }
            )
        });
        if equal_output_everywhere {
            for claim in ["equal-aborts", "same-output"] {
                let (seq, _) = sequential(dir, theorem, oracle, claim);
                assert_eq!(
                    seq.summary.goal_fails, 0,
                    "{oracle}: lockstep verifies equal-output but sequential {claim} fails"
                );
            }
        }
        let (seq, deps) = sequential(dir, theorem, oracle, "invariant");
        if seq.summary.goal_fails > 0 && deps == 0 {
            assert!(
                lockstep
                    .outcome
                    .pairs
                    .iter()
                    .any(|p| invariant(p).is_failure()),
                "{oracle}: sequential invariant fails but lockstep reports no failure"
            );
        }
    }

    #[test]
    fn lockstep_agrees_with_sequential_execution_on_the_acceptance_cases() {
        for (dir, theorem, oracle) in CASES {
            let lockstep = lockstep_easycrypt(dir, theorem, oracle);
            assert_consistent(dir, theorem, oracle, &lockstep);
        }
    }

    #[test]
    fn lockstep_agrees_with_sequential_execution_on_the_rule_oracles() {
        // invariant claims here have no dependencies, so the second direction
        // is exercised for real (`BadState`, `AbortState`)
        for oracle in [
            "Determined",
            "Synced",
            "Split",
            "SplitPruned",
            "OneSided",
            "SyncSample",
            "IndepSample",
            "BadOutput",
            "BadState",
            "AbortDiff",
            "AbortBoth",
            "AbortState",
        ] {
            let lockstep = run_rules(oracle);
            assert_consistent("testdata/lockstep/rules", "T", oracle, &lockstep);
        }
    }

    /// Records the progress events of a lockstep run as owned strings.
    #[derive(Default)]
    struct Events(Vec<String>);

    impl DebugObserver for Events {
        fn on_event(&mut self, ev: &DebugEvent<'_>) {
            #[allow(unreachable_patterns)]
            match ev {
                DebugEvent::Started { .. } => self.0.push("started".into()),
                DebugEvent::JointNode { index, kind } => {
                    self.0.push(format!("node {index} {kind}"))
                }
                DebugEvent::JointPairChecked { id, .. } => self.0.push(format!("pair {id}")),
                DebugEvent::StuckPointFound { id, reason, .. } => {
                    self.0.push(format!("stuck {id} {reason}"))
                }
                DebugEvent::LockstepFinished { pairs, stuck, .. } => {
                    self.0.push(format!("finished {pairs} {stuck}"))
                }
                _ => {}
            }
        }
    }

    #[test]
    fn progress_events_report_nodes_pairs_and_stuck_points() {
        let dir = "testdata/lockstep/rules";
        let files = DirectoryFiles::load(Path::new(dir)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(dir), &files).unwrap();
        let mut events = Events::default();
        run_lockstep_on(
            ListingKind::Domino,
            ClaimSet::EasyCrypt,
            &project,
            "T",
            0,
            "StuckOrder",
            &LockstepDebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(tempfile::tempdir().unwrap().keep()),
            &mut events,
            None,
        )
        .unwrap();
        assert_eq!(
            events.0,
            [
                "started",
                "node 0 stuck",
                "stuck S1 partner-not-at-head",
                "node 1 sampling-synchronized",
                "node 2 stuck",
                "stuck S2 no-partner-reachable",
                "node 3 terminal-pair",
                "pair J1",
                "finished 1 2",
            ]
        );
    }

    #[test]
    fn an_interrupted_run_leaves_a_partial_trace() {
        let dir = "testdata/lockstep/rules";
        let files = DirectoryFiles::load(Path::new(dir)).unwrap();
        let project = DirectoryProject::load(PathBuf::from(dir), &files).unwrap();
        let out = tempfile::tempdir().unwrap();
        let stop = AtomicBool::new(true);
        run_lockstep_on(
            ListingKind::Domino,
            ClaimSet::EasyCrypt,
            &project,
            "T",
            0,
            "Split",
            &LockstepDebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(out.path().to_path_buf()),
            &mut NopObserver,
            Some(&stop),
        )
        .unwrap();
        let trace: serde_json::Value = serde_json::from_str(
            &std::fs::read_to_string(out.path().join("lockstep_trace.json")).unwrap(),
        )
        .unwrap();
        assert_eq!(trace["stop_reason"]["kind"], "interrupted");
        let text = std::fs::read_to_string(out.path().join("lockstep_summary.txt")).unwrap();
        assert!(
            text.contains("STOPPED EARLY (interrupted by Ctrl-C)"),
            "{text}"
        );
    }

    #[test]
    fn the_summary_names_stuck_points_failures_and_the_stop_reason() {
        let run = run_rules("StuckOrder");
        let text = lockstep_report::render_summary(&run);
        for needle in [
            "COMPLETE",
            "joint paths   1",
            "verified      / verified     1",
            "S1  left sampling",
            "partner-not-at-head",
            "S2  right sampling",
            "no-partner-reachable",
        ] {
            assert!(text.contains(needle), "missing `{needle}` in:\n{text}");
        }

        // `invariant` is the only state relation of BadState: no part, so no part failure
        let run = run_rules("BadState");
        let text = lockstep_report::render_summary(&run);
        assert!(!text.contains("state relations failing"), "{text}");
        assert!(text.contains("J1"), "{text}");
    }

    /// Story EC 94: stdout and `summary.txt` count the claims by status in one line.
    #[test]
    fn the_summary_and_the_tree_text_count_the_claims_by_status() {
        let mut run = run_rules("BadState");
        run.summary.claims = ["a", "b", "c"]
            .iter()
            .zip([counts(0, 0, 1, 0), counts(0, 0, 0, 1), counts(1, 0, 0, 0)])
            .map(|(name, c)| ClaimCounts {
                claim: name.to_string(),
                counts: c,
            })
            .collect();
        let line = "claims        3 (1 verified, 1 inconclusive, 1 GOAL FAILS)";
        let text = lockstep_report::render_summary(&run);
        assert!(text.contains(line), "{text}");
        let tree = lockstep_report::render_tree(&run.meta, &run.outcome, &run.summary);
        assert!(tree.contains(line), "{tree}");
    }

    #[test]
    fn the_tree_text_marks_every_node_and_joint_path() {
        let run = run_rules("SplitPruned");
        let text = lockstep_report::render_tree(&run.meta, &run.outcome, &run.summary);
        assert!(text.contains("[0] split"), "{text}");
        assert!(text.contains("pruned, infeasible"), "{text}");
        for id in ["J1", "J2"] {
            assert!(text.contains(id), "{text}");
        }
    }

    /// Story 36: with `--smt all`, every terminal query of a joint path has its own file
    /// `smt/<J>/<query>.smt2`, with one `check-sat` and no `:incremental`; the file alone gives
    /// the answer in its header, and a claim's file gives the answer of its verdict. With
    /// `--smt deltas`, `base.smt2` followed by the file gives the same answers.
    #[test]
    fn each_terminal_query_of_a_joint_path_has_a_file_that_gives_its_answer() {
        use crate::debug::smtout::{query_files, replay, replay_after};

        for oracle in ["Split", "BadState", "AbortDiff"] {
            let out = tempfile::tempdir().unwrap();
            let run = run_rules_with(
                oracle,
                LockstepDebugOptions {
                    smt_out: SmtOut::All,
                    ..LockstepDebugOptions::default()
                },
                Some(out.path().to_path_buf()),
            );
            let smt = out.path().join("lockstep/smt");
            let mut answers = std::collections::BTreeMap::new();
            for file in query_files(&smt) {
                let text = std::fs::read_to_string(&file).unwrap();
                assert_eq!(text.matches("(check-sat)").count(), 1, "{}", file.display());
                assert!(!text.contains("incremental"), "{}", file.display());
                assert!(!text.contains("(push"), "{}", file.display());
                let (got, recorded) = replay(&file);
                assert_eq!(got, recorded, "{}", file.display());
                let rel = file.strip_prefix(&smt).unwrap().to_path_buf();
                answers.insert(rel, recorded);
            }
            for pair in &run.outcome.pairs {
                let dir = std::path::Path::new(&pair.id);
                assert!(
                    answers.contains_key(&dir.join("vacuity.smt2")),
                    "{oracle} {}",
                    pair.id
                );
                for claim in &pair.claims {
                    let goal = answers.get(&dir.join(format!("{}.smt2", claim.claim)));
                    let expected = match &claim.verdict {
                        Verdict::Verified => Some("unsat"),
                        Verdict::GoalFails { .. } => Some("sat"),
                        // the vacuity or a dependency false on the terminals: no goal query
                        Verdict::Unreachable { .. } => None,
                        other => panic!("unexpected {other:?}"),
                    };
                    assert_eq!(goal.map(String::as_str), expected, "{oracle} {}", pair.id);
                }
            }

            let deltas = tempfile::tempdir().unwrap();
            run_rules_with(
                oracle,
                LockstepDebugOptions {
                    smt_out: SmtOut::Deltas,
                    ..LockstepDebugOptions::default()
                },
                Some(deltas.path().to_path_buf()),
            );
            let smt = deltas.path().join("lockstep/smt");
            let base = std::fs::read_to_string(smt.join("base.smt2")).unwrap();
            let mut delta_answers = std::collections::BTreeMap::new();
            for file in query_files(&smt) {
                let (got, recorded) = replay_after(&base, &file);
                assert_eq!(got, recorded, "{}", file.display());
                delta_answers.insert(file.strip_prefix(&smt).unwrap().to_path_buf(), got);
            }
            assert_eq!(delta_answers, answers, "{oracle}: deltas and all agree");
        }
    }

    fn deps_project() -> (PathBuf, DirectoryProject<'static>) {
        // the files are leaked: the project borrows them for the length of the test binary
        let dir = PathBuf::from("testdata/story19/deps");
        let files: &'static DirectoryFiles =
            Box::leak(Box::new(DirectoryFiles::load(&dir).unwrap()));
        let project = DirectoryProject::load(dir.clone(), files).unwrap();
        (dir, project)
    }

    fn deps_run(oracle: &str, claim: Option<&str>, out: &Path) -> LockstepRun {
        let (_, project) = deps_project();
        run_lockstep_domino(
            &project,
            "T",
            0,
            oracle,
            ClaimSet::of(false, claim),
            &LockstepDebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(out.to_path_buf()),
            &mut NopObserver,
            None,
        )
        .unwrap()
    }

    /// Under `prove` semantics `equal-aborts` has no dependencies and `same-output` has
    /// `no-abort`, so on a pair where one side aborts they must not share a verdict.
    #[test]
    fn the_domino_listing_reports_equal_aborts_and_same_output_as_two_claims() {
        let out = tempfile::tempdir().unwrap();
        let run = deps_run("AbortDiff", None, out.path());
        assert_eq!(run.meta.listing, "domino");
        assert!(run.meta.all_claims);
        let names: Vec<_> = run
            .summary
            .claims
            .iter()
            .map(|c| c.claim.as_str())
            .collect();
        assert_eq!(names, ["equal-aborts", "same-output", "invariant"]);
        assert!(run
            .outcome
            .pairs
            .iter()
            .all(|p| p.verdict_of(EQUAL_OUTPUT).is_none()));

        let aborting = run
            .outcome
            .pairs
            .iter()
            .find(|p| p.left.terminal.is_abort && !p.right.terminal.is_abort)
            .expect("the pair where the left side aborts");
        assert!(matches!(
            aborting.verdict_of("equal-aborts"),
            Some(Verdict::GoalFails { .. })
        ));
        for claim in ["same-output", "invariant"] {
            assert!(
                matches!(
                    aborting.verdict_of(claim),
                    Some(Verdict::Unreachable {
                        reason: Unreachability::DependencyFalse { dependency }
                    }) if dependency == "no-abort"
                ),
                "{claim}: {:?}",
                aborting.verdict_of(claim)
            );
        }
        assert!(!run.is_ok(), "equal-aborts fails on that pair");
        // the counts split the two kinds of unreachable
        let same_output = &run.summary.claims[1].counts;
        assert_eq!(
            (same_output.unreachable, same_output.unreachable_dependency),
            (1, 1)
        );
    }

    #[test]
    fn a_lockstep_claim_filter_narrows_the_set_and_names_the_directory() {
        let out = tempfile::tempdir().unwrap();
        let run = deps_run("AbortDiff", Some("same-output"), out.path());
        assert!(!run.meta.all_claims);
        assert_eq!(run.meta.claim, "same-output");
        assert_eq!(run.summary.claims.len(), 1);
        assert!(
            run.is_ok(),
            "same-output assumes no-abort, so the aborting pair is unreachable"
        );
    }

    /// Lockstep and sequential execution give one verdict per claim, and they agree about
    /// which claims fail.
    #[test]
    fn lockstep_and_sequential_agree_about_which_claims_fail() {
        for oracle in ["Branch", "AbortDiff", "AbortBoth", "Admitted"] {
            let out = tempfile::tempdir().unwrap();
            let lock = deps_run(oracle, None, out.path());
            let (_, project) = deps_project();
            let seq = crate::debug::driver::run_debug_command(
                &project,
                "T",
                0,
                oracle,
                ClaimSet::of(false, None),
                &crate::debug::driver::DebugOptions::default(),
                &Cvc5LibBackend::new(true, None),
                Some(tempfile::tempdir().unwrap().keep()),
                &mut NopObserver,
                None,
            )
            .unwrap();
            for c in &lock.summary.claims {
                let seq_fails = seq
                    .claim_summaries
                    .iter()
                    .find(|s| s.claim == c.claim)
                    .unwrap()
                    .goal_fails;
                assert_eq!(
                    c.counts.goal_fails > 0,
                    seq_fails > 0,
                    "{oracle} {}: lockstep and sequential disagree",
                    c.claim
                );
            }
        }
    }

    /// The EasyCrypt listing checks the same two claims as ever, into the same file names:
    /// `equal-output` with no dependency, and `invariant` under `no-abort` (story 87).
    #[test]
    fn the_easycrypt_listing_checks_invariant_under_no_abort_with_plain_names() {
        let (_, project) = deps_project();
        let out = tempfile::tempdir().unwrap();
        let run = run_lockstep_command(
            &project,
            "T",
            0,
            "AbortBoth",
            &LockstepDebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(out.path().to_path_buf()),
            &mut NopObserver,
            None,
        )
        .unwrap();
        assert_eq!(run.meta.listing, "easycrypt");
        let names: Vec<_> = run.meta.claims.iter().map(|c| c.name.as_str()).collect();
        assert_eq!(names, ["equal-output", "invariant"]);
        let dependencies: Vec<_> = run.meta.claims.iter().map(|c| &c.dependencies).collect();
        assert_eq!(
            dependencies,
            [&Vec::<String>::new(), &vec!["no-abort".to_string()]]
        );
        let trace: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(out.path().join("trace.json")).unwrap())
                .unwrap();
        let text = trace.to_string();
        assert!(text.contains(r#""dependencies":["no-abort"]"#), "{text}");
        let goals = &run.meta.goals.claims;
        assert!(goals[0].dependencies.is_empty());
        assert_eq!(goals[1].dependencies.len(), 1, "the no-abort assertion");
        for file in [
            "trace.json",
            "summary.txt",
            "index.html",
            "inlined.txt",
            "smt/base.smt2",
        ] {
            assert!(out.path().join(file).is_file(), "{file}");
        }
        assert!(run
            .outcome
            .pairs
            .iter()
            .all(|p| p.verdict_of("equal-output").is_some()));
    }

    #[test]
    fn smt_failures_writes_only_the_failing_joint_paths() {
        let out = tempfile::tempdir().unwrap();
        let run = run_rules_with(
            "Split",
            LockstepDebugOptions::default(),
            Some(out.path().to_path_buf()),
        );
        let smt = out.path().join("lockstep/smt");
        assert!(smt.join("base.smt2").is_file());
        let present: Vec<bool> = run
            .outcome
            .pairs
            .iter()
            .map(|p| smt.join(&p.id).is_dir())
            .collect();
        assert_eq!(present, [false, true, true, false]);
        // only the failing claims' goals (and their parts) have a file
        for pair in run
            .outcome
            .pairs
            .iter()
            .filter(|p| smt.join(&p.id).is_dir())
        {
            for claim in &pair.claims {
                let file = smt.join(&pair.id).join(format!("{}.smt2", claim.claim));
                assert_eq!(
                    file.is_file(),
                    claim.verdict.is_failure(),
                    "{}",
                    file.display()
                );
            }
            assert!(!smt.join(&pair.id).join("vacuity.smt2").exists());
        }

        let none = tempfile::tempdir().unwrap();
        run_rules_with(
            "Split",
            LockstepDebugOptions {
                smt_out: SmtOut::None,
                ..LockstepDebugOptions::default()
            },
            Some(none.path().to_path_buf()),
        );
        assert!(!none.path().join("lockstep/smt").exists());
    }

    // -- Story 23: the core claim set --------------------------------------------------------

    const MY_LEMMA: &str = "general-relation!my-lemma!";

    fn story23_project() -> DirectoryProject<'static> {
        project_at(PathBuf::from("testdata/debug/story23"))
    }

    fn project_at(dir: PathBuf) -> DirectoryProject<'static> {
        // the files are leaked: the project borrows them for the length of the test binary
        let files: &'static DirectoryFiles =
            Box::leak(Box::new(DirectoryFiles::load(&dir).unwrap()));
        DirectoryProject::load(dir, files).unwrap()
    }

    fn story23_lockstep(listing: ListingKind, claim_set: ClaimSet, out: &Path) -> LockstepRun {
        run_lockstep_on(
            listing,
            claim_set,
            &story23_project(),
            "Eq",
            0,
            "O",
            &LockstepDebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(out.to_path_buf()),
            &mut NopObserver,
            None,
        )
        .unwrap()
    }

    fn story23_sequential(claim_set: ClaimSet, out: &Path) -> crate::debug::driver::DebugRun {
        crate::debug::driver::run_debug_command(
            &story23_project(),
            "Eq",
            0,
            "O",
            claim_set,
            &crate::debug::driver::DebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(out.to_path_buf()),
            &mut NopObserver,
            None,
        )
        .unwrap()
    }

    /// The lemma's `define-fun` comes with the theorem's files; no line may assert it.
    fn asserts_my_lemma(smt: &str) -> bool {
        smt.lines()
            .filter(|line| line.contains(MY_LEMMA))
            .any(|line| !line.trim_start().starts_with("(define-fun"))
    }

    /// No package invariant: `prove` checks each package once on its own (story 74).
    const CORE: [&str; 4] = [
        "equal-aborts",
        "same-output",
        "invariant",
        "game-invariant!main!gl!",
    ];

    /// Story 71, then story 74: each named package invariant of an instance is assumed on the
    /// old state in the base frame, named by the owner function, and is no claim of the run.
    #[test]
    fn two_named_package_invariants_are_assumed_but_no_claims_of_an_all_claim_run() {
        use crate::writers::smt::contexts::package_invariant_claim_name;
        let dir = tempfile::tempdir().unwrap();
        let status = std::process::Command::new("cp")
            .args(["-R", "testdata/debug/story23/."])
            .arg(dir.path())
            .status()
            .unwrap();
        assert!(status.success());
        let a = dir.path().join("packages/A.smt2");
        let text = std::fs::read_to_string(&a).unwrap();
        std::fs::write(
            &a,
            format!("{text}\n(define-package-invariant small\n  (< pkg.k 1000))\n"),
        )
        .unwrap();
        let out = tempfile::tempdir().unwrap();
        let run = run_lockstep_on(
            ListingKind::Domino,
            ClaimSet::of(true, None),
            &project_at(dir.path().to_path_buf()),
            "Eq",
            0,
            "O",
            &LockstepDebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(out.path().to_path_buf()),
            &mut NopObserver,
            None,
        )
        .unwrap();
        let names: Vec<_> = run.summary.claims.iter().map(|c| c.claim.clone()).collect();
        for name in ["main", "small"] {
            let claim = package_invariant_claim_name(name, Some("gl"), "p");
            assert!(!names.contains(&claim), "{claim} in {names:?}");
            assert!(
                run.meta.base_frame_smt.contains(&format!("({claim} ")),
                "{claim} is not assumed"
            );
        }
    }

    #[test]
    fn the_easycrypt_listing_assumes_no_project_lemma() {
        let out = tempfile::tempdir().unwrap();
        let run = story23_lockstep(ListingKind::EasyCrypt, ClaimSet::EasyCrypt, out.path());
        assert!(
            run.meta.base_frame_smt.contains(MY_LEMMA),
            "the lemma is defined"
        );
        assert!(!asserts_my_lemma(&run.meta.base_frame_smt));
        let goals = serde_json::to_string(&run.meta.goals).unwrap();
        assert!(!goals.contains(MY_LEMMA), "{goals}");
    }

    #[test]
    fn a_lockstep_core_run_checks_the_core_claims_without_the_project_lemma() {
        let out = tempfile::tempdir().unwrap();
        let run = story23_lockstep(ListingKind::Domino, ClaimSet::of(true, None), out.path());
        let names: Vec<_> = run
            .summary
            .claims
            .iter()
            .map(|c| c.claim.as_str())
            .collect();
        assert_eq!(names, CORE);
        assert!(run.meta.core && run.meta.all_claims);
        assert_eq!(run.meta.claim, "!core-claims!");
        assert!(!asserts_my_lemma(&run.meta.base_frame_smt));
        let goals = serde_json::to_string(&run.meta.goals).unwrap();
        assert!(!goals.contains(MY_LEMMA), "{goals}");
        assert_eq!(
            run.summary.claims[2].counts.goal_fails, 1,
            "invariant fails without it"
        );
        let summary = lockstep_report::render_summary(&run);
        assert!(
            summary.contains("all 4 claims of the core claim set"),
            "{summary}"
        );
    }

    #[test]
    fn with_the_obligation_set_invariant_holds_under_the_project_lemma() {
        let out = tempfile::tempdir().unwrap();
        let run = story23_lockstep(ListingKind::Domino, ClaimSet::of(false, None), out.path());
        let invariant = run
            .summary
            .claims
            .iter()
            .find(|c| c.claim == "invariant")
            .unwrap();
        assert_eq!(
            (invariant.counts.goal_fails, invariant.counts.inconclusive),
            (0, 0)
        );
        assert!(run.summary.claims.iter().any(|c| c.claim == "my-lemma"));
    }

    #[test]
    fn a_sequential_core_run_checks_the_core_claims_without_the_project_lemma() {
        let out = tempfile::tempdir().unwrap();
        let run = story23_sequential(ClaimSet::of(true, None), out.path());
        let names: Vec<_> = run.claims.iter().map(|c| c.name.as_str()).collect();
        assert_eq!(names, CORE);
        assert!(run
            .claims
            .iter()
            .all(|c| !c.dependencies.contains(&"my-lemma".to_string())));
        assert!(!asserts_my_lemma(&run.base_frame_smt));
        let invariant = run
            .claim_summaries
            .iter()
            .find(|c| c.claim == "invariant")
            .unwrap();
        assert_eq!(invariant.goal_fails, 1);

        let out = tempfile::tempdir().unwrap();
        let run = story23_sequential(ClaimSet::of(false, None), out.path());
        let invariant = run
            .claim_summaries
            .iter()
            .find(|c| c.claim == "invariant")
            .unwrap();
        assert_eq!((invariant.goal_fails, invariant.inconclusive), (0, 0));
    }

    #[test]
    fn a_project_lemma_is_not_in_the_core_claim_set() {
        let out = tempfile::tempdir().unwrap();
        let err = run_lockstep_on(
            ListingKind::Domino,
            ClaimSet::of(true, Some("my-lemma")),
            &story23_project(),
            "Eq",
            0,
            "O",
            &LockstepDebugOptions::default(),
            &Cvc5LibBackend::new(true, None),
            Some(out.path().to_path_buf()),
            &mut NopObserver,
            None,
        )
        .err()
        .unwrap();
        assert!(
            err.to_string()
                .starts_with("claim `my-lemma` is not in the core claim set"),
            "{err}"
        );
    }
}

#[cfg(test)]
mod throttle_tests {
    use super::*;

    #[test]
    fn partial_flushes_are_limited_to_two_a_second() {
        let t0 = Instant::now();
        let mut throttle = FlushThrottle::new(FLUSH_GAP, t0);
        assert!(!throttle.due(t0), "the initial write just happened");
        assert!(!throttle.due(t0 + Duration::from_millis(499)));
        assert!(throttle.due(t0 + Duration::from_millis(500)));
        assert!(
            !throttle.due(t0 + Duration::from_millis(600)),
            "counted from the last flush"
        );
        assert!(throttle.due(t0 + Duration::from_millis(1000)));
        assert!(FLUSH_GAP >= Duration::from_millis(500));
    }
}
