// SPDX-License-Identifier: MIT OR Apache-2.0

//! `domino debug --game C` (symbolic-execution story 32, ADR 0021): one-sided execution of each
//! oracle of composition `C` on the **Domino listing**, with no theorem.
//!
//! The free composition comes from `C` alone ([`crate::game_invariant`]), as for
//! `domino prove --game C`. Its parameters are free, so no branch on a parameter folds. The
//! claims, the base frame and the fingerprint are those of the side tree of
//! `domino easycrypt debug --game C` ([`execute_free`]); only the listing is different.
//! The run checks the game invariants of `C` and assumes the package invariants of its
//! instances.
//!
//! A run writes into [`game_run_dir`] the artifacts of a one-sided run (`index.html`,
//! `trace.json`, `summary.txt`, `models/`, `smt/`) and the result record
//! `one-sided_result.json`, whose owner is the composition.

use std::path::Path;
use std::sync::atomic::AtomicBool;
use std::time::Instant;

use crate::debug::driver::DebugError;
use crate::debug::layout::{game_run_dir, Layout};
use crate::debug::lockstep_run::{ListingKind, LockstepDebugOptions, LockstepRun};
use crate::debug::progress::DebugObserver;
use crate::debug::side_run::{execute_free, FreeRun};
use crate::game_invariant::error::Error as GameError;
use crate::game_invariant::{
    assumption_note, composition_of, composition_theorem, entry_point, entry_point_in,
    induction_note, scope_checks, Check, CheckKind, GameScope, Scoped,
};
use crate::invariant_claim::ClaimMatch;
use crate::package::Composition;
use crate::project::Project;
use crate::transforms::theorem_transforms::EquivalenceTransform;
use crate::transforms::TheoremTransform;
use crate::util::smtsolver::SmtSolverBackend;
use crate::writers::smt::contexts::EquivalenceContext;

/// One run of `domino debug --game C`: an oracle that a check walks, and the claim of the run.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GameRun {
    /// The scope of the run: `C`, or `C!<instance>` for a package-invariant check. It names the
    /// run directory and is the scope to give [`run_game_command`].
    pub scope: GameScope,
    /// An export of `C`, or an entry point of a subgame.
    pub oracle: String,
    /// The full claim name to give [`run_game_command`]: of the claim that `--claim` selects,
    /// or for the entry point of a subgame, of the subgame invariant; `None` for an all-claim
    /// run. A full name selects one claim, also when two kinds share a short name. The run
    /// directory has the short name.
    pub claim: Option<String>,
}

/// The runs of `domino debug --game C [--package inst] [--oracle O] [--claim N]`: the oracles
/// that `domino prove` checks for the same scope and claims ([`scope_checks`], ADR 0028,
/// 0029). First each export of `C` for the game invariants, then each entry point of each
/// subgame invariant, with the subgame invariant as its claim, then each entry point of the
/// one-package subgame of each instance with a package invariant, in the scope of that
/// instance; or, with an instance, only the entry points of its one-package subgame.
/// `--claim` takes the short or the full name. `--oracle` keeps the runs of `O`: an export,
/// a subgame entry point `<instance>.O`, or its short name `O` when it is unique in the check.
///
/// Errors: [`GameError::UnknownComposition`], the errors of [`scope_checks`],
/// [`GameError::UnknownOracle`] (it lists the exports of `C`) and [`GameError::AmbiguousOracle`]
/// (it lists the full names), as for `domino prove --game C`.
pub fn game_runs<P: Project>(
    project: &P,
    scope: &GameScope,
    oracle: Option<&str>,
    claim: Option<&str>,
) -> Result<Vec<GameRun>, DebugError> {
    let (comp, scoped) = selected_checks(project, scope, claim)?;
    let narrowed = scoped.claim.is_some();
    let mut runs = Vec::new();
    for check in &scoped.checks {
        let walked = match oracle {
            Some(oracle) => entry_point_in(&check.comp, oracle).map_err(Box::new)?,
            None => None,
        };
        let (run_scope, one) = match &check.kind {
            CheckKind::Subgame(_) => (scope.clone(), true),
            CheckKind::Game => (scope.clone(), narrowed),
            CheckKind::Instance(instance) => {
                (GameScope::new(&scope.composition, Some(instance)), narrowed)
            }
        };
        // narrowed by an exact name, a check has one claim (`scope_checks`, Exact)
        debug_assert!(!one || check.claims.len() == 1, "{check:?}");
        let claim = one.then(|| check.claims[0].name().to_string());
        let names = check.comp.exports.iter().map(|export| export.name());
        runs.extend(
            names
                .filter(|name| oracle.is_none() || walked.as_deref() == Some(*name))
                .map(|name| GameRun {
                    scope: run_scope.clone(),
                    oracle: name.to_string(),
                    claim: claim.clone(),
                }),
        );
    }
    if let (Some(oracle), true) = (oracle, runs.is_empty()) {
        entry_point(comp, oracle).map_err(Box::new)?;
    }
    Ok(runs)
}

/// The checks of `scope` ([`scope_checks`]) for the invariants that `claim` (an exact short or
/// full name) selects; all with `None`.
///
/// Errors: [`GameError::UnknownComposition`] and the errors of [`scope_checks`].
fn selected_checks<'p, P: Project>(
    project: &'p P,
    scope: &GameScope,
    claim: Option<&str>,
) -> Result<(&'p Composition, Scoped), DebugError> {
    let comp = composition_of(project, &scope.composition).map_err(Box::new)?;
    let (theorem, eq) = composition_theorem(comp);
    let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(&theorem)?;
    let mut eqctx = EquivalenceContext::new(&eq, &theorem_eq, &auxs_eq);
    eqctx.load_invariants(project)?;
    let scoped =
        scope_checks(&eqctx, comp, scope, claim, ClaimMatch::Exact).map_err(|err| match err {
            GameError::NoInvariantMatches(err) => DebugError::NoInvariantMatches(err),
            err => Box::new(err).into(),
        })?;
    Ok((comp, scoped))
}

fn no_invariant_in_scope(composition: &str) -> DebugError {
    Box::new(GameError::NoInvariantInScope {
        composition: composition.to_string(),
    })
    .into()
}

/// Run one-sided execution of `oracle` of composition `composition` on the Domino listing, and
/// write its artifacts and result record into [`game_run_dir`] under `root`. With no `claim`,
/// the run checks the game invariants on an export of `C` (with an instance in `scope`: the
/// package invariants of that instance). With `claim` (the exact short or full name), it
/// checks only that invariant, and the run directory has its short name. For a subgame or
/// package invariant, `oracle` is an entry point of its subgame and the tree is the subgame
/// tree: the entry oracle with the subgame below it inlined ([`GameRun`]).
/// `oracle` is the full name, or the short name `O` of the one entry point `<instance>.O` of the
/// check; the run directory has the full name.
///
/// Errors: [`GameError::UnknownComposition`], [`GameError::UnknownOracle`] (it lists the
/// oracles of the check), [`GameError::AmbiguousOracle`], [`GameError::NoInvariantInScope`]
/// (the errors of `domino prove --game C`), and [`DebugError::NoInvariantMatches`] when no game invariant has
/// the name `claim` (its help lists the game invariants of `C`). All come before any solver
/// work.
#[allow(clippy::too_many_arguments)]
pub fn run_game_command<P, B>(
    project: &P,
    scope: &GameScope,
    oracle: &str,
    claim: Option<&str>,
    opts: &LockstepDebugOptions,
    backend: &B,
    root: &Path,
    observer: &mut dyn DebugObserver,
    stop: Option<&AtomicBool>,
) -> Result<LockstepRun, DebugError>
where
    P: Project,
    B: SmtSolverBackend,
{
    let started = Instant::now();
    let composition = scope.composition.as_str();
    let (check, short) = game_check(project, scope, claim)?;
    // the short name of the claim names the run directory and the record
    let claim = short.as_deref();
    let oracle = entry_point(&check.comp, oracle).map_err(Box::new)?;
    let oracle = oracle.as_str();
    let (theorem, eq) = composition_theorem(&check.comp);
    let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(&theorem)?;
    let mut eqctx = EquivalenceContext::new(&eq, &theorem_eq, &auxs_eq);
    eqctx.load_invariants(project)?;
    let out = game_run_dir(root, &scope.key(), oracle, claim);
    let run = execute_free(
        FreeRun {
            theorem: &theorem,
            eqctx: &eqctx,
            composition,
            oracle,
            listing: ListingKind::Domino,
            claim,
            claims: check.claims,
        },
        opts,
        backend,
        out.clone(),
        observer,
        stop,
        started,
    )?;
    let notes = [assumption_note(&check.comp), induction_note(scope, claim)];
    let notes: Vec<String> = notes.into_iter().flatten().collect();
    if !notes.is_empty() {
        let summary = out.join(Layout::Plain.summary());
        let mut text = std::fs::read_to_string(&summary)?;
        for note in notes {
            text.push_str(&format!("\n{note}\n"));
        }
        std::fs::write(&summary, text)?;
    }
    Ok(run)
}

/// The check of a run with claim `claim`, and the short name of the claim: the one check that
/// has `claim` (a game, subgame or package invariant), or with no claim the check of the
/// instance of `scope`, or else of the game invariants. With no claim and no instance, a
/// composition with no game invariant has no such check: [`GameError::NoInvariantInScope`].
///
/// Errors: as [`run_game_command`], except the oracle.
fn game_check<P: Project>(
    project: &P,
    scope: &GameScope,
    claim: Option<&str>,
) -> Result<(Check, Option<String>), DebugError> {
    let (_, scoped) = selected_checks(project, scope, claim)?;
    let short = scoped.claim;
    let check = scoped
        .checks
        .into_iter()
        .next()
        .filter(|check| {
            claim.is_some() || scope.instance.is_some() || check.kind == CheckKind::Game
        })
        .ok_or_else(|| no_invariant_in_scope(&scope.composition))?;
    Ok((check, short))
}

/// The line that names the package invariants which `domino debug --game C` assumes, as
/// `domino prove --game C` prints it; `None` when `C` is unknown or no instance of it has a
/// package invariant.
pub fn assumption_line<P: Project>(project: &P, composition: &str) -> Option<String> {
    assumption_note(composition_of(project, composition).ok()?)
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::debug::driver::Verdict;
    use crate::debug::lockstep::NodeKind;
    use crate::debug::progress::NopObserver;
    use crate::debug::side_run::run_side_command;
    use crate::project::{DirectoryFiles, DirectoryProject};
    use crate::util::smtsolver::process::IncrementalCvc5Backend;

    const GAME: &str = "game-invariant!main!S!";

    fn project_in(dir: &str) -> DirectoryProject<'static> {
        // the files are leaked: the project borrows them for the length of the test binary
        let dir = PathBuf::from(dir);
        let files: &'static DirectoryFiles =
            Box::leak(Box::new(DirectoryFiles::load(&dir).unwrap()));
        DirectoryProject::load(dir, files).unwrap()
    }

    fn opts() -> LockstepDebugOptions {
        LockstepDebugOptions::easycrypt(Some(10_000))
    }

    fn game_run(project: &DirectoryProject<'_>, claim: Option<&str>, root: &Path) -> LockstepRun {
        run_game_command(
            project,
            &GameScope::new("S", None),
            "O",
            claim,
            &opts(),
            &IncrementalCvc5Backend,
            root,
            &mut NopObserver,
            None,
        )
        .unwrap()
    }

    fn html_pages(dir: &Path) -> Vec<String> {
        let mut pages = Vec::new();
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                pages.extend(html_pages(&path));
            } else if path.extension().is_some_and(|e| e == "html") {
                pages.push(std::fs::read_to_string(&path).unwrap());
            }
        }
        pages
    }

    fn failing(run: &LockstepRun) -> Vec<bool> {
        run.outcome
            .pairs
            .iter()
            .map(|p| matches!(p.verdict_of(GAME), Some(Verdict::GoalFails { .. })))
            .collect()
    }

    /// Story SE 43: the tree marks count the failing game invariant checks of each joint
    /// path, as the trace records them, and the page embeds them.
    #[test]
    fn the_tree_marks_count_the_failing_game_invariant_checks_of_the_trace() {
        let root = tempfile::tempdir().unwrap();
        let run = game_run(&project_in("testdata/debug/se25"), None, root.path());
        let view = crate::debug::lockstep_viewer::invariant_view(&run.outcome, &run.meta);
        let failing_in_trace: Vec<(String, usize)> = run
            .outcome
            .pairs
            .iter()
            .map(|p| {
                let n = p.claims.iter().filter(|c| c.verdict.is_failure()).count();
                (p.id.clone(), n)
            })
            .filter(|(_, n)| *n > 0)
            .collect();
        let marks: Vec<(String, usize)> = view
            .marks
            .iter()
            .map(|(id, m)| (id.clone(), m.goal_fails + m.inconclusive))
            .collect();
        assert_eq!(failing_in_trace.len(), 2);
        assert_eq!(marks, failing_in_trace);
        let row = view.invariants.iter().find(|r| r.name == GAME).unwrap();
        assert_eq!((row.counts.goal_fails, row.counts.verified), (2, 2));
        assert_eq!(row.owner, "game invariants of S");

        let json = serde_json::to_string(&view).unwrap();
        assert!(html_pages(root.path())
            .iter()
            .any(|page| page.contains(&json)));
    }

    #[test]
    fn the_free_composition_splits_on_its_parameter_on_the_domino_listing() {
        let root = tempfile::tempdir().unwrap();
        let run = game_run(&project_in("testdata/debug/se25"), None, root.path());
        assert_eq!(run.meta.listing, "domino");
        assert_eq!(run.meta.subject, "game invariants of S");
        // every `invoke` of a composition has an edge: no open call (story 33)
        assert!(!run
            .meta
            .left_listing
            .contains(crate::debug::ir::OPEN_CALL_MARK));
        assert_eq!(run.outcome.tree.nodes[0].kind, NodeKind::Split);
        assert_eq!(run.outcome.pairs.len(), 4);
        // the two terminals with x < 0 fail `main`, the other two verify
        assert_eq!(failing(&run), [true, false, true, false]);
        for p in &run.outcome.pairs {
            if !matches!(p.verdict_of(GAME), Some(Verdict::GoalFails { .. })) {
                assert!(matches!(p.verdict_of(GAME), Some(Verdict::Verified)));
            }
        }
        // the labels are lines of the Domino listing, not of the EasyCrypt one
        let ec_out = tempfile::tempdir().unwrap();
        let ec = run_side_command(
            &project_in("testdata/debug/se25"),
            "T",
            "S",
            "O",
            &opts(),
            &IncrementalCvc5Backend,
            ec_out.path().to_path_buf(),
            &mut NopObserver,
            None,
        )
        .unwrap();
        assert_ne!(run.meta.left_listing, ec.meta.left_listing);
        assert!(
            run.meta.left_listing.contains("p.k <- n;"),
            "{}",
            run.meta.left_listing
        );
        // agreement: the same terminals fail on both listings
        assert_eq!(failing(&run), failing(&ec));
        assert_eq!(ec.meta.listing, "easycrypt");
        assert_eq!(ec.meta.subject, "side invariants of S");
    }

    #[test]
    fn the_free_instance_is_not_the_theorem_instance_of_the_same_name() {
        let root = tempfile::tempdir().unwrap();
        let run = game_run(
            &project_in("testdata/debug/se25-name-taken"),
            None,
            root.path(),
        );
        assert_eq!(run.outcome.tree.nodes[0].kind, NodeKind::Split);
    }

    #[test]
    fn the_run_writes_into_the_game_directory_by_its_claim() {
        let root = tempfile::tempdir().unwrap();
        let project = project_in("testdata/debug/se25");
        game_run(&project, None, root.path());
        let all = root.path().join("!game!/S/O/!all-claims!");
        for file in [
            "index.html",
            "trace.json",
            "summary.txt",
            "one-sided_result.json",
        ] {
            assert!(all.join(file).exists(), "{file}");
        }
        let summary = std::fs::read_to_string(all.join("summary.txt")).unwrap();
        assert!(
            summary.contains(
                "assumes the package invariants of P and the game and subgame invariants of S"
            ),
            "{summary}"
        );
        let record = std::fs::read_to_string(all.join("one-sided_result.json")).unwrap();
        assert!(record.contains("\"composition\": \"S\""), "{record}");
        assert!(record.contains("\"listing\": \"domino\""), "{record}");

        // `main` is also a package invariant of `p`: the full name selects the game invariant
        let run = game_run(&project, Some(GAME), root.path());
        assert!(root.path().join("!game!/S/O/main/index.html").exists());
        let summary =
            std::fs::read_to_string(root.path().join("!game!/S/O/main/summary.txt")).unwrap();
        assert!(
            summary.contains("the induction is complete only when"),
            "{summary}"
        );
        assert_eq!(run.meta.claim, "main");
        assert!(!run.meta.all_claims);
    }

    #[test]
    fn an_unknown_claim_lists_the_game_invariants() {
        let root = tempfile::tempdir().unwrap();
        let err = run_game_command(
            &project_in("testdata/debug/se25"),
            &GameScope::new("S", None),
            "O",
            Some("nope"),
            &opts(),
            &IncrementalCvc5Backend,
            root.path(),
            &mut NopObserver,
            None,
        )
        .unwrap_err();
        let DebugError::NoInvariantMatches(err) = err else {
            panic!("{err}");
        };
        // `main` is the name of the game invariant and of the package invariant of `p`
        assert_eq!(err.declared_names, ["main"]);
    }

    #[test]
    fn the_errors_of_prove_game_come_before_any_solver_work() {
        let project = project_in("testdata/debug/se25");
        let unknown = game_runs(&project, &GameScope::new("Nope", None), None, None).unwrap_err();
        assert!(matches!(
            unknown,
            DebugError::GameInvariant(ref e) if matches!(**e, GameError::UnknownComposition { .. })
        ));
        let oracle =
            game_runs(&project, &GameScope::new("S", None), Some("Nope"), None).unwrap_err();
        assert!(matches!(
            oracle,
            DebugError::GameInvariant(ref e) if matches!(**e, GameError::UnknownOracle { .. })
        ));
        assert_eq!(
            game_runs(&project, &GameScope::new("S", None), None, None).unwrap(),
            [
                GameRun {
                    scope: GameScope::new("S", None),
                    oracle: "O".to_string(),
                    claim: None
                },
                GameRun {
                    scope: GameScope::new("S", Some("p")),
                    oracle: "O".to_string(),
                    claim: None
                }
            ]
        );
    }

    #[test]
    fn the_project_index_lists_the_composition_after_the_theorems() {
        use crate::debug::index::{refresh_indexes, Level};
        let root = tempfile::tempdir().unwrap();
        game_run(&project_in("testdata/debug/se25"), None, root.path());
        let game = Level::Game {
            composition: "S".to_string(),
        };
        refresh_indexes(root.path(), &game).unwrap();
        refresh_indexes(root.path(), &Level::Project).unwrap();

        let project = std::fs::read_to_string(root.path().join("summary.txt")).unwrap();
        assert!(project.contains("game  S  1  1"), "{project}");
        assert!(project.contains("!game!/S/index.html"), "{project}");
        assert!(!project.contains("$Invariant"), "{project}");
        let html = std::fs::read_to_string(root.path().join("index.html")).unwrap();
        assert!(html.contains("href=\"!game!/S/index.html\""), "{html}");

        let index = std::fs::read_to_string(root.path().join("!game!/S/summary.txt")).unwrap();
        assert!(index.contains("game invariants of S"), "{index}");
        assert!(index.contains("O  !all-claims!  one-sided"), "{index}");
        assert!(index.contains("game S O [!all-claims!]"), "{index}");
        assert!(!index.contains("$Invariant"), "{index}");
    }

    fn subgame_run(oracle: &str, claim: Option<&str>, root: &Path) -> LockstepRun {
        run_game_command(
            &project_in("testdata/subgame"),
            &GameScope::new("G", None),
            oracle,
            claim,
            &opts(),
            &IncrementalCvc5Backend,
            root,
            &mut NopObserver,
            None,
        )
        .unwrap()
    }

    /// `(oracle, claim)` of each failing claim of the run.
    fn failures(run: &LockstepRun, oracle: &str) -> Vec<(String, String)> {
        let mut failed: Vec<(String, String)> = run
            .outcome
            .pairs
            .iter()
            .flat_map(|p| p.claims.iter())
            .filter(|c| !matches!(c.verdict, Verdict::Verified | Verdict::Unreachable { .. }))
            .map(|c| (oracle.to_string(), c.claim.clone()))
            .collect();
        failed.dedup();
        failed
    }

    fn runs_of(runs: &[GameRun]) -> Vec<(&str, Option<&str>)> {
        runs.iter()
            .map(|r| (r.oracle.as_str(), r.claim.as_deref()))
            .collect()
    }

    /// Story SE 45: plain `--game G` also runs the package invariants of each instance, in the
    /// scope of that instance (`!game!/G!p/`).
    #[test]
    fn plain_game_runs_the_package_invariants_in_the_scope_of_their_instance() {
        let project = project_in("testdata/game-package");
        let runs = game_runs(&project, &GameScope::new("G", None), None, None).unwrap();
        let scopes: Vec<(String, &str)> = runs
            .iter()
            .map(|r| (r.scope.key(), r.oracle.as_str()))
            .collect();
        assert_eq!(
            scopes,
            [("G".to_string(), "Step"), ("G!p".to_string(), "Step")]
        );
        let full = "package-invariant!nonneg!G-p!";
        let one = game_runs(&project, &GameScope::new("G", None), None, Some(full)).unwrap();
        assert_eq!(
            one,
            [GameRun {
                scope: GameScope::new("G", Some("p")),
                oracle: "Step".to_string(),
                claim: Some(full.to_string()),
            }]
        );
    }

    const WONE: &str = "subgame-invariant!wone!G!b!";
    const SMALL: &str = "subgame-invariant!small!G!b-c!";

    #[test]
    fn the_debugger_walks_the_entry_points_of_each_subgame() {
        let project = project_in("testdata/subgame");
        let runs = game_runs(&project, &GameScope::new("G", None), None, None).unwrap();
        assert_eq!(
            runs_of(&runs),
            [
                ("Run", None),
                ("Poke", None),
                ("b.Step", Some(WONE)),
                ("c.Set", Some(WONE)),
                ("b.Step", Some(SMALL)),
                ("c.Set", Some(SMALL)),
            ]
        );
        let set = game_runs(
            &project,
            &GameScope::new("G", None),
            Some("Set"),
            Some("small"),
        )
        .unwrap();
        // a unique short name selects the entry point `<instance>.<oracle>`
        assert_eq!(runs_of(&set), [("c.Set", Some(SMALL))]);
        // an entry point is not an export: the game invariants are not checked on it
        let err = run_game_command(
            &project,
            &GameScope::new("G", None),
            "Set",
            None,
            &opts(),
            &IncrementalCvc5Backend,
            tempfile::tempdir().unwrap().path(),
            &mut NopObserver,
            None,
        )
        .unwrap_err();
        assert!(matches!(
            err,
            DebugError::GameInvariant(ref e) if matches!(**e, GameError::UnknownOracle { .. })
        ));
    }

    #[test]
    fn a_subgame_invariant_broken_by_an_outside_call_fails_on_that_entry_point() {
        let root = tempfile::tempdir().unwrap();
        let set = subgame_run("Set", Some("small"), root.path());
        assert_eq!(
            failures(&set, "c.Set"),
            [(
                "c.Set".to_string(),
                "subgame-invariant!small!G!b-c!".to_string()
            )]
        );
        assert!(root.path().join("!game!/G/c.Set/small/index.html").exists());
        let step = subgame_run("Step", Some("small"), root.path());
        assert_eq!(failures(&step, "Step"), []);
    }

    #[test]
    fn debug_and_prove_agree_claim_by_claim_on_the_subgame_fixture() {
        use crate::game_invariant::error::Error as ProveError;
        use crate::game_invariant::{prove_game, GameRequest};

        let project = project_in("testdata/subgame");
        let root = tempfile::tempdir().unwrap();
        let mut debugged = Vec::new();
        for run in game_runs(&project, &GameScope::new("G", None), None, None).unwrap() {
            let result = subgame_run(&run.oracle, run.claim.as_deref(), root.path());
            debugged.extend(failures(&result, &run.oracle));
        }

        let req = GameRequest {
            scope: &GameScope::new("G", None),
            oracle: None,
            invariant_start: false,
            claim: None,
            transcript: false,
            parallel: 1,
        };
        let Err(ProveError::Parallel { failed_claims, .. }) =
            prove_game(&project, &IncrementalCvc5Backend, &req)
        else {
            panic!("prove --game G fails on `small`");
        };
        let proved: Vec<(String, String)> = failed_claims
            .iter()
            .map(|err| match err {
                ProveError::ClaimFailed(failed) => {
                    (failed.claim_group_name.clone(), failed.claim_name.clone())
                }
                other => panic!("{other}"),
            })
            .collect();
        assert_eq!(debugged, proved);
        assert_eq!(
            proved,
            [(
                "c.Set".to_string(),
                "subgame-invariant!small!G!b-c!".to_string()
            )]
        );
    }

    const BOTH: &str = "subgame-invariant!both!G!q1-q2!";

    fn clash_request(oracle: Option<&'static str>) -> crate::game_invariant::GameRequest<'static> {
        crate::game_invariant::GameRequest {
            scope: Box::leak(Box::new(GameScope::new("G", None))),
            oracle,
            invariant_start: false,
            claim: None,
            transcript: false,
            parallel: 1,
        }
    }

    /// Story SE 47: two instances of one template are both entry points with the oracle name
    /// `Ping`; the names `<instance>.<oracle>` keep them apart in prove and debug.
    #[test]
    fn the_subgame_clash_fixture_runs_in_prove_and_debug() {
        let project = project_in("testdata/subgame-clash");
        let scope = GameScope::new("G", None);
        let runs = game_runs(&project, &scope, None, None).unwrap();
        assert_eq!(
            runs_of(&runs),
            [("q2.Ping", Some(BOTH)), ("q1.Ping", Some(BOTH))]
        );
        let root = tempfile::tempdir().unwrap();
        for run in &runs {
            let result = run_game_command(
                &project,
                &run.scope,
                &run.oracle,
                run.claim.as_deref(),
                &opts(),
                &IncrementalCvc5Backend,
                root.path(),
                &mut NopObserver,
                None,
            )
            .unwrap();
            assert_eq!(failures(&result, &run.oracle), []);
            let page = format!("!game!/G/{}/both/index.html", run.oracle);
            assert!(root.path().join(&page).exists(), "{page}");
        }
        crate::game_invariant::prove_game(&project, &IncrementalCvc5Backend, &clash_request(None))
            .unwrap();
    }

    #[test]
    fn a_short_oracle_name_of_two_entry_points_is_an_error_in_prove_and_debug() {
        use crate::game_invariant::prove_game;

        let project = project_in("testdata/subgame-clash");
        let scope = GameScope::new("G", None);
        let err = game_runs(&project, &scope, Some("Ping"), None).unwrap_err();
        assert!(matches!(
            err,
            DebugError::GameInvariant(ref e)
                if matches!(**e, GameError::AmbiguousOracle { .. })
        ));
        let err = prove_game(
            &project,
            &IncrementalCvc5Backend,
            &clash_request(Some("Ping")),
        )
        .unwrap_err();
        let GameError::AmbiguousOracle { full_names, .. } = err else {
            panic!("{err}");
        };
        assert_eq!(full_names, ["q2.Ping", "q1.Ping"]);
        let one = game_runs(&project, &scope, Some("q1.Ping"), None).unwrap();
        assert_eq!(runs_of(&one), [("q1.Ping", Some(BOTH))]);
        prove_game(
            &project,
            &IncrementalCvc5Backend,
            &clash_request(Some("q1.Ping")),
        )
        .unwrap();
    }
}
