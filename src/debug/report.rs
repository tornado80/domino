// SPDX-License-Identifier: MIT OR Apache-2.0

//! Serialisation of a [`DebugRun`](crate::debug::driver::DebugRun) to
//! `trace.json` and a self-contained `index.html` tree viewer.
//!
//! `trace.json` is the source of truth; `index.html` is only a renderer over it
//! (a future TUI or CI check consumes the same JSON). The HTML embeds the JSON
//! verbatim in a `<script type="application/json">` block and carries all of its
//! CSS and JS inline — it opens from `file://` with the machine offline and
//! fetches nothing.
//!
//! Determinism: for an unchanged project two runs produce byte-identical
//! `trace.json` and `index.html`. `serde_json` preserves struct field order,
//! [`DebugRun`](crate::debug::driver::DebugRun) uses `BTreeMap` for its site
//! maps, and the absolute `out_dir` is `#[serde(skip)]`ped.

use std::fmt::Write as _;
use std::path::{Path, PathBuf};

use crate::debug::driver::{
    self, ClaimVerdict, DebugRun, StepView, StopReason, TerminalView, Verdict,
};
use crate::debug::invariant_marks::{InvariantSource, InvariantView};
use crate::debug::layout::Layout;
use crate::debug::panes::{INVARIANTS_JS, PANES_CSS, PANES_JS};

/// The spelling of `run`'s artifact names: prefixed with its strategy, so that both Domino
/// strategies can write into one directory (story 19 §4.6).
fn layout_of(run: &DebugRun) -> Layout {
    Layout::Strategy(run.strategy)
}

/// Write the JSON trace (`<strategy>_trace.json`) into `out_dir`. Returns the path written.
pub fn write_trace_json(run: &DebugRun, out_dir: &Path) -> std::io::Result<PathBuf> {
    let path = out_dir.join(layout_of(run).trace());
    let mut json = serde_json::to_string_pretty(run).map_err(std::io::Error::other)?;
    json.push('\n');
    std::fs::write(&path, json)?;
    Ok(path)
}

/// Write the trace, the viewer and the summary for the run so far.
///
/// Called after every left path (story 09's incremental flush, so a `Ctrl-C` or
/// `--max-paths` leaves a usable partial trace + viewer) and once at the end.
/// All files truncate-write, so an intermediate flush is simply overwritten by
/// the next one; the *final* `trace.json` / `index.html` bytes are byte-identical
/// to a single end-of-run write (story 07's determinism guarantee — no
/// timestamps enter `DebugRun`).
///
/// As of story 17 all three files are byte-deterministic across two runs of an
/// unchanged project: `summary.txt` now holds the per-left-path execution tree
/// (`driver::render_tree`), not the wall-clock-bearing concise report. That
/// report moved to stdout ([`render_summary`], which reads `run.elapsed`).
///
/// Errors are surfaced: a failing flush is a real problem (out of disk, bad
/// path).
pub fn flush(run: &DebugRun, out_dir: &Path) -> std::io::Result<()> {
    write_trace_json(run, out_dir)?;
    write_html(run, out_dir)?;
    write_summary(run, out_dir)?;
    Ok(())
}

/// Write the self-contained viewer (`<strategy>_viewer.html`) into `out_dir`. Returns the path
/// written.
pub fn write_html(run: &DebugRun, out_dir: &Path) -> std::io::Result<PathBuf> {
    let path = out_dir.join(layout_of(run).viewer());
    let json = serde_json::to_string(run).map_err(std::io::Error::other)?;
    let invariants = invariant_view(run);
    let invariants = serde_json::to_string(&invariants).map_err(std::io::Error::other)?;
    std::fs::write(&path, render_html(&json, &invariants))?;
    Ok(path)
}

/// Write the per-left-path execution tree to `<out_dir>/<strategy>_summary.txt`.
///
/// As of story 17 this file holds the **full tree** — `driver::render_tree`,
/// every step of every left path, its right paths and their verdicts, the pruned
/// branches — plus, for a run that stopped early, one trailing bracketed line
/// naming why. It is what stdout printed before story 17. The concise
/// "did it finish, what did it find?" report now goes to stdout instead
/// ([`render_summary`]).
///
/// Rewritten in full on every [`flush`] (once per left path), truncate-write, so
/// an interrupted run still has the tree of the left paths it finished. It is
/// byte-deterministic across two runs of an unchanged project (no `elapsed`).
pub fn write_summary(run: &DebugRun, out_dir: &Path) -> std::io::Result<PathBuf> {
    let path = out_dir.join(layout_of(run).summary());
    std::fs::write(&path, render_paths_report(run))?;
    Ok(path)
}

/// `driver::render_tree(run)` plus, for a partial run, a trailing
/// `[STOPPED EARLY (…) — N of M left paths explored]` line (nothing for a
/// completed or admitted run). Same status wording as [`render_summary`].
fn render_paths_report(run: &DebugRun) -> String {
    let mut s = driver::render_tree(run);
    if let Some(line) = stop_line(run) {
        s.push('\n');
        s.push_str(&line);
        s.push('\n');
    }
    s
}

/// The trailing stop line for `summary.txt`, or `None` for a completed /
/// admitted run.
fn stop_line(run: &DebugRun) -> Option<String> {
    if run.admitted || !run.partial() {
        return None;
    }
    let what = match run.stop_reason {
        StopReason::Interrupted => "STOPPED EARLY (interrupted by Ctrl-C)".to_string(),
        StopReason::MaxPaths { limit } => {
            format!("STOPPED EARLY (--max-paths {limit} reached)")
        }
        StopReason::Completed => return None,
    };
    Some(format!(
        "[{what} — {} of {} left paths explored]",
        run.left_paths.len(),
        run.left_syntactic
    ))
}

/// `1h 02m 03s` / `2m 04s` / `4.3s` / `0.2s`.
pub(crate) fn format_elapsed(d: std::time::Duration) -> String {
    let total = d.as_secs();
    if total >= 3600 {
        format!(
            "{}h {:02}m {:02}s",
            total / 3600,
            (total % 3600) / 60,
            total % 60
        )
    } else if total >= 60 {
        format!("{}m {:02}s", total / 60, total % 60)
    } else {
        format!("{:.1}s", d.as_secs_f64())
    }
}

/// `L14 else → L20 then → L36 return` — the branch decisions that pin this path,
/// then the terminal. `assert-holds` / `unwrap-some` steps are dropped: they are
/// the *non*-events (the assert passed, the value was present), so a chain of
/// them adds width without telling you where the two sides diverged.
fn chain_str(steps: &[StepView], terminal: &TerminalView) -> String {
    let mut parts: Vec<String> = steps
        .iter()
        .filter(|s| !matches!(s.decision.as_str(), "assert-holds" | "unwrap-some"))
        .map(|s| format!("L{} {}", s.label, s.decision))
        .collect();
    parts.push(format!(
        "L{} {}",
        terminal.label,
        if terminal.is_abort { "abort" } else { "return" }
    ));
    parts.join(" → ")
}

/// The concise run report printed to **stdout** by `domino debug` (story 17;
/// this text lived in `summary.txt` from story 12 until then).
///
/// It answers "did it finish, and what did it find?": status, `elapsed`, path
/// and verdict counts, the failing / inconclusive pairs with their model files,
/// and an `artifacts` block pointing at everything on disk (the per-path tree
/// itself is `summary.txt`). A pure function of `run` — the only
/// non-deterministic part is the `elapsed` line, read from `run.elapsed`.
pub fn render_summary(run: &DebugRun) -> String {
    let o = &run.options;
    let elapsed = run.elapsed;
    let mut s = String::new();

    // ---- header block -----------------------------------------------------
    s.push_str("domino debug — summary\n");
    s.push_str("======================\n");
    let _ = writeln!(s, "{:<14}{}", "strategy", run.strategy);
    let _ = writeln!(
        s,
        "{:<14}{}, game hop {}",
        "theorem", run.theorem, run.proofstep
    );
    let _ = writeln!(
        s,
        "{:<14}{}  ==  {}",
        "games", run.left_game, run.right_game
    );
    let _ = writeln!(s, "{:<14}{}", "oracle", run.oracle);
    let _ = writeln!(s, "{:<14}{}", "claim", claim_line(run));
    let _ = writeln!(
        s,
        "{:<14}check-left={} check-right={} timeout={} max-paths={} jobs=1 smt={}",
        "options",
        if o.check_left { "on" } else { "off" },
        if o.check_right { "on" } else { "off" },
        match o.timeout_ms {
            Some(ms) => format!("{ms}ms"),
            None => "none".to_string(),
        },
        match o.max_paths {
            Some(n) => n.to_string(),
            None => "unlimited".to_string(),
        },
        o.smt.as_str(),
    );
    s.push('\n');

    // ---- status ---------------------------------------------------------
    let status = if run.admitted {
        "ADMITTED — nothing to check".to_string()
    } else if !run.partial() {
        "COMPLETE — all paths explored".to_string()
    } else {
        match run.stop_reason {
            StopReason::Interrupted => "STOPPED EARLY (interrupted by Ctrl-C)".to_string(),
            StopReason::MaxPaths { limit } => {
                format!("STOPPED EARLY (--max-paths {limit} reached)")
            }
            StopReason::Completed => "COMPLETE — all paths explored".to_string(),
        }
    };
    let _ = writeln!(s, "{:<14}{}", "status", status);
    let _ = writeln!(s, "{:<14}{}", "elapsed", format_elapsed(elapsed));

    if run.admitted {
        return s;
    }

    let sm = &run.summary;

    // ---- paths ---------------------------------------------------------
    s.push_str("\npaths\n");
    let of_syntactic = if run.left_syntactic > 0 {
        format!(" of {} syntactic", run.left_syntactic)
    } else {
        String::new()
    };
    let left_note = if sm.left_pruned > 0 {
        format!(
            "   ({} unreachable, pruned at its terminal)",
            sm.left_pruned
        )
    } else {
        String::new()
    };
    let _ = writeln!(
        s,
        "  {:<13}{} explored{}{}",
        "left", sm.left_paths, of_syntactic, left_note
    );
    let right_note = if sm.right_pruned_branches > 0 {
        format!("   ({} branches pruned)", sm.right_pruned_branches)
    } else {
        String::new()
    };
    let _ = writeln!(
        s,
        "  {:<13}{} explored{}",
        "right", sm.right_paths, right_note
    );
    let _ = writeln!(
        s,
        "  {:<13}{} left / {} right pruned as unreachable",
        "branches", sm.left_pruned_branches, sm.right_pruned_branches
    );
    let _ = writeln!(s, "  {:<13}{} checked", "pairs", sm.right_paths);

    // ---- verdicts ----------------------------------------------------
    s.push_str("\nverdicts\n");
    let _ = writeln!(s, "  {:<14}{}", "verified", sm.verified);
    let _ = writeln!(s, "  {:<14}{}", "unreachable", sm.unreachable);
    let _ = writeln!(s, "  {:<14}{}", "GOAL FAILS", sm.goal_fails);
    let _ = writeln!(s, "  {:<14}{}", "inconclusive", sm.inconclusive);
    write_claim_table(&mut s, run);

    // ---- failing / inconclusive pairs --------------------------------
    let (goal_fails, inconclusive) = failing_pairs(run);
    write_pair_block(&mut s, "goal failures", &goal_fails);
    write_pair_block(&mut s, "inconclusive", &inconclusive);

    // ---- artifacts -------------------------------------------------
    // The output directory once, on the heading line; then one row per file,
    // `summary.txt` (the per-path tree) first (story 17).
    let _ = writeln!(s, "\n{:<14}{}", "artifacts", run.out_dir);
    let mut artifact = |label: &str, target: &str| {
        let _ = writeln!(s, "  {label:<14}{target}");
    };
    artifact(
        "paths",
        &format!(
            "{}        (per-path tree: {} left, {} right)",
            layout_of(run).summary(),
            sm.left_paths,
            sm.right_paths
        ),
    );
    let layout = layout_of(run);
    artifact("tree", &layout.viewer());
    artifact("trace", &layout.trace());
    artifact("listing", "inlined.txt");
    if o.smt.as_str() != "none" {
        artifact(
            "smt",
            &format!("{}/               ({})", layout.rel("smt"), o.smt.as_str()),
        );
    }
    if o.transcript {
        artifact("transcript", &layout.rel("transcript.smt2"));
    }

    s
}

/// A row of `summary.txt`'s failure blocks: pair id, path chain, model.
type PairRow = (String, String, Option<String>);

/// The `goal-fails` and the `inconclusive` pairs of `run`. An all-claim run names the checks
/// that are not verified on each pair; a single-claim run has one claim, already in the header.
fn failing_pairs(run: &DebugRun) -> (Vec<PairRow>, Vec<PairRow>) {
    let mut goal_fails: Vec<PairRow> = Vec::new();
    let mut inconclusive: Vec<PairRow> = Vec::new();
    for lp in &run.left_paths {
        for rp in &lp.right_paths {
            let tagged = |wanted: fn(&Verdict) -> bool| -> String {
                let chain = chain_str(&rp.steps, &rp.terminal);
                let checks: Vec<String> = rp
                    .claims
                    .iter()
                    .flat_map(|c| c.failing_checks(wanted))
                    .collect();
                if checks.is_empty() {
                    chain
                } else {
                    format!("{chain}  [{}]", checks.join(", "))
                }
            };
            match &rp.verdict {
                Verdict::GoalFails { model } => goal_fails.push((
                    rp.id.clone(),
                    tagged(|v| matches!(v, Verdict::GoalFails { .. })),
                    Some(model.clone()),
                )),
                Verdict::Inconclusive { model } => inconclusive.push((
                    rp.id.clone(),
                    tagged(|v| matches!(v, Verdict::Inconclusive { .. })),
                    model.clone(),
                )),
                _ => {}
            }
        }
    }
    (goal_fails, inconclusive)
}

/// `same-output`, `all 5 claims of the oracle`, or `all 5 claims of the core claim set`.
fn claim_line(run: &DebugRun) -> String {
    if run.all_claims {
        let checked = run.claims.iter().filter(|c| !c.admitted).count();
        all_claims_line(checked, run.claims.len() - checked, run.core)
    } else if run.core {
        let name = run
            .claims
            .first()
            .map_or(run.claim.as_str(), |c| c.name.as_str());
        format!("{name} (core claim set)")
    } else {
        run.claim.clone()
    }
}

/// `all <checked> claims of the oracle` (or `of the core claim set`), with the admitted count
/// when there is one. Both strategies' summaries say this.
pub(crate) fn all_claims_line(checked: usize, admitted: usize, core: bool) -> String {
    let set = if core {
        "the core claim set"
    } else {
        "the oracle"
    };
    if admitted == 0 {
        format!("all {checked} claims of {set}")
    } else {
        format!("all {checked} claims of {set} ({admitted} admitted, not checked)")
    }
}

/// The per-claim verdict table of an all-claim run: what `prove` would say for each claim,
/// pair by pair. An unreachable pair says why (`pair` infeasible, or the claim's own
/// dependency `dep` false on it).
fn write_claim_table(s: &mut String, run: &DebugRun) {
    if run.claim_summaries.is_empty() {
        return;
    }
    let width = run
        .claim_summaries
        .iter()
        .map(|c| c.claim.len())
        .max()
        .unwrap_or(0)
        .max(5);
    let _ = writeln!(
        s,
        "\nclaims     {:<width$}  verified  unreachable (pair / dependency)  GOAL FAILS  inconclusive",
        "claim"
    );
    for c in &run.claim_summaries {
        let _ = writeln!(
            s,
            "           {:<width$}  {:>8}  {:>11} / {:<10}  {:>10}  {:>12}{}",
            c.claim,
            c.verified,
            c.unreachable_pair,
            c.unreachable_dependency,
            c.goal_fails,
            c.inconclusive,
            if c.skipped > 0 {
                format!(
                    "   ({} pairs not checked after its first failure)",
                    c.skipped
                )
            } else {
                String::new()
            },
        );
    }
    for info in run.claims.iter().filter(|c| c.admitted) {
        let _ = writeln!(
            s,
            "           {:<width$}  admitted — not checked",
            info.name
        );
    }
    let q = run.queries;
    let _ = writeln!(
        s,
        "\nsolver queries  {} exploring, {} checking claims",
        q.exploration, q.claims
    );
}

/// A `goal failures` / `inconclusive` block: heading, up to 20 entries, then a
/// `… and N more` line. Nothing at all when the list is empty.
fn write_pair_block(s: &mut String, heading: &str, entries: &[(String, String, Option<String>)]) {
    if entries.is_empty() {
        return;
    }
    let _ = writeln!(s, "\n{heading}");
    const CAP: usize = 20;
    for (id, chain, model) in entries.iter().take(CAP) {
        let id = format!("#{id}");
        match model {
            Some(m) => {
                let _ = writeln!(s, "  {id:<7} {chain:<40}  {m}");
            }
            None => {
                let _ = writeln!(s, "  {id:<7} {chain}");
            }
        }
    }
    if entries.len() > CAP {
        let _ = writeln!(s, "  … and {} more (see the viewer)", entries.len() - CAP);
    }
}

/// The tree marks and the *Invariants* tab of `run`. A mark is keyed by the right path id;
/// only a path with a failing or inconclusive check has one. A single-claim run records no
/// claim list, so its one claim stands for the pair verdict.
fn invariant_view(run: &DebugRun) -> InvariantView {
    let single: Vec<(String, Vec<ClaimVerdict>)> = run
        .left_paths
        .iter()
        .flat_map(|lp| &lp.right_paths)
        .map(|rp| {
            let claims = if rp.claims.is_empty() {
                vec![ClaimVerdict::of(&run.claim, rp.verdict.clone())]
            } else {
                rp.claims.clone()
            };
            (rp.id.clone(), claims)
        })
        .collect();
    InvariantView::of(
        single.iter().map(|(id, c)| (id.as_str(), c.as_slice())),
        InvariantSource::Hop { goals: &run.checks },
    )
}

/// Splice the trace JSON and the invariant view JSON into the static template.
fn render_html(trace_json: &str, invariants_json: &str) -> String {
    // Every `<` in valid JSON is inside a string literal, so replacing it with
    // the equivalent `<` escape keeps the JSON semantically identical while
    // making a `</script>` breakout impossible.
    let escape = |json: &str| json.replace('<', "\\u003c");
    TEMPLATE
        .replace("__VIEWER_CSS__", VIEWER_CSS)
        .replace("__PANES_CSS__", PANES_CSS)
        .replace("__LISTING_CSS__", LISTING_CSS)
        .replace("__PANES_JS__", PANES_JS)
        .replace("__INVARIANTS_JS__", INVARIANTS_JS)
        .replace("__EFFECT_JS__", EFFECT_JS)
        .replace("__LISTING_JS__", LISTING_JS)
        .replace("__VERDICTS_JS__", VERDICTS_JS)
        .replace("__VERDICTS_CSS__", VERDICTS_CSS)
        .replace("__INVARIANTS_JSON__", &escape(invariants_json))
        .replace("__TRACE_JSON__", &escape(trace_json))
}

const TEMPLATE: &str = r##"<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>domino debug — execution tree</title>
<style>
__VIEWER_CSS__
__PANES_CSS__
__LISTING_CSS__
__VERDICTS_CSS__
.lp-head:focus, .rp:focus { outline: 1px dotted var(--accent); outline-offset: -1px; }
</style>
</head>
<body>
<header>
  <h1 id="h-title"></h1>
  <div class="sub" id="h-sub"></div>
</header>
<main id="panes">
  <div class="cell" id="cell-tree">
    <div id="filter">
      <input type="text" id="q" placeholder="filter by path id or source text…" autocomplete="off">
      <div class="toggles" id="vtoggles"></div>
      <div class="treetoolbar">
        <button type="button" id="tree-collapse">Collapse all</button>
        <button type="button" id="tree-expand">Expand all</button>
      </div>
    </div>
    <div id="tree"></div>
  </div>
  <div class="cell lcell" id="cell-left"></div>
  <div class="cell lcell" id="cell-right"></div>
  <div class="cell" id="cell-detail"><div class="empty">Select a path in the tree.</div></div>
  <div class="cell" id="cell-invariants"></div>
  <div class="cell" id="cell-overview">
    <div class="chips" id="h-summary"></div>
    <div class="chips" id="h-opts"></div>
  </div>
</main>

<script type="application/json" id="trace">__TRACE_JSON__</script>
<script type="application/json" id="invariants">__INVARIANTS_JSON__</script>
<script>
"use strict";
const T = JSON.parse(document.getElementById("trace").textContent);
const INV = JSON.parse(document.getElementById("invariants").textContent);

const el = (tag, cls, txt) => {
  const n = document.createElement(tag);
  if (cls) n.className = cls;
  if (txt != null) n.textContent = txt;
  return n;
};
const verdictKind = v => (v && v.kind) || "verified";
const badgeClass = k => ({ "verified":"verified", "unreachable":"unreachable",
  "goal-fails":"goalfails", "inconclusive":"inconclusive", "pruned":"pruned" }[k] || "verified");
const badgeText = k => ({ "verified":"verified", "unreachable":"unreachable",
  "goal-fails":"GOAL FAILS", "inconclusive":"inconclusive", "pruned":"pruned (unsat)" }[k] || k);

__VERDICTS_JS__
__INVARIANTS_JS__
// "left aborts at L27, and this claim assumes no-abort" for an unreachable verdict.
const reasonText = v => {
  if (!v || v.kind !== "unreachable" || !v.reason) return "";
  if (v.reason.kind === "pair-infeasible") return "pair infeasible";
  return `this claim assumes ${v.reason.dependency}, which is false here`;
};
// What each check said about a pair. A single-claim run records only the pair's verdict,
// and its parts where the claim failed.
const pairClaims = rp => (rp.claims && rp.claims.length) ? rp.claims
  : (T.checks || []).slice(0, 1).map(k => ({ claim: k.claim, verdict: rp.verdict, model: rp.model_smt, parts: [] }));

// A pruned branch is rendered with the same machinery as a path: a synthetic
// row whose "terminal" is the cut fork line and whose verdict is "pruned".
const PRUNED = { kind: "pruned" };
const prunedRow = (pb, parentId) => ({
  id: pb.id,
  steps: pb.steps,
  terminal: { label: pb.label, line: pb.line, is_abort: false },
  lines: pb.lines,
  verdict: PRUNED,
  pruned: true,
  decision: pb.decision,
  model_smt: null,
  smt: [],
  _parent: parentId,
});

// ---- header ---------------------------------------------------------------
document.getElementById("h-title").textContent =
  `${T.theorem} · game hop ${T.proofstep} · ${T.left_game} == ${T.right_game}`;
document.getElementById("h-sub").textContent =
  `oracle ${T.oracle} · claim ${T.claim}` + (T.admitted ? " · ADMITTED (nothing checked)" : "");

const optChips = document.getElementById("h-opts");
const o = T.options;
[["check-left", o.check_left], ["check-right (vacuity)", o.check_right],
 ["timeout", o.timeout_ms == null ? "off" : o.timeout_ms + "ms"],
 ["max-paths", o.max_paths == null ? "unlimited" : o.max_paths],
 ["smt", o.smt == null ? "failures" : o.smt],
 ["transcript", o.transcript ? "on" : "off"]].forEach(([k, val]) => {
  optChips.appendChild(el("span", "chip", `${k}: ${val}`));
});

const s = T.summary;
const sc = document.getElementById("h-summary");
const addChip = (cls, txt) => sc.appendChild(el("span", "chip " + cls, txt));
addChip("", `${s.left_paths} left paths` + (s.left_pruned ? ` (${s.left_pruned} pruned)` : ""));
addChip("", `${s.right_paths} right paths`);
if (s.left_pruned_branches || s.right_pruned_branches)
  addChip("unreach", `${s.left_pruned_branches + s.right_pruned_branches} branches pruned` +
    ` (${s.left_pruned_branches}L / ${s.right_pruned_branches}R)`);
addChip("ok", `${s.verified} verified`);
addChip("unreach", `${s.unreachable} unreachable`);
addChip(s.goal_fails ? "fail" : "", `${s.goal_fails} goal fails`);
addChip(s.inconclusive ? "amber" : "", `${s.inconclusive} inconclusive`);
if (s.sibling_shortcuts) addChip("", `${s.sibling_shortcuts} sibling shortcuts`);
// story 12: `partial: bool` became `stop_reason: {kind, …}`. Read the new shape,
// fall back to the old flag so a schema-4 trace still renders.
const stopReason = T.stop_reason || null;
const partial = stopReason ? stopReason.kind !== "completed" : !!T.partial;
if (partial) {
  let why = "";
  if (stopReason && stopReason.kind === "interrupted") why = " (interrupted by Ctrl-C)";
  else if (stopReason && stopReason.kind === "max-paths") why = ` (--max-paths ${stopReason.limit} reached)`;
  addChip("fail", "PARTIAL — exploration stopped early" + why);
}

// ---- verdict toggles ----------------------------------------------------
const VERDICTS = ["verified", "unreachable", "goal-fails", "inconclusive", "pruned"];
const active = new Set(VERDICTS);
const vt = document.getElementById("vtoggles");
VERDICTS.forEach(k => {
  const lab = el("label");
  const cb = el("input");
  cb.type = "checkbox";
  cb.checked = true;
  cb.onchange = () => { cb.checked ? active.add(k) : active.delete(k); applyFilter(); };
  lab.appendChild(cb);
  lab.appendChild(document.createTextNode(" " + k));
  vt.appendChild(lab);
});

// ---- tree ---------------------------------------------------------------
const chainSpan = (steps, terminal, pruned) => {
  const c = el("span", "chain");
  steps.forEach(st => {
    c.appendChild(document.createTextNode(`L${st.label} `));
    c.appendChild(el("span", "dec", st.decision));
    c.appendChild(document.createTextNode(" → "));
  });
  if (pruned) {
    c.appendChild(document.createTextNode(`L${terminal.label} `));
    c.appendChild(el("span", "dec", "✂ branch pruned"));
  } else {
    c.appendChild(document.createTextNode(`L${terminal.label} ${terminal.is_abort ? "abort" : "return"}`));
  }
  return c;
};

let selected = null;
const tree = document.getElementById("tree");

const rpRow = (lp, rp) => {
  const k = verdictKind(rp.verdict);
  const row = el("div", "rp");
  row._lp = lp; row._rp = rp; row._vk = k; row._pid = rp.id;
  row.tabIndex = 0;
  row.appendChild(el("span", "twist", ""));
  row.appendChild(el("span", "pid", "#" + rp.id));
  row.appendChild(chainSpan(rp.steps, rp.terminal, rp.pruned));
  // The core claims that fail; the invariant checks are in the mark (ADR 0030 point 4).
  const failed = rp.pruned ? [] : (rp.claims || []).filter(c => isFailing(c.verdict)).map(c => c.claim);
  const bt = rp.pruned ? `pruned at L${rp.terminal.label} (unsat)` : badgeText(k);
  row.appendChild(el("span", "badge " + badgeClass(k), bt + (failed.length ? ` [${failed.join(", ")}]` : "")));
  const mark = rp.pruned ? null : invMark(rp.id, () => showInvariants(rp.id));
  if (mark) row.appendChild(mark);
  row.onclick = () => select(row, row, lp, rp);
  return row;
};

T.left_paths.forEach(lp => {
  const prunes = (lp.pruned_branches || []).map(pb => prunedRow(pb, lp.id));
  const kids = lp.reachable ? lp.right_paths.concat(prunes) : [];
  const node = el("div", "node lp");
  node._lp = lp;
  // Story 13: a left path with a wall of right paths opens collapsed, so a big
  // run reads as an overview instead of a 100-row scroll. Re-toggling is cheap;
  // nothing here is persisted.
  if (kids.length > 25) node.classList.add("collapsed");
  const head = el("div", "lp-head");
  head._pid = lp.id;
  head.tabIndex = 0;
  const twist = el("span", "twist", kids.length ? (node.classList.contains("collapsed") ? "▸" : "▾") : "");
  head.appendChild(twist);
  head.appendChild(el("span", "pid", "#" + lp.id));
  head.appendChild(chainSpan(lp.steps, lp.terminal));

  if (!lp.reachable) {
    head.appendChild(el("span", "badge pruned", "pruned (unsat)"));
  } else {
    const counts = {};
    kids.forEach(rp => {
      const k = verdictKind(rp.verdict);
      counts[k] = (counts[k] || 0) + 1;
    });
    const summ = Object.entries(counts).map(([k, n]) => `${n} ${badgeText(k)}`).join(" · ");
    head.appendChild(el("span", "mini", summ || "no right paths"));
  }

  head.onclick = e => {
    if (e.target === twist) {
      setCollapsed(node, !node.classList.contains("collapsed"));
      return;
    }
    select(node, head, lp, null);
  };
  node.appendChild(head);

  if (kids.length) {
    const list = el("div", "rp-list");
    kids.forEach(rp => list.appendChild(rpRow(lp, rp)));
    node.appendChild(list);
  }
  tree.appendChild(node);
});

// Left branches cut before any terminal below them — top-level rows.
(T.left_pruned_branches || []).forEach(pb => {
  const rp = prunedRow(pb, null);
  const node = el("div", "node lp");
  node._lp = null; node._leftPrune = rp;
  const head = el("div", "lp-head");
  head._pid = rp.id;
  head.tabIndex = 0;
  head.appendChild(el("span", "twist", ""));
  head.appendChild(el("span", "pid", "#" + rp.id));
  head.appendChild(chainSpan(rp.steps, rp.terminal, true));
  head.appendChild(el("span", "badge pruned", `pruned at L${rp.terminal.label} (unsat)`));
  head.onclick = () => select(node, head, rp, null);
  node.appendChild(head);
  tree.appendChild(node);
});

// `domNode` carries the `sel` mark; `row` is the focusable row whose `_pid` goes in the hash.
function select(domNode, row, lp, rp) {
  if (selected) selected.classList.remove("sel");
  selected = domNode;
  selected.classList.add("sel");
  writeHash({ p: row._pid });
  renderDetail(lp, rp);
  showListings(lp, rp);
}

// ---- tree collapse / expand (story 13; not persisted — cheap to redo) -------
function setCollapsed(node, collapsed) {
  if (!node.querySelector(".rp-list")) return;
  node.classList.toggle("collapsed", collapsed);
  node.querySelector(".lp-head > .twist").textContent = collapsed ? "▸" : "▾";
}
function setAllNodes(collapsed) {
  tree.querySelectorAll(".node.lp").forEach(node => setCollapsed(node, collapsed));
}
document.getElementById("tree-collapse").onclick = () => setAllNodes(true);
document.getElementById("tree-expand").onclick = () => setAllNodes(false);

// ---- detail -----------------------------------------------------------
const detail = document.getElementById("cell-detail");

// `localStorage` can *throw* (not just return null) on a file:// page in a
// browser with site data blocked — every access is guarded (story 13).
function lsGet(k) { try { return localStorage.getItem(k); } catch (e) { return null; } }
function lsSet(k, v) { try { localStorage.setItem(k, v); } catch (e) {} }
const secKey = title => "domino.debug.sec." + title;

// One shared legend, one copy per listing (story 16). Colour is never the
// only signal — the left rule on each row carries the same distinction.
function legend() {
  const wrap = el("div", "legend");
  [["exec", "executed"], ["ret", "return"], ["abort", "abort"], ["cut", "branch cut"], ["", "not executed"]]
    .forEach(([cls, label]) => {
      const item = el("span", "legend-item" + (cls ? " " + cls : ""));
      item.appendChild(el("span", "legend-swatch"));
      item.appendChild(document.createTextNode(label));
      wrap.appendChild(item);
    });
  return wrap;
}

// `path` is a LeftPath / RightPath or the synthetic `prunedRow`: `{ lines, steps,
// terminal, pruned? }`. Story 16: every executed line is painted; the terminal,
// or the cut fork line of a prune, gets a stronger colour on top.
function pathSpec(path) {
  const exec = new Set();
  (path.lines || []).forEach(([a, b]) => { for (let n = a; n <= b; n++) exec.add(n); });
  const t = path.terminal;
  return {
    exec,
    decisions: new Map((path.steps || []).map(s => [s.label, s.decision])),
    heads: new Set(), waits: new Set(), tags: new Map(),
    terminal: path.pruned ? null : { label: t.label, abort: t.is_abort },
    cuts: new Set(path.pruned ? [t.label] : []),
  };
}
const CLEAR_SPEC = { exec: new Set(), decisions: new Map(), heads: new Set(), waits: new Set(),
  tags: new Map(), terminal: null, cuts: new Set() };

// A collapsible detail section. `title` keys its open/closed state in
// localStorage, so the choice persists across selections and reloads; `meta`
// shows on the summary line so a closed section still says how big it is.
function sec(title, body, defaultOpen, meta) {
  const d = el("details", "sec");
  const stored = lsGet(secKey(title));
  d.open = stored === "1" ? true : stored === "0" ? false : !!defaultOpen;

  const sum = el("summary");
  sum.appendChild(el("span", "sec-title", title));
  if (meta) sum.appendChild(el("span", "sec-meta", meta));
  d.appendChild(sum);

  const wrap = el("div", "sec-body");
  wrap.appendChild(body);
  d.appendChild(wrap);

  d.addEventListener("toggle", () => lsSet(secKey(title), d.open ? "1" : "0"));
  return d;
}

// Expand all / Collapse all for the current detail pane (persists each choice).
function addSecToolbar() {
  const bar = el("div", "sectoolbar");
  const setAll = open => detail.querySelectorAll("details.sec").forEach(d => {
    d.open = open;
    const t = d.querySelector(".sec-title");
    if (t) lsSet(secKey(t.textContent), open ? "1" : "0");
  });
  const mk = (label, open) => {
    const b = el("button", null, label);
    b.type = "button";
    b.onclick = () => setAll(open);
    return b;
  };
  bar.appendChild(mk("Expand all", true));
  bar.appendChild(mk("Collapse all", false));
  detail.appendChild(bar);
}

function stepsTable(steps, sites) {
  const tbl = el("table", "steps");
  steps.forEach(st => {
    const tr = el("tr");
    tr.appendChild(el("td", "l", "L" + st.label));
    tr.appendChild(el("td", "d", st.decision));
    const site = sites && sites[st.label];
    tr.appendChild(el("td", "s", (site && site.line) || st.line || ""));
    tbl.appendChild(tr);
  });
  return tbl;
}

// ---- section metas + SMT / claim-assertion bodies (story 13) ---------------
const termWord = t => (t.is_abort ? "abort" : "return");
const plural = (n, w) => `${n} ${w}${n === 1 ? "" : "s"}`;

const pathMeta = (steps, terminal) =>
  `${plural(steps.length, "step")} → L${terminal.label} ${termWord(terminal)}`;
const smtMeta = (lp, rp) =>
  `${plural(lp.smt.length + (rp ? rp.smt.length : 0), "assertion")} + base frame`;

// The `smt/` files of this pair's claim goals that are on disk (story 36): one file for each
// terminal query, `sequential/smt/<L>/<R>/<claim>.smt2`. `failures` writes the failing and
// inconclusive goals; `all` and `deltas` every goal that was asked.
function smtFiles(lp, rp) {
  const mode = (T.options && T.options.smt) || "failures";
  if (mode === "none" || !rp) return [];
  const dir = `sequential/smt/${lp.id}/${rp.id.split(".").pop()}`;
  const failing = k => k === "goal-fails" || k === "inconclusive";
  const asked = k => failing(k) || k === "verified";
  return pairClaims(rp)
    .filter(c => (mode === "failures" ? failing : asked)(verdictKind(c.verdict)))
    .map(c => `${dir}/${c.claim}.smt2`);
}

// The runnable query for a pair: base frame, both path deltas, the vacuity
// check-sat, then each check as the solver got it (story 21) — the sequence
// `domino debug` sent the solver.
function pairQueryText(lp, rp) {
  const parts = [];
  if (T.base_frame_smt) parts.push(T.base_frame_smt);
  lp.smt.forEach(l => parts.push(l));
  if (rp) rp.smt.forEach(l => parts.push(l));
  parts.push("(check-sat)");
  if (rp) {
    const checks = checksQueryText(T.checks, pairClaims(rp));
    if (checks) parts.push(checks);
  }
  return parts.join("\n") + "\n";
}

function execCopyFallback(text) {
  try {
    const ta = el("textarea");
    ta.value = text;
    ta.style.position = "fixed";
    ta.style.opacity = "0";
    document.body.appendChild(ta);
    ta.focus();
    ta.select();
    const ok = document.execCommand("copy");
    document.body.removeChild(ta);
    return ok;
  } catch (e) { return false; }
}

function copyBtn(label, getText) {
  const b = el("button", "copy-btn", label);
  b.type = "button";
  b.onclick = () => {
    const flash = () => { b.textContent = "copied"; setTimeout(() => { b.textContent = label; }, 1200); };
    let text = "";
    try { text = getText(); } catch (e) { return; }
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) {
        navigator.clipboard.writeText(text).then(flash, () => { if (execCopyFallback(text)) flash(); });
      } else if (execCopyFallback(text)) {
        flash();
      }
    } catch (e) { /* silent — a copy failure must never break the pane */ }
  };
  return b;
}

function smtBlock(lp, rp) {
  const wrap = el("div");
  wrap.appendChild(copyBtn("Copy runnable query", () => pairQueryText(lp, rp)));
  smtFiles(lp, rp).forEach(path => {
    const note = el("div", "assertion-note", "also on disk: ");
    const a = el("a", null, path);
    a.href = path;
    note.appendChild(a);
    wrap.appendChild(note);
  });
  const base = el("details");
  base.appendChild(el("summary", null, "base frame (asserted once at level 0)"));
  base.appendChild((() => { const p = el("pre"); p.textContent = T.base_frame_smt || "(none)"; return p; })());
  wrap.appendChild(base);
  wrap.appendChild(el("div", "path-sub", "left path #" + lp.id));
  const lpre = el("pre");
  lpre.textContent = lp.smt.join("\n");
  wrap.appendChild(lpre);
  if (rp) {
    wrap.appendChild(el("div", "path-sub", "right path #" + rp.id));
    const rpre = el("pre");
    rpre.textContent = rp.smt.join("\n");
    wrap.appendChild(rpre);
  }
  return wrap;
}

// The actual claim assertion the solver was asked about at this terminal pair.
function claimAssertionSec(lp, rp) {
  const k = verdictKind(rp.verdict);
  const tw = termWord(rp.terminal);
  const wrap = el("div");

  wrap.appendChild(el("div", "assertion-note",
    `checked after right path #${rp.id} terminates at L${rp.terminal.label} (${tw})`));
  wrap.appendChild(copyBtn("Copy runnable query", () => pairQueryText(lp, rp)));

  const infeasible = k === "unreachable" && rp.verdict.reason && rp.verdict.reason.kind === "pair-infeasible";
  if (infeasible) {
    const pre = el("pre");
    pre.textContent =
      "; the vacuity (check-sat) was `unsat` — this (left, right) pair cannot\n" +
      "; occur, so no check was made.";
    wrap.appendChild(pre);
  } else {
    wrap.appendChild(el("div", "assertion-note",
      "(check-sat) — vacuity: is this (left, right) pair reachable? Then each check, in the order the solver got them:"));
    wrap.appendChild(checkBlocks(T.checks, pairClaims(rp)));
  }

  const outcome = {
    "verified": "vacuity `sat`, goal check `unsat` — the claim holds on this pair.",
    "unreachable": "vacuity check `unsat` — the pair is unreachable; the goal was not checked.",
    "goal-fails": "a goal check `sat` — a check FAILS; the Verdicts section above has its model.",
    "inconclusive": "goal check `unknown` — timed out or undecided within the budget.",
  }[k] || "";
  const out = el("div", "assertion-outcome");
  out.appendChild(el("span", "badge " + badgeClass(k), badgeText(k)));
  out.appendChild(document.createTextNode(" " + outcome));
  wrap.appendChild(out);

  return sec("Claim assertion", wrap, true, `#${rp.id} → L${rp.terminal.label} ${tw}`);
}

// ---- effect: symbolic return value & new state (story 18) ------------------

__EFFECT_JS__
function effectSec(lp, rp) {
  const wrap = el("div");
  const leftEff = lp.effect || null;
  const grid = el("div", "eff-grid");

  if (rp) {
    grid.appendChild(effectColumn(T.left_game, leftEff, lp.terminal));
    grid.appendChild(effectColumn(T.right_game, rp.effect || null, rp.terminal));
  } else {
    grid.appendChild(effectColumn(null, leftEff, lp.terminal));
  }
  wrap.appendChild(grid);
  wrap.appendChild(el("div", "eff-note",
    "a display derived from the path SMT — when in doubt, SMT asserted is authoritative"));

  let meta;
  if (rp) {
    const l = fieldCounts(leftEff), r = fieldCounts(rp.effect);
    meta = `left: ${l.changed}/${l.total} · right: ${r.changed}/${r.total}`;
  } else {
    const c = fieldCounts(leftEff);
    const rv = leftEff && leftEff.returns != null ? "returns 1 value" : "no return value";
    meta = `${rv} · ${c.changed} of ${c.total} fields changed`;
  }
  return sec("Effect — return value & new state", wrap, true, meta);
}

function renderDetail(lp, rp) {
  detail.innerHTML = "";

  // A top-level left-branch prune is passed as `lp` with `.pruned`.
  if (lp && lp.pruned && !rp) {
    detail.appendChild(el("h2", null, "Left branch prune #" + lp.id));
    detail.appendChild(el("div", "path-sub",
      `cut at L${lp.terminal.label} ${lp.decision} — prefix unsat, subtree not explored`));
    addSecToolbar();
    detail.appendChild(sec("Path — left", stepsTable(lp.steps, T.left_sites), true,
      pathMeta(lp.steps, lp.terminal)));
    return;
  }

  const isRight = !!rp;
  const node = rp || lp;
  const rightPruned = isRight && rp.pruned;
  detail.appendChild(el("h2", null,
    (rightPruned ? "Right branch prune #" : isRight ? "Right path #" : "Left path #") + node.id));

  const sub = el("div", "path-sub");
  if (rightPruned) {
    sub.textContent = `under left path #${lp.id} — cut at L${rp.terminal.label} ${rp.decision}, prefix unsat`;
  } else if (isRight) {
    sub.textContent = `under left path #${lp.id} — verdict: ${badgeText(verdictKind(rp.verdict))}`;
  } else {
    sub.textContent = lp.reachable
      ? `${lp.right_paths.length} right path(s) explored`
      : "unreachable — pruned by check-left, right side not explored";
  }
  detail.appendChild(sub);

  addSecToolbar();

  // The question and the answer come before the bulk (story 13 reorder).
  detail.appendChild(sec("Path — left", stepsTable(lp.steps, T.left_sites), true,
    pathMeta(lp.steps, lp.terminal)));
  if (isRight) detail.appendChild(sec("Path — right", stepsTable(rp.steps, T.right_sites), true,
    pathMeta(rp.steps, rp.terminal)));

  // A right-branch prune never reached a terminal: no claim assertion, no SMT.
  if (rightPruned) return;

  // What the path actually computed (story 18) — the first thing you read.
  detail.appendChild(effectSec(lp, isRight ? rp : null));


  if (isRight) {
    const claims = pairClaims(rp);
    const failed = failingChecks(claims);
    detail.appendChild(sec("Verdicts", verdictsList(claims, T.checks, { reason: reasonText }), true,
      failed.length ? failed.join(", ") : badgeText(verdictKind(rp.verdict))));
    detail.appendChild(claimAssertionSec(lp, rp));
  }

  detail.appendChild(sec("SMT asserted", smtBlock(lp, isRight ? rp : null), false,
    smtMeta(lp, isRight ? rp : null)));
}

// ---- the listings: built once, repainted per selection (story 20) ---------

__LISTING_JS__
__PANES_JS__
const listings = {
  left: makeListing(document.getElementById("cell-left"), `left · ${T.left_game} · ${T.oracle}`, T.left_listing || "", legend(), T.left_folded),
  right: makeListing(document.getElementById("cell-right"), `right · ${T.right_game} · ${T.oracle}`, T.right_listing || "", legend(), T.right_folded),
};

// `lp` is the left path, or the synthetic row of a top-level left-branch prune;
// `rp` is the right path or right-branch prune, or null.
// The two listings scroll on their own: the sequential viewer has no scroll link (story 49).
function showListings(lp, rp) {
  paintListing(listings.left, pathSpec(lp));
  bringListingTo(listings.left, lp.terminal.label);
  if (rp) {
    paintListing(listings.right, pathSpec(rp));
    bringListingTo(listings.right, rp.terminal.label);
    return;
  }
  paintListing(listings.right, CLEAR_SPEC);
  listings.right.meta.textContent = "no right path selected";
}

// ---- filter ---------------------------------------------------------
const q = document.getElementById("q");
q.oninput = applyFilter;

function applyFilter() {
  const needle = q.value.trim().toLowerCase();
  const matchText = (steps, terminal, id) => {
    if (!needle) return true;
    if (("#" + id).includes(needle)) return true;
    if (steps.some(st => (st.line || "").toLowerCase().includes(needle)
                      || st.decision.includes(needle))) return true;
    return (terminal.line || "").toLowerCase().includes(needle);
  };

  tree.querySelectorAll(".lp").forEach(node => {
    const lp = node._lp;

    // top-level left-branch prune row
    if (!lp) {
      const rp = node._leftPrune;
      const show = active.has("pruned") && matchText(rp.steps, rp.terminal, rp.id);
      node.classList.toggle("hidden", !show);
      return;
    }

    let anyChild = false;
    node.querySelectorAll(".rp").forEach(row => {
      const rp = row._rp;
      const vOk = active.has(row._vk);
      const tOk = matchText(rp.steps, rp.terminal, rp.id) || matchText(lp.steps, lp.terminal, lp.id);
      const show = vOk && tOk;
      row.classList.toggle("hidden", !show);
      if (show) anyChild = true;
    });
    const kidCount = lp.right_paths.length + (lp.pruned_branches || []).length;
    let showNode;
    if (!lp.reachable) {
      showNode = active.has("pruned") && matchText(lp.steps, lp.terminal, lp.id);
    } else if (kidCount === 0) {
      showNode = matchText(lp.steps, lp.terminal, lp.id);
    } else {
      showNode = anyChild;
    }
    node.classList.toggle("hidden", !showNode);
  });
}
applyFilter();

// ---- location.hash (story 20) ---------------------------------------------
// `p` the selected row's path id, `ls` / `rs` the listing scroll offsets. The layout is
// the pane manager's, not the hash's.
function parseHash() {
  const out = {};
  location.hash.replace(/^#/, "").split("&").forEach(kv => {
    const [k, v] = kv.split("=");
    if (k && v != null) out[k] = decodeURIComponent(v);
  });
  return out;
}
function writeHash(patch) {
  const h = parseHash();
  Object.keys(patch).forEach(k => { if (patch[k] == null) delete h[k]; else h[k] = String(patch[k]); });
  const s = "#" + Object.entries(h).map(([k, v]) => `${k}=${encodeURIComponent(v)}`).join("&");
  try { history.replaceState(null, "", s === "#" ? location.pathname + location.search : s); }
  catch (e) { /* the state just does not survive a reload */ }
}

// ---- keyboard navigation in the tree (story 20) ------------------------------
const treeRows = () => [...tree.querySelectorAll(".lp-head, .rp")].filter(r => r.offsetParent !== null);
function stepRow(row, delta) {
  const rows = treeRows();
  return rows[rows.indexOf(row) + delta];
}
function rightTarget(row) {
  const node = row.parentElement;
  if (!row.classList.contains("lp-head") || !node.querySelector(".rp-list")) return null;
  if (node.classList.contains("collapsed")) { setCollapsed(node, false); return null; }
  return [...node.querySelectorAll(".rp")].find(r => r.offsetParent !== null) || null;
}
function leftTarget(row) {
  if (row.classList.contains("rp")) return row.closest(".node").querySelector(".lp-head");
  const node = row.parentElement;
  if (node.querySelector(".rp-list") && !node.classList.contains("collapsed")) setCollapsed(node, true);
  return null;
}
const TREE_KEYS = {
  ArrowUp: row => stepRow(row, -1),
  ArrowDown: row => stepRow(row, 1),
  ArrowRight: rightTarget,
  ArrowLeft: leftTarget,
};
tree.addEventListener("keydown", e => {
  const go = TREE_KEYS[e.key];
  const row = e.target.closest && e.target.closest(".lp-head, .rp");
  if (!go || !row) return;
  e.preventDefault();
  const next = go(row);
  if (!next) return;
  next.focus();
  next.click();
});

// ---- the panes (ADR 0030 point 1) and the restore from the hash ------------------
const byId = id => document.getElementById(id);
// A click on a failing path in the Invariants tab selects that path in the tree.
function pickPath(pid) {
  const row = [...tree.querySelectorAll(".rp")].find(r => String(r._pid) === pid);
  if (!row) return;
  setCollapsed(row.closest(".node"), false);
  row.classList.remove("hidden");
  row.scrollIntoView({ block: "nearest" });
  row.click();
}
const showInvariants = initViewer("sequential", [
  { id: "left", title: `left · ${T.left_game}`, el: byId("cell-left"), canClose: true },
  { id: "right", title: `right · ${T.right_game}`, el: byId("cell-right"), canClose: true }], pickPath);
{
  const h = parseHash();
  const row = [...tree.querySelectorAll(".lp-head, .rp")].find(r => String(r._pid) === h.p);
  if (row) {
    const node = row.closest(".node");
    if (row.classList.contains("rp")) setCollapsed(node, false);
    row.click();
  }
  [[listings.left.pre, h.ls], [listings.right.pre, h.rs]].forEach(([pane, v]) => {
    if (v != null && Number.isFinite(Number(v))) pane.scrollTop = Number(v);
  });
}
let scrollTimer = null;
const rememberScroll = () => {
  clearTimeout(scrollTimer);
  scrollTimer = setTimeout(() => writeHash({
    ls: Math.round(listings.left.pre.scrollTop), rs: Math.round(listings.right.pre.scrollTop),
  }), 200);
};
[listings.left.pre, listings.right.pre].forEach(p => p.addEventListener("scroll", rememberScroll));
</script>
</body>
</html>
"##;

/// The stylesheet both trace viewers share (the sequential one here and the
/// joint-tree viewer of `lockstep_viewer`). Spliced in at `__VIEWER_CSS__`.
pub(crate) const VIEWER_CSS: &str = r##":root {
  --bg: #ffffff;
  --bg-alt: #f4f5f7;
  --bg-inset: #eceef1;
  --fg: #1c1e21;
  --fg-muted: #626772;
  --border: #d5d8dd;
  --accent: #3355cc;
  --ok-fg: #1f6f3f;      --ok-bg: #e3f3e8;
  --unreach-fg: #55606e; --unreach-bg: #e7e9ec;
  --fail-fg: #a11d1d;    --fail-bg: #f7e0e0;
  --amber-fg: #8a5a00;   --amber-bg: #fbeecc;
  --exec-bg: #eaf7ee;    --exec-edge: #bfe3ca;
  --mono: ui-monospace, SFMono-Regular, "SF Mono", Menlo, Consolas, monospace;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #16181c;
    --bg-alt: #1e2127;
    --bg-inset: #12141a;
    --fg: #e7e9ec;
    --fg-muted: #9aa2ae;
    --border: #333842;
    --accent: #8aa0ff;
    --ok-fg: #7fd6a0;      --ok-bg: #16321f;
    --unreach-fg: #aab2bf; --unreach-bg: #262a31;
    --fail-fg: #ff9b9b;    --fail-bg: #3a1d1d;
    --amber-fg: #f0c674;   --amber-bg: #38300f;
    --exec-bg: #17251b;    --exec-edge: #2c4634;
  }
}
* { box-sizing: border-box; }
html, body { height: 100%; }
body {
  margin: 0;
  background: var(--bg);
  color: var(--fg);
  font: 14px/1.5 system-ui, -apple-system, Segoe UI, Roboto, sans-serif;
  display: flex;
  flex-direction: column;
  overflow: hidden;
}
header {
  padding: 10px 16px;
  border-bottom: 1px solid var(--border);
  background: var(--bg-alt);
  flex: none;
}
header h1 { font-size: 15px; margin: 0 0 2px; font-weight: 600; }
header .sub { color: var(--fg-muted); font-size: 13px; }
.chips { margin-top: 8px; display: flex; flex-wrap: wrap; gap: 6px; }
.chip {
  font: 12px/1 var(--mono);
  padding: 4px 8px;
  border-radius: 10px;
  background: var(--bg-inset);
  color: var(--fg-muted);
  white-space: nowrap;
}
.chip.ok { background: var(--ok-bg); color: var(--ok-fg); }
.chip.unreach { background: var(--unreach-bg); color: var(--unreach-fg); }
.chip.fail { background: var(--fail-bg); color: var(--fail-fg); }
.chip.amber { background: var(--amber-bg); color: var(--amber-fg); }

main { flex: 1; display: flex; min-height: 0; }
#filter {
  padding: 8px 12px;
  border-bottom: 1px solid var(--border);
  background: var(--bg-alt);
  flex: none;
}
#filter input[type=text] {
  width: 100%;
  padding: 5px 8px;
  border: 1px solid var(--border);
  border-radius: 5px;
  background: var(--bg);
  color: var(--fg);
  font: 13px var(--mono);
}
#filter .toggles { margin-top: 6px; display: flex; flex-wrap: wrap; gap: 10px; }
#filter label { font-size: 12px; color: var(--fg-muted); cursor: pointer; user-select: none; }
#tree { overflow: auto; padding: 6px 0 40px; flex: 1; }

.lp { border-bottom: 1px solid var(--border); }
.lp-head, .rp {
  display: flex;
  gap: 8px;
  align-items: baseline;
  padding: 5px 12px;
  cursor: pointer;
}
.lp-head:hover, .rp:hover { background: var(--bg-alt); }
.node.sel > .lp-head, .rp.sel { background: var(--bg-inset); box-shadow: inset 3px 0 0 var(--accent); }
.twist { width: 12px; color: var(--fg-muted); flex: none; font-size: 11px; }
.pid { font: 12px var(--mono); color: var(--fg-muted); flex: none; }
.chain { font: 12px/1.4 var(--mono); color: var(--fg); flex: 1; word-break: break-word; }
.chain .dec { color: var(--accent); }
.rp-list { }
.rp { padding-left: 30px; font-size: 13px; border-top: 1px dashed var(--border); }
.lp.collapsed .rp-list { display: none; }

.badge {
  font: 11px/1 var(--mono);
  padding: 3px 6px;
  border-radius: 4px;
  flex: none;
  white-space: nowrap;
}
.badge.verified { background: var(--ok-bg); color: var(--ok-fg); }
.badge.unreachable { background: var(--unreach-bg); color: var(--unreach-fg); }
.badge.goalfails { background: var(--fail-bg); color: var(--fail-fg); }
.badge.inconclusive { background: var(--amber-bg); color: var(--amber-fg); }
.badge.pruned { background: var(--unreach-bg); color: var(--unreach-fg); text-decoration: line-through; }
.mini { font: 11px var(--mono); color: var(--fg-muted); flex: none; }

#cell-detail h2 { font-size: 14px; margin: 0 0 4px; }
#cell-detail .path-sub { color: var(--fg-muted); font-size: 12px; margin-bottom: 12px; }
/* Detail-pane toolbar + tree toolbar (story 13). */
.sectoolbar { display: flex; gap: 8px; margin-bottom: 14px; }
.sectoolbar button, .treetoolbar button {
  font: 11px var(--mono);
  padding: 3px 9px;
  border: 1px solid var(--border);
  border-radius: 4px;
  background: var(--bg);
  color: var(--fg-muted);
  cursor: pointer;
}
.sectoolbar button:hover, .treetoolbar button:hover { color: var(--fg); border-color: var(--accent); }
.treetoolbar { display: flex; gap: 8px; margin-top: 8px; }

/* Every detail section is a <details class="sec"> (story 13). */
details.sec {
  margin: 0 0 10px;
  border: 1px solid var(--border);
  border-radius: 6px;
  background: var(--bg-alt);
}
details.sec > summary {
  cursor: pointer;
  list-style: none;
  padding: 8px 12px;
  display: flex;
  gap: 10px;
  align-items: baseline;
  font: 12px/1.3 var(--mono);
  text-transform: uppercase;
  letter-spacing: .05em;
  color: var(--fg-muted);
}
details.sec > summary::-webkit-details-marker { display: none; }
details.sec > summary::before {
  content: "\25B8";
  color: var(--fg-muted);
  font-size: 10px;
  flex: none;
}
details.sec[open] > summary::before { content: "\25BE"; }
details.sec .sec-title { color: var(--fg); font-weight: 600; }
details.sec .sec-meta {
  margin-left: auto;
  text-transform: none;
  letter-spacing: 0;
  color: var(--fg-muted);
  font-size: 11px;
  text-align: right;
}
details.sec > .sec-body { padding: 0 12px 12px; }
.copy-btn {
  font: 11px var(--mono);
  padding: 2px 8px;
  margin-bottom: 8px;
  border: 1px solid var(--border);
  border-radius: 4px;
  background: var(--bg);
  color: var(--fg-muted);
  cursor: pointer;
}
.copy-btn:hover { color: var(--fg); border-color: var(--accent); }
.assertion-note { color: var(--fg-muted); font-size: 12px; margin-bottom: 8px; }
.assertion-outcome { font-size: 12px; margin-top: 8px; }

/* Effect section (story 18). */
.eff-grid { display: grid; grid-template-columns: 1fr 1fr; gap: 16px; }
@media (max-width: 900px) { .eff-grid { grid-template-columns: 1fr; } }
.eff-col { min-width: 0; }
.eff-colhead { font: 12px var(--mono); color: var(--fg-muted); margin-bottom: 6px; }
.eff-row { margin: 2px 0; }
.eff-k { color: var(--fg-muted); font: 11px var(--mono); text-transform: uppercase; letter-spacing: .05em; margin: 10px 0 4px; }
.eff-ret { font: 12px/1.5 var(--mono); background: var(--bg-inset); border: 1px solid var(--border); border-radius: 5px; padding: 6px 8px; white-space: pre-wrap; word-break: break-word; }
.eff-pkg { margin: 6px 0; }
.eff-pkg-name { font: 12px var(--mono); color: var(--accent); }
.eff-field { display: flex; gap: 8px; padding: 2px 0; align-items: baseline; }
.eff-fname { color: var(--fg-muted); font: 12px var(--mono); flex: none; min-width: 8ch; }
.eff-fval { font: 12px/1.5 var(--mono); white-space: pre-wrap; word-break: break-word; min-width: 0; }
.eff-dim { color: var(--fg-muted); font: 12px var(--mono); }
.eff-note { color: var(--fg-muted); font-size: 11px; margin-top: 10px; }
table.steps { border-collapse: collapse; width: 100%; font: 12px var(--mono); }
table.steps td { padding: 3px 8px 3px 0; vertical-align: top; }
table.steps td.l { color: var(--fg-muted); white-space: nowrap; }
table.steps td.d { color: var(--accent); white-space: nowrap; }
pre {
  margin: 0;
  padding: 10px 12px;
  background: var(--bg-inset);
  border: 1px solid var(--border);
  border-radius: 6px;
  overflow-x: auto;
  font: 12px/1.5 var(--mono);
  white-space: pre;
}
.listing { counter-reset: ln; }
.listing .row {
  display: flex;
  border-left: 3px solid transparent;
}
.listing .row .n {
  color: var(--fg-muted);
  text-align: right;
  padding-right: 12px;
  user-select: none;
  flex: none;
  min-width: 3ch;
}
.listing .row .dtag {
  margin-left: auto;
  padding-left: 12px;
  color: var(--fg-muted);
  font-size: 11px;
  white-space: nowrap;
  user-select: none;
}
.listing .row.exec { background: var(--exec-bg); border-left-color: var(--exec-edge); }
.listing .row.ret { background: var(--ok-bg); border-left-color: var(--ok-fg); }
.listing .row.abort { background: var(--fail-bg); border-left-color: var(--fail-fg); }
.listing .row.cut { background: var(--amber-bg); border-left-color: var(--amber-fg); }
.legend { display: flex; flex-wrap: wrap; gap: 12px; margin-bottom: 8px; font: 11px var(--mono); color: var(--fg-muted); }
.legend-item { display: inline-flex; align-items: center; gap: 5px; }
.legend-swatch {
  display: inline-block;
  width: 10px;
  height: 10px;
  border-radius: 2px;
  background: var(--bg-inset);
  border: 1px solid var(--border);
}
.legend-item.exec .legend-swatch { background: var(--exec-bg); border-color: var(--exec-edge); }
.legend-item.ret .legend-swatch { background: var(--ok-bg); border-color: var(--ok-fg); }
.legend-item.abort .legend-swatch { background: var(--fail-bg); border-color: var(--fail-fg); }
.legend-item.cut .legend-swatch { background: var(--amber-bg); border-color: var(--amber-fg); }
details { margin-top: 6px; }
summary { cursor: pointer; color: var(--fg-muted); font: 12px var(--mono); }
.empty { color: var(--fg-muted); padding: 20px; }
.hidden { display: none !important; }"##;

/// The story-18 effect renderer (`fieldCounts`, `effectColumn`), shared by both
/// viewers. Spliced in at `__EFFECT_JS__`; needs an `el(tag, cls, text)` helper.
pub(crate) const EFFECT_JS: &str = r##"function fieldCounts(eff) {
  let changed = 0, total = 0;
  (eff && eff.state || []).forEach(p => {
    changed += p.changed.length;
    total += p.changed.length + p.unchanged.length;
  });
  return { changed, total };
}

// One column: render a PathEffect, or an abort notice when `eff` is null.
function effectColumn(gameName, eff, terminal) {
  const col = el("div", "eff-col");
  if (gameName) col.appendChild(el("div", "eff-colhead", gameName));

  if (!eff) {
    col.appendChild(el("div", "eff-dim",
      `aborts at L${terminal.label} — no return value`));
    return col;
  }

  col.appendChild(el("div", "eff-k", "returns"));
  col.appendChild(el("div", "eff-ret", eff.returns == null ? "()" : eff.returns));

  col.appendChild(el("div", "eff-k", "new state"));
  if (!eff.state.length) col.appendChild(el("div", "eff-dim", "(no package state)"));
  eff.state.forEach(p => {
    const block = el("div", "eff-pkg");
    block.appendChild(el("div", "eff-pkg-name", p.pkg_inst));
    p.changed.forEach(f => {
      const row = el("div", "eff-field");
      row.appendChild(el("span", "eff-fname", f.field));
      const v = el("span", "eff-fval");
      if (f.table && f.table.entries.length >= 2) {
        v.textContent = f.table.base + "[\n"
          + f.table.entries.map(e => "  " + e.key + " -> " + e.value).join(",\n")
          + " ]";
      } else {
        v.textContent = f.value;
      }
      row.appendChild(v);
      block.appendChild(row);
    });
    if (p.unchanged.length) {
      block.appendChild(el("div", "eff-dim", "unchanged: " + p.unchanged.join(", ")));
    }
    col.appendChild(block);
  });

  if (eff.rand && eff.rand.length) {
    col.appendChild(el("div", "eff-k", "randomness"));
    eff.rand.forEach(r => col.appendChild(
      el("div", "eff-row eff-fval", `${r.point} +${r.draws}`)));
  }

  if (eff.wheres && eff.wheres.length) {
    col.appendChild(el("div", "eff-k", "where"));
    eff.wheres.forEach(b => col.appendChild(
      el("div", "eff-dim", `${b.name} = ${b.value}`)));
  }

  if (eff.truncated) {
    col.appendChild(el("div", "eff-note",
      "term elided — see SMT asserted for the exact encoding"));
  }
  return col;
}
"##;

/// The checks of a pair (symbolic-execution story 21), shared by both viewers: the `Verdicts`
/// section (`verdictsList`), the `Claim assertion` blocks (`checkBlocks`), the runnable query
/// of the checks (`checksQueryText`) and the tree-row summary (`failingChecks`). Spliced in at
/// `__VERDICTS_JS__`; needs `el`, `verdictKind`, `badgeClass` and `badgeText`.
///
/// `claims` is a pair's claim verdicts (`claim`, `verdict`, `model`, `parts`); `checks` is the
/// run's checks (`claim`, `dependencies`, `smt`, `parts[].name`, `parts[].smt`). The names come
/// from these, so the page has no prefix rule of its own.
pub(crate) const VERDICTS_JS: &str = r##"const isFailing = v => verdictKind(v) === "goal-fails" || verdictKind(v) === "inconclusive";

function modelDetails(text) {
  const d = el("details", "vmodel");
  d.appendChild(el("summary", null, "model"));
  const p = el("pre");
  p.textContent = text;
  d.appendChild(p);
  return d;
}

// `opts.reason(v)`: the text for an unreachable verdict; `opts.modelLink(path)`: a node for a
// model file, or null.
function verdictRow(cls, name, v, model, opts) {
  const r = el("div", "vrow " + cls);
  r.appendChild(el("span", "k", name));
  r.appendChild(el("span", "badge " + badgeClass(verdictKind(v)), badgeText(verdictKind(v))));
  const link = v.model && opts.modelLink ? opts.modelLink(v.model) : null;
  if (link) r.appendChild(link);
  const why = opts.reason ? opts.reason(v) : "";
  if (why) r.appendChild(el("span", "eff-dim", " — " + why));
  const box = el("div", "vcheck");
  box.appendChild(r);
  if (model) box.appendChild(modelDetails(model));
  return box;
}

function partNames(checks, claim) {
  const check = (checks || []).find(k => k.claim === claim);
  return check ? (check.parts || []).map(p => p.name) : [];
}

// One row for each check: each claim, then the parts of a claim under it. A part with no
// verdict was not checked, because its claim did not fail.
function verdictsList(claims, checks, opts) {
  const wrap = el("div", "verdicts");
  claims.forEach(c => {
    wrap.appendChild(verdictRow("vclaim", c.claim, c.verdict, c.model, opts));
    partNames(checks, c.claim).forEach(name => {
      const pv = (c.parts || []).find(p => p.name === name);
      if (pv) {
        wrap.appendChild(verdictRow("vpart", name, pv.verdict, pv.model, opts));
        return;
      }
      const r = el("div", "vrow vpart");
      r.appendChild(el("span", "k", name));
      r.appendChild(el("span", "eff-dim", `not checked: ${c.claim} ${badgeText(verdictKind(c.verdict))}`));
      wrap.appendChild(r);
    });
  });
  return wrap;
}

// "invariant → state-relation r" for each part that is not verified, else the claim's name,
// for each claim that is not verified.
function failingChecks(claims) {
  const out = [];
  claims.filter(c => isFailing(c.verdict)).forEach(c => {
    const parts = (c.parts || []).filter(p => isFailing(p.verdict));
    if (parts.length) parts.forEach(p => out.push(`${c.claim} → ${p.name}`));
    else out.push(c.claim);
  });
  return out;
}

// A dependency that the terminals decide: the solver gets nothing for its claim.
const TERMINAL_DEPENDENCIES = ["no-abort", "left-no-abort", "right-no-abort", "equal-aborts"];
const askedNothing = v => verdictKind(v) === "unreachable" && (!v.reason || v.reason.kind === "pair-infeasible" ||
  TERMINAL_DEPENDENCIES.includes(v.reason.dependency));

// The checks of a pair in the order the solver got them, each as `[title, lines]`: `push`,
// the dependencies, the negated goal and its `check-sat`, then each part that has a verdict,
// then `pop`. A claim that the run did not check on the pair is left out.
function checkSequence(checks, claims) {
  const out = [];
  (checks || []).forEach(k => {
    const c = claims.find(x => x.claim === k.claim);
    if (!c || askedNothing(c.verdict)) return;
    const lines = ["(push 1)"].concat(k.dependencies || [], ["(push 1)", k.smt, "(check-sat)", "(pop 1)"]);
    (k.parts || []).forEach(p => {
      if ((c.parts || []).some(pv => pv.name === p.name)) lines.push(`; part ${p.name}`, "(push 1)", p.smt, "(check-sat)", "(pop 1)");
    });
    if (verdictKind(c.verdict) === "unreachable") lines.push("(check-sat)          ; the dependencies alone");
    lines.push("(pop 1)");
    out.push([c, lines]);
  });
  return out;
}

function checksQueryText(checks, claims) {
  return checkSequence(checks, claims).map(([c, lines]) => `; claim ${c.claim}\n` + lines.join("\n")).join("\n");
}

// One block for each check of the pair, in the order the solver got them.
function checkBlocks(checks, claims) {
  const wrap = el("div", "checks");
  checkSequence(checks, claims).forEach(([c, lines]) => {
    const head = el("div", "path-sub");
    head.appendChild(document.createTextNode(c.claim + " "));
    head.appendChild(el("span", "badge " + badgeClass(verdictKind(c.verdict)), badgeText(verdictKind(c.verdict))));
    wrap.appendChild(head);
    const pre = el("pre");
    pre.textContent = lines.join("\n");
    wrap.appendChild(pre);
  });
  return wrap;
}
"##;

/// The styles of [`VERDICTS_JS`]. Spliced in at `__VERDICTS_CSS__`.
pub(crate) const VERDICTS_CSS: &str = r##".vrow { display: flex; gap: 8px; align-items: baseline; flex-wrap: wrap; margin: 4px 0; font: 12px/1.4 var(--mono); }
.vrow .k { color: var(--fg-muted); min-width: 13ch; overflow-wrap: anywhere; }
.vrow a { color: var(--accent); }
.vpart { margin-left: 26px; }
.vmodel { margin: 0 0 6px 26px; font-size: 12px; }
.vmodel pre { max-height: 240px; overflow: auto; }
"##;

/// The styles of the listings of [`LISTING_JS`] (stories 48 and 49), shared by both viewers.
/// Spliced in at `__LISTING_CSS__`, after `VIEWER_CSS` and `PANES_CSS`.
pub(crate) const LISTING_CSS: &str = r##".ltitle { display: flex; flex-wrap: wrap; gap: 8px; align-items: baseline; padding: 6px 12px 2px; flex: none; }
.ltitle-name { font: 600 12px var(--mono); }
.ltitle-meta { font: 11px var(--mono); color: var(--fg-muted); }
.ltitle .fold-toggle { margin-left: auto; font: 11px var(--mono); color: var(--fg-muted); cursor: pointer; }
.lcell > .legend { padding: 0 12px; flex: none; }
.listing .row.wait { background: var(--bg-alt); border-left: 3px dashed var(--fg-muted); }
.legend-item.wait .legend-swatch { background: var(--bg-alt); border: 1px dashed var(--fg-muted); }
.legend-item.tagonly { font-style: italic; }
.listing .row .atag { margin-left: auto; padding-left: 12px; color: var(--accent); font-size: 11px; white-space: nowrap; user-select: none; }
.listing .row .atag ~ .atag, .listing .row .atag ~ .dtag { margin-left: 0; }
.listing .row .nm { text-decoration: underline dotted; cursor: help; }
.listing .row .gut { position: relative; flex: none; width: 24px; align-self: stretch; }
.listing .row .gut .br { position: absolute; top: 0; bottom: 0; width: 4px; border-left: 2px solid var(--accent); }
.listing .row .gut .br.top { top: 50%; border-top: 2px solid var(--accent); }
.listing .row .gut .br.bot { bottom: 50%; border-bottom: 2px solid var(--accent); }
.lcell > pre.lscroll { flex: 1; min-height: 0; overflow: auto; margin: 0 8px 8px; position: relative; }
.listing .row.pulse { animation: target-pulse 1.2s ease-out; }
@keyframes target-pulse { from { outline: 2px solid var(--accent); } to { outline: 2px solid transparent; } }
@media (prefers-reduced-motion: reduce) { .listing .row.pulse { animation: none; outline: 2px solid var(--accent); } }"##;

/// The persistent listings (story 48), shared by both viewers. Spliced in at `__LISTING_JS__`; needs an `el(tag, cls, text)` helper.
/// A listing is built once; a selection repaints it from a spec
/// `{ exec: Set, decisions: Map, heads: Set, terminal: {label, abort} | null, cuts: Set,
/// waits: Set, tags: Map }` and brings it to a target line. `annotateFrames` adds the
/// story-49 callee hovers, tags and gutter brackets once, at build time.
pub(crate) const LISTING_JS: &str = r##"// A listing has a full view and, when the page has one, a folded view (symbolic-execution
// story 28): the folded listing's rows, each numbered by the full-listing label it shows.
// Specs, frames and targets are in labels in both views. The reader's choice is kept in
// local storage; the page works without it.
const FOLD_KEY = "domino.hide-trivial-branches";
const foldListings = [];
function foldStored() {
  try { return localStorage.getItem(FOLD_KEY) === "1"; } catch (e) { return false; }
}
function setFolded(on) {
  try { localStorage.setItem(FOLD_KEY, on ? "1" : "0"); } catch (e) { /* not kept */ }
  foldListings.forEach(L => showView(L, on));
}
function listingView(text, labels) {
  const wrap = el("div", "listing");
  const lines = text.split("\n").slice(0, labels ? labels.length : undefined);
  const ns = labels || lines.map((_, i) => i + 1);
  const rows = lines.map((line, i) => {
    const row = el("div", "row");
    row.dataset.line = String(ns[i]);
    row.appendChild(el("span", "n", String(ns[i])));
    row.appendChild(el("span", "c", line));
    wrap.appendChild(row);
    return row;
  });
  const index = new Map(ns.map((n, i) => [n, i]));
  return {
    wrap, rows, labels: ns,
    rowOf: n => (index.has(n) ? rows[index.get(n)] : null),
    // A label this view leaves out is shown on the first row after it.
    shown: n => { const i = ns.findIndex(l => l >= n); return rows[i < 0 ? rows.length - 1 : i]; },
    // The labels row `i` shows: its own, and those left out just before it.
    covers: i => { const out = []; for (let n = i ? ns[i - 1] + 1 : 1; n <= ns[i]; n++) out.push(n); return out; },
  };
}
function makeListing(cell, title, text, legendEl, folded) {
  const head = el("div", "ltitle");
  head.appendChild(el("span", "ltitle-name", title));
  const meta = el("span", "ltitle-meta");
  head.appendChild(meta);
  const pre = el("pre", "lscroll");
  const full = listingView(text, null);
  full.covers = i => [full.labels[i]];
  const L = { views: { full }, view: full, meta, pre, spec: null, target: null };
  pre.appendChild(full.wrap);
  if (folded && folded.labels && folded.labels.length) {
    L.views.folded = listingView(folded.text, folded.labels);
    pre.appendChild(L.views.folded.wrap);
    const label = el("label", "fold-toggle");
    L.box = el("input");
    L.box.type = "checkbox";
    L.box.onchange = () => setFolded(L.box.checked);
    label.append(L.box, document.createTextNode(" hide trivial branches"));
    head.appendChild(label);
    foldListings.push(L);
  }
  cell.append(head, legendEl, pre);
  showView(L, foldStored());
  return L;
}
function showView(L, folded) {
  L.view = folded && L.views.folded ? L.views.folded : L.views.full;
  Object.values(L.views).forEach(V => { V.wrap.style.display = V === L.view ? "" : "none"; });
  if (L.box) L.box.checked = L.view === L.views.folded;
  if (L.spec) paintListing(L, L.spec);
  if (L.target != null) bringListingTo(L, L.target);
}
const PAINT_CLASSES = ["exec", "head", "ret", "abort", "cut", "wait"];
function paintClass(spec, ns) {
  const any = set => ns.some(n => set.has(n));
  if (any(spec.cuts)) return "cut";
  if (spec.terminal && ns.includes(spec.terminal.label)) return spec.terminal.abort ? "abort" : "ret";
  if (any(spec.waits)) return "wait";
  if (any(spec.heads)) return "head";
  return any(spec.exec) ? "exec" : null;
}
function paintListing(L, spec) {
  L.spec = spec;
  const V = L.view;
  V.rows.forEach((row, i) => {
    const ns = V.covers(i);
    row.classList.remove(...PAINT_CLASSES);
    const cls = paintClass(spec, ns);
    if (cls) row.classList.add(cls);
    const old = row.querySelector(".dtag");
    if (old) old.remove();
    const d = ns.flatMap(n => [spec.decisions.get(n), spec.tags.get(n)]).filter(Boolean).join(" · ");
    if (d) row.appendChild(el("span", "dtag", d));
  });
  L.meta.textContent = `${V.rows.length} lines · ${spec.exec.size} executed`;
}
// Each inlined call: a hover on every occurrence of its result names, end-of-line
// tags on their `var` lines, its close line and its call-result guard, and a
// gutter bracket from its open line to its close line.
function annotateFrames(L, frames, lines) {
  if (!frames.length) return;
  const titles = new Map();
  frames.forEach(f => {
    const callee = `${f.pkg_inst}.${f.oracle}`;
    if (f.result_temp) titles.set(f.result_temp, `${f.result_temp}: result of ${callee} (call at L${f.open})`);
    titles.set(f.result_local, `${f.result_local}: the result inside ${callee}`);
  });
  const guards = lines.filter(l => l.role === "guard-head").map(l => l.line);
  Object.values(L.views).forEach(V => {
    V.rows.forEach(row => hoverNames(row.querySelector(".c"), titles));
    frames.forEach(f => frameTags(V, f, guards));
    frameBrackets(V, frames);
  });
}
const escapeRe = s => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
function hoverNames(cell, titles) {
  const re = new RegExp(`(?<![\\w])(${[...titles.keys()].map(escapeRe).join("|")})(?![\\w])`, "g");
  const text = cell.textContent;
  if (!re.test(text)) return;
  cell.textContent = "";
  text.split(re).forEach((part, i) => {
    if (i % 2 === 0) { if (part) cell.appendChild(document.createTextNode(part)); return; }
    const span = el("span", "nm", part);
    span.title = titles.get(part);
    cell.appendChild(span);
  });
}
function atag(row, text) {
  if (row) row.appendChild(el("span", "atag", text));
}
// `V` is one view of a listing: a line the view leaves out gets no tag.
function frameTags(V, f, guards) {
  const callee = `${f.pkg_inst}.${f.oracle}`;
  [f.result_temp, f.result_local].filter(Boolean).forEach(name => {
    const decl = V.rows.find(r => r.querySelector(".c").textContent.trim().startsWith(`var ${name} :`));
    atag(decl, `← result of ${callee}`);
  });
  atag(V.rowOf(f.close), `← result of ${callee}`);
  atag(V.rowOf(f.open), `┌ ${callee}`);
  if (!f.result_temp) return;
  guards.map(g => V.rowOf(g)).filter(r => r && r.querySelector(".c").textContent.includes(`(${f.result_temp} = None)`))
    .forEach(r => atag(r, `did ${callee} return?`));
}
function frameBrackets(V, frames) {
  V.rows.forEach((row, i) => {
    const n = V.labels[i];
    const gut = el("span", "gut");
    frames.forEach(f => {
      if (n < f.open || n > f.close) return;
      const depth = frames.filter(g => g.open < f.open && f.close <= g.close).length;
      const br = el("span", "br" + (n === f.open ? " top" : "") + (n === f.close ? " bot" : ""));
      br.style.left = `${depth * 6}px`;
      br.title = `${f.pkg_inst}.${f.oracle}`;
      gut.appendChild(br);
    });
    row.insertBefore(gut, row.firstChild);
  });
}
function bringListingTo(L, line) {
  L.target = line;
  const row = L.view.shown(line);
  if (!row) return;
  const top = row.offsetTop - (L.pre.clientHeight - row.offsetHeight) / 2;
  const reduced = matchMedia("(prefers-reduced-motion: reduce)").matches;
  L.pre.scrollTo({ top: Math.max(0, top), behavior: reduced ? "auto" : "smooth" });
  row.classList.remove("pulse");
  void row.offsetWidth;
  row.classList.add("pulse");
  setTimeout(() => row.classList.remove("pulse"), 1200);
}"##;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::debug::driver::{
        DebugRun, LeftPath, OptionsView, PrunedBranch, RightPath, SiteView, StepView, StopReason,
        Summary, TerminalView, Verdict, TRACE_SCHEMA,
    };
    use crate::debug::effect::{Binding, Entry, FieldEffect, PathEffect, PkgEffect, TableUpdate};
    use std::collections::BTreeMap;
    use std::time::Duration;

    /// The stdout report for a fixture run at a given wall-clock time (story 17:
    /// `render_summary` reads `run.elapsed`).
    fn stdout_report_of(run: &DebugRun, elapsed: Duration) -> String {
        let mut run = run.clone();
        run.elapsed = elapsed;
        render_summary(&run)
    }

    /// The `summary.txt` contents written for a run (story 17: the per-path tree).
    fn summary_txt_of(run: &DebugRun) -> String {
        let dir = tempfile::tempdir().unwrap();
        let p = write_summary(run, dir.path()).unwrap();
        assert_eq!(p.file_name().unwrap(), "sequential_summary.txt");
        std::fs::read_to_string(&p).unwrap()
    }

    /// A small [`PathEffect`] with a table update and a `where` binding, for the
    /// viewer test (story 18).
    fn demo_effect() -> PathEffect {
        PathEffect {
            returns: Some("ctxt".into()),
            state: vec![PkgEffect {
                pkg_inst: "MON_CCA_PKE".into(),
                changed: vec![FieldEffect {
                    field: "SENTCTXT".into(),
                    value: "old.MON_CCA_PKE.SENTCTXT[old.MON_CCA_PKE.ctr -> ctxt]".into(),
                    table: Some(TableUpdate {
                        base: "old.MON_CCA_PKE.SENTCTXT".into(),
                        entries: vec![Entry {
                            key: "old.MON_CCA_PKE.ctr".into(),
                            value: "ctxt".into(),
                        }],
                    }),
                }],
                unchanged: vec!["TESTED".into(), "sk".into()],
            }],
            rand: vec![crate::debug::effect::RandEffect {
                point: "MON_CCA_PKE.PKENC.enc_rand".into(),
                ty: "Bits(256)".into(),
                draws: 1,
            }],
            wheres: vec![Binding {
                name: "ctxt".into(),
                value: "encaps(old.MON_CCA_PKE.pk, rand#0).1".into(),
            }],
            truncated: false,
        }
    }

    fn synthetic_run(out_dir: &str) -> DebugRun {
        let mut left_sites = BTreeMap::new();
        left_sites.insert(
            12usize,
            SiteView {
                kind: "branch".into(),
                line: "if (k != bot) {".into(),
                pkg_inst: "MON_CCA_PKE".into(),
                oracle: "PKDEC".into(),
                depth: 1,
            },
        );

        DebugRun {
            schema: TRACE_SCHEMA,
            strategy: "sequential",
            all_claims: false,
            core: false,
            claims: vec![],
            claim_summaries: vec![],
            queries: Default::default(),
            theorem: "demo".into(),
            proofstep: 0,
            left_game: "Game_L".into(),
            right_game: "Game_R".into(),
            oracle: "O".into(),
            claim: "same-output".into(),
            admitted: false,
            out_dir: out_dir.into(),
            elapsed: Duration::ZERO,
            options: OptionsView {
                check_left: false,
                check_right: true,
                timeout_ms: None,
                max_paths: Some(1000),
                smt: crate::debug::smtout::SmtOut::Failures,
                transcript: false,
                first_failure_per_claim: false,
            },
            base_frame_smt: "(declare-const x Int)".into(),
            goal_smt: "(assert (not (= x 0)))".into(),
            checks: vec![],
            left_listing: "OracleO {\n    if (k != bot) {\n    return k\n}".into(),
            right_listing: "OracleO {\n    return k\n}".into(),
            left_folded: Default::default(),
            right_folded: Default::default(),
            left_sites,
            right_sites: BTreeMap::new(),
            left_paths: vec![LeftPath {
                id: "1".into(),
                steps: vec![StepView {
                    label: 2,
                    line: "if (k != bot) {".into(),
                    decision: "then".into(),
                }],
                terminal: TerminalView {
                    label: 3,
                    line: "return k".into(),
                    is_abort: false,
                },
                effect: Some(demo_effect()),
                lines: vec![[2, 3]],
                reachable: true,
                smt: vec!["(assert true)".into()],
                pruned_branches: vec![PrunedBranch {
                    id: "1.p1".into(),
                    steps: vec![StepView {
                        label: 2,
                        line: "if (k != bot) {".into(),
                        decision: "else".into(),
                    }],
                    label: 2,
                    line: "if (k != bot) {".into(),
                    decision: "else".into(),
                    lines: vec![[2, 2]],
                }],
                right_paths: vec![
                    RightPath {
                        id: "1.1".into(),
                        steps: vec![],
                        terminal: TerminalView {
                            label: 2,
                            line: "return k".into(),
                            is_abort: false,
                        },
                        effect: Some(demo_effect()),
                        lines: vec![[1, 2]],
                        verdict: Verdict::Verified,
                        claims: vec![],
                        model_smt: None,
                        smt: vec!["(assert true)".into()],
                    },
                    RightPath {
                        id: "1.2".into(),
                        steps: vec![],
                        terminal: TerminalView {
                            label: 2,
                            line: "return k".into(),
                            is_abort: false,
                        },
                        effect: None,
                        lines: vec![[1, 2]],
                        verdict: Verdict::GoalFails {
                            model: "models/1.2.smt2".into(),
                        },
                        claims: vec![],
                        model_smt: Some("(define-fun x () Int 0)".into()),
                        smt: vec!["(assert false)".into()],
                    },
                ],
            }],
            left_pruned_branches: vec![PrunedBranch {
                id: "p1".into(),
                steps: vec![StepView {
                    label: 2,
                    line: "if (k != bot) {".into(),
                    decision: "then".into(),
                }],
                label: 2,
                line: "if (k != bot) {".into(),
                decision: "then".into(),
                lines: vec![[2, 2]],
            }],
            summary: Summary {
                left_paths: 1,
                left_pruned: 0,
                left_pruned_branches: 1,
                right_paths: 2,
                right_pruned_branches: 1,
                sibling_shortcuts: 0,
                verified: 1,
                unreachable: 0,
                goal_fails: 1,
                inconclusive: 0,
            },
            left_syntactic: 3,
            stop_reason: StopReason::Completed,
            unchecked: String::new(),
        }
    }

    #[test]
    fn trace_json_round_trips_and_is_deterministic() {
        let dir = tempfile::tempdir().unwrap();
        let run = synthetic_run("/some/absolute/path");

        let p1 = write_trace_json(&run, dir.path()).unwrap();
        let first = std::fs::read_to_string(&p1).unwrap();
        let second_run = synthetic_run("/a/completely/different/path");
        write_trace_json(&second_run, dir.path()).unwrap();
        let second = std::fs::read_to_string(&p1).unwrap();

        assert_eq!(first, second, "trace.json must not depend on out_dir");
        assert!(!first.contains("absolute/path"), "out_dir must be skipped");

        let parsed: serde_json::Value = serde_json::from_str(&first).unwrap();
        assert_eq!(parsed["schema"], TRACE_SCHEMA);
        assert_eq!(parsed["options"]["max_paths"], 1000);
        assert_eq!(parsed["goal_smt"], "(assert (not (= x 0)))");
        assert_eq!(
            parsed["left_paths"][0]["right_paths"][1]["verdict"]["kind"],
            "goal-fails"
        );
        assert_eq!(parsed["summary"]["goal_fails"], 1);
        assert_eq!(parsed["left_sites"]["12"]["kind"], "branch");
        assert_eq!(parsed["left_pruned_branches"][0]["id"], "p1");
        assert_eq!(parsed["left_paths"][0]["pruned_branches"][0]["id"], "1.p1");
        assert_eq!(parsed["summary"]["right_pruned_branches"], 1);
        assert_eq!(
            parsed["left_paths"][0]["lines"][0],
            serde_json::json!([2, 3])
        );
        assert_eq!(
            parsed["left_pruned_branches"][0]["lines"][0],
            serde_json::json!([2, 2])
        );
    }

    #[test]
    fn unlimited_max_paths_serialises_as_null() {
        let dir = tempfile::tempdir().unwrap();
        let mut run = synthetic_run("/x");
        run.options.max_paths = None;
        let p = write_trace_json(&run, dir.path()).unwrap();
        let parsed: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&p).unwrap()).unwrap();
        assert_eq!(parsed["schema"], TRACE_SCHEMA);
        assert!(parsed["options"]["max_paths"].is_null());
    }

    /// Story 36: the pair pane links each claim's own query file,
    /// `sequential/smt/<L>/<R>/<claim>.smt2`, the name the `smt/` writer gives a goal query.
    #[test]
    fn the_pair_pane_links_each_claim_to_its_own_query_file() {
        use crate::debug::smtout::QueryKind;
        assert!(
            TEMPLATE.contains("const dir = `sequential/smt/${lp.id}/${rp.id.split(\".\").pop()}`;")
        );
        assert!(TEMPLATE.contains(".map(c => `${dir}/${c.claim}.smt2`)"));
        assert_eq!(QueryKind::Goal { claim: "c" }.file_name(), "c.smt2");
    }

    #[test]
    fn html_is_self_contained_and_embeds_the_trace() {
        let dir = tempfile::tempdir().unwrap();
        let run = synthetic_run("/x");
        let p = write_html(&run, dir.path()).unwrap();
        let html = std::fs::read_to_string(&p).unwrap();

        assert!(html.starts_with("<!doctype html>"));
        assert!(
            !html.contains("http://") && !html.contains("https://"),
            "no external references allowed"
        );
        assert!(html.contains("application/json\" id=\"trace\""));
        assert!(html.contains("goal-fails"));
        // story 18: the effect section + a rendered table update travel in the
        // embedded trace JSON.
        assert!(
            html.contains("Effect — return value &amp; new state")
                || html.contains("Effect — return value & new state")
        );
        assert!(
            html.contains("old.MON_CCA_PKE.ctr -&gt; ctxt")
                || html.contains("old.MON_CCA_PKE.ctr -> ctxt")
        );
        // the embedded JSON must still parse after `<` escaping
        let start = html.find("id=\"trace\">").unwrap() + "id=\"trace\">".len();
        let end = html[start..].find("</script>").unwrap() + start;
        let _: serde_json::Value = serde_json::from_str(&html[start..end]).unwrap();
    }

    #[test]
    fn the_sequential_page_is_the_pane_manager_from_the_shared_code() {
        let page = render_html("{}", "{}");
        for shared in [PANES_CSS, PANES_JS, INVARIANTS_JS, LISTING_CSS, LISTING_JS] {
            assert!(page.contains(shared));
            assert_eq!(
                page.matches(shared).count(),
                1,
                "the shared code is in the page once"
            );
        }
        assert!(!page.contains("__PANES_JS__") && !page.contains("__LINK_JS__"));
        assert!(!page.contains("__INVARIANTS_JSON__"));
        for id in [
            "cell-tree",
            "cell-left",
            "cell-right",
            "cell-detail",
            "cell-invariants",
            "cell-overview",
        ] {
            assert!(
                page.contains(&format!("id=\"{id}\"")),
                "the page has the pane {id}"
            );
        }
        assert!(
            page.contains("initViewer(\"sequential\""),
            "the page registers its panes"
        );
        assert!(
            !page.contains("localStorage.getItem(\"domino.panes"),
            "only the pane manager reads the layout"
        );
    }

    /// Story 49: the two panes of the sequential viewer scroll on their own.
    #[test]
    fn the_sequential_page_has_no_scroll_link() {
        let page = render_html("{}", "{}");
        assert!(!page.contains("const Link = "), "no link code");
        assert!(!page.contains("Link.init(") && !page.contains("Link.setAnchors("));
        assert!(
            !page.contains("scroll the two programs together"),
            "no link toggle"
        );
    }

    /// Story 49: the viewer start (panes, dock tabs, Invariants tab) is the shared `initViewer`.
    #[test]
    fn the_sequential_page_keeps_no_private_viewer_start() {
        assert!(!TEMPLATE.contains("Panes.init("));
        assert!(!TEMPLATE.contains("function showInvariants"));
        assert!(!TEMPLATE.contains("renderInvariants("));
    }

    #[test]
    fn the_sequential_page_keeps_no_private_listing_code() {
        assert!(!TEMPLATE.contains("function makeListing"));
        assert!(!TEMPLATE.contains("function paintListing"));
        assert!(!TEMPLATE.contains("function initGrid") && !TEMPLATE.contains("splitter"));
        assert!(
            !TEMPLATE.contains("listingBlock"),
            "listings are built once, not per selection"
        );
    }

    #[test]
    fn html_is_byte_identical_across_runs() {
        let dir = tempfile::tempdir().unwrap();
        let a = write_html(&synthetic_run("/one"), dir.path()).unwrap();
        let first = std::fs::read_to_string(&a).unwrap();
        write_html(&synthetic_run("/two"), dir.path()).unwrap();
        let second = std::fs::read_to_string(&a).unwrap();
        assert_eq!(first, second);
    }

    // ---- story 17: the concise report is stdout (`render_summary`) -------
    // These were the story-12 `summary_txt_*` tests; that text now prints to
    // stdout, so they target `render_summary` and are renamed `stdout_report_*`.

    #[test]
    fn stdout_report_completed_run_shape() {
        let txt = stdout_report_of(&synthetic_run("/x"), Duration::from_secs(64));
        assert!(txt.starts_with("domino debug — summary\n======================\n"));
        assert!(
            txt.contains("\nstatus        COMPLETE — all paths explored\n"),
            "{txt}"
        );
        assert!(txt.contains("\nelapsed       1m 04s\n"), "{txt}");
        // options line is greppable and stable
        assert!(
            txt.contains("options       check-left=off check-right=on timeout=none max-paths=1000 jobs=1 smt=failures\n"),
            "{txt}"
        );
        // verdict counts equal run.summary
        assert!(txt.contains("  verified      1\n"), "{txt}");
        assert!(txt.contains("  GOAL FAILS    1\n"), "{txt}");
        assert!(txt.contains("  inconclusive  0\n"), "{txt}");
        // the one goal-fail pair is listed with its id + model
        assert!(txt.contains("goal failures\n"), "{txt}");
        assert!(txt.contains("#1.2"), "{txt}");
        assert!(txt.contains("models/1.2.smt2"), "{txt}");
        // left-path line carries the syntactic denominator
        assert!(txt.contains("explored of 3 syntactic"), "{txt}");
        // no empty inconclusive block
        assert!(!txt.contains("\ninconclusive\n"), "{txt}");
        // story 17: artifacts block names the out dir and points `paths` at the tree
        assert!(txt.contains("\nartifacts     /x\n"), "{txt}");
        assert!(
            txt.contains(
                "  paths         sequential_summary.txt        (per-path tree: 1 left, 2 right)\n"
            ),
            "{txt}"
        );
    }

    #[test]
    fn stdout_report_stop_reason_status_lines() {
        let mut run = synthetic_run("/x");
        run.stop_reason = StopReason::MaxPaths { limit: 20 };
        assert!(stdout_report_of(&run, Duration::from_secs(1))
            .contains("status        STOPPED EARLY (--max-paths 20 reached)\n"));

        run.stop_reason = StopReason::Interrupted;
        assert!(stdout_report_of(&run, Duration::from_secs(1))
            .contains("status        STOPPED EARLY (interrupted by Ctrl-C)\n"));
    }

    #[test]
    fn stdout_report_admitted_is_header_plus_status() {
        let mut run = synthetic_run("/x");
        run.admitted = true;
        let txt = stdout_report_of(&run, Duration::from_secs(1));
        assert!(
            txt.contains("status        ADMITTED — nothing to check\n"),
            "{txt}"
        );
        assert!(!txt.contains("\nverdicts\n"), "{txt}");
        assert!(!txt.contains("\npaths\n"), "{txt}");
        assert!(!txt.contains("\nartifacts"), "{txt}");
    }

    #[test]
    fn stdout_report_differs_only_in_the_elapsed_line() {
        let run = synthetic_run("/x");
        let a = stdout_report_of(&run, Duration::from_secs(3));
        let b = stdout_report_of(&run, Duration::from_secs(9999));
        let diffs: Vec<_> = a.lines().zip(b.lines()).filter(|(x, y)| x != y).collect();
        assert_eq!(a.lines().count(), b.lines().count());
        assert_eq!(diffs.len(), 1, "{diffs:?}");
        assert!(diffs[0].0.starts_with("elapsed"), "{diffs:?}");
    }

    #[test]
    fn stdout_report_goal_fail_ids_match_the_trace() {
        let dir = tempfile::tempdir().unwrap();
        let run = synthetic_run("/x");
        let txt = stdout_report_of(&run, Duration::from_secs(1));
        let tp = write_trace_json(&run, dir.path()).unwrap();
        let parsed: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&tp).unwrap()).unwrap();

        let mut trace_ids: Vec<String> = Vec::new();
        for lp in parsed["left_paths"].as_array().unwrap() {
            for rp in lp["right_paths"].as_array().unwrap() {
                if rp["verdict"]["kind"] == "goal-fails" {
                    trace_ids.push(rp["id"].as_str().unwrap().to_string());
                }
            }
        }
        assert_eq!(trace_ids, vec!["1.2".to_string()]);
        for id in &trace_ids {
            assert!(
                txt.contains(&format!("#{id}")),
                "report must list {id}:\n{txt}"
            );
        }
        assert_eq!(parsed["stop_reason"]["kind"], "completed");
        assert!(
            parsed.get("partial").is_none(),
            "partial must be gone from trace.json"
        );
    }

    // ---- story 17: summary.txt is the per-path tree ---------------------

    #[test]
    fn summary_txt_is_the_path_tree() {
        let run = synthetic_run("/x");
        let txt = summary_txt_of(&run);

        // a completed run: exactly `render_tree`, nothing appended
        assert_eq!(txt, driver::render_tree(&run));
        // one block per left path, and the right-path sub-block
        assert_eq!(txt.matches("left path #").count(), run.left_paths.len());
        assert!(txt.contains("right paths under #1:"), "{txt}");
        // it is not the concise report
        assert!(!txt.contains("domino debug — summary"), "{txt}");

        // a partial run gets the trailing bracketed stop line
        let mut partial = synthetic_run("/x");
        partial.stop_reason = StopReason::Interrupted;
        let ptxt = summary_txt_of(&partial);
        assert!(ptxt.starts_with(&driver::render_tree(&partial)), "{ptxt}");
        assert!(
            ptxt.trim_end()
                .ends_with("[STOPPED EARLY (interrupted by Ctrl-C) — 1 of 3 left paths explored]"),
            "{ptxt}"
        );

        let mut mp = synthetic_run("/x");
        mp.stop_reason = StopReason::MaxPaths { limit: 7 };
        assert!(summary_txt_of(&mp)
            .trim_end()
            .ends_with("[STOPPED EARLY (--max-paths 7 reached) — 1 of 3 left paths explored]"));

        // admitted: the two-line tree, no stop line
        let mut adm = synthetic_run("/x");
        adm.admitted = true;
        assert_eq!(summary_txt_of(&adm), driver::render_tree(&adm));
    }

    #[test]
    fn summary_txt_is_byte_identical_across_runs() {
        // no `elapsed` on it any more (story 17)
        let dir = tempfile::tempdir().unwrap();
        let a = write_summary(&synthetic_run("/one"), dir.path()).unwrap();
        let first = std::fs::read_to_string(&a).unwrap();
        write_summary(&synthetic_run("/one"), dir.path()).unwrap();
        let second = std::fs::read_to_string(&a).unwrap();
        assert_eq!(first, second);
    }
}
