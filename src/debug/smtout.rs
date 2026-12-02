// SPDX-License-Identifier: MIT OR Apache-2.0

//! The `smt/` tree (story 11, symbolic-execution story 36): one runnable cvc5 input for each
//! terminal query.
//!
//! Every terminal query of a debug run (the pair-vacuity check, a claim's negated goal, its
//! dependency-vacuity check, each part) runs on its own fresh solver, loaded with the live stack
//! of the exploration solver ([`crate::util::smtsolver::FreshSolver`]). The file of a query is
//! the text that fresh solver got: the options, the live stack ([`LiveStack`], the recorder's
//! own record, not a second composition), the query's assertions and one `check-sat`. So
//! `cvc5 --lang smt2 <file>` gives the answer the run got, which the file's header records.
//!
//! ```text
//! smt/
//!   base.smt2                 level 0 of the stack: the options and the base frame
//!   J6/                       a lockstep joint path            (sequential: <L>/<R>/)
//!     vacuity.smt2            the pair-vacuity check
//!     <claim>.smt2            the claim's negated goal
//!     <claim>.deps.smt2       the claim's dependency-vacuity check
//!     <claim>.deps-<n>.smt2   the search for the false dependency: dependency n alone
//!     <claim>.part-<n>.smt2   part n of the claim's goal
//! ```
//!
//! The fork queries run on the exploration solver, incrementally, and get no file: a file could
//! not give their answer. `--transcript` keeps them.
//!
//! Coverage is a flag ([`SmtOut`]): `failures` (default) writes the files of the goals that
//! failed or were inconclusive, and of their parts; `all` writes every query's file; `deltas`
//! writes every query's file without level 0 (`cat smt/base.smt2 smt/J6/<query>.smt2 | cvc5
//! --lang smt2 -`); `none` writes nothing.
//!
//! [`SmtWriter`] is `Send + Sync`: it creates directories and truncate-writes files, and
//! writes `base.smt2` once.

use std::path::{Path, PathBuf};

use serde_derive::Serialize;

use crate::debug::driver::DebugRun;
use crate::debug::layout::Layout;
use crate::util::smtsolver::{LiveStack, SmtSolverResponse};
use crate::writers::smt::exprs::SmtExpr;

/// Which terminal queries get a `.smt2` file under `<out>/smt/`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "kebab-case")]
pub enum SmtOut {
    /// Write nothing — no `smt/` directory at all.
    None,
    /// Self-contained files for the goals that fail or are inconclusive, and their parts
    /// (default).
    Failures,
    /// A self-contained file for every terminal query. Each holds the whole stack — large.
    All,
    /// `base.smt2`, and for every terminal query only what is above level 0. Reassemble with
    /// `cat smt/base.smt2 smt/J6/<query>.smt2 | cvc5 --lang smt2 -`.
    Deltas,
}

impl SmtOut {
    fn writes_anything(self) -> bool {
        !matches!(self, SmtOut::None)
    }

    /// The kebab-case name (matches the `Serialize` output). For `summary.txt`
    /// and the CLI trailer.
    pub fn as_str(self) -> &'static str {
        match self {
            SmtOut::None => "none",
            SmtOut::Failures => "failures",
            SmtOut::All => "all",
            SmtOut::Deltas => "deltas",
        }
    }

    /// Does this query, with this answer, get a file in this mode?
    fn covers(self, query: &QueryKind<'_>, answer: SmtSolverResponse) -> bool {
        match self {
            SmtOut::None => false,
            SmtOut::All | SmtOut::Deltas => true,
            SmtOut::Failures => match query {
                QueryKind::Goal { .. } => !matches!(answer, SmtSolverResponse::Unsat),
                QueryKind::Part { .. } => true,
                _ => false,
            },
        }
    }

    /// In `deltas` mode a query file does not carry level 0 of the stack.
    fn self_contained(self) -> bool {
        !matches!(self, SmtOut::Deltas)
    }
}

/// One terminal query at a pair: what its file is called and what its header says.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QueryKind<'a> {
    /// The pair-vacuity check.
    Vacuity,
    /// The claim's dependencies and its negated goal.
    Goal { claim: &'a str },
    /// The claim's dependencies alone (asked after an `unsat` goal).
    Dependencies { claim: &'a str },
    /// One dependency alone, numbered from 1 (the search for the false dependency).
    Dependency {
        claim: &'a str,
        index: usize,
        name: &'a str,
    },
    /// One part of the claim's goal, under its dependencies, numbered from 1.
    Part {
        claim: &'a str,
        index: usize,
        name: &'a str,
    },
}

impl QueryKind<'_> {
    /// The file name, below the pair's directory.
    pub fn file_name(&self) -> String {
        match self {
            QueryKind::Vacuity => "vacuity.smt2".to_string(),
            QueryKind::Goal { claim } => format!("{claim}.smt2"),
            QueryKind::Dependencies { claim } => format!("{claim}.deps.smt2"),
            QueryKind::Dependency { claim, index, .. } => format!("{claim}.deps-{index}.smt2"),
            QueryKind::Part { claim, index, .. } => format!("{claim}.part-{index}.smt2"),
        }
    }

    fn describe(&self) -> String {
        match self {
            QueryKind::Vacuity => {
                "the pair-vacuity check — `unsat` means the pair cannot happen".to_string()
            }
            QueryKind::Goal { claim } => {
                format!("the negated goal of {claim} — `sat` means the claim FAILS here")
            }
            QueryKind::Dependencies { claim } => format!(
                "the dependencies of {claim} alone — `unsat` means one is false on the pair"
            ),
            QueryKind::Dependency { claim, name, .. } => {
                format!("the dependency {name} of {claim} alone")
            }
            QueryKind::Part { claim, name, .. } => {
                format!("the part {name} of {claim} — `sat` means the part FAILS here")
            }
        }
    }
}

fn answer_slug(answer: SmtSolverResponse) -> &'static str {
    match answer {
        SmtSolverResponse::Sat => "sat",
        SmtSolverResponse::Unsat => "unsat",
        SmtSolverResponse::Unknown => "unknown",
    }
}

/// The header of a sequential run's files — a snapshot of the run's identity.
pub fn sequential_header(run: &DebugRun) -> String {
    format!(
        "; domino debug ({}) — theorem {}, game hop {}, {} == {}\n; oracle {}, claim {}\n",
        run.strategy,
        run.theorem,
        run.proofstep,
        run.left_game,
        run.right_game,
        run.oracle,
        run.claim
    )
}

/// Writes the `smt/` tree of a run. Holds the root, the mode and the run's header.
pub struct SmtWriter {
    root: PathBuf,
    /// `root` relative to the run's output directory: `smt`, or `sequential/smt`.
    rel: String,
    mode: SmtOut,
    header: String,
    base_written: std::sync::Mutex<bool>,
}

impl SmtWriter {
    /// Creates `<out_dir>/smt/` unless `mode == None`. `header` names the run in every file.
    pub fn new(
        out_dir: &Path,
        layout: Layout,
        mode: SmtOut,
        header: String,
    ) -> std::io::Result<Self> {
        let writer = Self {
            root: layout.path(out_dir, "smt"),
            rel: layout.rel("smt"),
            mode,
            header,
            base_written: std::sync::Mutex::new(false),
        };
        if mode.writes_anything() {
            std::fs::create_dir_all(&writer.root)?;
        }
        Ok(writer)
    }

    /// The files of the pair whose directory is `dir` below `smt/` (`J6`, or `3/7`); `label`
    /// names the pair in the headers.
    pub fn pair(&self, dir: String, label: String) -> PairFiles<'_> {
        PairFiles {
            writer: Some(self),
            dir,
            label,
        }
    }

    /// `smt/base.smt2`: level 0 of the stack, once.
    fn write_base(&self, live: &LiveStack<'_>) -> std::io::Result<()> {
        let mut written = self.base_written.lock().unwrap_or_else(|e| e.into_inner());
        if *written {
            return Ok(());
        }
        let mut s = self.header.clone();
        s.push_str("; level 0 of the stack: the options and the base frame\n\n");
        s.push_str(&level_zero(live));
        std::fs::write(self.root.join("base.smt2"), s)?;
        *written = true;
        Ok(())
    }
}

/// The options of `live` (with `produce-models`, which every debug solver has on) and its
/// base frame.
fn level_zero(live: &LiveStack<'_>) -> String {
    let mut s = live.options_text();
    if !live.options.iter().any(|(key, _)| key == "produce-models")
        && !live.base().contains("produce-models")
    {
        s.push_str("(set-option :produce-models true)\n");
    }
    s.push_str(live.base());
    s
}

/// The `smt/` files of one pair. [`PairFiles::none`] writes nothing (the one-sided runs).
pub struct PairFiles<'w> {
    writer: Option<&'w SmtWriter>,
    dir: String,
    label: String,
}

impl PairFiles<'_> {
    pub fn none() -> Self {
        PairFiles {
            writer: None,
            dir: String::new(),
            label: String::new(),
        }
    }

    /// Writes the file of `query`, asked on a fresh solver loaded with `live`, then
    /// `assertions`, and answered `answer` — if the mode covers it.
    pub fn write(
        &self,
        query: &QueryKind<'_>,
        live: &LiveStack<'_>,
        assertions: &[&SmtExpr],
        answer: SmtSolverResponse,
    ) -> std::io::Result<()> {
        let Some(writer) = self.writer else {
            return Ok(());
        };
        if !writer.mode.writes_anything() {
            return Ok(());
        }
        writer.write_base(live)?;
        if !writer.mode.covers(query, answer) {
            return Ok(());
        }
        let dir = writer.root.join(&self.dir);
        std::fs::create_dir_all(&dir)?;
        let name = query.file_name();

        let mut s = writer.header.clone();
        s.push_str(&format!("; pair {}\n", self.label));
        s.push_str(&format!("; query: {}\n", query.describe()));
        s.push_str(&format!("; answer: {}\n", answer_slug(answer)));
        if writer.mode.self_contained() {
            s.push_str("; run:  cvc5 --lang smt2 <this file>\n\n");
            s.push_str(&level_zero(live));
        } else {
            let rel = &writer.rel;
            s.push_str(&format!(
                "; run:  cat {rel}/base.smt2 {rel}/{}/{name} | cvc5 --lang smt2 -\n\n",
                self.dir
            ));
        }
        s.push_str(&live.above_base());
        for assertion in assertions {
            s.push_str(&assertion.to_string());
            s.push('\n');
        }
        s.push_str("(check-sat)\n");
        std::fs::write(dir.join(name), s)
    }
}

/// Test helper: runs `cvc5 --lang smt2` on the query file `path`; returns its first output
/// line and the answer the file's header records.
#[cfg(test)]
pub(crate) fn replay(path: &Path) -> (String, String) {
    replay_after("", path)
}

/// Test helper: as [`replay`], on `prefix` followed by the file (`deltas` mode: `prefix` is
/// `base.smt2`), the `cat … | cvc5 --lang smt2 -` recipe.
#[cfg(test)]
pub(crate) fn replay_after(prefix: &str, path: &Path) -> (String, String) {
    use std::io::Write as _;
    let text = std::fs::read_to_string(path).unwrap();
    let recorded = text
        .lines()
        .find_map(|line| line.strip_prefix("; answer: "))
        .unwrap_or_else(|| panic!("no answer in {}", path.display()))
        .to_string();
    let mut child = std::process::Command::new("cvc5")
        .args(["--lang", "smt2", "-"])
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("cvc5 on PATH");
    let mut stdin = child.stdin.take().unwrap();
    stdin.write_all(prefix.as_bytes()).unwrap();
    stdin.write_all(text.as_bytes()).unwrap();
    drop(stdin);
    let output = child.wait_with_output().unwrap();
    let stdout = String::from_utf8_lossy(&output.stdout);
    let got = stdout.lines().next().unwrap_or("").trim().to_string();
    (got, recorded)
}

/// Test helper: every query file below `smt` (all but `base.smt2`), sorted.
#[cfg(test)]
pub(crate) fn query_files(smt: &Path) -> Vec<PathBuf> {
    fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
        for entry in std::fs::read_dir(dir).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                walk(&path, out);
            } else if path.file_name().is_some_and(|n| n != "base.smt2") {
                out.push(path);
            }
        }
    }
    let mut out = Vec::new();
    if smt.is_dir() {
        walk(smt, &mut out);
    }
    out.sort();
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn live<'a>(options: &'a [(String, String)], frames: &'a [String]) -> LiveStack<'a> {
        LiveStack { options, frames }
    }

    fn atom(text: &str) -> SmtExpr {
        SmtExpr::Atom(text.to_string())
    }

    fn files(dir: &Path, mode: SmtOut) -> SmtWriter {
        SmtWriter::new(dir, Layout::Plain, mode, "; run header\n".into()).unwrap()
    }

    #[test]
    fn a_query_file_is_the_fresh_text_and_one_check_sat() {
        let tmp = tempfile::tempdir().unwrap();
        let writer = files(tmp.path(), SmtOut::All);
        let options = [("tlimit-per".to_string(), "5000".to_string())];
        let frames = [
            "(set-logic ALL)\n(declare-const x Int)\n".to_string(),
            "(assert (> x 1))\n".to_string(),
        ];
        let goal = atom("(assert (not (> x 0)))");
        writer
            .pair("J6".into(), "J6".into())
            .write(
                &QueryKind::Goal { claim: "c!1!" },
                &live(&options, &frames),
                &[&goal],
                SmtSolverResponse::Unsat,
            )
            .unwrap();
        let text = std::fs::read_to_string(tmp.path().join("smt/J6/c!1!.smt2")).unwrap();
        assert_eq!(text.matches("(check-sat)").count(), 1, "{text}");
        assert!(!text.contains("incremental"), "{text}");
        assert!(!text.contains("(push"), "{text}");
        assert!(text.contains("; answer: unsat"), "{text}");
        assert!(
            text.contains("; run:  cvc5 --lang smt2 <this file>"),
            "{text}"
        );
        assert!(
            text.contains(
                "(set-option :tlimit-per 5000)\n(set-option :produce-models true)\n(set-logic ALL)"
            ),
            "{text}"
        );
        assert!(
            text.ends_with("(assert (> x 1))\n(assert (not (> x 0)))\n(check-sat)\n"),
            "{text}"
        );
        let base = std::fs::read_to_string(tmp.path().join("smt/base.smt2")).unwrap();
        assert!(
            base.contains("(declare-const x Int)") && !base.contains("(> x 1)"),
            "{base}"
        );
        // the cvc5 binary, on the file alone
        let (got, recorded) = replay(&tmp.path().join("smt/J6/c!1!.smt2"));
        assert_eq!((got.as_str(), recorded.as_str()), ("unsat", "unsat"));
    }

    #[test]
    fn failures_covers_only_failing_goals_and_parts() {
        use QueryKind::*;
        let failing = SmtSolverResponse::Unknown;
        let mode = SmtOut::Failures;
        assert!(mode.covers(&Goal { claim: "c" }, failing));
        assert!(mode.covers(&Goal { claim: "c" }, SmtSolverResponse::Sat));
        assert!(!mode.covers(&Goal { claim: "c" }, SmtSolverResponse::Unsat));
        assert!(mode.covers(
            &Part {
                claim: "c",
                index: 1,
                name: "p"
            },
            SmtSolverResponse::Unsat
        ));
        assert!(!mode.covers(&Vacuity, failing));
        assert!(!mode.covers(&Dependencies { claim: "c" }, failing));
        assert!(!SmtOut::None.covers(&Goal { claim: "c" }, failing));
        assert!(SmtOut::All.covers(&Vacuity, SmtSolverResponse::Sat));
    }

    #[test]
    fn deltas_leave_level_zero_to_base() {
        let tmp = tempfile::tempdir().unwrap();
        let writer = files(tmp.path(), SmtOut::Deltas);
        let frames = [
            "(set-logic ALL)\n(declare-const x Int)\n".to_string(),
            "(assert (> x 1))\n".to_string(),
        ];
        writer
            .pair("3/7".into(), "#3.7".into())
            .write(
                &QueryKind::Vacuity,
                &live(&[], &frames),
                &[],
                SmtSolverResponse::Sat,
            )
            .unwrap();
        let text = std::fs::read_to_string(tmp.path().join("smt/3/7/vacuity.smt2")).unwrap();
        assert!(!text.contains("declare-const"), "{text}");
        assert!(
            text.contains("; run:  cat smt/base.smt2 smt/3/7/vacuity.smt2 | cvc5 --lang smt2 -"),
            "{text}"
        );
        assert!(text.ends_with("(assert (> x 1))\n(check-sat)\n"), "{text}");
        let base = std::fs::read_to_string(tmp.path().join("smt/base.smt2")).unwrap();
        let (got, recorded) = replay_after(&base, &tmp.path().join("smt/3/7/vacuity.smt2"));
        assert_eq!((got.as_str(), recorded.as_str()), ("sat", "sat"));
        assert_eq!(query_files(&tmp.path().join("smt")).len(), 1);
    }

    #[test]
    fn none_writes_no_tree() {
        let tmp = tempfile::tempdir().unwrap();
        let writer = files(tmp.path(), SmtOut::None);
        writer
            .pair("J1".into(), "J1".into())
            .write(
                &QueryKind::Vacuity,
                &live(&[], &[String::new()]),
                &[],
                SmtSolverResponse::Sat,
            )
            .unwrap();
        assert!(!tmp.path().join("smt").exists());
    }
}
