// SPDX-License-Identifier: MIT OR Apache-2.0

//! Symbolic-execution story 46 (ADR 0031): a game hop assumes the invariants, and a theorem run
//! checks them first. In `testdata/check-invariants` the game invariant `zero` of `C` is false,
//! but the hop `C_1 == D_1` that assumes it verifies. Each test runs cvc5 on this small fixture.

use std::path::Path;
use std::process::{Command, Output};

const LINE: &str = "assumes 1 invariants, not checked in this run";

/// A copy of the fixture: `debug` writes below the project.
fn fixture() -> tempfile::TempDir {
    let from = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../testdata/check-invariants");
    let dir = tempfile::tempdir().unwrap();
    copy_dir(&from, dir.path());
    dir
}

fn copy_dir(from: &Path, to: &Path) {
    std::fs::create_dir_all(to).unwrap();
    for entry in std::fs::read_dir(from).unwrap() {
        let path = entry.unwrap().path();
        let target = to.join(path.file_name().unwrap());
        if path.is_dir() {
            copy_dir(&path, &target);
        } else {
            std::fs::copy(&path, &target).unwrap();
        }
    }
}

fn domino(command: &str, project: &Path, extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_domino"))
        .args([command, "--project"])
        .arg(project)
        .args(extra)
        .output()
        .unwrap()
}

fn text(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

#[test]
fn a_theorem_run_fails_at_the_composition_check() {
    let dir = fixture();
    let out = domino("prove", dir.path(), &[]);
    let text = text(&out);
    assert!(!out.status.success(), "{text}");
    assert!(
        text.contains("game-invariant!zero!C!") && text.contains("composition C"),
        "{text}"
    );
    assert!(!text.contains(LINE), "{text}");
}

#[test]
fn one_gamehop_assumes_the_invariants_and_says_so() {
    let dir = fixture();
    let out = domino(
        "prove",
        dir.path(),
        &["--theorem", "Proof", "--gamehop", "0"],
    );
    let text = text(&out);
    assert!(out.status.success(), "{text}");
    assert!(
        text.contains(&format!(
            "{LINE}; domino prove --game C (C in: C) or --gamehop N --check-invariants checks them"
        )),
        "{text}"
    );
}

#[test]
fn check_invariants_checks_the_compositions_of_the_hop_first() {
    let dir = fixture();
    let out = domino(
        "prove",
        dir.path(),
        &["--theorem", "Proof", "--gamehop", "0", "--check-invariants"],
    );
    let text = text(&out);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("game-invariant!zero!C!"), "{text}");
}

#[test]
fn check_invariants_without_gamehop_is_refused() {
    let dir = fixture();
    let out = domino(
        "prove",
        dir.path(),
        &["--theorem", "Proof", "--check-invariants"],
    );
    assert!(!out.status.success());
    assert!(text(&out).contains("--gamehop"), "{}", text(&out));
}

#[cfg(feature = "cvc5-lib")]
#[test]
fn debug_of_a_gamehop_has_no_invariant_claim_and_writes_the_line() {
    let dir = fixture();
    let out = domino(
        "debug",
        dir.path(),
        &[
            "--progress",
            "none",
            "--theorem",
            "Proof",
            "--gamehop",
            "0",
            "--oracle",
            "Inc",
        ],
    );
    let text = text(&out);
    assert!(out.status.success(), "{text}");
    // equal-aborts, same-output and invariant; no claim for the game invariant `zero`
    assert!(text.contains("all 3 claims of the oracle"), "{text}");
    let run = dir
        .path()
        .join("_build/debug/Proof/C_1-D_1/Inc/!all-claims!");
    let summary = std::fs::read_to_string(run.join("sequential_summary.txt")).unwrap();
    assert!(summary.contains(LINE), "{summary}");
}
