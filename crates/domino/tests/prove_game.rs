// SPDX-License-Identifier: MIT OR Apache-2.0

//! Symbolic-execution story 30: `domino prove --game C` proves the game invariants of a
//! composition on their own. Each test runs cvc5 on a small fixture.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(dir: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(dir)
}

fn prove(dir: &str, extra: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_domino"))
        .args(["prove", "--project"])
        .arg(fixture(dir))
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

const SE25: &str = "testdata/debug/se25";
const SAME_NAME: &str = "testdata/prove-game/same-name";

#[test]
fn the_oracle_group_of_se25_fails_and_the_run_exits_non_zero() {
    let out = prove(SE25, &["--game", "S"]);
    let text = text(&out);
    assert!(!out.status.success(), "{text}");
    assert!(
        text.contains("game-invariant!main!S!") && text.contains("for O"),
        "{text}"
    );
}

#[test]
fn the_start_group_of_se25_verifies() {
    let out = prove(SE25, &["--game", "S", "--invariant-start"]);
    assert!(out.status.success(), "{}", text(&out));
}

#[test]
fn oracle_selects_only_its_group() {
    // only the group of `O` runs, and it fails
    let out = prove(SE25, &["--game", "S", "--oracle", "O"]);
    let text = text(&out);
    assert!(!out.status.success(), "{text}");
    assert!(!text.contains("invariant-start ("), "{text}");
}

#[test]
fn the_free_parameters_are_read_by_the_game_invariant() {
    let out = prove("test-projects/test-game-invariant-params", &["--game", "C"]);
    assert!(out.status.success(), "{}", text(&out));
}

/// Story SE 39: compositions and a package with a free type parameter (ADR 0026).
const TYPE_PARAMS: &str = "testdata/type-params";

#[test]
fn a_game_invariant_over_a_free_type_parameter_verifies() {
    let out = prove(TYPE_PARAMS, &["--game", "C"]);
    assert!(out.status.success(), "{}", text(&out));
}

#[test]
fn a_wrong_game_invariant_over_a_free_type_parameter_has_a_model() {
    let out = prove(TYPE_PARAMS, &["--game", "Wrong"]);
    let text = text(&out);
    assert!(!out.status.success(), "{text}");
    assert!(
        text.contains("game-invariant!empty!Wrong!") && text.contains("solver said sat"),
        "{text}"
    );
}

#[test]
fn a_package_invariant_over_a_free_type_parameter_verifies_with_open_calls() {
    let out = prove(TYPE_PARAMS, &["--package", "P"]);
    assert!(out.status.success(), "{}", text(&out));
}

#[test]
fn the_report_names_the_assumed_package_invariants() {
    let out = prove(SE25, &["--game", "S", "--invariant-start"]);
    assert!(
        text(&out).contains(
            "assumes the package invariants of P and the game and subgame invariants of S on \
             the old state; check the package invariants with domino prove --game S --package \
             <instance>"
        ),
        "{}",
        text(&out)
    );
}

/// Story SE 45: `Bare` has no game invariant, but its instance `x` has package invariants, so
/// plain `--game Bare` checks them. A composition with no invariant at all gives the hint.
#[test]
fn a_composition_with_no_invariant_gives_the_hint() {
    let bare = text(&prove(SAME_NAME, &["--game", "Bare"]));
    assert!(!bare.contains("has no invariant"), "{bare}");
    let out = prove("testdata/game-package-clash", &["--game", "Empty"]);
    let text = words(&out);
    assert!(!out.status.success());
    assert!(
        text.contains("composition `Empty` has no invariant to check here")
            && text.contains("package of one of its instances"),
        "{text}"
    );
}

#[test]
fn an_unknown_composition_lists_the_compositions() {
    let out = prove(SAME_NAME, &["--game", "Nope"]);
    let text = text(&out);
    assert!(!out.status.success());
    assert!(text.contains("Bare, X"), "{text}");
}

#[test]
fn an_unknown_oracle_lists_the_exports() {
    let out = prove(SE25, &["--game", "S", "--oracle", "Nope"]);
    let text = text(&out);
    assert!(!out.status.success());
    assert!(text.contains("exports of S: O"), "{text}");
}

#[test]
fn clap_refuses_game_with_the_other_targets() {
    for extra in [
        &["--theorem", "T"][..],
        &["--gamehop", "0"],
        &["--injective-randmap"],
    ] {
        let mut args = vec!["--game", "S"];
        args.extend_from_slice(extra);
        let out = prove(SE25, &args);
        let text = text(&out);
        assert!(!out.status.success(), "{extra:?}: {text}");
        assert!(text.contains("cannot be used with"), "{extra:?}: {text}");
        if extra[0].starts_with("--theorem") {
            assert!(text.contains("ADR"), "{extra:?}: {text}");
            assert!(
                text.contains("--game cannot be used with --theorem or --gamehop"),
                "{extra:?}: {text}"
            );
        }
    }
}

#[test]
fn package_and_game_select_by_kind_when_the_names_are_the_same() {
    let pkg = prove(SAME_NAME, &["--package", "X"]);
    assert!(pkg.status.success(), "{}", text(&pkg));
    let game = prove(SAME_NAME, &["--game", "X"]);
    assert!(game.status.success(), "{}", text(&game));
    // the error of an unknown oracle names the kind that the flag selects
    let pkg = prove(SAME_NAME, &["--package", "X", "--oracle", "Nope"]);
    assert!(text(&pkg).contains("package X"), "{}", text(&pkg));
    let game = prove(SAME_NAME, &["--game", "X", "--oracle", "Nope"]);
    assert!(text(&game).contains("composition X"), "{}", text(&game));
}

/// Story EC 95: `domino gamehops` prints each theorem's game hops with their index.
#[test]
fn gamehops_lists_the_game_hops_of_each_theorem() {
    let out = Command::new(env!("CARGO_BIN_EXE_domino"))
        .args(["gamehops", "--project"])
        .arg(fixture(SE25))
        .output()
        .unwrap();
    let text = text(&out);
    assert!(out.status.success(), "{text}");
    assert!(text.starts_with("T:\n0: Equivalence "), "{text}");
}

/// Story SE 41 (ADR 0029): `--game C --package inst` proves the package invariants of an
/// instance in `C`, with its imports inlined. In `testdata/game-package`, `nonneg` of `Pos`
/// needs that the import `Get` returns 1: it fails for the template, with open calls, and
/// holds in `G`.
const GAME_PACKAGE: &str = "testdata/game-package";
const NONNEG: &str = "package-invariant!nonneg!G-p!";

#[test]
fn an_invariant_that_needs_the_import_fails_for_the_template_and_holds_in_the_game() {
    let template = prove(GAME_PACKAGE, &["--package", "Pos", "--claim", "nonneg"]);
    assert!(!template.status.success(), "{}", text(&template));
    let instance = prove(GAME_PACKAGE, &["--game", "G", "--package", "p"]);
    let text = text(&instance);
    assert!(instance.status.success(), "{text}");
    assert!(
        text.contains("the induction is complete only when"),
        "{text}"
    );
}

#[test]
fn a_full_claim_name_alone_proves_the_invariant_in_its_composition() {
    for args in [
        &["--claim", NONNEG][..],
        &["--game", "G", "--package", "p", "--claim", NONNEG],
        &["--game", "G", "--package", "p", "--claim", "nonneg"],
    ] {
        let out = prove(GAME_PACKAGE, args);
        assert!(out.status.success(), "{args:?}: {}", text(&out));
    }
}

#[test]
fn a_full_claim_name_with_a_template_says_to_add_game() {
    let out = prove(GAME_PACKAGE, &["--package", "Pos", "--claim", NONNEG]);
    let text = words(&out);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("Add `--game G` --package p"), "{text}");
}

/// The text of `out` with each run of white space (and the line frame of miette) made one
/// space, so that a test does not depend on where miette breaks a line.
fn words(out: &Output) -> String {
    text(out)
        .split_whitespace()
        .filter(|w| *w != "│")
        .collect::<Vec<_>>()
        .join(" ")
}

#[test]
fn a_wrong_instance_and_a_wrong_claim_list_the_names() {
    let out = prove(GAME_PACKAGE, &["--game", "G", "--package", "Pos"]);
    assert!(words(&out).contains("p (Pos), o (One)"), "{}", text(&out));
    let out = prove(
        GAME_PACKAGE,
        &["--game", "G", "--package", "p", "--claim", "nope"],
    );
    assert!(words(&out).contains("are: nonneg, small"), "{}", text(&out));
}

/// Story SE 45 (ADR 0029 point 6): plain `--game G` proves the package invariants of each
/// instance too, and it is no narrowed run.
#[test]
fn plain_game_proves_every_invariant_and_writes_no_narrowed_run_line() {
    let out = prove(GAME_PACKAGE, &["--game", "G"]);
    let text = text(&out);
    assert!(out.status.success(), "{text}");
    assert!(
        !text.contains("the induction is complete only when"),
        "{text}"
    );
}

#[test]
fn plain_game_finds_a_package_invariant_by_its_full_and_short_name() {
    for claim in [NONNEG, "nonneg"] {
        let out = prove(GAME_PACKAGE, &["--game", "G", "--claim", claim]);
        let text = text(&out);
        assert!(out.status.success(), "{claim}: {text}");
        assert!(
            text.contains("the induction is complete only when"),
            "{text}"
        );
    }
}

/// In `testdata/game-package-clash`, `nonneg` is a game invariant and a package invariant of
/// `p`: the prove wildcard selects both.
#[test]
fn a_short_name_of_two_kinds_proves_both() {
    let out = prove(
        "testdata/game-package-clash",
        &["--game", "G", "--claim", "nonneg"],
    );
    assert!(out.status.success(), "{}", text(&out));
}
