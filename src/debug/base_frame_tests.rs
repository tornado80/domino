// SPDX-License-Identifier: MIT OR Apache-2.0

//! Symbolic-execution story 34: the debug base frames have no oracle bodies.
//!
//! When the walk binds the return of `oracle` (`Some(oracle)`), the base frame of every debug
//! builder leaves out each `<oracle-…>` define-fun and the return assertions (with their
//! helpers) of the other oracles. With `None` (`prove`, `prove --game`, `prove --package`) the
//! SMT stays byte-identical, pinned by goldens in `testdata/story34`.

use crate::debug::driver::shared_base_frame;
use crate::game_invariant::{base_frame as side_base_frame, composition_theorem, oracle_frame};
use crate::gamehops::GameHop;
use crate::package_invariant::PackageInvariantContext;
use crate::project::{DirectoryFiles, DirectoryProject, Project as _};
use crate::transforms::{theorem_transforms::EquivalenceTransform, TheoremTransform};
use crate::writers::smt::contexts::EquivalenceContext;
use crate::writers::smt::exprs::SmtExpr;

const KEM_DEM: &str = "example-projects/kem-dem/kem-dem-cca-ssp";
const KEM_DEM_THEOREM: &str = "kem_dem_cca_ssp";
const KEM_DEM_ORACLE: &str = "PKENC";
const KEM_DEM_OTHER_ORACLE: &str = "PKGEN";
const KEM_GAME: &str = "Game_CCA_KEM";
const PKG_PROJECT: &str = "test-projects/test-package-invariant-imports";

fn load(root: &str) -> DirectoryProject<'static> {
    let files = Box::leak(Box::new(
        DirectoryFiles::load(std::path::Path::new(root)).unwrap(),
    ));
    DirectoryProject::load(std::path::PathBuf::from(root), files).unwrap()
}

fn render(exprs: &[SmtExpr]) -> String {
    exprs.iter().map(|e| format!("{e}\n")).collect::<String>()
}

/// Each top-level command on one line, whitespace collapsed.
fn flat_lines(exprs: &[SmtExpr]) -> Vec<String> {
    exprs
        .iter()
        .map(|e| {
            e.to_string()
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
        })
        .collect()
}

fn with_kem_dem_eqctx(f: impl FnOnce(&EquivalenceContext<'_>)) {
    let project = load(KEM_DEM);
    let theorem = project.get_theorem(KEM_DEM_THEOREM).unwrap();
    let (theorem, auxs) = EquivalenceTransform.transform_theorem(theorem).unwrap();
    let eq = theorem
        .game_hops
        .iter()
        .find_map(|hop| match hop {
            GameHop::Equivalence(eq) => Some(eq),
            _ => None,
        })
        .expect("a game hop is an equivalence");
    let mut eqctx = EquivalenceContext::new(eq, &theorem, &auxs);
    eqctx.load_invariants(&project).unwrap();
    f(&eqctx);
}

fn with_side_eqctx(f: impl FnOnce(&EquivalenceContext<'_>)) {
    let project = load(KEM_DEM);
    let comp = project.get_game(KEM_GAME).unwrap();
    let (theorem, eq) = composition_theorem(comp);
    let (theorem, auxs) = EquivalenceTransform.transform_theorem(&theorem).unwrap();
    let eqctx = EquivalenceContext::new(&eq, &theorem, &auxs);
    f(&eqctx);
}

fn side_oracles(eqctx: &EquivalenceContext<'_>) -> (String, String) {
    let game = eqctx.theorem().find_game_instance(KEM_GAME).unwrap().game();
    assert!(game.exports.len() >= 2, "the fixture needs two oracles");
    (
        game.exports[0].name().to_string(),
        game.exports[1].name().to_string(),
    )
}

/// No oracle body and no return assertion of `other`.
fn assert_no_bodies(lines: &[String], other: &str) {
    for line in lines {
        assert!(
            !line.starts_with("(define-fun <oracle-"),
            "an oracle body is in the base frame: {}",
            &line[..line.len().min(120)]
        );
        assert!(
            !(line.starts_with("(assert (= <return-") && line.contains(&format!("-{other}> "))),
            "the return of {other} is asserted in the base frame: {line}"
        );
        assert!(
            !line.contains(&format!("-new-{other}>>")),
            "the new state of {other} is in the base frame: {line}"
        );
    }
}

fn has_oracle_body(lines: &[String]) -> bool {
    lines.iter().any(|l| l.starts_with("(define-fun <oracle-"))
}

fn check_golden(name: &str, actual: &str) {
    let path = std::path::Path::new("testdata/story34").join(name);
    match std::fs::read_to_string(&path) {
        Ok(expected) => assert!(actual == expected, "golden mismatch for {name}"),
        Err(_) => {
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(&path, actual).unwrap();
            panic!("wrote new golden {}; re-run the test", path.display());
        }
    }
}

// ---------------------------------------------------------------------------
// `debug`, `debug --lockstep`: `shared_base_frame`
// ---------------------------------------------------------------------------

#[test]
fn the_lockstep_base_frame_has_no_oracle_bodies() {
    with_kem_dem_eqctx(|eqctx| {
        let lines = flat_lines(&shared_base_frame(eqctx, KEM_DEM_ORACLE));
        assert_no_bodies(&lines, KEM_DEM_OTHER_ORACLE);
    });
}

#[test]
fn the_lockstep_base_frame_keeps_the_game_level_definitions() {
    with_kem_dem_eqctx(|eqctx| {
        let text = flat_lines(&shared_base_frame(eqctx, KEM_DEM_ORACLE)).join("\n");
        for needle in [
            "(define-fun invariant",
            "(declare-const <randomness-mapping> Bool)",
            "<<game-consts-",
            "(declare-const <<theorem-consts>>",
        ] {
            assert!(
                text.contains(needle),
                "{needle} is missing in the base frame"
            );
        }
        // the walked oracle's return and its helpers stay: the walk binds the return
        assert!(text.contains(&format!("-{KEM_DEM_ORACLE}>")));
    });
}

/// `prove` (`emit_game_definitions(None)` + `emit_constant_declarations(None)`) is unchanged.
#[test]
fn the_prove_frame_is_byte_identical() {
    with_kem_dem_eqctx(|eqctx| {
        let mut smt = eqctx.emit_game_definitions(None);
        smt.extend(eqctx.emit_constant_declarations(None));
        assert!(has_oracle_body(&flat_lines(&smt)));
        check_golden("prove_frame.smt2", &render(&smt));
    });
}

// ---------------------------------------------------------------------------
// `debug --game`, `easycrypt debug --game`: `free.rs`
// ---------------------------------------------------------------------------

#[test]
fn the_side_base_frame_has_no_oracle_bodies() {
    with_side_eqctx(|eqctx| {
        let (oracle, other) = side_oracles(eqctx);
        let lines = flat_lines(&side_base_frame(eqctx, &oracle));
        assert_no_bodies(&lines, &other);
    });
}

/// `prove --game` keeps the bodies, byte-identical.
#[test]
fn the_prove_game_oracle_frame_is_byte_identical() {
    with_side_eqctx(|eqctx| {
        let (oracle, _) = side_oracles(eqctx);
        let frame = oracle_frame(eqctx, &oracle);
        assert!(has_oracle_body(&flat_lines(&frame)));
        check_golden("prove_game_oracle_frame.smt2", &render(&frame));
    });
}

// ---------------------------------------------------------------------------
// `debug --package`, `easycrypt debug --package`: `emit_tree_base_frame`
// ---------------------------------------------------------------------------

#[test]
fn the_package_tree_base_frame_has_no_oracle_bodies() {
    let project = load(PKG_PROJECT);
    let ctx = PackageInvariantContext::new(project.get_package("Ctr").unwrap(), &project).unwrap();
    let lines = flat_lines(&ctx.emit_tree_base_frame("Step"));
    assert_no_bodies(&lines, "Peek");
    assert_no_bodies(&lines, "Get");
}

/// `prove --package` is unchanged.
#[test]
fn the_prove_package_frame_is_byte_identical() {
    let project = load(PKG_PROJECT);
    let ctx = PackageInvariantContext::new(project.get_package("Ctr").unwrap(), &project).unwrap();
    let mut smt = ctx.emit_call_records();
    smt.extend(ctx.emit_game_definitions(None));
    smt.extend(ctx.emit_constant_declarations(None));
    assert!(has_oracle_body(&flat_lines(&smt)));
    check_golden("prove_package_frame.smt2", &render(&smt));
}

// ---------------------------------------------------------------------------
// A missing body fails loudly
// ---------------------------------------------------------------------------

/// A lemma that names an oracle body is an undeclared-symbol error on the debug base frame,
/// not a verdict.
#[cfg(feature = "cvc5-lib")]
#[test]
fn a_lemma_naming_an_oracle_body_is_an_error_in_debug() {
    use crate::util::smtsolver::{cvc5lib::Cvc5LibBackend, SmtSolver, SmtSolverBackend};

    with_kem_dem_eqctx(|eqctx| {
        // the name `prove` gives to a body of the walked oracle
        // `prove`'s return assertion of another oracle: it calls that oracle's body
        let tie = flat_lines(&eqctx.emit_constant_declarations(None))
            .into_iter()
            .find(|l| {
                l.starts_with("(assert (= <return-")
                    && l.contains(&format!("-{KEM_DEM_OTHER_ORACLE}> (<oracle-"))
            })
            .expect("prove asserts the return of the other oracle");

        let mut solver = Cvc5LibBackend::new(false, None).new_smtsolver().unwrap();
        for e in shared_base_frame(eqctx, KEM_DEM_ORACLE) {
            solver.write_smt(e).unwrap();
        }
        assert!(
            solver.write_smt(SmtExpr::Atom(tie.clone())).is_err(),
            "the body in {tie} must be undeclared in the debug base frame"
        );
    });
}
