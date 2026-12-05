// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::{
    invariant_claim::ClaimMatch,
    project::Project,
    transforms::{theorem_transforms::EquivalenceTransform, TheoremTransform},
    ui::{indicatif::IndicatifTheoremUI, TheoremUI},
    util::smtsolver::SmtSolverBackend,
    writers::smt::contexts::EquivalenceContext,
};

use super::error::{Error, Result};
use super::free::composition_theorem;
use super::lookup::{check_export, composition_of};
use super::scope::{every_claim, induction_note, scope_checks, GameScope};
use super::subgame::{Check, CheckKind};
use super::verify::{assumed_packages, assumption_line, GameInvariantSmtDriver, UI_SECTION_NAME};

/// What `domino prove --game` selects.
pub struct GameRequest<'r> {
    /// The composition (as in `games/C.comp.ssp`), not a game instance, and with `--package`
    /// an instance of it.
    pub scope: &'r GameScope,
    /// `--oracle`: only the claim group of this export.
    pub oracle: Option<&'r str>,
    /// `--invariant-start`: only the start group.
    pub invariant_start: bool,
    /// `--claim`: a wildcard on the short and the full names of the invariants in scope.
    pub claim: Option<&'r str>,
    pub transcript: bool,
    pub parallel: usize,
}

/// `domino prove --game C`: proves each game invariant of composition `C`, for every value of
/// its parameters, with no theorem, on the exports of `C`; and each subgame invariant on the
/// entry points of its subgame ([`super::subgame`]). With an instance in the scope
/// (`--game C --package inst`), it proves the package invariants of `inst` on the entry points
/// of its one-package subgame. The UI has one section with one row for each check: `C`, then
/// `C subgame <name>`, or `C package <inst>`. With `--oracle`, only the checks that walk it.
/// When an instance of `C` has a package invariant, one line names the invariants that the
/// check assumes; with an instance or `--claim`, one line says that the induction is complete
/// only when every invariant of `C` is checked.
///
/// Errors: [`Error::UnknownComposition`] (the help lists the compositions), the errors of
/// [`scope_checks`] (before any solver work), [`Error::UnknownOracle`] (the help lists the
/// exports of `C`), and [`Error::Parallel`] when a claim is not proved.
pub fn prove_game<P: Project + Sync>(
    project: &P,
    backend: &(impl SmtSolverBackend + Sync),
    req: &GameRequest<'_>,
) -> Result<()> {
    let composition = req.scope.composition.as_str();
    let comp = composition_of(project, composition)?;

    let (theorem, eq) = composition_theorem(comp);
    let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(&theorem)?;
    let mut eqctx = EquivalenceContext::new(&eq, &theorem_eq, &auxs_eq);
    eqctx.load_invariants(project).map_err(Box::new)?;
    let mut checks = scope_checks(&eqctx, comp, req.scope, req.claim, ClaimMatch::Wildcard)?.checks;
    if let Some(oracle) = req.oracle {
        checks.retain(|check| check_export(&check.comp, oracle).is_ok());
        if checks.is_empty() {
            check_export(comp, oracle)?;
        }
    }

    let mut ui = IndicatifTheoremUI::new(1);
    let notes = [
        assumption_line(composition, &assumed_packages(comp)),
        induction_note(req.scope, req.claim),
    ];
    for line in notes.into_iter().flatten() {
        println!("{line}");
    }
    ui.start_theorem(UI_SECTION_NAME, checks.len().try_into().unwrap());
    let mut failed_claims = Vec::new();
    for check in &checks {
        let row = row_name(check);
        ui.start_proofstep(UI_SECTION_NAME, &row);
        match verify_check(project, backend, req, check, &mut ui, &row) {
            Err(Error::Parallel {
                failed_claims: failed,
                ..
            }) => failed_claims.extend(failed),
            other => other?,
        }
        ui.finish_proofstep(UI_SECTION_NAME, &row);
    }
    ui.finish_theorem(UI_SECTION_NAME);
    if failed_claims.is_empty() {
        Ok(())
    } else {
        Err(Error::Parallel {
            composition: composition.to_string(),
            failed_claims,
        })
    }
}

/// The number of invariants that plain `--game C` checks for composition `composition`: its
/// game, subgame and package invariants. `0` when `C` declares no invariant and no package of
/// it does (then no invariant file is read).
///
/// Errors: [`Error::UnknownComposition`] and the load errors of the invariant files.
pub fn invariant_count<P: Project>(project: &P, composition: &str) -> Result<usize> {
    let comp = composition_of(project, composition)?;
    if comp.invariants.is_empty() && comp.pkgs.iter().all(|i| i.pkg.invariants.is_empty()) {
        return Ok(0);
    }
    let (theorem, eq) = composition_theorem(comp);
    let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(&theorem)?;
    let mut eqctx = EquivalenceContext::new(&eq, &theorem_eq, &auxs_eq);
    eqctx.load_invariants(project).map_err(Box::new)?;
    Ok(every_claim(&eqctx, comp).len())
}

/// The compositions of `compositions` that have an invariant, in their order, and the sum of
/// their [`invariant_count`]s.
///
/// Errors: as [`invariant_count`].
pub fn compositions_with_invariants<P: Project>(
    project: &P,
    compositions: &[String],
) -> Result<(Vec<String>, usize)> {
    let mut with_invariants = Vec::new();
    let mut count = 0;
    for composition in compositions {
        let n = invariant_count(project, composition)?;
        if n > 0 {
            with_invariants.push(composition.clone());
            count += n;
        }
    }
    Ok((with_invariants, count))
}

/// The report line of a run that assumes `count` invariants of `compositions` and does not
/// check them (ADR 0031 point 5); `None` when `count` is `0`.
pub fn unchecked_line(count: usize, compositions: &[String]) -> Option<String> {
    (count > 0).then(|| {
        format!(
            "assumes {count} invariants, not checked in this run; domino prove --game C (C in: \
             {}) or --gamehop N --check-invariants checks them",
            compositions.join(", ")
        )
    })
}

/// The UI row of `check`: the composition, then the subgame invariant or the instance.
fn row_name(check: &Check) -> String {
    match &check.kind {
        CheckKind::Game => check.comp.name.clone(),
        CheckKind::Subgame(invariant) => format!("{} subgame {invariant}", check.comp.name),
        CheckKind::Instance(instance) => format!("{} package {instance}", check.comp.name),
    }
}

/// Proves the claims of one check on its own free composition.
fn verify_check<P: Project + Sync>(
    project: &P,
    backend: &(impl SmtSolverBackend + Sync),
    req: &GameRequest<'_>,
    check: &Check,
    ui: &mut IndicatifTheoremUI,
    row: &str,
) -> Result<()> {
    let (theorem, eq) = composition_theorem(&check.comp);
    let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(&theorem)?;
    let mut eqctx = EquivalenceContext::new(&eq, &theorem_eq, &auxs_eq);
    eqctx.load_invariants(project).map_err(Box::new)?;
    GameInvariantSmtDriver::new(
        &eqctx,
        check,
        project,
        backend,
        req.transcript,
        req.oracle,
        req.parallel,
        req.invariant_start,
    )
    .verify(ui, row)
}
