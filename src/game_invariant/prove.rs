// SPDX-License-Identifier: MIT OR Apache-2.0

use crate::{
    invariant_claim::select,
    project::Project,
    transforms::{theorem_transforms::EquivalenceTransform, TheoremTransform},
    ui::{indicatif::IndicatifTheoremUI, TheoremUI},
    util::smtsolver::SmtSolverBackend,
    writers::smt::contexts::EquivalenceContext,
};

use super::error::{Error, Result};
use super::free::{claims, composition_theorem};
use super::lookup::{check_export, composition_of};
use super::subgame::{checks, Check};
use super::verify::{assumed_packages, assumption_line, GameInvariantSmtDriver, UI_SECTION_NAME};

/// What `domino prove --game` selects.
pub struct GameRequest<'r> {
    /// The composition (as in `games/C.comp.ssp`), not a game instance.
    pub composition: &'r str,
    /// `--oracle`: only the claim group of this export.
    pub oracle: Option<&'r str>,
    /// `--invariant-start`: only the start group.
    pub invariant_start: bool,
    /// `--claim`: a wildcard on the declared names of the game invariants to prove.
    pub claim: Option<&'r str>,
    pub transcript: bool,
    pub parallel: usize,
}

/// `domino prove --game C`: proves each game invariant of composition `C`, for every value of
/// its parameters, with no theorem, on the exports of `C`; and each subgame invariant on the
/// entry points of its subgame ([`super::subgame`]). The UI has one section with one row for
/// each check: `C`, then `C subgame <name>`. With `--oracle`, only the checks that walk it. When an
/// instance of `C` has a package invariant, one line names the package invariants that the
/// check assumes.
///
/// Errors: [`Error::UnknownComposition`] (the help lists the compositions),
/// [`Error::NoGameInvariant`], [`Error::NoInvariantMatches`] (before any solver work), [`Error::UnknownOracle`] (the help lists the exports of `C`),
/// and [`Error::Parallel`] when a claim is not proved.
pub fn prove_game<P: Project + Sync>(
    project: &P,
    backend: &(impl SmtSolverBackend + Sync),
    req: &GameRequest<'_>,
) -> Result<()> {
    let composition = req.composition;
    let comp = composition_of(project, composition)?;

    let (theorem, eq) = composition_theorem(comp);
    let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(&theorem)?;
    let mut eqctx = EquivalenceContext::new(&eq, &theorem_eq, &auxs_eq);
    eqctx.load_invariants(project).map_err(Box::new)?;
    let all = claims(&eqctx);
    if all.is_empty() {
        return Err(Error::NoGameInvariant {
            composition: composition.to_string(),
        });
    }
    let selected = select(all, req.claim, composition)?;
    let mut checks = checks(&eqctx, comp, selected);
    if let Some(oracle) = req.oracle {
        checks.retain(|check| check_export(&check.comp, oracle).is_ok());
        if checks.is_empty() {
            check_export(comp, oracle)?;
        }
    }

    let mut ui = IndicatifTheoremUI::new(1);
    if let Some(line) = assumption_line(&assumed_packages(comp)) {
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

/// The UI row of `check`: the composition, then the subgame invariant.
fn row_name(check: &Check) -> String {
    match &check.subgame {
        None => check.comp.name.clone(),
        Some(invariant) => format!("{} subgame {invariant}", check.comp.name),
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
