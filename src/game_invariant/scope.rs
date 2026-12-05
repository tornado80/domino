// SPDX-License-Identifier: MIT OR Apache-2.0

//! The scope of a one-sided check and the `--claim` resolver (ADR 0029, story 41).
//! `domino prove` and `domino debug` both read this module, so the same flags select the same
//! claims on the same oracles.
//!
//! | Flags | Scope |
//! |---|---|
//! | `--package P` | [`OneSided::Template`]: template `P`, open calls |
//! | `--game C` | [`OneSided::Game`]: every invariant of `C` (game, subgame, package) |
//! | `--game C --package inst` | [`OneSided::Game`]: the package invariants of instance `inst` |
//! | `--claim <full name>` alone | [`OneSided::Game`] of the composition that has that claim |
//!
//! Each [`GameScope`] assumes every invariant of `C` on the old state (the base frame of
//! [`super::free`]) and `no-abort`.

use crate::invariant_claim::{select_scoped, ClaimMatch, ScopedClaim};
use crate::package::Composition;
use crate::project::Project;
use crate::theorem::ResolvedClaim;
use crate::transforms::{theorem_transforms::EquivalenceTransform, TheoremTransform as _};
use crate::writers::smt::contexts::EquivalenceContext;

use super::error::{Error, Result};
use super::free::{claims, composition_theorem, package_claims};
use super::subgame::{composition_checks, instance_check, Check};

/// A `--game` scope: composition `C`, and with `--package`, one package instance of `C`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GameScope {
    /// As in `games/C.comp.ssp`; not a game instance.
    pub composition: String,
    /// `--package` with `--game`: an instance name of `C`.
    pub instance: Option<String>,
}

impl GameScope {
    pub fn new(composition: &str, instance: Option<&str>) -> Self {
        Self {
            composition: composition.to_string(),
            instance: instance.map(str::to_string),
        }
    }

    /// The name of the scope in the debug directory and its index: `C`, or `C!<instance>`
    /// with an instance. A name has no `!`, so it cannot be the name of a composition.
    pub fn key(&self) -> String {
        match &self.instance {
            None => self.composition.clone(),
            Some(instance) => format!("{}!{instance}", self.composition),
        }
    }
}

/// What the one-sided flags select.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OneSided {
    /// `--package P` alone: the template `P`, with open calls.
    Template(String),
    /// A `--game` form, or a full claim name alone.
    Game(GameScope),
}

/// The one-sided scope of `--game`, `--package` and `--claim`; `None` when the flags select
/// no one-sided check (the equivalences of the theorems). Only call it with no `--theorem`.
///
/// A full claim name alone selects the composition that has it. The lookup builds the free
/// composition of each composition of the project and compares the names: it does not parse.
///
/// Errors: [`Error::FullNameNeedsGame`] for `--package P` with the full name of an invariant.
pub fn one_sided<P: Project>(
    project: &P,
    game: Option<&str>,
    package: Option<&str>,
    claim: Option<&str>,
) -> Result<Option<OneSided>> {
    let full = || claim.and_then(|name| scope_of_full_name(project, name));
    match (game, package) {
        (Some(composition), instance) => {
            Ok(Some(OneSided::Game(GameScope::new(composition, instance))))
        }
        (None, Some(package)) => match full() {
            Some(scope) => Err(Error::FullNameNeedsGame {
                claim: claim.unwrap_or_default().to_string(),
                composition: scope.composition,
                instance: scope.instance,
            }),
            None => Ok(Some(OneSided::Template(package.to_string()))),
        },
        (None, None) => Ok(full().map(OneSided::Game)),
    }
}

/// The scope of the composition whose free context has an invariant with the full claim name
/// `name`; the compositions in name order, the first that has it.
fn scope_of_full_name<P: Project>(project: &P, name: &str) -> Option<GameScope> {
    let mut names: Vec<&str> = project.games().collect();
    names.sort_unstable();
    names.into_iter().find_map(|composition| {
        let comp = project.get_game(composition)?;
        let (theorem, eq) = composition_theorem(comp);
        let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(&theorem).ok()?;
        let mut eqctx = EquivalenceContext::new(&eq, &theorem_eq, &auxs_eq);
        eqctx.load_invariants(project).ok()?;
        let (_, instance) = eqctx.left_invariant_declaration(name)?;
        Some(GameScope::new(composition, instance))
    })
}

/// The checks of a scope, for `--claim`.
#[derive(Debug)]
pub(crate) struct Scoped {
    /// Not empty.
    pub(crate) checks: Vec<Check>,
    /// With `--claim`: the short name of the first selected claim. `domino debug` names the
    /// run directory with it, so a short and a full name write into one directory.
    pub(crate) claim: Option<String>,
}

/// The checks of `scope` (`eqctx` is the free context of `comp`) for the claims that `claim`
/// selects, compared by `how` with the short and the full name of each claim. A game scope
/// gives [`composition_checks`] (game, subgames, then each instance with a package invariant);
/// an instance scope gives one [`instance_check`]. With [`ClaimMatch::Wildcard`] a pattern may
/// select claims of more than one check; with [`ClaimMatch::Exact`] (debug) it may not.
///
/// Errors: [`Error::NoInvariantInScope`] (no invariant in scope), [`Error::UnknownInstance`] (its
/// help lists the instances with their templates), [`Error::NoPackageInvariant`],
/// [`Error::NoInvariantMatches`] (its help lists the short names in scope),
/// and [`Error::AmbiguousClaim`] (exact match, claims of two checks; its help lists the full
/// names). All come before any solver work.
pub(crate) fn scope_checks(
    eqctx: &EquivalenceContext<'_>,
    comp: &Composition,
    scope: &GameScope,
    claim: Option<&str>,
    how: ClaimMatch,
) -> Result<Scoped> {
    let owner = scope.key();
    let all = match scope.instance.as_deref() {
        None => every_claim(eqctx, comp),
        Some(instance) => instance_claims(eqctx, comp, instance)?,
    };
    if all.is_empty() {
        return Err(Error::NoInvariantInScope {
            composition: comp.name.clone(),
        });
    }
    let selected = select_scoped(scoped(eqctx, all), claim, &owner, how)?;
    let short = claim.map(|_| selected[0].short.clone());
    let checks = match scope.instance.as_deref() {
        None => composition_checks(eqctx, comp, unscoped(selected)),
        Some(instance) => vec![instance_check(comp, instance, unscoped(selected))],
    };
    if let (Some(claim), ClaimMatch::Exact, true) = (claim, how, checks.len() > 1) {
        return Err(Error::AmbiguousClaim {
            composition: comp.name.clone(),
            claim: claim.to_string(),
            full_names: checks
                .iter()
                .flat_map(|c| c.claims.iter().map(|c| c.name().to_string()))
                .collect(),
        });
    }
    Ok(Scoped {
        checks,
        claim: short,
    })
}

/// The claims of plain `--game C`: the game and subgame invariants, then the package
/// invariants of each instance of `comp`, in composition order.
pub(crate) fn every_claim(
    eqctx: &EquivalenceContext<'_>,
    comp: &Composition,
) -> Vec<ResolvedClaim> {
    let mut all = claims(eqctx);
    for inst in &comp.pkgs {
        all.extend(package_claims(eqctx, &inst.name));
    }
    all
}

/// The package-invariant claims of instance `instance` of `comp`.
///
/// Errors: [`Error::UnknownInstance`], [`Error::NoPackageInvariant`].
fn instance_claims(
    eqctx: &EquivalenceContext<'_>,
    comp: &Composition,
    instance: &str,
) -> Result<Vec<ResolvedClaim>> {
    let Some(inst) = comp.pkgs.iter().find(|p| p.name == instance) else {
        return Err(Error::UnknownInstance {
            composition: comp.name.clone(),
            instance: instance.to_string(),
            known_instances: comp
                .pkgs
                .iter()
                .map(|p| format!("{} ({})", p.name, p.pkg.name))
                .collect(),
        });
    };
    let claims = package_claims(eqctx, instance);
    if claims.is_empty() {
        return Err(Error::NoPackageInvariant {
            composition: comp.name.clone(),
            instance: instance.to_string(),
            package: inst.pkg.name.clone(),
        });
    }
    Ok(claims)
}

/// Each claim with the short name of its declaration.
fn scoped(eqctx: &EquivalenceContext<'_>, claims: Vec<ResolvedClaim>) -> Vec<ScopedClaim> {
    claims
        .into_iter()
        .map(|claim| ScopedClaim {
            short: eqctx
                .left_invariant_declaration(claim.name())
                .map(|(short, _)| short.to_string())
                .unwrap_or_default(),
            claim,
        })
        .collect()
}

fn unscoped(claims: Vec<ScopedClaim>) -> Vec<ResolvedClaim> {
    claims.into_iter().map(|c| c.claim).collect()
}

/// The report line of a run that checks only a part of the invariants of `C` (an instance
/// scope or `--claim`): the induction is complete only when every invariant of `C` is
/// checked. `None` for plain `--game C`, which checks every invariant of `C`.
pub fn induction_note(scope: &GameScope, claim: Option<&str>) -> Option<String> {
    (scope.instance.is_some() || claim.is_some()).then(|| {
        format!(
            "this run checks a part of the invariants of {0} and assumes all of them: the \
             induction is complete only when every invariant of {0} is checked (domino prove \
             --game {0})",
            scope.composition
        )
    })
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::game_invariant::free::oracle_frame;
    use crate::game_invariant::lookup::{entry_point, entry_point_in};
    use crate::game_invariant::subgame::CheckKind;
    use crate::project::{DirectoryFiles, DirectoryProject};

    fn project(dir: &str) -> DirectoryProject<'static> {
        let dir = PathBuf::from(dir);
        let files: &'static DirectoryFiles =
            Box::leak(Box::new(DirectoryFiles::load(&dir).unwrap()));
        DirectoryProject::load(dir, files).unwrap()
    }

    const NONNEG: &str = "package-invariant!nonneg!G-p!";

    /// Calls `f` with the free context of composition `G` of the fixture `dir`.
    fn with_context<T>(dir: &str, f: impl FnOnce(&EquivalenceContext<'_>, &Composition) -> T) -> T {
        let project = project(dir);
        let comp = project.get_game("G").unwrap();
        let (theorem, eq) = composition_theorem(comp);
        let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(&theorem).unwrap();
        let mut eqctx = EquivalenceContext::new(&eq, &theorem_eq, &auxs_eq);
        eqctx.load_invariants(&project).unwrap();
        f(&eqctx, comp)
    }

    fn instance_scope(claim: Option<&str>) -> Result<Scoped> {
        with_context("testdata/game-package", |eqctx, comp| {
            scope_checks(
                eqctx,
                comp,
                &GameScope::new("G", Some("p")),
                claim,
                ClaimMatch::Exact,
            )
        })
    }

    fn claim_names(scoped: &Scoped) -> Vec<&str> {
        scoped
            .checks
            .iter()
            .flat_map(|c| c.claims.iter().map(ResolvedClaim::name))
            .collect()
    }

    #[test]
    fn an_instance_scope_checks_its_package_invariants_on_its_entry_points() {
        let scoped = instance_scope(None).unwrap();
        let [check] = scoped.checks.as_slice() else {
            panic!("one check: {scoped:?}");
        };
        assert_eq!(check.kind, CheckKind::Instance("p".to_string()));
        let entries: Vec<&str> = check.comp.exports.iter().map(|e| e.name()).collect();
        assert_eq!(entries, ["Step"]);
        assert_eq!(
            claim_names(&scoped),
            [NONNEG, "package-invariant!small!G-p!"]
        );
    }

    fn game_scope(dir: &str, claim: Option<&str>, how: ClaimMatch) -> Result<Scoped> {
        with_context(dir, |eqctx, comp| {
            scope_checks(eqctx, comp, &GameScope::new("G", None), claim, how)
        })
    }

    fn kinds(scoped: &Scoped) -> Vec<CheckKind> {
        scoped.checks.iter().map(|c| c.kind.clone()).collect()
    }

    #[test]
    fn a_plain_game_scope_checks_the_package_invariants_of_each_instance() {
        let scoped = game_scope("testdata/game-package", None, ClaimMatch::Wildcard).unwrap();
        assert_eq!(
            kinds(&scoped),
            [CheckKind::Game, CheckKind::Instance("p".to_string())]
        );
        assert_eq!(
            claim_names(&scoped),
            [
                "game-invariant!calls!G!",
                NONNEG,
                "package-invariant!small!G-p!"
            ]
        );
        let entries: Vec<&str> = scoped.checks[1]
            .comp
            .exports
            .iter()
            .map(|e| e.name())
            .collect();
        assert_eq!(entries, ["Step"]);
    }

    #[test]
    fn a_plain_game_scope_finds_a_package_invariant_by_its_short_and_full_name() {
        for (claim, how) in [
            (NONNEG, ClaimMatch::Exact),
            ("nonneg", ClaimMatch::Exact),
            (NONNEG, ClaimMatch::Wildcard),
        ] {
            let scoped = game_scope("testdata/game-package", Some(claim), how).unwrap();
            assert_eq!(kinds(&scoped), [CheckKind::Instance("p".to_string())]);
            assert_eq!(claim_names(&scoped), [NONNEG]);
            assert_eq!(scoped.claim.as_deref(), Some("nonneg"));
        }
    }

    #[test]
    fn a_short_name_of_two_kinds_selects_both_in_prove_and_is_an_error_in_debug() {
        const CLASH: &str = "testdata/game-package-clash";
        let both = game_scope(CLASH, Some("nonneg"), ClaimMatch::Wildcard).unwrap();
        assert_eq!(claim_names(&both), ["game-invariant!nonneg!G!", NONNEG]);
        let Err(Error::AmbiguousClaim { full_names, .. }) =
            game_scope(CLASH, Some("nonneg"), ClaimMatch::Exact)
        else {
            panic!("an exact short name of two checks is an error");
        };
        assert_eq!(full_names, ["game-invariant!nonneg!G!", NONNEG]);
    }

    #[test]
    fn a_short_and_a_full_claim_name_select_the_same_claim() {
        let short = instance_scope(Some("nonneg")).unwrap();
        let full = instance_scope(Some(NONNEG)).unwrap();
        assert_eq!(claim_names(&short), [NONNEG]);
        assert_eq!(claim_names(&full), claim_names(&short));
        assert_eq!(full.claim.as_deref(), Some("nonneg"));
    }

    #[test]
    fn no_match_lists_the_short_names_in_scope() {
        let Err(Error::NoInvariantMatches(err)) = instance_scope(Some("nope")) else {
            panic!("no match");
        };
        assert_eq!(err.declared_names, ["nonneg", "small"]);
        assert_eq!(err.owner, "G!p");
    }

    #[test]
    fn a_wrong_instance_lists_the_instances_with_their_templates() {
        let err = with_context("testdata/game-package", |eqctx, comp| {
            scope_checks(
                eqctx,
                comp,
                &GameScope::new("G", Some("Pos")),
                None,
                ClaimMatch::Exact,
            )
            .unwrap_err()
        });
        let Error::UnknownInstance {
            known_instances, ..
        } = err
        else {
            panic!("{err}");
        };
        assert_eq!(known_instances, ["p (Pos)", "o (One)"]);
    }

    #[test]
    fn a_full_name_alone_selects_its_composition_and_instance() {
        let project = project("testdata/game-package");
        assert_eq!(
            one_sided(&project, None, None, Some(NONNEG)).unwrap(),
            Some(OneSided::Game(GameScope::new("G", Some("p"))))
        );
        assert_eq!(
            one_sided(&project, None, None, Some("game-invariant!calls!G!")).unwrap(),
            Some(OneSided::Game(GameScope::new("G", None)))
        );
        // a short name or an equivalence claim is no full name
        assert_eq!(
            one_sided(&project, None, None, Some("nonneg")).unwrap(),
            None
        );
    }

    #[test]
    fn a_full_name_with_a_template_says_to_add_game() {
        let project = project("testdata/game-package");
        let err = one_sided(&project, None, Some("Pos"), Some(NONNEG)).unwrap_err();
        assert!(matches!(
            err,
            Error::FullNameNeedsGame { ref composition, ref instance, .. }
                if composition == "G" && instance.as_deref() == Some("p")
        ));
        assert_eq!(
            one_sided(&project, None, Some("Pos"), Some("nonneg")).unwrap(),
            Some(OneSided::Template("Pos".to_string()))
        );
    }

    fn subgame_check(dir: &str) -> Check {
        with_context(dir, |eqctx, comp| {
            scope_checks(
                eqctx,
                comp,
                &GameScope::new("G", None),
                None,
                ClaimMatch::Exact,
            )
            .unwrap()
            .checks
            .into_iter()
            .find(|check| matches!(check.kind, CheckKind::Subgame(_)))
            .unwrap()
        })
    }

    #[test]
    fn subgame_entry_points_are_named_instance_dot_oracle() {
        let check = subgame_check("testdata/subgame-clash");
        let names: Vec<&str> = check.comp.exports.iter().map(|e| e.name()).collect();
        assert_eq!(names, ["q2.Ping", "q1.Ping"]);
    }

    #[test]
    fn a_short_oracle_name_of_two_entry_points_is_an_error() {
        let check = subgame_check("testdata/subgame-clash");
        let Error::AmbiguousOracle { full_names, .. } =
            entry_point(&check.comp, "Ping").unwrap_err()
        else {
            panic!("not AmbiguousOracle");
        };
        assert_eq!(full_names, ["q2.Ping", "q1.Ping"]);
        assert_eq!(entry_point(&check.comp, "q1.Ping").unwrap(), "q1.Ping");
    }

    #[test]
    fn a_unique_short_oracle_name_selects_its_entry_point() {
        let check = subgame_check("testdata/subgame");
        assert_eq!(entry_point(&check.comp, "Set").unwrap(), "c.Set");
        assert_eq!(entry_point_in(&check.comp, "Run").unwrap(), None);
    }

    #[test]
    fn a_game_scope_assumes_the_package_invariants_on_the_old_state() {
        let frame = with_context("testdata/game-package", |eqctx, _| {
            oracle_frame(eqctx, "Step")
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join("\n")
        });
        for claim in [
            NONNEG,
            "package-invariant!small!G-p!",
            "game-invariant!calls!G!",
        ] {
            assert!(
                frame.contains(&format!("(assert ({claim} ")),
                "{claim} is not assumed:\n{frame}"
            );
        }
    }

    #[test]
    fn a_part_of_the_invariants_says_that_the_induction_is_not_complete() {
        let game = GameScope::new("G", None);
        assert_eq!(induction_note(&game, None), None);
        assert!(induction_note(&game, Some("calls"))
            .unwrap()
            .contains("complete only when every invariant of G is checked"));
        assert!(induction_note(&GameScope::new("G", Some("p")), None).is_some());
    }
}
