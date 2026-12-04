// SPDX-License-Identifier: MIT OR Apache-2.0

//! Subgames (ADR 0028): the checks of the game and subgame invariants of one composition.
//!
//! A subgame invariant lists package instances. Its **subgame** is those instances and all
//! instances that they reach through imports. Its **entry points** ([`subgame_exports`]) are the
//! calls into the subgame from outside: the exports of the composition that go into it and the
//! calls of the other instances into it. A game invariant is the subgame invariant of the whole
//! composition: its entry points are the exports.
//!
//! `domino prove --game C` and `domino debug --game C` both read [`checks`], so they walk the
//! same oracles for each claim.

use crate::package::{Composition, Export};
use crate::theorem::ResolvedClaim;
use crate::writers::smt::contexts::EquivalenceContext;

/// The entry points of the subgame of `packages` (instance names) in `comp`.
///
/// It removes, one at a time, an instance that no other remaining instance calls and that
/// `packages` does not list: its exports go away, and its calls become exports. The instances
/// that are left are the subgame. Order: the exports of `comp` that stay, then the calls of
/// each removed instance, in removal order.
pub(crate) fn subgame_exports(comp: &Composition, packages: &[String]) -> Vec<Export> {
    let mut exports = comp.exports.clone();
    let mut edges = comp.edges.clone();

    let mut pkgs = comp.ordered_pkgs_idx();
    pkgs.reverse();

    while let Some((idx, pkg)) = pkgs.iter().enumerate().find(|(_, pkg)| {
        edges.iter().all(|edge| edge.to() != **pkg)
            && !packages
                .iter()
                .any(|pkgname| comp.pkgs[**pkg].name() == *pkgname)
    }) {
        let pkg = *pkg;
        pkgs.remove(idx);

        exports.retain(|export| export.to() != pkg);
        exports.extend(
            edges
                .iter()
                .filter(|edge| edge.from() == pkg)
                .map(|edge| Export::new(edge.to(), edge.sig().clone(), edge.alias().cloned())),
        );
        edges.retain(|edge| edge.from() != pkg);
    }

    exports
}

/// One invariant check of a composition: the claims, and the composition whose exports are
/// the oracles that the check walks.
#[derive(Debug, Clone)]
pub(crate) struct Check {
    /// The declared name of the subgame invariant; `None` for the game invariants.
    pub(crate) subgame: Option<String>,
    /// The composition with the entry points of the subgame as its exports. Its name, its
    /// instances and its edges are those of the composition.
    pub(crate) comp: Composition,
    /// Not empty.
    pub(crate) claims: Vec<ResolvedClaim>,
}

/// The checks of `selected` (game-invariant claims of `eqctx`, the context of `comp`): first
/// one check of the game invariants on the exports of `comp`, then one check for each subgame
/// invariant on the entry points of its subgame, in declaration order. A check with no claim
/// is left out.
pub(crate) fn checks(
    eqctx: &EquivalenceContext<'_>,
    comp: &Composition,
    selected: Vec<ResolvedClaim>,
) -> Vec<Check> {
    let (subgame_claims, game_claims): (Vec<_>, Vec<_>) = selected
        .into_iter()
        .partition(|claim| eqctx.left_subgame_packages(claim.name()).is_some());
    let whole = (!game_claims.is_empty()).then(|| Check {
        subgame: None,
        comp: comp.clone(),
        claims: game_claims,
    });
    let subgames = subgame_claims.into_iter().map(|claim| {
        let packages = eqctx
            .left_subgame_packages(claim.name())
            .expect("partitioned on it");
        Check {
            subgame: Some(declared_name(&claim).to_string()),
            comp: Composition {
                exports: subgame_exports(comp, packages),
                ..comp.clone()
            },
            claims: vec![claim],
        }
    });
    whole.into_iter().chain(subgames).collect()
}

/// The name an invariant file declares, from a claim name `<kind>!<name>!…`.
fn declared_name(claim: &ResolvedClaim) -> &str {
    claim.name().split('!').nth(1).unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use super::*;
    use crate::game_invariant::{claims, composition_of, composition_theorem};
    use crate::project::{DirectoryFiles, DirectoryProject, Project as _};
    use crate::transforms::{theorem_transforms::EquivalenceTransform, TheoremTransform as _};

    fn project() -> DirectoryProject<'static> {
        let dir = PathBuf::from("testdata/subgame");
        let files: &'static DirectoryFiles =
            Box::leak(Box::new(DirectoryFiles::load(&dir).unwrap()));
        DirectoryProject::load(dir, files).unwrap()
    }

    fn entry_points(comp: &Composition, exports: &[Export]) -> Vec<String> {
        exports
            .iter()
            .map(|e| format!("{}.{}", comp.pkgs[e.to()].name, e.name()))
            .collect()
    }

    #[test]
    fn the_entry_points_are_the_calls_into_the_subgame() {
        let project = project();
        let comp = project.get_game("G").unwrap();
        let exports = subgame_exports(comp, &["b".to_string()]);
        assert_eq!(entry_points(comp, &exports), ["b.Step", "c.Set"]);
        let whole: Vec<String> = comp.pkgs.iter().map(|p| p.name.clone()).collect();
        assert_eq!(subgame_exports(comp, &whole), comp.exports);
    }

    #[test]
    fn each_subgame_invariant_is_a_check_of_its_own() {
        let project = project();
        let comp = composition_of(&project, "G").unwrap();
        let (theorem, eq) = composition_theorem(comp);
        let (theorem_eq, auxs_eq) = EquivalenceTransform.transform_theorem(&theorem).unwrap();
        let mut eqctx = EquivalenceContext::new(&eq, &theorem_eq, &auxs_eq);
        eqctx.load_invariants(&project).unwrap();
        let checks = checks(&eqctx, comp, claims(&eqctx));
        let shape: Vec<(Option<&str>, Vec<String>, usize)> = checks
            .iter()
            .map(|c| {
                (
                    c.subgame.as_deref(),
                    entry_points(&c.comp, &c.comp.exports),
                    c.claims.len(),
                )
            })
            .collect();
        assert_eq!(
            shape,
            [
                (None, vec!["a.Run".to_string(), "r.Poke".to_string()], 1),
                (
                    Some("wone"),
                    vec!["b.Step".to_string(), "c.Set".to_string()],
                    1
                ),
                (
                    Some("small"),
                    vec!["b.Step".to_string(), "c.Set".to_string()],
                    1
                ),
            ]
        );
    }
}
