// SPDX-License-Identifier: MIT OR Apache-2.0

//! The checks that `domino prove --game C` and `domino debug --game C` share (stories 30, 32):
//! the composition exists, and it exports the oracle.

use crate::package::Composition;
use crate::project::Project;

use super::error::{Error, Result};

/// The composition `name` (as in `games/C.comp.ssp`).
///
/// Errors: [`Error::UnknownComposition`]; its help lists the compositions of the project.
pub(crate) fn composition_of<'p, P: Project>(
    project: &'p P,
    name: &str,
) -> Result<&'p Composition> {
    project.get_game(name).ok_or_else(|| {
        let mut known_compositions: Vec<String> = project.games().map(str::to_string).collect();
        known_compositions.sort();
        Error::UnknownComposition {
            composition: name.to_string(),
            known_compositions,
        }
    })
}

/// The names of the exported oracles of `comp`, in declaration order.
pub(crate) fn export_names(comp: &Composition) -> Vec<String> {
    comp.exports.iter().map(|e| e.name().to_string()).collect()
}

/// The full name of the entry point of `comp` that `oracle` names: the export with the name
/// `oracle`, or else the one subgame entry point `<instance>.<oracle>` (ADR 0028 point 5).
///
/// Errors: [`Error::UnknownOracle`] (its help lists the exports of `comp`) and
/// [`Error::AmbiguousOracle`] (the short name matches two entry points; its help lists their
/// full names).
pub(crate) fn entry_point(comp: &Composition, oracle: &str) -> Result<String> {
    let known_oracle_names = export_names(comp);
    if known_oracle_names.iter().any(|name| name == oracle) {
        return Ok(oracle.to_string());
    }
    let mut matches: Vec<String> = known_oracle_names
        .iter()
        .filter(|name| {
            name.split_once('.')
                .is_some_and(|(_, short)| short == oracle)
        })
        .cloned()
        .collect();
    match matches.len() {
        0 => Err(Error::UnknownOracle {
            composition: comp.name.clone(),
            oracle_name: oracle.to_string(),
            known_oracle_names,
        }),
        1 => Ok(matches.remove(0)),
        _ => Err(Error::AmbiguousOracle {
            composition: comp.name.clone(),
            oracle: oracle.to_string(),
            full_names: matches,
        }),
    }
}

/// As [`entry_point`], but `Ok(None)` when `comp` has no entry point `oracle`: a check that
/// does not walk `oracle` is left out of a run with `--oracle`.
///
/// Errors: [`Error::AmbiguousOracle`].
pub(crate) fn entry_point_in(comp: &Composition, oracle: &str) -> Result<Option<String>> {
    match entry_point(comp, oracle) {
        Err(Error::UnknownOracle { .. }) => Ok(None),
        other => other.map(Some),
    }
}
