// SPDX-License-Identifier: MIT OR Apache-2.0

//! The game invariants of a composition, on their own (symbolic-execution story 30, ADR 0021).
//!
//! A game invariant is a property of the state of a composition `C`. `domino prove --game C`
//! proves each game invariant of `C` for every value of the parameters of `C`, with no theorem,
//! by induction over the exported oracles of `C`:
//!
//!  * *invariant start*: each game invariant holds after `init`, and
//!  * *one claim group per oracle*: if all package invariants of the instances of `C` and all
//!    game invariants of `C` hold on the old state, and the call does not abort, then each game
//!    invariant holds on the new state.
//!
//! The package invariants are assumed. `domino prove --package P` proves them for the template,
//! with open calls (ADR 0016); `--game C --package inst` in `C` (ADR 0029).
//!
//! A subgame invariant is checked on the entry points of its subgame, not on the exports
//! ([`subgame`], ADR 0028). `--game C --package inst` checks the package invariants of
//! instance `inst` on the entry points of its one-package subgame ([`scope`], ADR 0029). Each
//! check assumes all invariants of `C` on the old state.
//!
//! [`free`] owns the free composition (`C` and its copy `C$side`). The side tree of
//! `domino easycrypt debug --game C` reads the same claims and base frame.

pub mod error;

mod free;
mod lookup;
mod prove;
mod scope;
mod subgame;
mod verify;

/// The line that names the package invariants which a game-invariant check of `comp`
/// assumes; `None` when no instance of `comp` has a package invariant.
pub(crate) fn assumption_note(comp: &crate::package::Composition) -> Option<String> {
    verify::assumption_line(&comp.name, &verify::assumed_packages(comp))
}

#[cfg(test)]
pub(crate) use free::oracle_frame;
pub(crate) use free::{base_frame, claims, composition_theorem, free_theorem};
pub(crate) use lookup::{composition_of, entry_point, entry_point_in};
pub use prove::{
    compositions_with_invariants, invariant_count, prove_game, unchecked_line, GameRequest,
};
pub use scope::{induction_note, one_sided, GameScope, OneSided};
pub(crate) use scope::{scope_checks, Scoped};
pub(crate) use subgame::{Check, CheckKind};
