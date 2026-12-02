// SPDX-License-Identifier: MIT OR Apache-2.0

//! The claims of an oracle, checked at a terminal pair (story 19).
//!
//! An **all-claim run** explores an oracle once and asks every claim of its obligation set
//! about each terminal pair. The pair's path conditions and what every claim shares are on the
//! solver stack already; a claim adds only its **own declared dependencies** (`no-abort`,
//! project lemmas, …) and its negated goal, in one `push` / `check-sat` / `pop`.
//!
//! Verdicts are meant to be comparable to `domino prove`'s, which grants each claim its own
//! dependencies, so the claim's dependencies are never dropped. What moving them from the base
//! frame to the terminal pair adds is *scope* for [`Verdict::Unreachable`]: the pair may be
//! infeasible ([`Unreachability::PairInfeasible`]), or feasible with this claim's premise
//! false on it ([`Unreachability::DependencyFalse`]).

use std::path::Path;

use serde_derive::Serialize;

use crate::debug::driver::{
    write_model, ClaimInfo, ClaimVerdict, DebugError, PartVerdict, Unreachability, Verdict,
};
use crate::debug::layout::{self, Layout};
use crate::debug::smtout::{PairFiles, QueryKind};
use crate::theorem::{ClaimKind, ResolvedClaim};
use crate::util::smtsolver::{FreshSolver, SmtSolver, SmtSolverResponse};
use crate::writers::smt::contexts::EquivalenceContext;
use crate::writers::smt::exprs::SmtExpr;

/// A claim of the oracle's obligation set, ready to be checked at a terminal pair.
pub struct ClaimQuery {
    pub name: String,
    /// The claim's own declared dependencies, by name, with the assertion each one is —
    /// what a single-claim run has in its base frame.
    pub dependencies: Vec<(String, SmtExpr)>,
    /// `(assert (not <goal>))`.
    pub negated: SmtExpr,
    /// The named parts of the goal, each negated; empty for every claim but `invariant`.
    /// [`check_claim`] checks them only where the claim is not verified.
    pub parts: Vec<(String, SmtExpr)>,
}

/// The name of the check that one state relation is on the Domino listing.
pub fn state_relation_part(relation: &str) -> String {
    format!("state-relation {relation}")
}

/// A claim of `kind` called `name` with no dependencies: its goal is the goal of that claim
/// alone.
pub(crate) fn no_dependency_claim(name: &str, kind: ClaimKind) -> ResolvedClaim {
    ResolvedClaim {
        name: name.to_string(),
        kind,
        dependencies: Vec::new(),
        admitted: false,
    }
}

/// The negated goal of each state relation except `invariant` on the new states, each named
/// by `name_of`: the parts of the `invariant` claim.
pub(crate) fn state_relation_parts(
    eqctx: &EquivalenceContext<'_>,
    oracle: &str,
    name_of: impl Fn(&str) -> String,
) -> Vec<(String, SmtExpr)> {
    eqctx
        .state_relation_names()
        .into_iter()
        .filter(|name| name != "invariant")
        .map(|name| {
            let negated = eqctx.emit_claim_goal_negated(
                &no_dependency_claim(&name, ClaimKind::StateRelation),
                oracle,
            );
            (name_of(&name), negated)
        })
        .collect()
}

/// One check as the solver gets it at a terminal pair, rendered: the claim's dependencies, its
/// negated goal, then its parts. Both pages render the `Claim assertion` and `Verdicts`
/// sections from this.
#[derive(Debug, Clone, Serialize)]
pub struct ClaimGoalView {
    pub claim: String,
    /// The claim's own dependencies, as the assertions made at the terminal pair.
    pub dependencies: Vec<String>,
    pub smt: String,
    pub parts: Vec<PartGoalView>,
}

#[derive(Debug, Clone, Serialize)]
pub struct PartGoalView {
    pub name: String,
    pub smt: String,
}

impl ClaimQuery {
    pub fn of(eqctx: &EquivalenceContext<'_>, claim: &ResolvedClaim, oracle: &str) -> Self {
        let assumptions = eqctx.emit_claim_own_assumptions(claim, oracle);
        debug_assert_eq!(assumptions.len(), claim.dependencies().len());
        Self {
            name: claim.name().to_string(),
            dependencies: claim
                .dependency_names()
                .into_iter()
                .zip(assumptions)
                .collect(),
            negated: eqctx.emit_claim_goal_negated(claim, oracle),
            parts: if claim.name() == "invariant" {
                state_relation_parts(eqctx, oracle, state_relation_part)
            } else {
                Vec::new()
            },
        }
    }

    /// The check rendered for the pages.
    pub fn view(&self) -> ClaimGoalView {
        ClaimGoalView {
            claim: self.name.clone(),
            dependencies: self
                .dependencies
                .iter()
                .map(|(_, a)| a.to_string())
                .collect(),
            smt: self.negated.to_string(),
            parts: self
                .parts
                .iter()
                .map(|(name, negated)| PartGoalView {
                    name: name.clone(),
                    smt: negated.to_string(),
                })
                .collect(),
        }
    }

    /// A claim with no dependencies and an explicit negated goal (the EasyCrypt listing's
    /// `equal-output`, which is a grouping of two claims).
    pub fn without_dependencies(name: &str, negated: SmtExpr) -> Self {
        Self {
            name: name.to_string(),
            dependencies: Vec::new(),
            negated,
            parts: Vec::new(),
        }
    }
}

/// The full obligation set of `oracle`: what `domino prove` discharges. `equal-aborts`,
/// `same-output` and `invariant` come first, then the rest of the proof tree in declaration
/// order, then the generated game-invariant claims — so a report reads like `prove`'s. Package
/// invariants are checked once for each package (story 74), not here.
pub(crate) fn obligations(eqctx: &EquivalenceContext<'_>, oracle: &str) -> Vec<ResolvedClaim> {
    const FIRST: [&str; 3] = ["equal-aborts", "same-output", "invariant"];
    let mut ranked: Vec<(usize, ResolvedClaim)> = eqctx
        .proof_tree(oracle)
        .into_iter()
        .map(|claim| {
            let rank = FIRST
                .iter()
                .position(|name| *name == claim.name())
                .unwrap_or(FIRST.len());
            (rank, claim)
        })
        .collect();
    ranked.extend(
        eqctx
            .generate_game_invariant_claims()
            .into_iter()
            .map(|claim| (FIRST.len() + 1, claim)),
    );
    ranked.sort_by_key(|(rank, _)| *rank);
    ranked.into_iter().map(|(_, claim)| claim).collect()
}

/// Which claims a run checks on every terminal pair. The only place that knows which claims a
/// set holds and which dependencies each keeps; both strategies resolve their claims here.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ClaimSet {
    /// The EasyCrypt claim set: `equal-output` (the conjunction of the `equal-aborts` and
    /// `same-output` goals, no dependency) and `invariant` under `no-abort`, as EasyCrypt's
    /// `inv` guards its relations under `¬abort_flag`. No project lemma is assumed. `prove` is
    /// built on exactly this set. Lockstep only.
    EasyCrypt,
    /// The oracle's obligation set, each claim with its own declared dependencies, narrowed to
    /// one claim by name.
    Obligations { only: Option<String> },
    /// The core claim set: `equal-aborts`, `same-output`, `invariant`, and the generated package
    /// and game invariant claims, each under its built-in dependencies only. Project lemmas and
    /// other declared claims are neither checked nor assumed. Narrowed to one claim by name.
    Core { only: Option<String> },
}

/// The claims of a run: what the engine checks, and what the reports say about them.
pub(crate) struct ResolvedClaims {
    /// The declared claims the set holds, with the dependencies they keep. Empty for
    /// [`ClaimSet::EasyCrypt`], whose checks are not declared claims.
    pub claims: Vec<ResolvedClaim>,
    pub queries: Vec<ClaimQuery>,
    pub infos: Vec<ClaimInfo>,
    /// No claim was named: the whole set is checked.
    pub all: bool,
    /// The directory below the oracle, and the claim the progress line names.
    pub label: String,
}

impl ClaimSet {
    /// The claim set of the `--claim-set` choice, narrowed to `only`.
    pub fn of(core: bool, only: Option<&str>) -> Self {
        let only = only.map(str::to_string);
        if core {
            ClaimSet::Core { only }
        } else {
            ClaimSet::Obligations { only }
        }
    }

    /// The claim this set is narrowed to, if any.
    pub fn only(&self) -> Option<&str> {
        match self {
            ClaimSet::EasyCrypt => None,
            ClaimSet::Obligations { only } | ClaimSet::Core { only } => only.as_deref(),
        }
    }

    /// `true` for the core claim set.
    pub fn is_core(&self) -> bool {
        matches!(self, ClaimSet::Core { .. })
    }

    /// The directory below the oracle that a Domino-listing run of this set writes to.
    pub fn dir(&self) -> String {
        layout::claim_dir(self.only(), self.is_core())
    }

    pub(crate) fn resolve(
        &self,
        eqctx: &EquivalenceContext<'_>,
        oracle: &str,
    ) -> Result<ResolvedClaims, DebugError> {
        let declared = match self {
            ClaimSet::EasyCrypt => {
                let queries = crate::debug::lockstep_run::easycrypt_queries(eqctx, oracle);
                return Ok(ResolvedClaims {
                    claims: Vec::new(),
                    infos: queries
                        .iter()
                        .map(|q| ClaimInfo {
                            name: q.name.clone(),
                            dependencies: q.dependencies.iter().map(|(d, _)| d.clone()).collect(),
                            admitted: false,
                        })
                        .collect(),
                    queries,
                    all: true,
                    label: "equal-output, invariant".to_string(),
                });
            }
            ClaimSet::Obligations { .. } => obligations(eqctx, oracle),
            ClaimSet::Core { .. } => {
                let generated: Vec<String> = eqctx
                    .generate_game_invariant_claims()
                    .iter()
                    .map(|c| c.name().to_string())
                    .collect();
                core_claims(obligations(eqctx, oracle), &generated)
            }
        };
        let claims = narrow(declared, self.only(), self.is_core())?;
        Ok(ResolvedClaims {
            infos: claims
                .iter()
                .map(|c| ClaimInfo {
                    name: c.name().to_string(),
                    dependencies: c.dependency_names(),
                    admitted: c.is_admitted(),
                })
                .collect(),
            queries: claims
                .iter()
                .filter(|c| !c.is_admitted())
                .map(|c| ClaimQuery::of(eqctx, c, oracle))
                .collect(),
            claims,
            all: self.only().is_none(),
            label: self.dir(),
        })
    }
}

/// The core claim set of `obligations`: `equal-aborts`, `same-output`, `invariant` and the
/// claims named in `generated`, each keeping only the dependencies [`false_by_terminals`] knows.
pub(crate) fn core_claims(
    obligations: Vec<ResolvedClaim>,
    generated: &[String],
) -> Vec<ResolvedClaim> {
    const CORE: [&str; 3] = ["equal-aborts", "same-output", "invariant"];
    obligations
        .into_iter()
        .filter(|c| CORE.contains(&c.name()) || generated.iter().any(|g| g == c.name()))
        .map(|mut c| {
            c.dependencies.retain(|d| is_built_in_dependency(d.name()));
            c
        })
        .collect()
}

/// `claims` narrowed to the one called `only`, if given.
fn narrow(
    claims: Vec<ResolvedClaim>,
    only: Option<&str>,
    core: bool,
) -> Result<Vec<ResolvedClaim>, DebugError> {
    let Some(name) = only else {
        return Ok(claims);
    };
    match claims.iter().find(|c| c.name() == name) {
        Some(claim) => Ok(vec![claim.clone()]),
        None => Err(DebugError::ClaimNotFound {
            claim: name.to_string(),
            available: claims.iter().map(|c| c.name().to_string()).collect(),
            core,
        }),
    }
}

/// A built-in dependency: one that [`false_by_terminals`] reads off the terminals.
fn is_built_in_dependency(name: &str) -> bool {
    let aborts = PairAborts {
        left: false,
        right: false,
    };
    false_by_terminals(name, aborts).is_some()
}

/// Which side(s) of a terminal pair abort. The driver knows this syntactically.
#[derive(Debug, Clone, Copy)]
pub struct PairAborts {
    pub left: bool,
    pub right: bool,
}

/// Is the dependency `name` false on a pair with these aborts — decided **without the solver**?
/// `build_no_abort` is `left_no_abort ∧ right_no_abort` over the two return values' abort
/// constructors, so for the dependencies every default and generated claim uses the answer is
/// read off the terminals. `None`: not one of these, only the solver can tell.
fn false_by_terminals(name: &str, aborts: PairAborts) -> Option<bool> {
    match name {
        "no-abort" => Some(aborts.left || aborts.right),
        "left-no-abort" => Some(aborts.left),
        "right-no-abort" => Some(aborts.right),
        "equal-aborts" => Some(aborts.left != aborts.right),
        _ => None,
    }
}

/// Check `claim` on the pair whose path conditions are on the solver stack (and found
/// satisfiable by the pair's vacuity check). The exploration solver answers none of these
/// queries: each terminal query runs on its own [`FreshSolver::fresh`] solver, loaded with the
/// live stack, then the claim's dependencies, then the query, and its `check-sat` is the first
/// and only one there. The exploration solver's stack is not touched.
///
/// 1. A dependency false on the terminals settles it: `Unreachable { DependencyFalse }`, no
///    solver call.
/// 2. Otherwise assert the claim's dependencies and the negated goal, `check-sat`. `sat` fails
///    the claim, `unknown` is inconclusive.
/// 3. `unsat` verifies the claim *unless the dependencies alone are unsatisfiable here*: a
///    dependency that is a project lemma or a user relation may be false on a pair whose
///    terminals do not say so. That is one more query, asked only after an `unsat` (a `sat`
///    goal check already proves the dependencies satisfiable), and only for a claim with such
///    a dependency.
///
/// 4. Where the claim fails or is inconclusive, each of its parts is checked under the same
///    dependencies ([`check_parts`]).
///
/// Each query's `smt/` file goes to `out.smt`. `model_id` names the model file of a failing
/// check under `models/`; `queries` counts the `check-sat` calls made.
pub(crate) fn check_claim<S: FreshSolver>(
    solver: &mut S,
    claim: &ClaimQuery,
    aborts: PairAborts,
    out: &PairOut<'_>,
    model_id: &str,
    queries: &mut usize,
) -> Result<ClaimVerdict, DebugError> {
    if let Some((name, _)) = claim
        .dependencies
        .iter()
        .find(|(name, _)| false_by_terminals(name, aborts) == Some(true))
    {
        return Ok(ClaimVerdict::of(
            &claim.name,
            dependency_false(name.clone()),
        ));
    }

    let dependencies: Vec<&SmtExpr> = claim.dependencies.iter().map(|(_, a)| a).collect();
    let goal = Query {
        solver: &*solver,
        claim: &claim.name,
        dependencies: &dependencies,
        out,
    };
    let (verdict, model) = goal.check_negated(
        &claim.negated,
        QueryKind::Goal { claim: &claim.name },
        model_id,
        queries,
    )?;
    let parts = if verdict.is_failure() {
        goal.check_parts(&claim.parts, model_id, queries)?
    } else {
        Vec::new()
    };
    let checked = ClaimVerdict {
        claim: claim.name.clone(),
        verdict,
        model,
        parts,
    };

    let by_solver: Vec<&(String, SmtExpr)> = claim
        .dependencies
        .iter()
        .filter(|(name, _)| false_by_terminals(name, aborts).is_none())
        .collect();
    if matches!(checked.verdict, Verdict::Verified)
        && !by_solver.is_empty()
        && unsat_alone(
            &*solver,
            &dependencies,
            &out.smt,
            QueryKind::Dependencies { claim: &claim.name },
            queries,
        )?
    {
        let dependency =
            dependency_false_here(&*solver, &claim.name, &by_solver, &out.smt, queries)?;
        return Ok(ClaimVerdict::of(&claim.name, dependency_false(dependency)));
    }
    Ok(checked)
}

/// The pair-vacuity check: is the pair on the live stack of `solver` infeasible? It runs on a
/// fresh solver, never on the exploration solver: it makes many quantifier instances, and on
/// the exploration solver it left the goal queries after it `unknown`.
pub(crate) fn pair_infeasible<S: FreshSolver>(
    solver: &S,
    smt: &PairFiles<'_>,
) -> Result<bool, DebugError> {
    unsat_alone(solver, &[], smt, QueryKind::Vacuity, &mut 0)
}

/// Where the artifacts of a pair's checks go: models under `out_dir`, query files to `smt`.
pub(crate) struct PairOut<'a> {
    pub out_dir: &'a Path,
    pub layout: Layout,
    pub smt: PairFiles<'a>,
}

fn dependency_false(dependency: String) -> Verdict {
    Verdict::Unreachable {
        reason: Unreachability::DependencyFalse { dependency },
    }
}

/// One terminal query: a fresh solver holding the live stack of `solver`, then `assertions`,
/// and its one `check-sat`. The query's file (the same text) goes to `smt`, with the answer.
/// The fresh solver comes back, for a model.
fn ask<S: FreshSolver>(
    solver: &S,
    assertions: &[&SmtExpr],
    smt: &PairFiles<'_>,
    query: QueryKind<'_>,
    queries: &mut usize,
) -> Result<(S::Fresh, SmtSolverResponse), DebugError> {
    let mut fresh = solver.fresh()?;
    for assertion in assertions {
        fresh.write_smt((*assertion).clone())?;
    }
    *queries += 1;
    let answer = fresh.check_sat()?;
    smt.write(&query, &solver.live(), assertions, answer)?;
    Ok((fresh, answer))
}

/// Are `assertions` unsatisfiable on the live stack of `solver`? One query on a fresh solver.
fn unsat_alone<S: FreshSolver>(
    solver: &S,
    assertions: &[&SmtExpr],
    smt: &PairFiles<'_>,
    query: QueryKind<'_>,
    queries: &mut usize,
) -> Result<bool, DebugError> {
    let (mut fresh, answer) = ask(solver, assertions, smt, query, queries)?;
    fresh.close();
    Ok(matches!(answer, SmtSolverResponse::Unsat))
}

/// The goal queries of one claim on one pair: the live stack of `solver`, then the claim's
/// `dependencies`, then one negated goal or part.
struct Query<'q, S> {
    solver: &'q S,
    claim: &'q str,
    dependencies: &'q [&'q SmtExpr],
    out: &'q PairOut<'q>,
}

impl<S: FreshSolver> Query<'_, S> {
    /// Assert `negated` on a fresh solver, `check-sat`, and classify the answer: `unsat`
    /// verifies, `sat` fails, `unknown` is inconclusive. The model of a failing check comes
    /// from that fresh solver and goes to `models/<model_id>.smt2`; its text comes back with
    /// the verdict.
    fn check_negated(
        &self,
        negated: &SmtExpr,
        query: QueryKind<'_>,
        model_id: &str,
        queries: &mut usize,
    ) -> Result<(Verdict, Option<String>), DebugError> {
        let assertions: Vec<&SmtExpr> =
            self.dependencies.iter().copied().chain([negated]).collect();
        let (mut fresh, answer) = ask(self.solver, &assertions, &self.out.smt, query, queries)?;
        let (out_dir, layout) = (self.out.out_dir, self.out.layout);
        let outcome = match answer {
            SmtSolverResponse::Unsat => (Verdict::Verified, None),
            SmtSolverResponse::Sat => {
                let (rel, text) = write_model(&mut fresh, out_dir, layout, model_id)?;
                (Verdict::GoalFails { model: rel }, Some(text))
            }
            SmtSolverResponse::Unknown => {
                match write_model(&mut fresh, out_dir, layout, model_id) {
                    Ok((rel, text)) => (Verdict::Inconclusive { model: Some(rel) }, Some(text)),
                    Err(_) => (Verdict::Inconclusive { model: None }, None),
                }
            }
        };
        fresh.close();
        Ok(outcome)
    }

    /// Each part of a claim on its own, under the claim's dependencies. The model of a failing
    /// part goes to `models/<model_id>.<part>.smt2`, with each space of the part's name as `-`.
    fn check_parts(
        &self,
        parts: &[(String, SmtExpr)],
        model_id: &str,
        queries: &mut usize,
    ) -> Result<Vec<PartVerdict>, DebugError> {
        parts
            .iter()
            .enumerate()
            .map(|(index, (name, negated))| {
                // a model file name has no space
                let part_id = format!("{model_id}.{}", name.replace(' ', "-"));
                let query = QueryKind::Part {
                    claim: self.claim,
                    index: index + 1,
                    name,
                };
                let (verdict, model) = self.check_negated(negated, query, &part_id, queries)?;
                Ok(PartVerdict {
                    name: name.clone(),
                    verdict,
                    model,
                })
            })
            .collect()
    }
}

/// Which dependency is false on the pair: the first of `dependencies` unsatisfiable on its own
/// (each on a fresh solver), or all of them, joined, when only their conjunction is.
fn dependency_false_here<S: FreshSolver>(
    solver: &S,
    claim: &str,
    dependencies: &[&(String, SmtExpr)],
    smt: &PairFiles<'_>,
    queries: &mut usize,
) -> Result<String, DebugError> {
    for (index, (name, assertion)) in dependencies.iter().enumerate() {
        let query = QueryKind::Dependency {
            claim,
            index: index + 1,
            name,
        };
        if unsat_alone(solver, &[assertion], smt, query, queries)? {
            return Ok(name.clone());
        }
    }
    Ok(dependencies
        .iter()
        .map(|(name, _)| name.as_str())
        .collect::<Vec<_>>()
        .join(", "))
}

/// Check every claim of `claims` on the pair, in order. `skip` says a claim is not checked on
/// this pair (`--first-failure-per-claim`, once the claim has failed), and then its parts are
/// not checked either.
pub(crate) fn check_claims<S: FreshSolver>(
    solver: &mut S,
    claims: &[ClaimQuery],
    aborts: PairAborts,
    out: &PairOut<'_>,
    pair_id: &str,
    queries: &mut usize,
    mut skip: impl FnMut(&str) -> bool,
) -> Result<Vec<ClaimVerdict>, DebugError> {
    let mut verdicts = Vec::with_capacity(claims.len());
    for claim in claims {
        if skip(&claim.name) {
            continue;
        }
        let model_id = format!("{pair_id}.{}", claim.name);
        verdicts.push(check_claim(solver, claim, aborts, out, &model_id, queries)?);
    }
    Ok(verdicts)
}

/// The one verdict that stands for a pair the claims were checked on: a failure if any claim
/// failed (`goal-fails` before `inconclusive`), otherwise `verified` if any claim verified,
/// otherwise every claim was unreachable and the first one's reason stands. The model text is
/// the standing failure's.
pub(crate) fn aggregate(checked: &[ClaimVerdict]) -> (Verdict, Option<String>) {
    let pick = |wanted: fn(&Verdict) -> bool| checked.iter().find(|c| wanted(&c.verdict));
    if let Some(c) = pick(|v| matches!(v, Verdict::GoalFails { .. })) {
        return (c.verdict.clone(), c.model.clone());
    }
    if let Some(c) = pick(|v| matches!(v, Verdict::Inconclusive { .. })) {
        return (c.verdict.clone(), c.model.clone());
    }
    if checked
        .iter()
        .any(|c| matches!(c.verdict, Verdict::Verified))
    {
        return (Verdict::Verified, None);
    }
    match checked.first() {
        Some(c) => (c.verdict.clone(), None),
        // every claim admitted, or skipped: nothing was asked, so nothing can fail
        None => (Verdict::Verified, None),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::theorem::BuiltInFact;

    fn aborts(left: bool, right: bool) -> PairAborts {
        PairAborts { left, right }
    }

    /// A declared claim of `kind`; each dependency is a built-in fact or a project lemma.
    fn declared(name: &str, kind: ClaimKind, deps: &[&str]) -> ResolvedClaim {
        let dependencies = deps
            .iter()
            .map(|d| crate::theorem::ResolvedDependency {
                name: d.to_string(),
                kind: BuiltInFact::from_name(d).map_or(ClaimKind::ProjectLemma, ClaimKind::BuiltIn),
            })
            .collect();
        ResolvedClaim {
            name: name.to_string(),
            kind,
            dependencies,
            admitted: false,
        }
    }

    fn names_and_dependencies(claims: &[ResolvedClaim]) -> Vec<(String, Vec<String>)> {
        claims
            .iter()
            .map(|c| (c.name().to_string(), c.dependency_names()))
            .collect()
    }

    #[test]
    fn the_core_set_keeps_the_core_claims_with_their_built_in_dependencies_only() {
        let obligations = vec![
            declared(
                "equal-aborts",
                ClaimKind::BuiltIn(BuiltInFact::EqualAborts),
                &[],
            ),
            declared(
                "same-output",
                ClaimKind::BuiltIn(BuiltInFact::SameOutput),
                &["no-abort", "my-lemma"],
            ),
            declared(
                "invariant",
                ClaimKind::StateRelation,
                &["my-lemma", "no-abort"],
            ),
            declared("my-lemma", ClaimKind::ProjectLemma, &[]),
            declared("relation-r", ClaimKind::StateRelation, &["left-no-abort"]),
            declared(
                "pkg-inv",
                ClaimKind::PackageInvariant {
                    side: crate::theorem::InvariantSide::Left,
                },
                &["no-abort"],
            ),
        ];
        let core = core_claims(obligations, &["pkg-inv".to_string()]);
        let s = |v: &str| v.to_string();
        assert_eq!(
            names_and_dependencies(&core),
            vec![
                (s("equal-aborts"), vec![]),
                (s("same-output"), vec![s("no-abort")]),
                (s("invariant"), vec![s("no-abort")]),
                (s("pkg-inv"), vec![s("no-abort")]),
            ]
        );
    }

    #[test]
    fn a_name_outside_the_core_set_is_not_found_in_it() {
        let core = vec![
            declared(
                "equal-aborts",
                ClaimKind::BuiltIn(BuiltInFact::EqualAborts),
                &[],
            ),
            declared("invariant", ClaimKind::StateRelation, &[]),
        ];
        let err = narrow(core.clone(), Some("my-lemma"), true).unwrap_err();
        assert_eq!(
            err.to_string(),
            "claim `my-lemma` is not in the core claim set (core claims: equal-aborts, invariant)"
        );
        let err = narrow(core.clone(), Some("my-lemma"), false).unwrap_err();
        assert!(err
            .to_string()
            .starts_with("no claim named `my-lemma` for this oracle"));
        assert_eq!(narrow(core, Some("invariant"), true).unwrap().len(), 1);
    }

    #[test]
    fn a_set_names_its_directory() {
        assert_eq!(ClaimSet::of(false, None).dir(), "!all-claims!");
        assert_eq!(ClaimSet::of(true, None).dir(), "!core-claims!");
        assert_eq!(ClaimSet::of(false, Some("invariant")).dir(), "invariant");
        assert_eq!(
            ClaimSet::of(true, Some("invariant")).dir(),
            "invariant!core!"
        );
    }

    #[test]
    fn the_four_dependencies_the_defaults_use_are_read_off_the_terminals() {
        assert_eq!(
            false_by_terminals("no-abort", aborts(false, false)),
            Some(false)
        );
        assert_eq!(
            false_by_terminals("no-abort", aborts(true, false)),
            Some(true)
        );
        assert_eq!(
            false_by_terminals("no-abort", aborts(false, true)),
            Some(true)
        );
        assert_eq!(
            false_by_terminals("left-no-abort", aborts(true, false)),
            Some(true)
        );
        assert_eq!(
            false_by_terminals("left-no-abort", aborts(false, true)),
            Some(false)
        );
        assert_eq!(
            false_by_terminals("right-no-abort", aborts(true, false)),
            Some(false)
        );
        assert_eq!(
            false_by_terminals("right-no-abort", aborts(false, true)),
            Some(true)
        );
        assert_eq!(
            false_by_terminals("equal-aborts", aborts(true, true)),
            Some(false)
        );
        assert_eq!(
            false_by_terminals("equal-aborts", aborts(true, false)),
            Some(true)
        );
        assert_eq!(false_by_terminals("my-lemma", aborts(true, true)), None);
    }

    fn claim(name: &str, verdict: Verdict) -> ClaimVerdict {
        ClaimVerdict::of(name, verdict)
    }

    fn dependency_false(name: &str) -> Verdict {
        Verdict::Unreachable {
            reason: Unreachability::DependencyFalse {
                dependency: name.to_string(),
            },
        }
    }

    #[test]
    fn a_failing_claim_stands_for_the_pair() {
        let checked = [
            claim("a", Verdict::Verified),
            claim("b", Verdict::Inconclusive { model: None }),
            claim("c", Verdict::GoalFails { model: "m".into() }),
        ];
        assert!(matches!(aggregate(&checked).0, Verdict::GoalFails { .. }));
    }

    #[test]
    fn a_verified_claim_outranks_an_unreachable_one() {
        let checked = [
            claim("a", dependency_false("no-abort")),
            claim("b", Verdict::Verified),
        ];
        assert!(matches!(aggregate(&checked).0, Verdict::Verified));
    }

    #[test]
    fn a_pair_where_every_claim_is_unreachable_keeps_the_reason() {
        let checked = [claim("a", dependency_false("no-abort"))];
        assert!(matches!(
            aggregate(&checked).0,
            Verdict::Unreachable {
                reason: Unreachability::DependencyFalse { .. }
            }
        ));
    }

    /// The claim checker on a live solver.
    #[cfg(feature = "cvc5-lib")]
    mod on_a_solver {
        use super::*;
        use crate::debug::smtout::{replay, SmtOut, SmtWriter};
        use crate::util::smtsolver::cvc5lib::Cvc5LibBackend;
        use crate::util::smtsolver::recording::test::CountingBackend;
        use crate::util::smtsolver::RecordingSolver;

        fn smt(text: &str) -> SmtExpr {
            SmtExpr::Atom(text.to_string())
        }

        /// `invariant` on the lemma `x > 5`, with the parts `x > 3` and `x > 100`.
        fn invariant_on_a_lemma() -> ClaimQuery {
            ClaimQuery {
                name: "invariant".into(),
                dependencies: vec![("my-lemma".into(), smt("(assert (> x 5))"))],
                negated: smt("(assert (not (and (> x 3) (> x 100))))"),
                parts: vec![
                    (state_relation_part("a"), smt("(assert (not (> x 3)))")),
                    (state_relation_part("b"), smt("(assert (not (> x 100)))")),
                ],
            }
        }

        fn checked_on_a_pair(claim: &ClaimQuery) -> (ClaimVerdict, usize, tempfile::TempDir) {
            let (checked, queries, dir, exploration) = checked_on(claim, &[]);
            assert_eq!(
                exploration, 0,
                "the exploration solver answers no terminal query"
            );
            (checked, queries, dir)
        }

        /// `claim` on a pair that asserts `pair` on top of `x`, with a recording solver over a
        /// counting backend. Every terminal query must be the first `check-sat` on its own
        /// solver; the last value is the number of `check-sat`s of the exploration solver.
        fn checked_on(
            claim: &ClaimQuery,
            pair: &[&str],
        ) -> (ClaimVerdict, usize, tempfile::TempDir, usize) {
            let dir = tempfile::tempdir().unwrap();
            std::fs::create_dir_all(Layout::Plain.path(dir.path(), "models")).unwrap();
            let backend = CountingBackend::new(Cvc5LibBackend::new(true, None));
            let mut solver = RecordingSolver::new(&backend).unwrap();
            solver.write_smt(smt("(set-logic ALL)")).unwrap();
            solver.write_smt(smt("(declare-const x Int)")).unwrap();
            solver.push().unwrap();
            for assertion in pair {
                solver.write_smt(smt(assertion)).unwrap();
            }
            let mut queries = 0;
            let writer =
                SmtWriter::new(dir.path(), Layout::Plain, SmtOut::All, String::new()).unwrap();
            let out = PairOut {
                out_dir: dir.path(),
                layout: Layout::Plain,
                smt: writer.pair("1/1".into(), "#1.1".into()),
            };
            let checked = check_claim(
                &mut solver,
                claim,
                aborts(false, false),
                &out,
                "1.1.invariant",
                &mut queries,
            )
            .unwrap();
            solver.pop().unwrap();
            let exploration = backend.assert_terminal_queries_fresh();
            assert_eq!(
                backend.fresh_solvers(),
                queries,
                "one fresh solver per query"
            );
            (checked, queries, dir, exploration)
        }

        /// Story 36: every terminal query of the check has its own file, with one `check-sat`,
        /// and the file alone gives the answer in its header.
        #[test]
        fn each_terminal_query_has_a_file_that_gives_its_answer() {
            let claim = ClaimQuery {
                negated: smt("(assert (not (> x 3)))"),
                ..invariant_on_a_lemma()
            };
            let (_, queries, dir, _) = checked_on(&claim, &["(assert (< x 0))"]);
            let pair = dir.path().join("smt/1/1");
            let mut names: Vec<String> = std::fs::read_dir(&pair)
                .unwrap()
                .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
                .collect();
            names.sort();
            assert_eq!(
                names,
                [
                    "invariant.deps-1.smt2",
                    "invariant.deps.smt2",
                    "invariant.smt2"
                ]
            );
            assert_eq!(names.len(), queries);
            for name in names {
                let (got, recorded) = replay(&pair.join(&name));
                assert_eq!(got, recorded, "{name}");
            }
            assert!(dir.path().join("smt/base.smt2").is_file());
        }

        /// The dependency-vacuity check and the search for the false dependency each run on
        /// a fresh solver: a lemma false on the pair makes the claim unreachable.
        #[test]
        fn a_dependency_false_on_the_pair_is_found_on_fresh_solvers() {
            let claim = ClaimQuery {
                negated: smt("(assert (not (> x 3)))"),
                ..invariant_on_a_lemma()
            };
            let (checked, queries, _dir, exploration) = checked_on(&claim, &["(assert (< x 0))"]);
            assert_eq!(exploration, 0);
            assert!(
                matches!(
                    &checked.verdict,
                    Verdict::Unreachable {
                        reason: Unreachability::DependencyFalse { dependency }
                    } if dependency == "my-lemma"
                ),
                "{:?}",
                checked.verdict
            );
            // the goal, the dependencies alone, then the lemma alone
            assert_eq!(queries, 3);
        }

        /// The old lockstep loop checked each state relation after the claim's dependencies were
        /// popped, so `a` failed where the lemma is false.
        #[test]
        fn the_parts_are_checked_under_the_claims_dependencies() {
            let (checked, queries, dir) = checked_on_a_pair(&invariant_on_a_lemma());
            assert!(matches!(checked.verdict, Verdict::GoalFails { .. }));
            assert!(checked.model.is_some());
            let parts: Vec<(&str, &str)> = checked
                .parts
                .iter()
                .map(|p| (p.name.as_str(), p.verdict.slug()))
                .collect();
            assert_eq!(
                parts,
                [
                    ("state-relation a", "verified"),
                    ("state-relation b", "goal-fails")
                ]
            );
            assert!(checked.parts[1].model.is_some());
            assert_eq!(queries, 3);
            let model =
                Layout::Plain.path(dir.path(), "models/1.1.invariant.state-relation-b.smt2");
            assert!(model.exists(), "{}", model.display());
        }

        #[test]
        fn a_verified_claim_checks_no_part() {
            let claim = ClaimQuery {
                negated: smt("(assert (not (> x 3)))"),
                ..invariant_on_a_lemma()
            };
            let (checked, queries, _dir) = checked_on_a_pair(&claim);
            assert!(matches!(checked.verdict, Verdict::Verified));
            assert!(checked.parts.is_empty());
            // the goal, then the dependencies alone
            assert_eq!(queries, 2);
        }
    }
}
