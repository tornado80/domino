// SPDX-License-Identifier: MIT OR Apache-2.0

//! The invariant marks of the viewer tree and the rows of its *Invariants* tab (ADR 0030
//! point 4, symbolic-execution story 43).
//!
//! A tree row shows one aggregate invariant mark: none when every invariant check on its path
//! is verified or unreachable, a red count when checks fail, an amber count when checks are
//! inconclusive. The *Invariants* tab lists each invariant once, with its verdict counts and
//! its failing paths. Both are computed here, not in the page, so that a test can check them
//! against the trace. Both viewers embed the result as JSON.
//!
//! The invariant checks of a path are:
//! * on a one-sided run (`--game`, `--package`), every claim: each claim is an invariant of
//!   the subject;
//! * on a game hop, each state-relation part of the `invariant` claim. The claims themselves
//!   (`invariant` too) are the core claims and keep their own marks in the tree.
//!
//! A part has a recorded verdict only where its claim failed. Where the `invariant` claim is
//! verified or unreachable, each of its parts has the claim's verdict. Where the claim failed
//! and a part has no verdict, the part was not checked, and it is not counted.

use std::collections::BTreeMap;

use serde_derive::Serialize;

use crate::debug::claims::ClaimGoalView;
use crate::debug::driver::{ClaimVerdict, Verdict};
use crate::debug::lockstep_run::VerdictCounts;
use crate::debug::lockstep_viewer::RelationFailure;

/// The claim whose parts are the invariant checks of a game hop.
const INVARIANT_CLAIM: &str = "invariant";

/// Where the invariant checks of a run come from.
#[derive(Debug, Clone, Copy)]
pub enum InvariantSource<'a> {
    /// A game hop: the parts of the `invariant` claim, as `goals` lists them.
    Hop { goals: &'a [ClaimGoalView] },
    /// A one-sided run: every claim is an invariant of `owner` (the page's subject).
    OneSided { owner: &'a str },
}

/// The aggregate mark of one tree row. Only rows with a failing or inconclusive check have one.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct PathMark {
    pub goal_fails: usize,
    pub inconclusive: usize,
}

/// One invariant, once: what it is, how its checks fared, and where it failed.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct InvariantRow {
    pub name: String,
    pub owner: String,
    pub counts: VerdictCounts,
    /// The paths where it failed or was inconclusive, in path order.
    pub failing: Vec<RelationFailure>,
}

/// What the page embeds at `__INVARIANTS_JSON__`.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize)]
pub struct InvariantView {
    /// By path id (`1.2` for a sequential pair, `J3` for a joint path).
    pub marks: BTreeMap<String, PathMark>,
    /// In the order the run first checks them.
    pub invariants: Vec<InvariantRow>,
}

impl InvariantView {
    /// The view of `paths`, each a path id and what the claims said about it, in tree order.
    pub fn of<'p>(
        paths: impl IntoIterator<Item = (&'p str, &'p [ClaimVerdict])>,
        source: InvariantSource<'_>,
    ) -> Self {
        let mut view = Self::default();
        for (path, claims) in paths {
            let mut mark = PathMark::default();
            for (name, owner, verdict) in checks_of(claims, source) {
                match verdict {
                    Verdict::GoalFails { .. } => mark.goal_fails += 1,
                    Verdict::Inconclusive { .. } => mark.inconclusive += 1,
                    _ => {}
                }
                view.row(name, owner).add(path, verdict);
            }
            if mark != PathMark::default() {
                view.marks.insert(path.to_string(), mark);
            }
        }
        view
    }

    fn row(&mut self, name: &str, owner: &str) -> &mut InvariantRow {
        let at = match self
            .invariants
            .iter()
            .position(|r| r.name == name && r.owner == owner)
        {
            Some(at) => at,
            None => {
                self.invariants.push(InvariantRow {
                    name: name.to_string(),
                    owner: owner.to_string(),
                    counts: VerdictCounts::default(),
                    failing: Vec::new(),
                });
                self.invariants.len() - 1
            }
        };
        &mut self.invariants[at]
    }
}

impl InvariantRow {
    fn add(&mut self, path: &str, verdict: &Verdict) {
        self.counts.bump(verdict);
        if verdict.is_failure() {
            self.failing.push(RelationFailure {
                pair: path.to_string(),
                verdict: verdict.slug(),
            });
        }
    }
}

/// Each invariant check of one path: its name, its owner and its verdict.
fn checks_of<'c>(
    claims: &'c [ClaimVerdict],
    source: InvariantSource<'c>,
) -> Vec<(&'c str, &'c str, &'c Verdict)> {
    match source {
        InvariantSource::OneSided { owner } => claims
            .iter()
            .map(|c| (c.claim.as_str(), owner, &c.verdict))
            .collect(),
        InvariantSource::Hop { goals } => {
            let Some(claim) = claims.iter().find(|c| c.claim == INVARIANT_CLAIM) else {
                return Vec::new();
            };
            part_names(goals)
                .filter_map(|name| part_verdict(claim, name).map(|v| (name, INVARIANT_CLAIM, v)))
                .collect()
        }
    }
}

fn part_names(goals: &[ClaimGoalView]) -> impl Iterator<Item = &str> {
    goals
        .iter()
        .filter(|g| g.claim == INVARIANT_CLAIM)
        .flat_map(|g| g.parts.iter().map(|p| p.name.as_str()))
}

/// The verdict of the part `name` of the `invariant` claim; `None` when it was not checked.
fn part_verdict<'c>(claim: &'c ClaimVerdict, name: &str) -> Option<&'c Verdict> {
    if !claim.verdict.is_failure() {
        return Some(&claim.verdict);
    }
    claim
        .parts
        .iter()
        .find(|p| p.name == name)
        .map(|p| &p.verdict)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::debug::claims::PartGoalView;
    use crate::debug::driver::PartVerdict;

    fn fails() -> Verdict {
        Verdict::GoalFails {
            model: String::new(),
        }
    }

    fn goals(parts: &[&str]) -> Vec<ClaimGoalView> {
        vec![ClaimGoalView {
            claim: "invariant".to_string(),
            dependencies: Vec::new(),
            smt: String::new(),
            parts: parts
                .iter()
                .map(|p| PartGoalView {
                    name: p.to_string(),
                    smt: String::new(),
                })
                .collect(),
        }]
    }

    fn invariant(verdict: Verdict, parts: &[(&str, Verdict)]) -> ClaimVerdict {
        ClaimVerdict {
            parts: parts
                .iter()
                .map(|(n, v)| PartVerdict {
                    name: n.to_string(),
                    verdict: v.clone(),
                    model: None,
                })
                .collect(),
            ..ClaimVerdict::of("invariant", verdict)
        }
    }

    #[test]
    fn a_hop_row_counts_the_failing_parts_of_invariant_and_not_the_core_claims() {
        let g = goals(&["state-relation a", "state-relation b"]);
        let p1 = vec![
            ClaimVerdict::of("same-output", fails()),
            invariant(
                fails(),
                &[("state-relation a", fails()), ("state-relation b", fails())],
            ),
        ];
        let p2 = vec![invariant(Verdict::Verified, &[])];
        let view = InvariantView::of(
            [("1.1", p1.as_slice()), ("1.2", p2.as_slice())],
            InvariantSource::Hop { goals: &g },
        );
        assert_eq!(
            view.marks,
            BTreeMap::from([(
                "1.1".to_string(),
                PathMark {
                    goal_fails: 2,
                    inconclusive: 0
                }
            )])
        );
        let a = &view.invariants[0];
        assert_eq!(
            (a.name.as_str(), a.owner.as_str()),
            ("state-relation a", "invariant")
        );
        assert_eq!((a.counts.verified, a.counts.goal_fails), (1, 1));
        assert_eq!(a.failing.len(), 1);
        assert_eq!(a.failing[0].pair, "1.1");
        assert_eq!(view.invariants.len(), 2);
    }

    #[test]
    fn a_part_with_no_verdict_under_a_failed_claim_is_not_counted() {
        let g = goals(&["state-relation a", "state-relation b"]);
        let p = vec![invariant(
            Verdict::Inconclusive { model: None },
            &[("state-relation b", Verdict::Inconclusive { model: None })],
        )];
        let view = InvariantView::of([("J1", p.as_slice())], InvariantSource::Hop { goals: &g });
        assert_eq!(
            view.marks["J1"],
            PathMark {
                goal_fails: 0,
                inconclusive: 1
            }
        );
        assert_eq!(view.invariants.len(), 1);
        assert_eq!(view.invariants[0].name, "state-relation b");
    }

    #[test]
    fn every_claim_of_a_one_sided_run_is_an_invariant_of_the_subject() {
        let p = vec![
            ClaimVerdict::of("inv-a", fails()),
            ClaimVerdict::of("inv-b", Verdict::Verified),
        ];
        let view = InvariantView::of(
            [("J1", p.as_slice())],
            InvariantSource::OneSided {
                owner: "game invariants of G",
            },
        );
        assert_eq!(
            view.marks["J1"],
            PathMark {
                goal_fails: 1,
                inconclusive: 0
            }
        );
        assert_eq!(view.invariants[1].owner, "game invariants of G");
        assert_eq!(view.invariants[1].counts.verified, 1);
    }

    #[test]
    fn a_run_with_no_invariant_claim_has_no_marks() {
        let g = goals(&[]);
        let p = vec![ClaimVerdict::of("same-output", fails())];
        let view = InvariantView::of([("1.1", p.as_slice())], InvariantSource::Hop { goals: &g });
        assert_eq!(view, InvariantView::default());
    }
}
