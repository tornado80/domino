# Idea — the unsat core of the goal replaces the vacuity checks

**Status:** captured, not planned. Future work of the epic
`docs/stories/symbolic-execution/epic-terminal-verdicts-on-a-fresh-solver.md` (Question 6′ of the
grilling of 2026-10-28 to 2026-11-30). The owner kept the separate vacuity check for now.
**Area:** `domino debug`, `domino easycrypt debug` (the terminal checks of `src/debug/claims.rs`,
`src/debug/lockstep.rs`, `src/debug/side.rs`).

---

## 1. The idea

Today a terminal pair can send three kinds of solver query for one claim (after story 35, each on
its own fresh solver):

1. the **pair-vacuity check**: base ∧ both paths ∧ return constraints. `unsat` gives the verdict
   "pair infeasible";
2. the **negated goal** of the claim;
3. the **dependency-vacuity check**, after an `unsat` goal: base ∧ paths ∧ the claim's
   dependencies. `unsat` gives the verdict "dependency false".

The idea: name three groups of assertions with `:named` (base + paths, the claim's dependencies,
the negated goal), set `produce-unsat-cores`, and read `get-unsat-core` after an `unsat` goal.
**One** query then gives all three verdicts:

| The unsat core of the goal query contains | Verdict |
|---|---|
| the negated goal | verified |
| no goal, but a dependency | dependency false |
| only base + paths | pair infeasible |

Queries 1 and 3 go away.

## 2. Why it is sound

A core is a subset of the assertions that is itself unsatisfiable. If the core does not contain the
negated goal, then base ∧ paths (∧ dependencies) is unsatisfiable without the goal, so the proof is
vacuous. This direction is a proof.

The other direction is not: cvc5 does not promise a minimal core. A core can contain the goal when
the pair is infeasible. The pair then shows "verified", which is the same result as no vacuity
check. It is never a false "infeasible".

## 3. Evidence

The 26 trace files of `4WHS/_build/debug/Full4WHS/` (hop 13, 13 oracles, lockstep and sequential,
2026-10-27):

| | Count |
|---|---|
| Terminal pairs (one pair-vacuity check each) | 205 |
| Vacuity `sat` | 0 (impossible: the base has 38 quantifiers, so cvc5 answers `unknown` at most) |
| Vacuity `unsat` (verdict `pair-infeasible`) | 0 |
| "dependency false" verdicts | 4167, all from `false_by_terminals`, none from the solver |

On this data the pair-vacuity check costs one query for each pair and gives no verdict. It was also
the query that polluted the incremental solver in the J6 bug (176 E-matching instances). The data
covers one hop of one project: a project with quantifier-free invariants can get `unsat` there.

## 4. Prior art

- Dafny `--warn-contradictory-assumptions` (v4.4): a warning when a proof finishes without the goal,
  from the unsat cores of proof dependencies —
  <https://dafny.org/blog/2023/10/27/proof-dependencies/>
- Static coverage in deductive verification (coverage is dual to vacuity) —
  <https://assets.amazon.science/23/88/b50d4c6a4611884acd9277330dbc/scipub-approval152134-40561952-static-coverage-in-deductive-software-verification.pdf>
- Verus: "if an assertion's tracking variable is not in the unsat core, it was proved without the
  goal" — <https://github.zuike.workers.dev/verus-lang/verus/pull/2307/files>
- cvc5 unsat cores with named assertions —
  <https://cvc5.github.io/tutorials/beginners/outputs.html>; the default cores use SAT solving
  under assumptions, and only `check-unsat-cores` is marked expensive —
  <https://dyn.manpages.debian.org/testing/cvc5/cvc5.1.en.html>

## 5. Open questions before it is planned

- The cost of `produce-unsat-cores` on our quantified goal queries. Not measured.
- Do the `:named` wrappers change cvc5's preprocessing, and so the verdicts? Measure on hop 13.
- Where the names live: inside `check_negated` (the single seam), so that no caller knows about
  cores.
- The per-query files of story 36 would then hold one goal query and no vacuity files.
