# Story 35 — Every terminal query runs on a fresh solver

**Epic:** `epic-terminal-verdicts-on-a-fresh-solver.md` (read `00-overview.md` first).
**Branch:** `amir/easycrypt-export`
**Depends on:** nothing (story 34 makes it faster; do 34 first).
**Blocks:** 36.
**Decisions:** grilling of 2026-10-28 to 2026-11-30, Questions 1′, 4, 5, 6, 9, 10.

A **debugger** story, Rust only. Test-first.

---

## 1. Why this story exists

On Full4WHS hop 13 `Reveal`, joint path J6 (the `Eval` path where `PRF.PRF[(kid,x)]` is `None` and
`H[kid] = Some(false)`), the claims `game-invariant!dishonest-PRF-values!H7_1_1_0!` and `!H7_1_1_1!`
are **inconclusive** in an all-claims run and in a lockstep run, but verified in a single-claim run
and by `prove`.

One cvc5 serves the whole oracle run. Before the goal, the pair-vacuity check runs on the same
solver. It makes 176 E-matching instances over the 38 quantified game invariants. After that, CEGQI
makes no new instance for the goal (`QUANTIFIERS_INST_CBQI_PROP` stays at 2), and cvc5 answers
`unknown`. The same goal on a fresh solver is `unsat` in 0.1 s.

Measured on the J6 transcript (91 queries): on a fresh solver with the live stack only, **every fork
and vacuity query gives the same answer, and only the goal changes (`unknown` → `unsat`)**. Fully
fresh solving costs 2.4× CPU, so the forks stay incremental.

The fault is one-directional: state from an earlier `check-sat` can turn `unsat` into `unknown`,
never the reverse. So a polluted terminal query gives a false inconclusive (the goal), a false
"verified" (a dependency-vacuity check that should be `unsat`), or a wrong diagnosis (a part).

## 2. Inherited

- `src/util/smtsolver/mod.rs`: `SmtSolverBackend` (`new_smtsolver`, `new_smtsolver_with_transcript`)
  and `SmtSolver` (`write_smt`, `push`, `pop`, `check_sat`, `get_model`, `set_option`, `close`).
  Implementations: `process.rs` (`Communicator`), `cvc5lib.rs` (`Cvc5LibSolver`); the test fake
  `ResourceOutBackend` (`driver.rs:2874`). The solver does not record its stack, and cvc5 has no
  clone API.
- `src/debug/claims.rs:376` `check_claim`: (1) a dependency false by the terminals settles it without
  the solver; (2) push the dependencies, push the negated goal, `check-sat`; (3) after `unsat`, the
  dependency-vacuity check; (4) after a failure, `check_parts` in the same dependency frame.
  `claims.rs:447` `check_negated` is the single seam for every negated goal.
- `check_claim` callers: `driver.rs:1225`, `claims.rs:544`, `claims.rs:797`, `lockstep.rs:1242`,
  `side.rs:302`.
- The pair-vacuity check: `lockstep.rs:1206` `check_pair` (lockstep), the sequential pair check in
  `driver.rs`, and `side.rs:287` (one-sided).
- The solver is made in `driver.rs:908–920`, `lockstep_run.rs:949–960`, `side_run.rs:433–437`, with
  `tlimit-per` from `--timeout`.
- `easycrypt prove` runs these engines: `tactics/mod.rs` calls `run_lockstep_command`,
  `run_side_command` and `run_pkg_command`.

## 3. Work to do

### 3.1 The recording solver

A wrapper around the backend's solver, in `util/smtsolver`:

- It forwards every `write_smt`, `push`, `pop` and `set_option` to the exploration solver, and it
  records the live frames (a `pop` drops the top frame) and the options.
- It has one new operation, `fresh()`. It gives a new solver from the same backend, with the same
  options, loaded with the live stack as flat assertions, with no `push`.
- It owns what it needs to make that solver (the backend, or a handle to it). No caller passes the
  backend, the base text or the path text to the claims seam.
- It implements `SmtSolver`, so the code that drives the exploration solver does not change.

The memory cost is the live stack: about 0.4 MB on hop 13 after story 34.

### 3.2 The terminal queries

Each terminal query runs on its own `fresh()` solver, and its `check-sat` is the **first and only**
one on that solver:

| Query | Where | Verdict it gives |
|---|---|---|
| Pair-vacuity check | `lockstep.rs` `check_pair`, the sequential pair check, `side.rs:287` | `unsat` → pair infeasible |
| Negated goal | `check_negated` | `unsat` verified, `sat` fails, `unknown` inconclusive |
| Dependency-vacuity check | `check_claim` step 3 | `unsat` → dependency false |
| Each part | `check_parts` | which conjunct fails |

The claim's dependencies are asserted on the fresh solver, after the live stack, exactly where the
exploration solver had them. A model of a failing query comes from that fresh solver.

The 5 call sites of `check_claim` do not change, apart from the type bound of the solver.

### 3.3 What does not change

- The fork queries (branch, unwrap, assert, branches-differ) stay on the exploration solver.
- The dependencies stay where they are today (Question 3): a single-claim run keeps its own
  dependencies in the base frame; an all-claims run keeps only the shared assumptions.
- The verdict kinds, the report format and the viewers. There is no new status field and no new
  flag: a reader of the report cannot tell, and need not tell, that a query ran fresh.
- `--transcript` is the exact replay of the exploration solver. It does not contain the fresh
  queries (story 36 writes those).

### 3.4 The time budget

Measure before and after, on the same machine:

- all-claims `debug` on every oracle of hop 13 (both strategies): at most **1.5×** today's wall time;
- `easycrypt prove` on Full4WHS: at most **1.2×**.

If a ratio breaks, do not make the queries parallel in this story. Write the numbers in the
report, and the owner decides on a follow-up story for parallel fresh queries.

## 4. Rejected alternatives

- **Fresh for every query, like `prove`:** 2.4× CPU on J6 to fix a fault that only the terminal
  queries have.
- **Keep incremental, and retry an `unknown` goal on a fresh solver:** two code paths; a verified
  pair hides its first `unknown`; the file and the run can differ.
- **The callers pass a `GoalQuery { backend, base_text, path_text }`:** 5 call sites in 4 files must
  build the text, each with its own push/pop structure. Two copies of "what is live" can drift, which
  is the fault of the exported files today.
- **`fresh_from(&solver)` in each backend:** the replay logic is copied into 2 backends and the fake.
- **One fresh solver for each claim, follow-ups with push/pop:** a polluted dependency-vacuity check
  reports "verified" for a vacuous claim.
- **One fresh solver for each pair:** the bug comes back for the second and later claims.
- **The pair-vacuity check on the exploration solver:** it is the query that polluted the solver.
- **A "fresh or not" mode flag, so that the EasyCrypt debugger keeps incremental solving:** state
  leaking out of its owner.

## 5. Tests first

- [ ] Red: on a small test project with a quantified game invariant, an all-claims run gives the
      same verdict for each claim as single-claim runs of each claim. (If no small project
      reproduces the pollution, the hop-13 check of §6 is the regression and the unit tests below
      carry the mechanism.)
- [x] Unit, the recorder: after `write_smt a; push; write_smt b; pop; push; write_smt c`, `fresh()`
      loads exactly `a, c`, flat, with the options set before (`tlimit-per`, `produce-models`).
- [x] Unit, a counting fake backend: every `check-sat` of a terminal query (vacuity, goal,
      dependency vacuity, part) is the first `check-sat` on its solver; the exploration solver gets
      only fork queries.
- [x] A failing claim still gets its model file under `models/`, from the fresh solver.
- [x] `side.rs` (one-sided, `--game` and `--package`) uses fresh solvers for its vacuity check and its
      claims.
- [x] Every verdict of every existing `debug` test is unchanged.

## 6. Acceptance criteria

- [ ] All tests of §5 green.
- [ ] Full4WHS hop 13 `Reveal`: `dishonest-PRF-values` for `H7_1_1_0` and `H7_1_1_1` is
      **verified** on J6 (lockstep) and 6.1 (sequential), in single-claim and all-claims runs.
- [ ] No verdict of the 13 oracles of hop 13 (both strategies) goes from verified to another verdict.
      `easycrypt debug` (relational, `--game H7`) gives the same or better verdicts, and
      `easycrypt prove` on Full4WHS gives the same or better scripts (no new admit).
- [ ] The time ratios of §3.4, with the measured numbers in the implementation report.
- [ ] CRAP gate of `implement` on the diff: no touched function over budget. `check_claim` gets a test
      at the seam before it is edited.
- [x] `cargo build/test/clippy --workspace`, with and without `--features cvc5-lib`: clean.

## 7. How to verify

```bash
cd ~/Research/ec4whs/4WHS
$D debug --theorem Full4WHS --gamehop 13 --oracle Reveal              # 6.1: both verified
$D debug --theorem Full4WHS --gamehop 13 --oracle Reveal --lockstep   # J6: both verified
time $D debug --theorem Full4WHS --gamehop 13                          # compare with before
```
