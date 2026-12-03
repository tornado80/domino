# Story 35: implementation report. Every terminal query runs on a fresh solver

A debugger story on branch `amir/easycrypt-export`, Rust only, test-first.

## Result

The exploration solver of every debug run (`debug`, `debug --lockstep`, `debug --game`,
`debug --package`, and the EasyCrypt listings, which run the same engines) is now a
`RecordingSolver`. It forwards every command to the backend's solver and records the live stack.
Every terminal query runs on its own `fresh()` solver, and its `check-sat` is the first and only
one there:

| Query | Where |
|---|---|
| Pair-vacuity check | `claims::pair_infeasible`, called by `driver.rs` (sequential `check_pair`), `lockstep.rs` `check_pair`, `side.rs` `check` |
| Negated goal | `claims::Query::check_negated` |
| Dependency-vacuity check, and the search for the false dependency | `claims::unsat_alone` (from `check_claim` and `dependency_false_here`) |
| Each part | `claims::Query::check_parts` |

The fresh solver gets the options set on the exploration solver, then the live stack as flat
text, then the claim's dependencies, then the query. A model of a failing query comes from that
fresh solver. The fork queries (branch, unwrap, assert, branches-differ, left reachability) stay on
the exploration solver. `--transcript` still records the exploration solver only. No verdict kind,
report field or flag changed.

## What changed

- `src/util/smtsolver/recording.rs` (new):
  - `trait FreshSolver: SmtSolver { type Fresh; fn fresh(&self) }`.
  - `RecordingSolver<'b, B>`: holds `&B`, the inner solver, the live frames as text (a `pop`
    drops the top frame; level 0 is never dropped) and the options (each key once, last value
    wins). `write_smt`, `fmt::Write`, `push`, `pop`, `set_option` forward and record;
    `check_sat`, `get_model`, `close` only forward. The text forwarded to the exploration solver
    is the same as before, so transcripts are byte-identical.
  - Test fakes (`cfg(test)`): `LogBackend` (logs every command) and `CountingBackend<B>` (wraps a
    real backend, records for each `check-sat` its solver and how many that solver answered
    before; `assert_terminal_queries_fresh`).
- `src/debug/claims.rs`: `check_claim` and `check_claims` take `S: FreshSolver`. `check_claim` no
  longer pushes or pops the exploration solver; the goal and part checks are methods of a small
  `Query` (solver, dependencies, output dir, layout); `unsat_alone` and `pair_infeasible` are the
  one place a fresh solver answers an `unsat`-or-not question.
- `src/debug/driver.rs`, `lockstep.rs`, `side.rs`: the bound `SmtSolver` becomes `FreshSolver`
  on the engines; the pair-vacuity check calls `pair_infeasible`. The 5 `check_claim` call sites
  are unchanged.
- `src/debug/driver.rs`, `lockstep_run.rs`, `side_run.rs`: the solver is made with
  `RecordingSolver::new` / `with_transcript` instead of `backend.new_smtsolver*`.

## Tests

| Test | What it checks |
|---|---|
| `recording::test::fresh_loads_the_live_stack_flat_with_the_options` | after `a; push; b; pop; push; c` with `tlimit-per` and `produce-models`, `fresh()` loads exactly the options, `a`, `c`, no `push` |
| `recording::test::a_pop_at_level_zero_keeps_the_base` | the base survives a stray `pop` |
| `recording::test::each_fresh_solver_answers_one_check_sat` | the counting fake itself |
| `claims::tests::on_a_solver::*` (changed helper `checked_on`) | written red first: every `check-sat` of `check_claim` (goal, parts, dependency check) is on a fresh solver, one solver per query, none on the exploration solver; the part models are still written under `models/` |
| `claims::tests::on_a_solver::a_dependency_false_on_the_pair_is_found_on_fresh_solvers` | the dependency-vacuity check and the search for the false lemma run on fresh solvers |
| `driver::story19_tests::every_terminal_query_runs_on_a_fresh_solver` | sequential all-claims run (`Branch`, `AbortDiff`): fresh solvers = claim queries + pairs (vacuity); the exploration solver's `check-sat`s + pairs = the exploration count |
| `lockstep_run::tests::every_terminal_query_of_a_lockstep_run_runs_on_a_fresh_solver` | kem-dem `PKDEC`, lockstep |
| `side_run::tests::every_terminal_query_of_a_game_run_runs_on_a_fresh_solver` | one-sided `--game` (`testdata/debug/se25`, process backend) |
| `pkg_run::tests::every_terminal_query_of_a_package_run_runs_on_a_fresh_solver` | one-sided `--package` (`testdata/debug/se29`, process backend) |

Runs (after `source ~/.cache/domino/cvc5-lib-env.sh`, filtered):

| Command | Result |
|---|---|
| `cargo test --features cvc5-lib --lib -- debug:: game_invariant package_invariant lockstep gamehops story04 recording` | 314 passed, 3 ignored |
| `cargo test --lib -- debug:: game_invariant package_invariant lockstep gamehops recording` | 216 passed, 2 ignored |
| `cargo test -p domino --features cvc5-lib --test debug_all_claims --test debug_game --test debug_package --test prove_claim --test prove_game` | 8, 6, 4, 8, 11 passed |
| `cargo clippy --workspace --all-targets`, with and without `--features cvc5-lib` | clean |

No assertion on a verdict of an existing test changed.

## Complexity

The CRAP gate was not run (the sandbox problem of story 34). By hand: `check_claim` went down
(its push/pop branches are gone; CC about 6); `check_negated` keeps its 3-arm match; the new
functions are straight-line or one loop.

## Not done / deviations

- **The red all-claims vs single-claim test on a small project with a quantified invariant** was
  not written: no small fixture reproduces the pollution, as §5 allows. The mechanism is carried by
  the counting tests; the existing `a_single_claim_run_is_the_all_claim_run_with_its_dependencies_moved_to_the_frame`
  still passes. The hop-13 check of §7 is the regression and must be run by hand.
- **Full4WHS hop 13 `Reveal`, J6 / 6.1: fixed** (run 2026-12-03 on `~/ec4whs/4WHS-prf-mac`,
  release build of `cea567ff`). `dishonest-PRF-values` for `H7_1_1_0` and `H7_1_1_1` is
  **verified** on 6.1 (sequential) and J6 (lockstep), in all-claims and single-claim (`--claim`)
  runs:

  | Run | 6.1 / J6 | All pairs | Wall time |
  |---|---|---|---|
  | all-claims, sequential | 6.1 verified (1.95 s) | 10 verified, 0 goal-fails, 0 inconclusive | 14.2 s |
  | all-claims, `--lockstep` | J6: every claim verified (1.71 s) | J5–J7 verified, the rest unreachable | 21.3 s |
  | `--claim …!H7_1_1_0!`, sequential / lockstep | verified (0.32 s / 0.46 s) | | |
  | `--claim …!H7_1_1_1!`, sequential / lockstep | verified (0.56 s / 0.67 s) | | |

  The criterion is ticked. Still not run: the 13 oracles of hop 13 (both strategies),
  `easycrypt debug`, `easycrypt prove`, and **the time ratios of §3.4** (no before-timing taken).
  Those criteria stay unticked.
- The pair-vacuity check in the lockstep and one-sided engines is not counted in any query counter
  (as before). In the sequential driver it is still counted under `exploration`, although it now
  runs on a fresh solver.
- Options are replayed on the fresh solver before the stack, in the order first set, whatever
  point of the stack they were set at. All callers set them before the base frame.
