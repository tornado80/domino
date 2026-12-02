# Story 36: implementation report. One SMT file for each terminal query

A debugger story on branch `amir/easycrypt-export`, Rust only, test-first.

## Result

Every terminal query of a debug run (the pair-vacuity check, a claim's negated goal, its
dependency-vacuity check, each dependency alone in the search for the false one, each part) now
has its own `.smt2` file. The file is written by the query itself, right after its `check-sat`,
from the text the fresh solver got: the recorder's options and live frames (`LiveStack`, the same
record `fresh()` loads), the query's assertions, and one `(check-sat)`. There is no
`:incremental`, no `push` and no `get-model`; `produce-models` is set as on every debug solver.
The header has the run identity, the pair, what the query is, `; answer: <sat|unsat|unknown>` (the
answer the run got) and the line to run it.

```text
smt/
  base.smt2                 level 0: the options and the base frame (written at the first query)
  J6/                       lockstep joint path          (sequential: smt/<L>/<R>/)
    vacuity.smt2
    <claim>.smt2            negated goal
    <claim>.deps.smt2       dependency-vacuity check
    <claim>.deps-<n>.smt2   dependency n alone (search for the false dependency)
    <claim>.part-<n>.smt2   part n
```

Modes: `failures` (default) writes the goals answered `sat` or `unknown` and every part (parts
are only asked for a failing claim); `all` every query; `deltas` every query without level 0
(`cat smt/base.smt2 smt/J6/<query>.smt2 | cvc5 --lang smt2 -`); `none` nothing. The fork queries
get no file. The one-sided runs still write no `smt/` tree (`PairFiles::none()`).

## What changed

- `src/util/smtsolver/recording.rs`: `FreshSolver::live() -> LiveStack` (options, frames);
  `LiveStack::{options_text, base, above_base, text}`.
- `src/debug/smtout.rs` (rewritten): `SmtOut` (with `covers(query, answer)`), `QueryKind` (file
  name and header text of each terminal query), `SmtWriter` (root, mode, header; writes
  `base.smt2` once, `OnceLock`), `PairFiles` (the files of one pair; `none()` writes nothing),
  `sequential_header`. The per-pair composition (`write_pair`, `write_left`, `left.smt2`, the
  `:incremental` preamble) is gone.
- `src/debug/lockstep_report.rs`: `LockstepSmtWriter` removed. `src/debug/driver.rs`:
  `GoalBlock`, `part_blocks`, `Checking::goals` removed.
- `src/debug/claims.rs`: one function, `ask`, runs a terminal query on a fresh solver and writes its
  file; `unsat_alone` and `Query::check_negated` go through it. `check_claim` / `check_claims` take
  a `PairOut { out_dir, layout, smt: PairFiles }` in place of `out_dir, layout`;
  `pair_infeasible` takes the pair's `PairFiles`.
- `src/debug/driver.rs` (sequential): the pair directory is `<lid>/<r>`; `handle_right_path` gets
  the `PairOut`. `src/debug/lockstep.rs`: `LockstepOptions::smt: Option<&SmtWriter>`, directory
  `J<n>`. `src/debug/side.rs`: `PairFiles::none()`.
- Viewers: the lockstep page (`lockstep_viewer.html`) links `smt/<J>/<claim>.smt2` for each claim
  whose file is on disk in the run's mode; the sequential page (`report.rs`) links
  `sequential/smt/<L>/<R>/<claim>.smt2` the same way.
- `crates/domino/src/cli.rs`: the `--smt` help text. `00-overview.md`: the Output row and a new
  **Solvers** row (exploration solver, fresh solvers, the files).

## Tests

| Test | What it checks |
|---|---|
| `recording::test::the_live_text_is_what_fresh_loads` | options, base and the frames above it, flat, after a push/pop |
| `smtout::tests::a_query_file_is_the_fresh_text_and_one_check_sat` | one `check-sat`, no `incremental`/`push`, header answer, options before `set-logic`; `base.smt2` is level 0; the `cvc5` binary gives the header answer |
| `smtout::tests::failures_covers_only_failing_goals_and_parts` | the mode table |
| `smtout::tests::deltas_leave_level_zero_to_base` | no level 0 in the file, the `cat` line; `base.smt2` + file replays to the header answer |
| `smtout::tests::none_writes_no_tree` | no `smt/` |
| `claims::tests::on_a_solver::each_terminal_query_has_a_file_that_gives_its_answer` | goal, dependency check, dependency alone: one file per query (count = queries), each replays to its answer |
| `driver::tests::each_terminal_query_has_a_file_that_gives_its_answer` | sequential, `--smt all`, hello-world: `smt/<L>/<R>/vacuity.smt2` for each pair, the goal file for each reachable pair; every file one `check-sat`, no `incremental`, replays to its answer (cvc5 binary) |
| `driver::tests::smt_deltas_files_reassemble_to_the_recorded_answers` | sequential `deltas`: `base.smt2` + file gives the header answer |
| `driver::tests::smt_tree_ids_match_the_trace`, `smt_failures_covers_only_failing_pairs`, `hello_world_same_output_is_all_green` | rewritten for the new layout |
| `lockstep_run::tests::each_terminal_query_of_a_joint_path_has_a_file_that_gives_its_answer` | lockstep (`Split`, `BadState`, `AbortDiff`), `all`: every file replays to its answer, each claim's goal file answers as its verdict (verified `unsat`, goal-fails `sat`, unreachable no file); `deltas` + `cat` gives exactly the answers of `all` |
| `lockstep_run::tests::smt_failures_writes_only_the_failing_joint_paths` | only failing joint paths get a directory, and in it only the failing claims' goal files, no vacuity file |
| `lockstep_viewer::tests::the_verdicts_link_each_claim_to_its_own_query_file`, `report::tests::the_pair_pane_links_each_claim_to_its_own_query_file` | the link templates match `QueryKind::Goal::file_name` |

The old tests that composed the per-pair file by hand (`emitted_pair_file_reproduces_the_recorded_verdict`,
`a_joint_path_smt_file_reproduces_the_recorded_verdicts`, the ignored
`emitted_pair_file_runs_under_the_cvc5_binary`) are replaced by the replay tests above, which run the
`cvc5` binary on every file. The replay helpers (`smtout::replay`, `replay_after`, `query_files`)
need `cvc5` on `PATH`.

Runs (after `source ~/.cache/domino/cvc5-lib-env.sh`, filtered):

| Command | Result |
|---|---|
| `cargo test --features cvc5-lib --lib -- debug:: game_invariant package_invariant lockstep gamehops story04 recording` | 322 passed, 2 ignored |
| `cargo test --lib -- debug:: game_invariant package_invariant lockstep gamehops story04 recording` | 227 passed, 2 ignored |
| `cargo test -p domino --features cvc5-lib --test debug_all_claims --test debug_game --test debug_package --test prove_claim --test prove_game` | 8, 6, 4, 8, 11 passed |
| `cargo clippy --workspace --all-targets`, with and without `--features cvc5-lib` | clean |

No verdict of an existing test changed.

## Complexity

The CRAP gate could not score: coverage ran (`.sdlc-workspace/crap-coverage.sh` on the touched
modules) but every `sdlc` git call fails on `bwrap: loopback: Failed RTM_NEWADDR` (the sandbox
problem of stories 34 and 35). By hand: `PairFiles::write` CC about 5, `SmtOut::covers` about 5,
`ask` straight-line; `check_claim` is unchanged in shape; the removed `write_pair`s (CC about 10
each) and `GoalBlock::render` are gone.

## Not done / deviations

- **Full4WHS hop 13 not run** (§6: `cvc5 <file>` on every file of `Reveal --smt all`, both
  strategies; the J6 / 6.1 `dishonest-PRF-values` files giving `unsat`; `easycrypt debug` on hop
  13): large-project runs are out of bounds for this session. Run §7 of the story by hand. The
  layout of `easycrypt debug` (relational) is the lockstep one by construction (same engine and
  writer), covered on `testdata/lockstep/rules`.
- **`failures` mode**: the story says "the failing or inconclusive queries and their parts". A
  vacuity or dependency check has no failing verdict, so it gets no file in this mode; every part
  of a failing claim gets one (a verified part included), since the parts are only asked for a
  failing claim.
- **`base.smt2` is written at the first terminal query**, from the recorder's level 0, so that
  `deltas` reassembles by construction. A run with no terminal pair has no `base.smt2`.
- **`left.smt2` is gone**: a `deltas` file carries everything above level 0, so the per-left-path
  delta is no longer needed for `cat`.
- **The file has no `(get-model)`**: the model of a failing query is in `models/` already, and
  `get-model` after `unsat` is an error that would make `cvc5 <file>` exit non-zero.
- **The viewers' "Copy runnable query" button** still composes its text in JavaScript from the
  trace (base frame, paths, check blocks); only the links to the files changed.
