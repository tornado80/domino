# Story 46: implementation report. An equivalence assumes the invariants; a theorem run checks them first

A prover story on branch `amir/easycrypt-export`, Rust only. ADR 0031.

## Result

Commits: `cdd87631` (the change, tests, fixture, docs), `64a56cca` (review fixes), then this report.

- Equivalence (`src/gamehops/equivalence/verify_fn.rs`, `src/debug/claims.rs`): no package, game
  or subgame invariant claim, in the start group and in the oracle groups, in `prove` and in
  `debug` (obligation set and core set). `core_claims` lost its `generated` parameter. The base
  frame (old-state assertions) and the new-state assumptions (`assumes_new_state_invariants`,
  `claim_own_dependency_names`) do not change.
- `src/project/mod.rs`, `Project::prove`: new `hop_compositions` (compositions of the selected
  equivalence and hybrid hops, sorted, each once) and `check_hop_invariants`. A theorem run (no
  `--gamehop`, `--oracle`, `--claim`, `--injective-randmap`) and a run with `--check-invariants`
  do plain `prove_game` for each composition that has an invariant, before the hops. The first
  failure stops the run. Any other run prints the line. The up-front template proofs are gone
  from this path (`required_package_invariants` and `packages_with_invariants` are removed);
  `--package P` still calls `prove_package_invariants`. New helper `hop_equivalence` removes the
  duplicate Equivalence and Hybrid arms.
- `src/game_invariant/prove.rs`: new `invariant_count`, `compositions_with_invariants`,
  `unchecked_line`. Line text: `assumes N invariants, not checked in this run; domino prove --game
  C (C in: <list>) or --gamehop N --check-invariants checks them`.
- `src/project/error.rs`: new variant `GameInvariant` (transparent).
- CLI: new flag `prove --check-invariants` (clap: `requires = "gamehop"`,
  `conflicts_with_all = ["oracle", "claim"]`; not on `debug`). Help of `--gamehop`, `--game`,
  `--oracle` and `debug --claim-set` updated.
- Debug: `DebugRun.unchecked` and `LockstepMeta.unchecked` (not serialized when empty). The hop
  `summary.txt` (sequential and lockstep, Domino listing only) prints the line. EasyCrypt runs set
  it empty, so EasyCrypt output does not change.
- Docs: `00-overview.md` (new table of the runs), `CONTEXT.md` (Equivalence, Game invariant).

Visible changes: a theorem run of `testdata/debug/se25` with `--claim` or `--oracle` now passes
(it assumes `main`). Two CLI tests changed for this (`debug_game::the_project_index_lists_the_composition`,
`prove_claim::proof_claim_still_matches_the_equivalence_claims`).

Rejected options:
- Keep the template section in the theorem run: ADR 0031 point 6 rejects it.
- Count the invariants for each game instance: two instances of one composition count twice.
- Print one line for each hop: the story asks for one line for each run.

## Tests

New fixture `testdata/check-invariants`: copy of `test-projects/test-game-invariant-consts` with a
false game invariant `zero` of `C`. The hop `C_1 == D_1` verifies because it assumes `zero`.

- New: `project::story46_tests::a_run_checks_each_composition_of_its_hops_once` (replaces the story
  74 test), `emit::story74_tests::an_equivalence_has_no_game_invariant_claim_but_assumes_each_one`
  (SMT check), CLI `check_invariants` (5 tests: theorem run fails at the composition check,
  `--gamehop` alone passes and prints the line, `--check-invariants` fails, clap refusal, `debug
  --gamehop` has 3 claims and the line in `sequential_summary.txt`),
  `cli::tests::check_invariants_needs_gamehop_and_refuses_oracle_and_claim`.
- Commands (each with `systemd-run --user --scope -p MemoryMax=6G timeout 1800`, `--test-threads=1
  --skip 4whs --skip 4WHS --skip yao --skip full4whs`; each filter listed first; the only 4WHS or
  yao names in the lists are removed by the skips):
  - `cargo test -p sspverif --lib game_`: 61 passed.
  - `cargo test -p sspverif --lib invariant`: 178 passed.
  - `cargo test -p sspverif --lib debug::`: 177 passed, 1 ignored.
  - `cargo test -p sspverif --lib easycrypt`: 730 passed, 1 ignored.
  - `cargo test -p sspverif --lib claims`: 23; `gamehops`: 21; `project::`: 1;
    `parser::tests::complete`: 13 passed, 1 ignored.
  - `cargo test -p domino --features cvc5-lib --bins --test check_invariants --test debug_all_claims
    --test debug_game --test debug_package --test prove_claim --test prove_game`: 6 + 5 + 8 + 10 +
    5 + 8 + 21 passed (after the two test changes above).
- `cargo build --all-targets`, `cargo clippy --workspace --all-targets`, `cargo clippy -p domino
  --features cvc5-lib --all-targets`: 0 warnings.
- EasyCrypt: no file under `src/easycrypt/` or `src/writers/easycrypt/` changed, and no EasyCrypt
  code reads the equivalence claim list. No separate byte-for-byte test was added; the 730
  EasyCrypt lib tests pass.
- Not run (memory rule): 4WHS, yao. No new test needs them.

## Complexity

UNMEASURED. `.sdlc-workspace/crap-coverage.sh project::story46` ran, but
`sdlc crap gate . --since-ref 5da56e69 --threshold 15` refused: `bwrap: loopback: Failed
RTM_NEWADDR: Operation not permitted`. Hand CC of each edited function:

| Symbol | CC |
|---|---|
| `Project::prove` | 10 |
| `Project::hop_compositions` (with closures) | 5 |
| `Project::check_hop_invariants` | 4 |
| `project::hop_equivalence` | 3 |
| `game_invariant::invariant_count`, `compositions_with_invariants`, `unchecked_line` | 3, 3, 2 |
| `lockstep_run::hop_unchecked_line` | 1 |
| `claims::obligations`, `core_claims`, `ClaimSet::resolve` | 2, 1, 3 |
| `verify_fn::verify_invariant_start`, `verify_oracle` | 2, 2 |
| `driver::render_tree`, `lockstep_report::render_tree` (one `if` added each) | under 15 |

All under 15. `Project::prove` went down (the duplicated arms are gone).

## Review notes

- Deterministic Scan: unmeasured (`sdlc deterministic-scan` refused, bwrap).
- Standards: fixed: name clash `unchecked_line` (debug helper renamed `hop_unchecked_line`), doc
  that hid the error case, a long doc line in `ClaimSet::Core`. Left open (judgement):
  `check_hop_invariants` has a `check` flag; `prove_package_invariants` still takes a slice with
  one caller; `backend, transcript, parallel, invariant_start` travel together (data clump);
  three small `pub` helpers in `game_invariant::prove`.
- Spec: left open: no separate EasyCrypt byte-for-byte test (see Tests); no test reads the lockstep
  `summary.txt` line; the hop invariant marks stay (see open decision 1); `--injective-randmap`
  counts as a narrowed run (see open decision 2).

## Code review
- fixed-point: 5da56e69
- head: 64a56cca12263b86179483e4810bf760376e40de
- patch-id: fa2e61b208b9c77649bdfa7bb469d9e19c8fd700
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 3
- findings-open: 7

## State handed to the next story

- An equivalence has no invariant claim. `generate_game_invariant_claims` and
  `generate_game_or_package_invariant_claims` now serve only the one-sided checks (`free.rs`) and
  the base frame of a side tree.
- `game_invariant::compositions_with_invariants` and `unchecked_line` give the count and the line.

## Open decisions for the owner

1. Hop invariant marks: the hop tree had no marks for package or game invariants; its marks come
   from the state-relation parts of the relational `invariant` claim (ADR 0030 point 4), and that
   claim stays. I kept these marks. Remove them too?
2. `--injective-randmap` with no other flag: I treat it as a narrowed run (no check, the line is
   printed). The ADR does not name it.
3. The line always names `--gamehop N --check-invariants`, also in an `--oracle` or `--claim` run,
   where clap refuses that pair. Keep one fixed text, or adapt it to the run?
4. "assumes 1 invariants": the text of the story has no singular form. Add one?
