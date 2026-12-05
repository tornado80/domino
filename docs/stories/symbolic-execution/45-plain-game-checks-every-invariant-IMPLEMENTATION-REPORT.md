# Story 45: implementation report. Plain `--game C` checks every invariant of `C`

A prover story on branch `amir/easycrypt-export`, Rust only.

## Result

Commits: `c9ef9562` (the change, tests, fixture, docs), `db45bc76` (review fixes), then this report.

- `src/game_invariant/subgame.rs`: new `composition_checks(eqctx, comp, selected)`. It gives the
  `checks` of the game and subgame claims, then one `instance_check` for each instance of `C` with a
  selected package invariant, in composition order.
- `src/game_invariant/scope.rs`: `scope_checks` with no instance collects every claim of `C`
  (`every_claim`: game, subgame, then the package invariants of each instance) and calls
  `composition_checks`. `--game C --package inst` does not change. `--claim` (short or full name)
  now finds a package invariant in plain `--game C`.
- Decision for item 3 (recorded in `00-overview.md` and in the doc of `scope_checks`): a short name
  that matches claims of two checks selects both in `prove` (wildcard). In `debug` (exact name) it
  is the new error `Error::AmbiguousClaim`; its help lists the full names.
- `src/debug/game_run.rs`: `GameRun` has a new field `scope` (`C` or `C!inst`). Instance runs have
  the instance scope, so they go under `!game!/C!inst/` as before. A narrowed run (or a subgame
  run) carries the full claim name; `run_game_command` writes into the directory of the short name.
  This keeps a short name that two kinds share from becoming ambiguous in the run.
- `crates/domino/src/main.rs`: `debug_game` runs one group (one `debug_free` call, one index) for
  each scope. A failed group does not stop the next group. `stop_on_ctrl_c` now gives one shared
  flag for each process (`OnceLock`), so a later group also sees Ctrl-C.
- The narrowed-run line comes only for `--package inst` or `--claim`; its text now points to plain
  `domino prove --game C`. The assumption line now says that plain `--game C` checks all invariants.
- `Error::NoGameInvariant` is now `Error::NoInvariantInScope` ("has no invariant to check here").
- `NoInvariantMatches` lists each short name once (a game and a package invariant can share it).
- `--help` of `--game` (prove and debug) and the flag table in `00-overview.md` are updated.
- `cargo fmt` also changed the format of two unrelated hunks (`src/debug/index.rs`,
  `crates/domino/tests/prove_claim.rs`). No behaviour change.

Visible change: in `testdata/debug/se25`, `main` is a game invariant and a package invariant of `p`.
`debug --game S --claim main` is now an error that lists the two full names. Tests use
`game-invariant!main!S!` now.

Rejected options:
- A flag for "all invariants" next to the old plain form: a second code path.
- Pick the game invariant first for an ambiguous short name in debug: it hides a check silently.
- Keep the short name in `GameRun.claim`: the run would resolve the short name again and become
  ambiguous.

## Tests

New fixture `testdata/game-package-clash`: `game-package` with the game invariant named `nonneg`,
and a composition `Empty` with no invariant.

- New: `scope::tests::a_plain_game_scope_checks_the_package_invariants_of_each_instance`,
  `a_plain_game_scope_finds_a_package_invariant_by_its_short_and_full_name`,
  `a_short_name_of_two_kinds_selects_both_in_prove_and_is_an_error_in_debug`;
  `game_run::tests::plain_game_runs_the_package_invariants_in_the_scope_of_their_instance`;
  CLI `prove_game`: `plain_game_proves_every_invariant_and_writes_no_narrowed_run_line`,
  `plain_game_finds_a_package_invariant_by_its_full_and_short_name`,
  `a_short_name_of_two_kinds_proves_both`, `a_composition_with_no_invariant_gives_the_hint`
  (replaces `a_composition_with_no_game_invariant_gives_the_hint`); `debug_game`:
  `plain_game_runs_the_instances_into_their_own_game_directories`,
  `a_short_name_of_two_kinds_is_an_error_that_lists_the_full_names`.
- Changed: se25 tests (two runs, full name for `main`), subgame run claims (full names), the
  assumption-line texts.
- Commands (each with `systemd-run --user --scope -p MemoryMax=6G timeout 1800`, `--test-threads=1
  --skip 4whs --skip 4WHS --skip yao --skip full4whs`; each filter listed first, no 4WHS or yao test):
  - `cargo test -p sspverif --lib game_`: 60 passed, 0 failed (after the review fixes).
  - `cargo test -p sspverif --lib invariant`: 177 passed (before the review fixes).
  - `cargo test -p sspverif --lib debug::`: 177 passed, 1 ignored (before the review fixes).
  - `cargo test -p sspverif --lib invariant_claim`: 8 passed.
  - `cargo test -p domino --features cvc5-lib --test debug_game --test prove_game --test
    prove_claim --test debug_package --test debug_all_claims`: 10 + 21 + 8 + 5 + 8 passed.
- `cargo build --all-targets`, `cargo clippy --workspace --all-targets` and `cargo clippy -p domino
  --features cvc5-lib --all-targets`: 0 warnings.
- `domino easycrypt` SMT: no EasyCrypt code changed (diff has no file under `src/easycrypt/`).
- Not run (memory rule): 4WHS, yao. No new test needs them.
- Not tested: the `C package <inst>` UI row of `prove` (indicatif does not print rows without a
  terminal). The row name comes from the unchanged `row_name`; the unit test checks the check kinds.

## Complexity

UNMEASURED. `.sdlc-workspace/crap-coverage.sh game_invariant::scope` ran, but the gate
`sdlc crap gate . --since-ref a091b396 --threshold 15` refused: `bwrap: loopback: Failed
RTM_NEWADDR: Operation not permitted`. Hand CC of each edited function:

| Symbol | CC |
|---|---|
| `subgame::composition_checks` (with closure) | 5 |
| `scope::scope_checks`, `every_claim`, `induction_note` | 8, 2, 2 |
| `invariant_claim::select_scoped` | 6 |
| `verify::assumption_line` | 2 |
| `game_run::game_runs`, `game_check`, `run_game_command` | 8, 4, 4 |
| `main::debug_game`, `stop_on_ctrl_c`, `install_ctrl_c` | 5, 1, 3 |

All under 15.

## Review notes

- Deterministic Scan: unmeasured (the MCP scan refused, bubblewrap). Not blocking by choice of the
  lead: the same bwrap fault as the gate.
- Standards: fixed: mysterious name (`NoGameInvariant` renamed), hidden contract (`debug_assert`
  on one claim for each narrowed check), `stop_on_ctrl_c` comment, the order that `chunk_by`
  needs (documented), a badly wrapped doc paragraph. Left open (judgement): `composition_checks`
  finds the instance of each package claim again after `every_claim` lost it (possible data
  clump); unrelated `cargo fmt` hunks.
- Spec: fixed: the assumption line pointed to `--package <instance>`. Left open: no end-to-end
  test of the UI row (see Tests); the decision is recorded in `00-overview.md`, not in ADR 0029.

## Code review
- fixed-point: a091b396
- head: db45bc76b05e3915b2d8a4fa0f199cdafc7b30a0
- patch-id: 2d1fea2c885894c79bcdd2ff5d3b889098f0b543
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 6
- findings-open: 4

## State handed to the next story

- Plain `--game C` proves every invariant of `C`. Story 46 can run plain `--game C` for each
  composition of a theorem.
- `scope_checks(.., GameScope::new(C, None), None, ..)` gives game, subgames, then instances.

## Open decisions for the owner

1. `debug --game C --claim <short>` is now an error when the short name belongs to two checks (for
   example se25 `main`). Keep this, or choose one kind first?
2. Record the item 3 decision in ADR 0029 too (now only in `00-overview.md` and code docs)?
3. In `debug --game C`, a failed group does not stop the next group. Is this the wanted behaviour?
