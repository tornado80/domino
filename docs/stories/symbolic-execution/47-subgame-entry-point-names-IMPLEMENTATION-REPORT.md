# Story 47: implementation report. Subgame entry points are named `<instance>.<oracle>`

A prover story on branch `amir/easycrypt-export`, Rust only. ADR 0028 point 5.

## Result

Commits: `a7a8eac5` (the change, tests, docs), `e106d221` (review fixes), then this report.

- `src/game_invariant/subgame.rs`: new `qualified`. A subgame invariant check (`CheckKind::Subgame`)
  gives each entry point the alias `<instance>.<oracle>`, for example `q1.Ping`. The SMT writers
  already use the alias of an export (`set_renamed`, `oracle_import_name`), so the SMT names
  (`<return-G-q1.Ping>`), the run directories (`!game!/G/q1.Ping/both/`), the UI rows and the
  reports all use the full name. Mapping: none. `.` is a legal SMT-LIB symbol character, so the
  name goes into SMT as it is.
- `unique_entry_points` and `Error::AmbiguousEntryPoint` are removed. `testdata/subgame-clash`
  now runs in prove and debug.
- `src/game_invariant/lookup.rs`: `check_export` is replaced by `entry_point` (gives the full
  name: an export with the exact name, or else the one entry point `<instance>.<oracle>`) and
  `entry_point_in` (`Ok(None)` when the check does not walk the oracle). New error
  `Error::AmbiguousOracle`: a short name that matches two entry points; its help lists the full
  names.
- `prove --game C --oracle O` (`prove.rs`, new `walked`): each check gets the full name of its
  entry point `O`; checks that do not walk `O` are left out; an ambiguous short name stops the run
  before any solver work. `verify.rs` uses the full name for the claim group.
- `debug --game C --oracle O` (`debug/game_run.rs`): `game_runs` and `run_game_command` resolve
  the short name in the same way.
- The exports of a hop, of the game invariant check on the whole composition and of a
  package-invariant check of one instance (`CheckKind::Instance`) keep their names (see open
  decision 1).
- Docs: `00-overview.md` (a paragraph after the story 41 table), `CONTEXT.md` (Subgame), `--help`
  of `prove --oracle` and `debug --oracle`.

Rejected options:
- A separate SMT spelling (for example `q1--Ping`): a second name for one entry point, and `.` is
  already legal in SMT-LIB symbols.
- Siccegge's `<oracle>--<instance index>`: ADR 0028 rejects it.
- Resolve the short name once on the whole composition: a game check and a subgame check can both
  walk `Send` (as `Send` and `fwd2.Send`); the story says "unique in the check".

## Tests

- New: `game_invariant::scope::tests::subgame_entry_points_are_named_instance_dot_oracle`,
  `a_short_oracle_name_of_two_entry_points_is_an_error`,
  `a_unique_short_oracle_name_selects_its_entry_point` (replace
  `two_entry_points_with_one_oracle_name_are_an_error`);
  `debug::game_run::tests::the_subgame_clash_fixture_runs_in_prove_and_debug`,
  `a_short_oracle_name_of_two_entry_points_is_an_error_in_prove_and_debug`.
- Changed (new names): `subgame::tests::each_subgame_invariant_is_a_check_of_its_own`,
  `game_run::tests::the_debugger_walks_the_entry_points_of_each_subgame`,
  `a_subgame_invariant_broken_by_an_outside_call_fails_on_that_entry_point` (directory
  `!game!/G/c.Set/small/`), `debug_and_prove_agree_claim_by_claim_on_the_subgame_fixture` (group
  `c.Set`).
- Commands (each with `systemd-run --user --scope -p MemoryMax=6G timeout 1800`, `--test-threads=1
  --skip 4whs --skip 4WHS --skip yao --skip full4whs`; each filter listed first; the `debug::` list
  holds one full_4whs and one yao test, removed by `--skip full_4whs` and `--skip yao`):
  - `cargo test -p sspverif --lib game_invariant::`: 17 passed.
  - `cargo test -p sspverif --lib debug::game_run`: 13 passed.
  - `cargo test -p sspverif --lib debug::` (also `--skip full_4whs`): 179 passed, 1 ignored.
  - `cargo test -p sspverif --lib gamehops::`: 21 passed.
  - `cargo test -p sspverif --lib writers::smt`: 15 passed (equivalence SMT unchanged).
  - `cargo test -p domino --test prove_game`: 21 passed.
- `cargo build --all-targets`, `cargo clippy --workspace --all-targets` and `cargo clippy -p
  domino --features cvc5-lib --all-targets`: 0 warnings.
- No test needs a big project.

## Complexity

**UNMEASURED.** `.sdlc-workspace/crap-coverage.sh game_invariant:: debug::game_run` ingested the
coverage, but `sdlc crap gate . --since-ref 6d215999 --threshold 15` refused (`bwrap: loopback:
Failed RTM_NEWADDR`). Hand count of CC for each edited function:

| Function | CC |
|---|---|
| `subgame::qualified` | 1 |
| `subgame::checks` | 2 |
| `lookup::entry_point` | 5 |
| `lookup::entry_point_in` | 2 |
| `prove::prove_game` | 6 |
| `prove::walked` | 4 |
| `prove::verify_check` | 2 |
| `verify::claim_groups` | 4 |
| `scope::scope_checks` | 6 (one less) |
| `game_run::game_runs` | 10 |
| `game_run::run_game_command` | 5 |

All are under 15.

## Review notes

Deterministic scan: UNMEASURED (`sdlc deterministic-scan` refused, bwrap). Complexity:
UNMEASURED (see above). Standards and Spec ran as sub-agents.

Fixed (3): a doc line over 100 columns in `prove_game`; the doc of `run_game_command` did not
say that a short oracle name is accepted; a test panic did not print the error.

Left open (judgement calls, 7):
- `walked` (prove) and the loop in `game_runs` (debug) repeat one shape (resolve for each check,
  then the fallback). The two loops build different values; I kept them apart.
- `verify_check` takes a tuple parameter `(check, oracle)`; it keeps the parameter count of the
  function under 7 without a new struct.
- `claim_groups` resolves the full name again; this is a cheap check of its own input.
- `entry_point_in` uses the `UnknownOracle` error as "not walked".
- Two new debug tests check more than one concept (runs, pages and prove; error and success).
- `clash_request` leaks a `GameScope` to get `'static` (test only).
- Spec: when no check walks `O`, the `UnknownOracle` help lists the exports of `C`, not the
  subgame entry points. Also open decision 1 (instance checks keep short names).

## Code review
- fixed-point: 6d215999
- head: e106d2216768afa0b889ddb9c7fc8423a9a9500a
- patch-id: db46275cbe16c6f0236585f04bfff54996069d38
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 3
- findings-open: 7

## State handed to the next story

- A subgame check's `comp.exports` carry aliases `<instance>.<oracle>`. Code that finds an export
  by name gets the full name; use `lookup::entry_point` to resolve a user's `--oracle`.
- `src/debug/lockstep_run.rs::hop_unchecked_line` (story 46) is not formatted by `cargo fmt`; I did
  not touch it.

## Open decisions for the owner

1. Package-invariant checks of one instance (`--game C --package inst`, and the instance checks of
   plain `--game C`) keep short names. Their entry points cannot clash only when they all go to
   one instance; two imported instances of one template inside the one-package subgame can still
   clash. I kept short names because the story names only subgame checks and the run
   directories of story 45 (`!game!/G!p/Step/`) stay the same. Qualify them too (one line: use
   `qualified` in `instance_check`)?
2. A short `--oracle Send` that matches one `X.Send` in each of two checks selects both checks
   ("unique in the check"). Keep this, or require it to be unique in the whole run?
3. When no check walks `--oracle O`, the `UnknownOracle` help lists only the exports of `C`. Add
   the subgame entry point names?
