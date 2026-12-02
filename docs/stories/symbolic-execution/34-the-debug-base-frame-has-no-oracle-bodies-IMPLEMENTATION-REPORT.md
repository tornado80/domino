# Story 34: implementation report. The debug base frame has no oracle bodies

A debugger story on branch `amir/easycrypt-export`, Rust only, test-first.

## Result

When the walk binds the return of `oracle` (`Some(oracle)`), the base frame of every debug
builder no longer holds:

- any `<oracle-G-…-O'>` define-fun, for every oracle `O'` of both games;
- the return of every other oracle: its `<return-…>` declaration, the return assertion, and the
  helpers `return-value-…`, `<return-is-abort-…>` and `<<game-state-G-new-O'>>` with their
  assertions.

The game-level definitions stay: the datatypes, the theorem, game and package constants, the
constant mappings, the randomness functions, the game invariants, `invariant`, the
randomness-mapping condition, and the walked oracle's own return and helpers (its return is
unconstrained, as since story 04).

With `None` (`prove`, `prove --game`, `prove --package`) the output is byte-identical. No caller
passes a new flag: the emitters get the argument the builders already had.

## What changed

- `src/writers/smt/contexts/game_defs.rs`
  - `emit_game_definitions(theorem, games, walked: Option<&str>)`: with `Some`, it skips
    `smt_oracle_function_definitions`. The split stays inside `game_defs.rs`.
  - `build_returns(game_inst, Some(o))`: every export other than `o` emits nothing.
- `EquivalenceContext::emit_game_definitions(walked)` (`equivalence/emit.rs`) and
  `PackageInvariantContext::emit_game_definitions(walked)` (`package_invariant/context.rs`) pass
  the argument through.
- Callers pass the same `Option` they pass to `emit_constant_declarations`:
  - `debug/driver.rs` `shared_base_frame`: `Some(oracle)` (lockstep and sequential runs).
  - `game_invariant/free.rs` `frame`: `unconstrained`, so `base_frame` (`Some`) is narrowed and
    `oracle_frame` (`None`, `prove --game`) keeps the bodies.
  - `package_invariant/context.rs` `emit_tree_base_frame`: `Some(oracle_name)`.
  - `prove` paths (`gamehops/equivalence/verify_fn.rs`, `game_invariant/verify.rs`,
    `package_invariant/verify.rs`, the context test, a driver test): `None`.
  - `debug/easycryptify_differential.rs` (test-only, it walks paths): `Some(oracle)`.
- `game_invariant/mod.rs`: re-exports `oracle_frame` under `cfg(test)` for the new tests.

### The package tree reads no oracle body

Checked before narrowing `emit_tree_base_frame`: `emit_call_records` declares only the call-record
datatypes (from the first statement of each oracle with import calls), and the open calls of the
walk bind fresh constants. Neither names an `<oracle-…>` function or another oracle's return. The
package tree is narrowed like the other two builders.

## Tests

New module `src/debug/base_frame_tests.rs` (fixtures: `example-projects/kem-dem/kem-dem-cca-ssp`,
two games with three oracles; its composition `Game_CCA_KEM` for the side tree;
`test-projects/test-package-invariant-imports`, package `Ctr` with `Step`, `Peek`, `Get`):

- `the_lockstep_base_frame_has_no_oracle_bodies` (`debug`, `debug --lockstep`,
  `shared_base_frame`), `the_side_base_frame_has_no_oracle_bodies` (`debug --game`,
  `easycrypt debug --game`), `the_package_tree_base_frame_has_no_oracle_bodies` (`debug --package`,
  `easycrypt debug --package`): no `(define-fun <oracle-`, no `(assert (= <return-…-<other>>`, no
  new state of another oracle. All three were red before the change. The relational EasyCrypt
  listing (`easycrypt debug`) uses the same `shared_base_frame`.
- `the_lockstep_base_frame_keeps_the_game_level_definitions`: `invariant`, `<randomness-mapping>`,
  `<<game-consts-…>>`, `<<theorem-consts>>` and the walked oracle's return are still there.
- `the_prove_frame_is_byte_identical`, `the_prove_game_oracle_frame_is_byte_identical`,
  `the_prove_package_frame_is_byte_identical`: goldens in `testdata/story34/`, written by the
  tests **before** the change (the signature change was made first with no behaviour change, the
  goldens bootstrapped, then the behaviour changed).
- `a_lemma_naming_an_oracle_body_is_an_error_in_debug` (cvc5-lib): after the debug base frame,
  `prove`'s return assertion of another oracle (which calls its `<oracle-…>` body) is refused by
  cvc5 as a write error, not answered. This stands in for a project lemma that names a body; no
  new fixture project was added.

Changed tests:

- `story04_tests::skip_return_constraint_drops_exactly_two_asserts` is now
  `skip_return_constraint_drops_the_tie_and_the_other_oracles`: `Some(o)` drops the two ties of
  `o` and everything of the other oracles, and nothing else of `o`.
- `testdata/debug/se25{,-name-taken}/side_inputs.golden` regenerated: the diff is exactly the two
  `<oracle-S-…-O>` define-funs removed (104 lines), nothing else. The fingerprint is unchanged.

Runs (all after `source ~/.cache/domino/cvc5-lib-env.sh`, filtered):

| Command | Result |
|---|---|
| `cargo test --features cvc5-lib --lib -- debug:: game_invariant package_invariant story04 lockstep gamehops` | 306 passed, 3 ignored |
| `cargo test -p domino --features cvc5-lib --test debug_all_claims --test debug_game --test debug_package --test prove_claim --test prove_game` | 8, 6, 4, 8, 11 passed |
| `cargo clippy --workspace --all-targets`, with and without `--features cvc5-lib` | clean |

Every verdict of the existing `debug` tests is unchanged (no assertion on a verdict changed).

## Complexity

`.sdlc-workspace/crap-coverage.sh base_frame_tests story04 side_run` ingested coverage; the gate
itself could not score (`bwrap: loopback: Failed RTM_NEWADDR`, the sandbox problem of earlier
stories). CC by hand: `emit_game_definitions` and `build_returns` each gained one branch (both far under 15). All other
touched functions only changed an argument.

## Not done / deviations

- **Full4WHS hop 13 not run** (the verdicts of the 13 oracles, `easycrypt debug`, and the base
  frame size ≤ 0.5 MB): large-project runs are out of bounds for this session. These two
  acceptance criteria stay unticked; run §7 of the story by hand.
- The CRAP gate is unmeasured (sandbox); hand CC above.
- `build_returns` also drops the *declarations* of the other oracles' returns and helpers, not
  only their assertions: without the body they are free constants that nothing may read, and an
  undeclared symbol is the loud failure §3.3 asks for.
