# Story 39: implementation report. A free type parameter is an uninterpreted sort in a one-sided check

A prover story on branch `amir/easycrypt-export`, Rust only. No cherry-picks from `keks/ty-params`.

## Result

Commits: `75a6c4c3` (the change and its tests), `bf0bb323` (story boxes, epic, inherited facts),
`00420f1d` (review fixes).

- `Type::free_type_parameter(owner, name)` (`src/types.rs`) gives the sort
  `TypeParam_<Owner>_<Name>`, a new `UserDefinedType::FreeTypeParameter`.
  `Type::free_type_parameters(owner, names)` gives the `types` list of an instance.
- A one-sided check binds each free type parameter to its sort, as an instance binds it to a
  concrete type: `free_theorem` (`src/game_invariant/free.rs`, both `C` and `C$side`, owner `C`)
  and `open_game_theorem` (`src/package_invariant/open_game.rs`, owner `P`; `lift_type` also
  lifts a parameter of type `T` to the sort). The existing instance mapping then mangles the
  state sorts and fills the `SmtRewrite` type mapping, so the invariant file names the parameter
  (`Domain`, `T`). Only these two functions know the mode. No caller has a flag.
- `emit_base_declarations` (`src/writers/smt/contexts/mod.rs`) declares the sort with
  `declare-sort … 0` (no cardinality constraint). When a free sort is present, it also adds
  `(set-option :finite-model-find true)`. Without it, cvc5 said `unknown` on a wrong invariant.
  An `unsat` answer stays a proof for every size. ADR 0026 point 6 records this.
- The counterexample view shows the model text: `; cardinality of TypeParam_Wrong_Domain is 1`
  and the elements `@TypeParam_Wrong_Domain_0`, as cvc5 names them. No view code changed.
- Before this story, `domino prove --package P` with `types { T }` failed with
  `Symbol 'T' previously declared as a type`, and a wrong game invariant gave `unknown`.

Rejected options:
- A mode flag or a second constructor on `SmtRewrite` that fills `type_mapping` from the owner's
  sorts. It tells the callers the mode. The instance binding gives the same map with no new
  path, so `smtrewrite.rs` did not change.
- The sort as `UserDefinedType::Theorem("TypeParam_…")`. Then the base declarations cannot tell a
  free sort from a theorem type parameter, so the solver option cannot be limited to free sorts.
- Finite model finding for all queries. It can change the equivalence SMT and its run time.

## Tests

Fixture `testdata/type-params`: composition `C` (`types { Domain }`, game invariant over
`Table(Domain, Integer)`), composition `Wrong` (a wrong invariant), package `P` (`types { T }`,
an open call `Pick() -> T`, package invariant over `T`).

- New, run, green: `prove_game::a_game_invariant_over_a_free_type_parameter_verifies`,
  `a_wrong_game_invariant_over_a_free_type_parameter_has_a_model`,
  `a_package_invariant_over_a_free_type_parameter_verifies_with_open_calls`;
  `debug_game::runs::the_model_of_a_free_type_parameter_gives_its_size`;
  `debug_package::runs::a_package_invariant_over_a_free_type_parameter_verifies`;
  `writers::smt::contexts::base_declaration_tests::*` (3 tests, one is the equivalence guard).
- Red before the change (by hand): `--package P` parse error; `--game Wrong` `unknown`.
- Byte-identical equivalence SMT (by hand): `domino prove -t` on `test-game-state-type-params`,
  `test-pkg-consts-type-params-two-games`, `test-oracle-return-type-params` with the binary of
  `f8706b69` and the new binary: `diff -r` of the transcripts is empty (23 SMT files).
- `cargo test -p sspverif --lib -- parser:: writers:: transforms:: package_invariant game_invariant
  subgame gamehops debug:: --skip 4whs --skip yao --test-threads=1` (6 GB cap): 709 passed, 0 failed.
- `cargo test -p domino --features cvc5-lib --test prove_game --test debug_game --test debug_package`:
  26 passed, 0 failed, at `00420f1d`.
- `cargo clippy --workspace --all-targets`: 0 warnings.
- Not run (memory rule): 4WHS, yao.

## Complexity

UNMEASURED. `bwrap --ro-bind / / --unshare-net true` fails (`loopback: Failed RTM_NEWADDR:
Operation not permitted`), so `.sdlc-workspace/crap-coverage.sh`, `sdlc crap gate` and the
deterministic scan cannot run. Hand-counted CC of the edited symbols:

| Symbol | CC |
|---|---|
| `Type::free_type_parameter` | 1 |
| `Type::free_type_parameters` | 1 |
| `UserDefinedType::fmt` | 1 |
| `free_theorem` | unchanged (argument swap) |
| `open_game_theorem` | unchanged (argument swap) |
| `lift_type` | about 10 |
| `Sorts::add_type` | about 11 |
| `emit_base_declarations` | 2 |

## Review notes

- Deterministic scan: unmeasured (the scanner sandbox cannot resolve the ref under bubblewrap).
- Standards, fixed: (1) two `free_types` copies; now `Type::free_type_parameters`. (2) The new
  `Sorts` arm repeated the dedupe code; now one arm.
- Standards, open (judgement): `emit_base_declarations` now also sets a solver option; the
  cvc5 model text in the debug test (`is 1`, `_0`) can change with a cvc5 version; the package
  tests do not assert the sort name.
- Spec, fixed: (3) no test kept the equivalence SMT unchanged; now a guard test checks that the
  equivalence base declarations have no free sort and no option. (4) Finite model finding was not
  in ADR 0026; now point 6.
- Spec, open (judgement): `smtrewrite.rs` is not touched (the map is filled through the instance,
  see Rejected options); only a used type parameter gets a sort (as for every sort); `lift_type`
  maps every `UserDefinedType::Package` type (in a package these are only its type parameters).

## Code review
- fixed-point: f8706b69
- head: 00420f1d50059c565d5bffad0e5748606050fcc4
- patch-id: 22b9027439207282f74f2d851c0887235923b620
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 4
- findings-open: 6

## State handed to the next story

- One-sided checks bind free type parameters to `TypeParam_<Owner>_<Name>` through
  `Type::free_type_parameters`; a new one-sided entry point must do the same.
- Stories 40 and 41 have a section "Inherited from story 39". Stories 42-44 need no fact from
  this story.
