# Story 38: implementation report. The type checker keeps a type parameter opaque

A type-checker story on branch `amir/easycrypt-export`, Rust only. No cherry-picks from
`keks/ty-params`.

## Result

Commits: `57e7fed5` (the check), `8ff430c2` (move the arithmetic and ordering arms out of
`handle_expression`), `9939c912` (review fixes).

- New error `TypeParameterOperationError` (`src/parser/error.rs`, code
  `domino::code::type_parameter_operation`). It names the operation and the type parameter, labels
  the operand and labels the declaration of the parameter (from `ParseContext.types`).
- `handle_operand` (`src/parser/package.rs`) parses an operand with its expected type, as before.
  If the operand type is a type parameter (directly, or as the `got` type of a type mismatch), it
  gives `TypeParameterOperationError`. Other results do not change.
- Packages and compositions use the same `handle_expression`, so the check applies to both
  (composition const and parameter values go through `src/parser/common.rs`).
- `Type::type_parameter_name()` (`src/types.rs`): `Package|Game|Theorem` user types, not a call record.
- `CONTEXT.md` (**Type parameter**): a type parameter is opaque; a hand-written SMT invariant may use
  only `=` and the declared functions on `T`.

## §2.1 Table: expressions with an operand of a type parameter type `T`

"Before" is the checker that came with story 37 (HEAD `1a7e0d2d`).

| Expression | Before | Now |
|---|---|---|
| `(a + b)` | rejected, generic `TypeMismatch` (lhs must be `Integer`) | rejected, `TypeParameterOperation` |
| `(a - b)`, `(a * b)`, `(a / b)` | **accepted** (no operand check) | rejected, `TypeParameterOperation` |
| `<`, `>`, `<=`, `>=` | rejected, generic `TypeMismatch` (operand must be `Integer`) | rejected, `TypeParameterOperation` |
| `and`, `or`, `xor`, `not` | rejected, generic `TypeMismatch` (`Bool`) | rejected, `TypeParameterOperation` |
| for-loop bounds | rejected, generic `TypeMismatch` (`Integer`) | rejected, `TypeParameterOperation` (`for`) |
| `==`, `!=` | accepted | accepted |
| tuple `(a, b)`, `Some(a)`, `None as T`, `Unwrap` of `Maybe(T)` | accepted | accepted |
| `Table(T, …)` index and value, `new Table(T, …)` | accepted | accepted |
| sample `x <-$ T` | accepted | accepted |
| call of a parameter `fn T -> U` | accepted | accepted |
| call of a function with a concrete argument type (for example `Bits(n)`) | rejected, `TypeMismatch` | rejected, `TypeMismatch` (unchanged) |
| table access with a concrete key type | rejected, `TypeMismatch` | rejected, `TypeMismatch` (unchanged) |
| assignment or return to a concrete type | rejected, `TypeMismatch` | rejected, `TypeMismatch` (unchanged) |
| oracle invoke with `T` argument | accepted if the signature has `T` | unchanged |

The gap was `- * /`: the checker accepted them on any type, also `T`.

Rejected options:
- Permit only `Integer` for `- * /`. It can break group or `Bits` code that this story does not own.
- Give `TypeParameterOperation` also for a concrete function argument, a concrete table key and an
  assignment. These are type mismatches of a value, not operations on `T`; the plain
  `TypeMismatchError` already names `T` as the type it got.

## Tests

- New, run: `parser::tests::sound::packages::an_ordering_on_a_type_parameter_is_rejected_with_the_parameter_name`,
  `each_arithmetic_and_ordering_operation_on_a_type_parameter_is_rejected` (13 operations),
  `parser::tests::sound::games::arithmetic_on_a_type_parameter_in_a_composition_is_rejected_with_its_declaration`,
  `parser::tests::complete::parametric_operations_on_a_type_parameter_are_accepted` (equality,
  tuple, `Table(T, Maybe(T))`, `Maybe(T)`, sampling `T`, call of `fn T -> Bool`).
  The red test did not compile before the change (the error type did not exist).
- `cargo test --lib -- parser:: writers:: transforms:: package_invariant subgame --skip 4whs --skip yao --test-threads=1`
  (6 GB cap): 518 passed, 0 failed, at `9939c912`.
- `cargo clippy --workspace --all-targets`: 0 warnings.
- `domino prove` (6 GB cap) exits 0 on the story 37 projects: `test-game-consts-type-params`,
  `test-pkg-consts-type-params-one-game`, `test-pkg-consts-type-params-two-games`,
  `test-oracle-return-type-params`, `test-game-consts-int-params`, `test-paramfun`,
  `hello-world-type-params`.
- Not run (memory rule): 4WHS, yao.

## Complexity

UNMEASURED. `bwrap --ro-bind / / --unshare-net true` fails (`loopback: Failed RTM_NEWADDR:
Operation not permitted`), so `.sdlc-workspace/crap-coverage.sh`, `sdlc crap gate` and the
deterministic scan cannot run. Hand-counted CC of the edited symbols:

| Symbol | CC |
|---|---|
| `handle_operand` | 5 |
| `handle_arithmetic_or_ordering` (new, 8 arms) | 12 |
| `Type::type_parameter_name` | 2 |
| `handle_expression` | about 40 → about 33 (pre-existing over budget; 8 arms moved out) |
| for-loop arm in the code-block parser | unchanged (call swap only) |

`handle_expression` stays over 15. It is one large `match` on the grammar rule; a full split is a
refactor outside this story. This is a deviation.

## Review notes

- Deterministic scan: unmeasured (the scanner sandbox cannot resolve the ref under bubblewrap).
- Standards, fixed: (1) `handle_operand` parsed with no expected type, so operand inference
  changed; now it keeps the expected type. (2) rustfmt-only changes in `src/debug/index.rs` and
  `crates/domino/tests/prove_claim.rs` reverted (the local rustfmt reformats them). (3) Test
  recomputed its expected list; now a literal list. (4) Composition test asserted `is_some()`; now
  it checks the declaration text.
- Standards, open (judgement): the arms of `handle_arithmetic_or_ordering` have the same shape (a
  table could remove it); `handle_arithmetic_or_ordering` is about 90 lines; the declaration
  lookup could be a method of `ParseContext`.
- Spec, fixed: boolean operators and for-loop bounds now give the named error.
- Spec, open: a theorem type parameter has no declaration label (theorems are not in the spec).

## Code review
- fixed-point: 1a7e0d2d528c98c2425b43b3a5b87269b68f2b26
- head: 9939c9120339f4d5eb90db62e28a114661a0adf7
- patch-id: 2cf4ea8016d5b65e1790f7e35c2b6c6c3923fc5d
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 5
- findings-open: 4

## State handed to the next story

- The table above, and the rejected operations: `+ - * /`, `< > <= >=`, `and or xor not`, for-loop
  bounds, on an operand of a type parameter type (`TypeParameterOperationError`).
- Story 39 has a section "Inherited from story 38". Stories 40-44 need no fact from this story.
