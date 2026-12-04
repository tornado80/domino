# Story 38 — The type checker keeps a type parameter opaque

**Epic:** `epic-type-parameters-and-subgames-in-the-debugger.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** 37. **Blocks:** 39.
**Decisions:** ADR 0026, point 3.

---

## 0. Inherited from story 37

- The merged tip of `domino-repo/keks/ty-params` is `7c2b6d46`. Take later commits of that branch
  only by `git cherry-pick -x` (ADR 0027).
- Prove and debug use this branch's `EquivalenceContext` and `verify_fn.rs`. The keks `verify/`
  modules are not in the tree. Copies: `git show 7c2b6d46:<path>`.
- `GameInstanceContext::new(game_inst, &SampleInfo)` holds the sample info, not `GameAux`.
- Sort names are mangled by params and types (packages, game consts, game state). The base
  declarations (`writers/smt/contexts/mod.rs`, `Sorts`) declare a type parameter as a
  `declare-sort` and keep the order of first use.
- `UserDefinedType::CallRecord` is the call record of ADR 0017. It is not a type parameter.
- The lockstep fingerprint changed (`d108b3f1…`); records made before story 37 are stale.
- The sampling check (`parser/package.rs`, `IllegalSampleType`) allows a type parameter
  (`UserDefinedType::Package|Game|Theorem`), but not a call record.

## 1. Why this story exists

A one-sided check that uses an uninterpreted sort for `T` is sound only if the code does nothing
with a value of `T` except move it, store it, return it, sample it and compare it with `=`. Any
other operation (`<`, arithmetic, a cast to `Bits(n)`, a function that exists only for some types)
makes the "for every type" claim false or unprovable. At the grilling we did not check if the
type checker of `keks/ty-params` enforces this. This story finds out and closes the gap.

## 2. Work to do

1. Investigate: in the type checker that came with story 37, which expressions accept an operand
   of a type parameter type? Write the answer in the report as a table (expression → allowed?).
2. Make the checker reject each operation that is not parametric, with an error that names the
   type parameter and its declaration, in packages and in compositions.
3. A function parameter of a package (`fn T -> U`) stays allowed: it is a value, not an operation
   of `T`.
4. The hand-written SMT invariant is not type-checked by Domino. Document in `CONTEXT.md`
   (**Type parameter**) that an invariant may use only `=` and the declared functions on `T`.

## 3. Tests first

- [ ] Red: a package with `x < y` on `x, y: T` is rejected, with the parameter name in the error.
- [ ] Green: equality, tuples of `T`, `Table(T, …)`, `Maybe(T)`, sampling `T`, and calls to a
      `fn T -> Bool` parameter are accepted.
- [ ] The test projects of story 37 still pass.

## 4. State handed to the next story

The table of §2.1 and the list of operations that are now rejected.
