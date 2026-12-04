# Story 39 — A free type parameter is an uninterpreted sort in a one-sided check

**Epic:** `epic-type-parameters-and-subgames-in-the-debugger.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** 37, 38.
**Decisions:** ADR 0026.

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
- `Sorts` in `writers/smt/contexts/mod.rs` already emits `declare-sort` for each user-defined
  type that is used.

## 1. Why this story exists

`keks/ty-params` only has the monomorphic mode: each instance's concrete types go into the sort
names. A one-sided check (`domino prove|debug --package P` or `--game C`) has free type
parameters, and nothing declares a sort for them.

## 2. Work to do

1. In a one-sided check, declare once, for each free type parameter of the owner,
   `(declare-sort TypeParam_<Owner>_<Name> 0)`, with no cardinality constraint. The owner is the
   package or composition (ADR 0021).
2. Fill `SmtRewrite`'s type mapping (`type_mapping`, `smtrewrite.rs`) from these sorts in a
   one-sided check, and from the instance in an equivalence (as now). Only the code that fills the
   mapping knows which one. No caller gets a flag.
3. A composition's type parameter that goes into a package instance (`types { Domain: Domain }`)
   gives that instance the same sort, so the existing name mangling makes the state sorts.
4. The invariant file uses the parameter name (`Domain`) in both modes.
5. The counterexample view shows the sort's elements as the solver names them, and the sort's
   size when the model has one.

## 3. Tests first

- [ ] Red: a small composition with `types { T }` and a game invariant over `Table(T, Integer)`:
      `domino prove --game C` and `domino debug --game C` verify it.
- [ ] A wrong invariant gives a counterexample, and the report shows the size of `T` in it.
- [ ] A package template with `types { T }`: `--package P` verifies its invariant with open calls.
- [ ] The equivalence of two instances of that composition (with `T` bound) gives the same
      result as before this story: its SMT is byte-identical.

## 4. Acceptance

- [ ] All tests of §3 green. CRAP gate on the diff: no touched function over budget.
