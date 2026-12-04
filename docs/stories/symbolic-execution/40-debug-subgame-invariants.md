# Story 40 — The debugger checks subgame invariants on the subgame's entry points

**Epic:** `epic-type-parameters-and-subgames-in-the-debugger.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** 37. **Blocks:** 41.
**Decisions:** ADR 0028. Glossary: **Subgame**, **Subgame invariant**.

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
- `subgame_exports` is not in the tree. Take it from
  `git show 7c2b6d46:src/gamehops/equivalence/verify/gameinvariant.rs`.
- Now, prove and debug treat `SmtStatementKind::SubGameInvariant` like a game invariant: it is
  checked on every oracle of the composition (`contexts/equivalence/emit.rs`, the `SubGameInvariant`
  arms; `gamehops/equivalence/claims.rs`). This story replaces that with the entry points.
- The parser keeps the package list: `smtrewrite.rs` `handle_define_subgame_invariant`, test
  `subgame_invariant_tests::a_subgame_invariant_keeps_its_package_list`.
- An invariant named as a dependency no longer hits `unreachable!("Not a valid dependency")`;
  that text is not in the tree.

## 1. Why this story exists

After story 37, `prove` knows `(define-game-invariant <name> packages (<inst> …) <body>)`. It
checks it on the entry points that `subgame_exports` (`verify/gameinvariant.rs`) computes: the
listed instances and everything they reach through imports, called from outside. The debugger
does not know subgame invariants yet.

## 2. Work to do

1. The one-sided game run (`--game C`) also checks C's subgame invariants. For each subgame
   invariant, the oracles walked are the entry points from `subgame_exports`. Use that function;
   do not copy it. Move it to a place that both `prove` and the debugger can call, if it is not.
2. Each entry point is a **subgame tree**: the entry oracle with the subgame below it inlined. It
   reuses the side tree code; the side tree is the subgame tree of the whole composition.
3. In an equivalence run, every package, game and subgame invariant of both sides is a built-in
   dependency of every claim, as in `prove` (old state always; new state except for `no-abort`
   and `equal-aborts`).
4. A lemma that names an invariant as a dependency gets a normal error that says invariants are
   built-in dependencies. Replace the `unreachable!` in `writers/smt/contexts/equivalence/emit.rs`.

## 3. Tests first

- [ ] Red: a small composition `A → B → C`, with a package `R` outside that also calls `C`, and a
      subgame invariant `packages (B)`. The debugger walks exactly the entry points `prove`
      checks: the calls into `B`, and `R → C`. Assert the list.
- [ ] A subgame invariant that a call into `C` from `R` breaks is reported on that entry point.
- [ ] A lemma with a subgame invariant as a dependency gives the error, not a panic.
- [ ] Debug and `prove` verdicts agree on the fixture, claim by claim.

## 4. Acceptance

- [ ] All tests green. CRAP gate on the diff.
