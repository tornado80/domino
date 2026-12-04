# Story 37 — Merge `keks/ty-params` and cherry-pick the mangling fixes

**Epic:** `epic-type-parameters-and-subgames-in-the-debugger.md` (read `00-overview.md` first).
**Branch:** `amir/easycrypt-export`
**Depends on:** nothing. **Blocks:** 38, 39, 40.
**Decisions:** ADR 0027.

---

## 1. Why this story exists

The type parameter work (parser for `types {}`, type checker, instantiation, sort name mangling,
`SmtRewrite` type mapping) and the subgame invariants live on `domino-repo/keks/ty-params`. This
branch must not write them again. At the grilling, the merge base was `0a9140d0`; the branch was
about 67 commits ahead of it and this branch 284.

## 2. Work to do

1. `git merge domino-repo/keks/ty-params` into `amir/easycrypt-export`. Resolve the conflicts. The
   expected conflict areas are `src/gamehops/equivalence/smtrewrite.rs`, the SMT writer contexts,
   `crates/domino/src/cli.rs` and the UI module.
2. Cherry-pick the three fixes that are on `myorigin/keks/ty-params` only:
   `fd9c1363` (package consts mangling), `24420d14` (game consts and state mangling), `9116635d`
   (consts resolved in instance names). Skip each one that the merge already contains.
3. Keep this branch's behavior where the two branches differ, and list each difference in the
   report. Known differences:
   - `--package` and `--game` CLI semantics (changed later in story 41; keep this branch's now).
   - Package invariants: this branch uses open calls; siccegge uses the one-package subgame.
   - `unreachable!("Not a valid dependency")` for an invariant named as a dependency (story 40).
4. Record in the report the SHA of `domino-repo/keks/ty-params` that was merged.

## 3. Tests

- [ ] `cargo build/clippy --workspace`, with and without `--features cvc5-lib`: clean.
- [ ] The debug and EasyCrypt test filters that passed before the merge still pass (filtered
      `cargo test`, never unfiltered — memory rule).
- [ ] The type-parameter test projects of `keks/ty-params` (`test-pkg-consts-type-params-*`,
      `hello-world-type-params*`) give the result their branch expects.
- [ ] `domino gamehops` (parse only) on `~/spqxdh-domino-/SPQXDH` parses the
      `packages (…)` subgame invariants.

## 4. State handed to the next story

The merged SHA, the cherry-picked SHAs, and the list of behavior differences with the place in
the code of each.
