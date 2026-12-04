# Story 37: implementation report. Merge `keks/ty-params` and cherry-pick the mangling fixes

A merge story on branch `amir/easycrypt-export`, Rust only.

## Result

- Merged `domino-repo/keks/ty-params` at **`7c2b6d46e46ed6c31a5e9e243ac867da64215127`** with a real
  `git merge` (commit `cebb2ca0`). The merge base was `47d7199c` (the branch was force-updated
  after the grilling; `0a9140d0` is no longer the base).
- Cherry-picked with `-x` from `myorigin/keks/ty-params`:
  - `fd9c1363` → `fbbd6fca` (package consts mangled by params and types).
  - `24420d14` → `aee04b7f` (game consts and game state mangled by types).
  - `9116635d` was skipped: the merge contains it (`instance_names.rs` is identical; the
    cherry-pick was empty).
- Two follow-up commits: `fdb22fa2` (clippy) and `8ce67046` (code-review fixes).

## Behavior differences (this branch kept), with the place in the code

| Difference | This branch keeps | Place |
|---|---|---|
| Prove and debug pipeline | `EquivalenceContext` with resolved claim kinds and `verify_fn.rs`; keks `verify/`, `verify/equivalence.rs`, `verify/gameinvariant.rs` not taken | `src/gamehops/equivalence/{mod,verify_fn}.rs` |
| UI | `src/ui/{mod,mock,indicatif}.rs`; keks `crates/domino/src/ui.rs` not taken | `src/ui/` |
| CLI, `--package` / `--game` | this branch's semantics (story 41 changes them); keks `project/configuration.rs` and `Wildcard` not taken | `crates/domino/src/cli.rs` |
| Package invariants | open calls (ADR 0017), not the one-package subgame | `src/package_invariant/context.rs` |
| Invariant named as a dependency | no `unreachable!("Not a valid dependency")`; a `SubGameInvariant` is a dependency like a game invariant | `src/writers/smt/contexts/equivalence/emit.rs` (`SubGameInvariant` arms), `src/gamehops/equivalence/claims.rs` |
| Subgame invariant check | checked on every oracle of the composition until story 40 | same as above |
| SMT writer | keks emit modules taken (`writer.rs` gone); `GameInstanceContext::new(game_inst, &SampleInfo)` holds the sample info, not `GameAux` | `src/writers/smt/contexts/{game_inst,oracle,pkg_inst}/emit.rs`, `game_defs.rs` |
| `test-splitinvoke` | this branch's version (the keks version is not well typed) | `test-projects/test-splitinvoke` |

The keks files that were not taken are in git: `git show 7c2b6d46:<path>`.

## Fixes found on the way (not in the story; needed for a working merge)

- The quantifier sort rewrite indexed `content[1]` of short lists (panic). `smtrewrite.rs`
  `rewrite_quantifier_sorts`.
- The keks base declarations iterate a `HashSet`. `Sorts` (`writers/smt/contexts/mod.rs`) keeps
  the order of first use, so the SMT is deterministic. This is a change in output: the goldens
  `testdata/story04`, `testdata/story34`, `testdata/debug/se25*` were regenerated (mangled names
  and order only).
- `UserDefinedType::CallRecord` (ADR 0017 call record): not a declared sort, not a sampling type.
- The sampling type check (`IllegalSampleType`) is back; it allows type parameters.
- Theorem function consts give their `Bits_n` types to the base declarations (`test-paramfun`).
- `example-projects/hello-world-type-params` moved to the one invariant file, a state relation and
  `randomness: simple`. It proves now. Their branch version did not prove on this pipeline.
- The lockstep fingerprint is now `d108b3f1fb18ee9586aa26cfc499b9c0`. Old lockstep and EasyCrypt
  session records are stale.

Rejected option: take the keks `verify/` pipeline and port the debugger to it. It removes the
claim kinds and the open calls of this branch (ADR 0017, 0027).

## Tests

- `cargo build --workspace`: clean.
- `cargo clippy --workspace --all-targets`, with and without `--features cvc5-lib`: 0 warnings.
- `cargo test --features cvc5-lib --lib -- debug:: game_invariant package_invariant lockstep gamehops story04 recording parser:: writers:: transforms:: types:: easycrypt subgame --skip 4whs --skip yao`: 1107 passed, 0 failed (before the cherry-picks).
- After the cherry-picks, the same filter without `easycrypt`: 538 passed, 0 failed.
- After the review fixes: `-- parser:: writers::smt package_invariant subgame`: 85 passed.
- `cargo test -p domino --features cvc5-lib --test debug_all_claims --test debug_game --test debug_package --test prove_claim --test prove_game`: 8 + 6 + 4 + 8 + 11 passed.
- `domino prove` (6 GB cap) exits 0 on: `test-game-consts-type-params`,
  `test-pkg-consts-type-params-one-game`, `test-pkg-consts-type-params-two-games`,
  `test-oracle-return-type-params`, `test-game-consts-int-params`, `test-paramfun`,
  `hello-world-type-params`.
- `hello-world-type-params-fail` fails with `package_type_param_mismatch`;
  `hello-world-type-params-fail2` fails with `missing_type_param_definition` (the expected errors).
- `domino gamehops` (parse only) on `~/spqxdh-domino-/SPQXDH`: exit 0; the `packages (…)` subgame
  invariants parse.
- New unit test, run: `subgame_invariant_tests::a_subgame_invariant_keeps_its_package_list`.
- Not run (big projects, memory rule): 4WHS, yao and the EasyCrypt export of them.

## Complexity

UNMEASURED. `bwrap --ro-bind / / --unshare-net true` fails (`loopback: Failed RTM_NEWADDR:
Operation not permitted`), so `.sdlc-workspace/crap-coverage.sh` and `sdlc crap gate` cannot run.
The new or changed resolution functions are small: `Sorts::add_type` CC 7, `emit_base_declarations`
CC 3, `rewrite_quantifier_sorts` CC 4, `rewrite_type` CC 4, `handle_define_subgame_invariant` CC 5,
`smt_build_parse` selector CC 3 (counted by hand from the match arms and branches).

## Review notes

- Deterministic scan: unmeasured (the scanner sandbox could not resolve the ref under bubblewrap).
- Standards: fixed two findings (a call record could be sampled; any user type was destructured
  as a call record). Open judgement calls: no unit test for the `Sorts` order; `Sorts.seen` keeps
  `Bits_n` and user names in one set; some new `pub(crate)` methods have no doc comment
  (`game_types`, `emit_invariant`, `rewrite_game`); the game name/params/types data clump. The
  merge commit is large because the story is a merge (ADR 0027).
- Spec: all items done; the open spec findings were about the missing report, now written.

## Code review
- fixed-point: c622524f
- head: 8ce67046
- patch-id: 844e2576f85877ef823df224a0a9cce7e0541501
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 2
- findings-open: 5

## Not done / deviations

- The complexity gate and the deterministic scan are unmeasured (sandbox).
- `hello-world-type-params` was changed (see above), so its result differs from the keks branch.

## State handed to the next story

- Merged SHA `7c2b6d46`; cherry-picks `fbbd6fca` (from `fd9c1363`), `aee04b7f` (from `24420d14`);
  `9116635d` already contained.
- Stories 38-41 have a section "0. Inherited from story 37" with the facts they need.
- Story 40: `subgame_exports` is only in `git show 7c2b6d46:src/gamehops/equivalence/verify/gameinvariant.rs`.
