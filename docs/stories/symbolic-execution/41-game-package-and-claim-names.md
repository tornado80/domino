# Story 41 — `--game C --package inst`, claim names and the assumption set

**Epic:** `epic-type-parameters-and-subgames-in-the-debugger.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** 40.
**Decisions:** ADR 0029.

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
- The `--package` and `--game` CLI semantics are still this branch's (`crates/domino/src/cli.rs`).
  The keks CLI (`project/configuration.rs`, `Wildcard`) is not taken.

### Inherited from story 39

- In a one-sided check (`free_theorem` in `src/game_invariant/free.rs`, `open_game_theorem` in
  `src/package_invariant/open_game.rs`), each free type parameter is bound like an instance
  binds it, to `Type::free_type_parameter(owner, name)`: the sort `TypeParam_<Owner>_<Name>`
  (`UserDefinedType::FreeTypeParameter`). Both `C` and `C$side` get the sort of owner `C`. A new
  one-sided entry point (a subgame, `--game C --package inst`) must build its game instance
  through these functions, or bind the types the same way.
- When a base declaration has a free sort, `emit_base_declarations` adds
  `(set-option :finite-model-find true)` after `set-logic`. Without it cvc5 says `unknown`.
  Equivalence SMT does not change (checked byte for byte).
- The model text of a failing claim has `; cardinality of TypeParam_… is N` and elements
  `@TypeParam_…_k`. Fixture: `testdata/type-params` (`C` verifies, `Wrong` fails, package `P`).

### Inherited from story 40

- `subgame_exports` and the checks are in `src/game_invariant/subgame.rs`. `checks(eqctx, comp,
  selected)` gives one `Check { subgame, comp, claims }` for the game invariants (on the exports)
  and one for each subgame invariant (on its entry points). `comp` is the composition with the
  entry points as its exports; build its free theorem with `composition_theorem(&check.comp)`.
  `domino prove --game` (`prove.rs`) and `domino debug --game` (`debug/game_run.rs`) both use it.
- `debug::game_run::game_runs(project, C, oracle, claim)` gives the runs `(oracle, claim)`: a
  subgame entry point runs with the subgame invariant as its claim and writes into
  `!game!/C/<entry>/<invariant>/`. `run_game_command` with no claim walks only the exports.
- `prove --game` has one UI row per check: `C`, then `C subgame <name>`.
- `EquivalenceContext::left_subgame_packages(claim_name)` gives the package list of a subgame
  invariant. A proof that names an invariant gives `Error::ClaimNamesInvariant`.
- Every equivalence claim except `no-abort`, `equal-aborts` and the invariant claims assumes
  all invariants on the new states (`claim_own_dependency_names` names them for the debugger).
- An equivalence still checks a subgame invariant on all of its oracles.
- Fixture: `testdata/subgame` (`G`: `a -> b -> c`, `r -> c`; invariants `calls`, `wone`,
  `small`; `small` fails on the entry point `Set`).

## 1. Why this story exists

A package invariant has two meanings: for the template, with open calls (this branch), and in
each composition, as a one-package subgame with the imports inlined (siccegge). The owner wants
to run both and compare them, in `domino prove` and in `domino debug`. Today `--package` and
`--game` conflict (`crates/domino/src/cli.rs`).

## 2. Work to do

1. Flags, the same in `prove` and `debug`:

   | Flags | Check |
   |---|---|
   | `--package P` | template `P`, open calls (no change) |
   | `--game C` | game and subgame invariants of `C` |
   | `--game C --package inst` | package invariants of instance `inst` of `C`, as a one-package subgame |
   | add `--claim n` | only invariant `n` of that scope |

   With `--game`, `--package` takes an instance name. A wrong name gets an error that lists C's
   instances with their templates. Remove the `conflicts_with` between the two flags.
2. `--claim` matches the short name or the full name (`SmtStatementKind::name()`, for example
   `subgame-invariant!<name>!<game>!<inst>-<inst>!`). Generate both names for each invariant in
   scope and compare; do not parse. In `prove`, the wildcard applies to both.
3. A full name without `--game` finds its claim in the composition that it names. With
   `--package P` alone, a full name gets an error that says to add `--game`. When nothing
   matches, the error lists the short names in scope.
4. Assumptions: `--package P` alone assumes only P's own invariants. Each `--game C` form assumes
   all invariants of `C` in the old state plus `no-abort`. A run with `--claim` writes one line in
   its report that the induction is complete only when every invariant of `C` is checked.
5. The EasyCrypt commands do not change.
6. Update the `--help` texts and `00-overview.md`.

## 3. Tests first

- [x] `--game C --package inst` checks the instance's package invariants on the entry points of
      its one-package subgame; `--package P` still uses open calls. Give a fixture where the two
      verdicts differ (an invariant that needs the import's behavior).
- [x] `--claim` with a short name and with a full name select the same claim; a pasted full name
      without `--game` works.
- [x] The wrong-instance error and the no-match error list the names.
- [x] `--game C` assumes the package invariants of C's instances (check the SMT).

## 4. Acceptance

- [x] All tests green. CRAP gate on the diff. `domino easycrypt` SMT unchanged.
