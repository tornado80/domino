# Story 41: implementation report. `--game C --package inst`, claim names and the assumption set

A prover story on branch `amir/easycrypt-export`, Rust only. No cherry-picks from `keks/ty-params`.

## Result

Commits: `2fe1c9a9` (the change, tests, fixtures, docs), `449bcb90` (review fix), then this report.

- `src/game_invariant/scope.rs` is the one resolver for `prove` and `debug` (ADR 0029).
  `one_sided(project, game, package, claim)` gives `OneSided::Template(P)` or
  `OneSided::Game(GameScope { composition, instance })`. `scope_checks(eqctx, comp, scope, claim,
  ClaimMatch)` gives the checks. `CheckKind` (`Game`, `Subgame(name)`, `Instance(inst)`) replaces
  `Check.subgame`.
- `--game C --package inst` checks the package invariants of `inst` on the entry points of its
  one-package subgame (imports inlined). A wrong instance gives `UnknownInstance` with
  `inst (Template)` for each instance. UI row: `C package inst`. Debug runs go into
  `!game!/C!inst/<oracle>/<claim>/`.
- `--claim` compares with the short name (from the declaration, through
  `EquivalenceContext::left_invariant_declaration`) and with the full name. It does not parse.
  `prove` uses a wildcard on both, `debug` an exact name; the debug run directory has the short
  name. A full name alone (no `--game`, `--package`, `--theorem`) selects its composition and
  instance. With `--package P` alone, a full name gives `FullNameNeedsGame` ("Add `--game G`
  --package p"). No match lists the short names in scope.
- Assumptions: unchanged code; the base frame already asserts every left invariant on the old
  state. A test now checks the SMT (`a_game_scope_assumes_the_package_invariants_on_the_old_state`).
  `--package P` alone is unchanged (only P's invariants). The assumption line now names the game
  and subgame invariants too and points to `--game C --package <instance>`. A run with an
  instance or `--claim` prints (prove) or writes into `summary.txt` (debug) that the induction is
  complete only when every invariant of `C` is checked.
- Owner item, two entry points with one oracle name: `subgame_exports` now merges two calls of
  one oracle of one instance (they are the same entry point; before, they were two exports with
  one name). Two entry points with one name on different instances give
  `Error::AmbiguousEntryPoint` (names the instances, says to add an alias). Fixture
  `testdata/subgame-clash`.
- `--package` and `--game` do not conflict in `prove` and `debug`. EasyCrypt commands and their
  SMT do not change (no EasyCrypt code path changed). Equivalences still check subgame invariants
  on all oracles.

Rejected options:
- Make entry-point names unique (for example `Ping@q1`). The oracle name is in SMT function names,
  in run directories and in `--oracle`; renaming changes them for each check. The error can block
  a valid project that calls two instances of one template from outside a subgame: owner decision.
- `--game C --claim <package full name>` selects the instance. The ADR table gives `--game C` the
  game and subgame invariants only; the full name alone does select it.

## Tests

Fixture `testdata/game-package`: `Pos` (`w <- invoke Get()`, invariants `nonneg`, `small`) and
`One` (`Get` returns 1) in `G`. Template fails, `--game G --package p` verifies.

- New, run, green: 9 in `game_invariant::scope::tests`, 2 in `invariant_claim::tests`; CLI
  `prove_game`: `an_invariant_that_needs_the_import_fails_for_the_template_and_holds_in_the_game`,
  `a_full_claim_name_alone_proves_the_invariant_in_its_composition`,
  `a_full_claim_name_with_a_template_says_to_add_game`,
  `a_wrong_instance_and_a_wrong_claim_list_the_names`; `debug_game`:
  `an_instance_scope_writes_into_its_own_game_directory`.
- Changed: assumption-line texts; `debug_package` clap test no longer expects `--game` to conflict.
- `cargo test -p sspverif --lib -- parser:: writers:: transforms:: package_invariant game_invariant
  subgame gamehops debug:: invariant_claim --skip 4whs --skip yao --test-threads=1` (6 GB cap):
  732 passed, 0 failed (before the review fix; the touched tests ran again after it: green).
- `cargo test -p domino --features cvc5-lib --test prove_game --test debug_game --test
  debug_package --test prove_claim --test debug_all_claims`: all green.
- `cargo clippy --workspace --all-targets --features cvc5-lib`: 0 warnings.
- Not run (memory rule): 4WHS, yao. No new test needs them.

## Complexity

UNMEASURED. `bwrap` fails (`loopback: Failed RTM_NEWADDR: Operation not permitted`). Hand CC:

| Symbol | CC |
|---|---|
| `left_invariant_declaration` | 4 |
| `select_scoped`, `ClaimMatch::matches` | 4, 2 |
| `package_claims`, `under_no_abort`, `claims` | 3, 1, 1 |
| `subgame_exports` | 7 |
| `instance_check`, `unique_entry_points` | 1, 3 |
| `one_sided`, `scope_of_full_name` | 5, 5 |
| `scope_checks`, `instance_claims`, `scoped`, `induction_note` | 6, 3, 2, 2 |
| `prove_game`, `row_name` | 8, 3 |
| `game_runs`, `selected_checks`, `game_check`, `run_game_command` | 5, 3, 3, 4 |
| main.rs `one_sided_scope`, `prove`, `debug`, `debug_game` | 2, 6, 5, 3 |

## Review notes

- Deterministic scan: unmeasured (needs bubblewrap).
- Fixed: the two arms of `scope_checks` repeated the claim selection.
- Standards, open (judgement): `scope_of_full_name` skips a composition that does not load
  (`.ok()?`), so the user then sees a no-match error; `one_sided_scope` in main takes
  `&Option<String>` and a `theorem_given` flag; `selected_checks` maps one game error back to
  the debug variant; `scoped` gives `""` when a claim has no declaration (not possible today);
  `select`/`select_exact` (template) and `select_scoped` (game) live side by side.
- Spec, open (judgement): the full-name lookup builds the free context of every composition on
  each `--package P --claim x` run and each theorem-less `--claim` run (slow on big projects);
  with `--claim`, only the selected checks are tested for name clashes; `declared_name` in
  `subgame.rs` (story 40) still splits the claim name; a game and a subgame invariant with one
  short name would share a debug directory; the merge of identical entry points is new.

## Code review
- fixed-point: 656a40d4
- head: 449bcb904e1f3de4e645ff826f425d49f1cc0b45
- patch-id: 9d0f38be94c054f54837c9a69e1043bb6e5aa99f
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 1
- findings-open: 10

## State handed to the next story

- `scope.rs` is the one source of one-sided scopes. A new one-sided flag goes there.
- Stories 42-44 (viewer) need no fact from this story; their files have no Inherited section.
