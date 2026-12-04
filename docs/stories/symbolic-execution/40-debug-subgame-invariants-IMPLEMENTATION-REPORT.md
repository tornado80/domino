# Story 40: implementation report. The debugger checks subgame invariants on the subgame's entry points

A prover story on branch `amir/easycrypt-export`, Rust only. No cherry-picks from `keks/ty-params`.

## Result

Commits: `7fd97dfd` (the change, tests, story boxes, epic, inherited facts), `0ed1b532` (review
fixes), then this report.

- `subgame_exports` is in `src/game_invariant/subgame.rs` (from `7c2b6d46`, now on a
  `Composition`). `checks(eqctx, comp, selected)` gives one `Check` for the game invariants (on
  the exports) and one `Check` for each subgame invariant (on its entry points). The `Check`
  holds the composition with the entry points as its exports, so the existing free composition,
  side tree and SMT code walk an entry point as an export. A game invariant is the subgame
  invariant of the whole composition (ADR 0028 point 3).
- `domino prove --game C` proves each check: one UI row `C`, then `C subgame <name>`.
  `--oracle` keeps the checks that walk that oracle.
- `domino debug --game C`: `game_runs` gives the runs. An entry point runs with the subgame
  invariant as its claim, into `!game!/C/<entry>/<invariant>/`. The tree is the subgame tree:
  the entry oracle with the subgame below it inlined. `debug_free` in `main.rs` is now generic
  over the run item.
- Equivalence: each claim except `no-abort`, `equal-aborts` and the invariant claims assumes
  every package, game and subgame invariant of both sides on the new states
  (`assumes_new_state_invariants`). `claim_own_dependency_names` names these assumptions for
  the debugger, so debug and prove send the same assumptions.
- A proof that names an invariant gives `Error::ClaimNamesInvariant` (help: invariants are
  built-in dependencies). Before, it gave `UndeclaredClaimName`.
- Fixed on sight: `IndicatifTheoremUI::new` panicked (`SetLoggerError`) when a process made a
  second UI. The new test calls `prove_game` in the test binary, so
  `prove_game_fails_the_oracles_whose_side_tree_fails` failed in a shared run.

Rejected options:
- Remove subgame invariants from the equivalence claims. Then `domino prove` of a theorem does
  not check them at all. The equivalence still checks them on all its oracles (sound, ADR 0028
  "Rejected" is about the one-sided check).
- Make `ClaimKind` or the SMT emit functions take an `Export` in place of an oracle name. It
  changes many signatures. A composition with the entry points as exports needs no new path.
- Keks dependency order (new state before old state). The order here keeps the shared part of
  story 19 the same for all claims; the conjunction is the same.

## Tests

Fixture `testdata/subgame`: `G` with `a -> b -> c`, `r -> c`; game invariant `calls`,
subgame invariants `wone` (`b`) and `small` (`b c`).

- New, run, green: `game_invariant::subgame::tests::*` (2: the entry points `b.Step`,
  `c.Set`; one check per subgame invariant), `debug::game_run::tests::the_debugger_walks_the_entry_points_of_each_subgame`,
  `a_subgame_invariant_broken_by_an_outside_call_fails_on_that_entry_point`,
  `debug_and_prove_agree_claim_by_claim_on_the_subgame_fixture`,
  `gamehops::equivalence::claims::tests::a_dependency_on_an_invariant_is_an_error_not_a_panic`,
  `every_claim_but_the_abort_facts_and_the_invariants_assumes_the_new_state_invariants`.
- Not red first: the new tests passed on first run (the functions did not exist before).
- `cargo test -p sspverif --lib -- parser:: writers:: transforms:: package_invariant
  game_invariant subgame gamehops debug:: invariant_claim --skip 4whs --skip yao
  --test-threads=1` (6 GB cap): 721 passed, 0 failed.
- `cargo test -p domino --features cvc5-lib --test prove_game --test debug_game --test
  debug_package --test prove_claim --test debug_all_claims`: 42 passed, 0 failed.
- `cargo clippy --workspace --all-targets --features cvc5-lib`: 0 warnings.
- Not run (memory rule): 4WHS, yao. No test needs them.

## Complexity

UNMEASURED. `bwrap --ro-bind / / --unshare-net true` fails (`loopback: Failed RTM_NEWADDR:
Operation not permitted`). Hand-counted CC of the edited symbols:

| Symbol | CC |
|---|---|
| `subgame_exports` | 5 |
| `checks` | 3 |
| `prove_game` | 8 |
| `row_name`, `verify_check` | 2, 1 |
| `GameInvariantSmtDriver::verify` / `verify_claim_group` | unchanged (3 / 3) |
| `game_runs` | 5 |
| `selected_checks`, `game_check`, `run_game_command` | 2, 3, 2 |
| `claim_assumption_parts` | about 6 (lower than before: two closures with a match moved to `invariant_names`) |
| `invariant_names`, `left_subgame_packages`, `assumes_new_state_invariants` | 3, 3, 1 |
| `claim_own_dependency_names` | 2 |
| `Declarations::from_kinds`, `lookup`, `resolve_claims` | about 6, 6, 4 |
| `debug_free` (main.rs) | unchanged (about 6) |

## Review notes

- Deterministic scan: unmeasured (the scanner sandbox needs bubblewrap).
- Standards, fixed: (1) `let composition = row` in `verify_claim_group` (a vague name); (2)
  `game_check` comment did not say the error for a composition with only subgame invariants.
- Standards, open (judgement): `declared_name` reads the name from the claim name string (as
  `invariant_claim` does); the build of the free context is in four places; the driver still has
  `#[allow(clippy::too_many_arguments)]`; `claim_own_dependency_names` and
  `emit_claim_own_assumptions` must keep one order (a `debug_assert` guards it); the logger
  error is now ignored; `FreeOracle` no longer holds the oracle.
- Spec, open (judgement): the agreement test compares the failures, not the passes; the
  dependency error has a unit test, not a project test; two entry points of one check with the
  same oracle name are not detected (story 41 can add an error); prove UI rows per check are new;
  the equivalence still checks a subgame invariant on all oracles (see Rejected options).

## Code review
- fixed-point: aa585730
- head: 0ed1b53230b5c3906ccff2b98c161d36739be2f4
- patch-id: fbe472471b6e03c0cfce90c259bd999451cf1670
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 3
- findings-open: 11

## State handed to the next story

- `checks` (`src/game_invariant/subgame.rs`) is the one source of the oracles that prove and
  debug walk for each game and subgame invariant. A new one-sided entry point (story 41,
  `--game C --package inst`) can build a `Check` the same way.
- Story 41 has a section "Inherited from story 40". Stories 42-44 need no fact from this story.
