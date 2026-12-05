# Story 45 — Plain `--game C` checks every invariant of `C`

**Epic:** `epic-invariants-once-and-one-frame-shape.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** —
**Decisions:** ADR 0029 point 1 and point 6 (changed on 2026-12-05, decision 4).

---

## 0. Context (state after story 44)

- The one-sided flags are resolved for `prove` and `debug` by one resolver,
  `src/game_invariant/scope.rs`. Checks come from `src/game_invariant/subgame.rs`:
  `checks(eqctx, comp, selected)` gives one `Check` for the game invariants (on the exports) and
  one for each subgame invariant (on its entry points); `instance_check` gives the one-package
  subgame of an instance (`--game C --package inst`).
- Today plain `--game C` checks only the game and subgame invariants. The package invariants of
  `C`'s instances come only from `--game C --package inst`. But each `--game C` form **assumes**
  every invariant of `C` on the old state (mutual induction), so plain `--game C` assumes package
  invariants that it does not prove.
- `--game C --claim <full name of a package invariant>` therefore gives "no match" (story 41
  report, Rejected options).
- `prove --game C` has one UI row for each check: `C`, then `C subgame <name>`.
- `debug --game C`: `debug::game_run::game_runs(project, C, oracle, claim)`; the runs of
  `--game C --package inst` are under `!game!/C!inst/`.
- Fixtures: `testdata/subgame`, `testdata/game-package` (`Pos`, invariants `nonneg`, `small`).

## 1. Why this story exists

The induction is complete only when every assumed invariant is proved. Story 46 makes a theorem
run do plain `--game C` for each composition; that is only sound if plain `--game C` proves every
invariant of `C`.

## 2. Work to do

1. Plain `--game C` (no `--package`, no `--claim`) checks: the game invariants on the exports, each
   subgame invariant on its entry points, **and the package invariants of each instance of `C`
   that has any**, each instance as its one-package subgame (the same `instance_check` as
   `--game C --package inst`). Order: game, subgames, then instances in composition order.
2. `--game C --package inst` keeps its meaning: only that instance. `--claim` narrows any form.
3. `--game C --claim <full name of a package invariant>` and `--game C --claim <short name of a
   package invariant>` find that invariant. A short name that matches invariants of two kinds
   (for example a game invariant and a package invariant) selects both (prove: wildcard) or is an
   error that lists the full names (debug: exact name). Choose and record it.
4. `prove --game C`: one UI row more for each instance with package invariants
   (`C package <inst>`). `debug --game C`: the instance runs go under `!game!/C!inst/` as now.
5. The "induction is complete only when every invariant of `C` is checked" line appears only when
   the run is narrowed (`--package inst` or `--claim`), not for plain `--game C`.
6. Update the `--help` texts of `--game` in `crates/domino/src/cli.rs` (Prove and Debug) and the
   flag table in `00-overview.md` (§ after story 41).

## 3. Tests first

- [ ] Plain `prove --game Pos…` (fixture `testdata/game-package`, or a new small one) proves the
      package invariants of each instance as well as the game and subgame invariants.
- [ ] Plain `debug --game C` makes the instance runs.
- [ ] `--game C --claim <package invariant full name>` selects it in prove and debug.
- [ ] The narrowed-run line is written only for narrowed runs.

## 4. Acceptance

- [ ] All touched tests green (filtered runs only, 6 GB cap, skip `4whs`, `4WHS`, `yao`,
      `full4whs`; list a filter's tests with `--list` first). `domino easycrypt` SMT unchanged.
- [ ] Complexity: gate or hand count, as the epic says.
