# Story 47 — Subgame entry points are named `<instance>.<oracle>`

**Epic:** `epic-invariants-once-and-one-frame-shape.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** —
**Decisions:** ADR 0028 point 5 (2026-12-05, decision 3).

---

## 0. Context

- `subgame_exports(comp, packages)` (`src/game_invariant/subgame.rs`) gives the entry points of a
  subgame. Two calls of one oracle of one instance are already merged into one entry point.
- Two entry points with the same oracle name on **different** instances (two instances of one
  template) stop the run with `Error::AmbiguousEntryPoint` (`unique_entry_points`,
  `subgame.rs:136`; called in `scope.rs:151`). Fixture `testdata/subgame-clash`.
- The oracle name of an entry point is used in SMT names, run directories
  (`!game!/C/<entry>/<invariant>/`), UI rows and `--oracle`.
- Siccegge renames to `<oracle>--<instance index>` (`gameinvariant.rs:195` at 7c2b6d46);
  rejected (ADR 0028).

## 1. Work to do

1. Name every **subgame** entry point `<instance>.<oracle>` (for example `fwd2.Send`), in SMT
   names (use a character the SMT names allow; record the mapping), run directories, UI rows and
   reports. The exports of a hop and the exports of plain game invariant checks on the whole
   composition keep their names.
2. `--oracle` accepts the short name `Send` when it is unique in the check, and `fwd2.Send` always.
   A short name that matches two entry points is an error that lists the full names.
3. Remove `Error::AmbiguousEntryPoint` and `unique_entry_points`. `testdata/subgame-clash` now
   runs.
4. Update `00-overview.md` and `--help` where entry points are named.

## 2. Tests first

- [ ] `testdata/subgame-clash` runs in prove and debug; both entry points are checked, with the
      names `<instance>.<oracle>`.
- [ ] `--oracle Send` is an error there (two matches) and `--oracle fwd2.Send` selects one;
      a unique short name still works on `testdata/subgame`.

## 3. Acceptance

- [ ] All touched tests green (filtered, capped, no 4WHS). Equivalence SMT unchanged.
- [ ] Complexity: gate or hand count.
