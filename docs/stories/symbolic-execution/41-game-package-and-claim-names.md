# Story 41 — `--game C --package inst`, claim names and the assumption set

**Epic:** `epic-type-parameters-and-subgames-in-the-debugger.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** 40.
**Decisions:** ADR 0029.

---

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

- [ ] `--game C --package inst` checks the instance's package invariants on the entry points of
      its one-package subgame; `--package P` still uses open calls. Give a fixture where the two
      verdicts differ (an invariant that needs the import's behavior).
- [ ] `--claim` with a short name and with a full name select the same claim; a pasted full name
      without `--game` works.
- [ ] The wrong-instance error and the no-match error list the names.
- [ ] `--game C` assumes the package invariants of C's instances (check the SMT).

## 4. Acceptance

- [ ] All tests green. CRAP gate on the diff. `domino easycrypt` SMT unchanged.
