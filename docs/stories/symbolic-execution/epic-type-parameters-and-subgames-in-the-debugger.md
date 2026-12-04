# Epic — debug: type parameters, subgame invariants and a simpler viewer

**Parent epic:** Symbolic-Execution Proof Debugger — read `00-overview.md` first.
**Branch:** `amir/easycrypt-export`
**Decisions:** owner's grilling session of 2026-12-04, Questions 1 to 13. ADRs 0026 to 0030.
**Effort:** L.
**Status:** Stories 37 to 44 are done. Open: the sequential viewer has no randomness-mapping anchors yet (ADR 0030 point 2; the sequential trace has no mapping-pair data), and the owner decisions listed in the reports of stories 40 to 44.

---

## 1. Goal

Bring the type parameter work of `keks/ty-params` into this branch without a second copy of it,
and make `domino debug` and `domino prove` check typed package, game and subgame invariants.
Then make the debug viewer simpler: a tree and two programs, with the rest in a helper dock.

After this epic:

- A one-sided check (`--package`, `--game`) proves an invariant **for every type** a free type
  parameter can take (ADR 0026).
- The debugger checks subgame invariants as `prove` does (ADR 0028).
- `--game C --package inst` checks a package invariant in one composition, and `--claim` takes
  short names and siccegge's full names (ADR 0029).
- The viewer has a tree | left | right main row, a helper dock, linked scrolling and no braces
  around inlined calls (ADR 0030).

## 2. Stories

| Order | # | Story | File | Depends on | Status |
|---|---|---|---|---|---|
| 1 | 37 | Merge `keks/ty-params` and cherry-pick the mangling fixes | `37-merge-keks-ty-params.md` | — | Done |
| 2 | 38 | The type checker keeps a type parameter opaque | `38-a-type-parameter-is-opaque.md` | 37 | Done |
| 3 | 39 | A free type parameter is an uninterpreted sort in a one-sided check | `39-a-free-type-parameter-is-an-uninterpreted-sort.md` | 37, 38 | Done |
| 4 | 40 | The debugger checks subgame invariants on the subgame's entry points | `40-debug-subgame-invariants.md` | 37 | Done |
| 5 | 41 | `--game C --package inst`, claim names and the assumption set | `41-game-package-and-claim-names.md` | 40 | Done |
| 6 | 42 | No braces around an inlined call in the debugger listing | `42-no-braces-around-an-inlined-call.md` | — | Done |
| 7 | 43 | The pane manager: tree, two programs and a helper dock | `43-the-pane-manager.md` | — | Done |
| 8 | 44 | The two programs scroll together through anchors | `44-linked-scrolling.md` | 43 | Done |

37 goes first. 38 and 40 can then go in any order. 42 and 43 do not depend on the type work and
can go at any time.

## 3. Out of scope

- EasyCrypt export of typed games (ADR 0026, last paragraph).
- The per-composition meaning of a package invariant in EasyCrypt: EasyCrypt keeps the template
  lemma with open calls (ADR 0029, point 5).
- A search for small counterexamples (a type with 1 or 2 values only), as an aid.
- Running `prove` or `debug` on 4WHS-size projects or SPQXDH in tests. Small, capped fixtures only.

## 4. Sync rule for `keks/ty-params` (ADR 0027)

After story 37, take new commits from `keks/ty-params` only by `git cherry-pick`, when a story needs
them. Do not merge that branch again: it is often rebased. Each story names the commits it
cherry-picks in its implementation report.

## 5. Complexity

**UNMEASURED.** Each story runs `.sdlc-workspace/crap-coverage.sh <filter>` on the symbols it edits,
before and after it edits them. Known risks: `smtrewrite.rs` (story 39), `report.rs` and its inline
JS (stories 43, 44), `ir.rs::render_call` (story 42).
