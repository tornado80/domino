# Epic — invariants once per composition, one frame shape, viewer clean-up

**Parent epic:** Symbolic-Execution Proof Debugger — read `00-overview.md` first.
**Previous epic:** `epic-type-parameters-and-subgames-in-the-debugger.md` (stories 37 to 44).
**Branch:** `amir/easycrypt-export`
**Decisions:** owner review of the open decisions of stories 37 to 44, 2026-12-05. ADR 0031 (new),
ADR 0028 point 5, ADR 0029 point 1 and 6, ADR 0030 points 1 to 4.
**Effort:** L.
**Status:** stories 45 to 49 implemented. Complexity is UNMEASURED for all five (bwrap). Open
owner decisions: story 45 (3), 46 (4), 47 (3), 48 (1), 49 (2); see the implementation reports.

---

## 1. Goal

Prove the package, game and subgame invariants **once for each composition**, with free
parameters, and let the equivalences only **assume** them. This removes slow, repeated work and the
invariant marks from the hop tree of the debugger. Also make the two listings build one frame shape
for an inlined call, give subgame entry points unique names, and clean up the viewer code.

After this epic:

- Plain `--game C` checks every invariant of `C`, package invariants included (ADR 0029).
- An equivalence (in `prove` and `debug`) proves only its own claims, the relational `invariant`
  claim included, and assumes the package, game and subgame invariants (ADR 0031).
- A whole theorem run does plain `--game C` for each composition it uses, then the hops.
  `prove --gamehop N --check-invariants` adds the checks for one hop (ADR 0031).
- Subgame entry points are named `<instance>.<oracle>` (ADR 0028 point 5).
- Every inlined frame ends with a closing line in both listings (ADR 0030 point 3).
- The viewers share their repeated code, only the lockstep viewer links its panes, and the scroll
  link has a browser test (ADR 0030 points 1 and 2).

## 2. Stories

| Order | # | Story | File | Depends on | Status |
|---|---|---|---|---|---|
| 1 | 45 | Plain `--game C` checks every invariant of `C` | `45-plain-game-checks-every-invariant.md` | — | Done |
| 2 | 46 | An equivalence assumes the invariants; a theorem run checks them first | `46-a-gamehop-assumes-the-invariants.md` | 45 | Done |
| 3 | 47 | Subgame entry points are named `<instance>.<oracle>` | `47-subgame-entry-point-names.md` | — | Done |
| 4 | 48 | Every inlined frame has a closing line in both listings | `48-one-frame-shape.md` | — | Done |
| 5 | 49 | Viewer clean-up: shared code, no sequential link, a browser test | `49-viewer-clean-up.md` | — | Done |

Do them in this order, one story per session.

## 3. Out of scope

- EasyCrypt: `domino easycrypt …` and its SMT do not change (ADR 0029 point 5).
- Randomness-mapping anchors in the sequential viewer (ADR 0030, Rejected).
- Running `prove` or `debug` on 4WHS-size projects or SPQXDH in tests. Small, capped fixtures only.

## 4. Complexity

**UNMEASURED so far** (bwrap fails with `loopback: Failed RTM_NEWADDR`). Each story runs
`.sdlc-workspace/crap-coverage.sh <filter>` on the symbols it edits; if it cannot run, report
UNMEASURED and count CC by hand. Known risks: `src/project/mod.rs::prove`,
`writers/smt/contexts/equivalence/emit.rs`, `debug/ir.rs::render_call`, `debug/report.rs`.
