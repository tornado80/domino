# Story 49 — Viewer clean-up: shared code, no sequential link, a browser test

**Epic:** `epic-invariants-once-and-one-frame-shape.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** —
**Decisions:** ADR 0030 points 1 and 2 (2026-12-05, decisions 6, 7, 7b and 8).

---

## 0. Context (state after story 44)

- Pane manager: `src/debug/panes.rs` (`PANES_CSS`, `PANES_JS`, `INVARIANTS_JS`). Scroll link:
  `src/debug/scroll_link.rs` (`LINK_JS`: `Link.init`, `setAnchors`, `partnerOffset`,
  `interpolate`). Viewers: `src/debug/report.rs` (sequential `index.html`) and
  `src/debug/lockstep_viewer.html` / `lockstep_viewer.rs`.
- The review of story 43 found code that both viewers repeat: the `Panes.init` call,
  `showInvariants` and `pickPath`.
- The sequential viewer links its panes with 2 anchors (`report.rs:1108-1110`, `Link.init(
  "sequential", …)` at about line 1235).
- `node` is not installed. Story 44 checked `interpolate` (8 cases) and the lockstep link in
  headless Chrome with a probe page that is not in the repo (story 44 report, Tests). Live
  EasyCrypt tests use the pattern "run only when `DOMINO_EASYCRYPT` is set".
- The link toggle state is in `localStorage` key `domino.link.<layout key>`, owned by `Link`
  (accepted, decision 8: no change).

## 1. Work to do

1. Move the repeated viewer code (`Panes.init` call, `showInvariants`, `pickPath`, and anything
   else the two viewers repeat) into `panes.rs`. A viewer only registers its panes and gives its
   data. No size limit applies.
2. Remove the scroll link from the sequential viewer: no `Link.init`, no anchors, no toggle; its
   two panes scroll on their own. The lockstep viewer keeps the link.
3. Add a browser test that runs only when `DOMINO_CHROME` (path to a Chrome binary) is set:
   the 8 `interpolate` cases, and on a small lockstep page (simple-KEM fixture or smaller) that
   matched lines are level after a scroll. Without the variable it is skipped. Use the same
   headless method as the story 44 probe (`--headless=new --dump-dom`).
4. Update `00-overview.md` if it describes the sequential link.

## 2. Tests first

- [ ] The sequential `index.html` has no `Link.init` and no link toggle; the lockstep page has.
- [ ] Both viewers include the shared code once (no duplicate function bodies).
- [ ] With `DOMINO_CHROME` set, the browser test passes; without it, it is skipped.

## 3. Acceptance

- [ ] All touched tests green (filtered, capped, skip 4WHS and yao).
- [ ] Complexity: gate or hand count (JS functions counted by hand, each under 15).
