# Story 44 — The two programs scroll together through anchors

**Epic:** `epic-type-parameters-and-subgames-in-the-debugger.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** 43.
**Decisions:** ADR 0030, point 2.

---

## 1. Why this story exists

The two program panes scroll independently. Matched lines exist only on the selected path: in
lockstep, each joint step has a `left_label` and a `right_label` (`lockstep_report.rs`); a
sequential run has the oracle start, the randomness-mapping pairs on the path and the two
terminals.

## 2. Work to do

1. Each viewer gives the pane manager the anchors of the selected path: a list of
   (left line, right line).
2. One function `partnerOffset(pane, y)` maps a scroll position of one pane to the other pane, by
   interpolation between the two nearest anchors. It runs at render time, with one scroll
   position as the source, so no scroll event loops back.
3. A click on a line jumps the other pane to its partner line, when it has one.
4. A *link* toggle in the program pane header turns linked scrolling off. The state is kept with
   the layout.
5. A one-sided run has one program pane and no anchors.

## 3. Tests

- [x] Unit test of `partnerOffset` (a node or a Rust-embedded JS test, whichever the viewers
      already use): positions on anchors map exactly; positions between anchors interpolate.
- [x] A browser check on a lockstep fixture with a long one-sided block: matched pairs are level
      when they pass.

## 4. Acceptance

- [x] All tests green.

## 5. Inherited from story 42

- The debugger listing (`src/debug/ir.rs`) has no `{` or `}` line around an inlined call. The
  `invoke` line is the first line of the frame; the frame ends at its last body line, or at
  `end_<Inst>_<Oracle>:` after an early return. Line numbers of a debugger listing are one or two
  lower for each inlined call than before story 42.
- `InlStmt::label()` and `InlStmt::last_line()` give the first and last line of a statement;
  the field `InlStmt::Call::close_line` is the frame's own closing line (`end_…:` or the
  EasyCrypt result line), `None` for a frame with no early return.
- The EasyCrypt listing and the lockstep labels did not change.

## 6. Inherited from story 43

- The pane manager is `src/debug/panes.rs`: `PANES_CSS`, `PANES_JS` (spliced at `__PANES_CSS__`
  and `__PANES_JS__` in both viewers) and `INVARIANTS_JS`. The old `GRID_CSS`, `initGrid` and
  `bindSplitter` are gone. The listing styles are `LISTING_CSS` in `src/debug/report.rs`.
- The JS interface: `Panes.init(root, { key, main, dock })` (once, by the viewer),
  `Panes.show(id)` (open a pane or select a dock tab) and `Panes.onLayout(fn)`: `fn()` runs after
  each layout change (collapse, close, open, splitter move, dock change). Register the anchor
  re-placement there. No hook runs on a selection or on a scroll: bind the scroll handlers on
  `listings.left.pre` and `listings.right.pre` (the scrolling `<pre>` of each program pane).
- The program panes have the ids `left` and `right`. A one-sided run registers only `left`, and
  the page removes `#cell-right`. A closed or collapsed program pane has a zero-height or hidden
  `pre`: the scroll link must do nothing then.
- The layout is in `localStorage` under `domino.panes.sequential`, `domino.panes.lockstep` or
  `domino.panes.side`. The location hash keeps only the selection and the scroll offsets
  (`ls`, `rs`, and `ts`, `ds` in the lockstep viewer); `gc` and `gr` are gone. A *link* toggle
  is a viewer choice, not layout state: keep it out of `Panes`.
- The browser check used headless Chrome (`google-chrome --headless=new --dump-dom`) with a probe
  script spliced into a copy of the page; `node` is not installed on this machine.
