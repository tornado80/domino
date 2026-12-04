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

- [ ] Unit test of `partnerOffset` (a node or a Rust-embedded JS test, whichever the viewers
      already use): positions on anchors map exactly; positions between anchors interpolate.
- [ ] A browser check on a lockstep fixture with a long one-sided block: matched pairs are level
      when they pass.

## 4. Acceptance

- [ ] All tests green.

## 5. Inherited from story 42

- The debugger listing (`src/debug/ir.rs`) has no `{` or `}` line around an inlined call. The
  `invoke` line is the first line of the frame; the frame ends at its last body line, or at
  `end_<Inst>_<Oracle>:` after an early return. Line numbers of a debugger listing are one or two
  lower for each inlined call than before story 42.
- `InlStmt::label()` and `InlStmt::last_line()` give the first and last line of a statement;
  the field `InlStmt::Call::close_line` is the frame's own closing line (`end_…:` or the
  EasyCrypt result line), `None` for a frame with no early return.
- The EasyCrypt listing and the lockstep labels did not change.
