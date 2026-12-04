# Story 43 — The pane manager: tree, two programs and a helper dock

**Epic:** `epic-type-parameters-and-subgames-in-the-debugger.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** nothing. **Blocks:** 44.
**Decisions:** ADR 0030, points 1 and 4.

---

## 1. Why this story exists

Both viewers (`index.html`, written by `src/debug/report.rs`, and `lockstep_viewer.html`) use the
2×2 grid of story 48 (`GRID_CSS`). No pane can be closed or collapsed, and the tree shows one mark
for each invariant verdict, which takes a lot of space. On a small screen, nothing puts the tree
first.

## 2. Work to do

1. One pane manager (inline CSS and JS, offline, deterministic output), shared by both viewers.
   It replaces `GRID_CSS` and the splitter code, and owns all layout state in `localStorage`. A
   viewer registers its panes (id, title, can close); it does not read or set layout state.
2. **Main row:** tree | left program | right program, with splitters. The tree cannot be closed.
   A one-sided run (`--game`, `--package`) has one program pane.
3. **Helper dock** below the main row, with tabs *Detail*, *Invariants*, *Overview* (the header
   summary chips move here).
4. Each pane can collapse to a strip with its name, or close. A **Panes** menu opens a closed
   pane. The dock can collapse as a whole. A **Focus tree** button collapses all but the tree.
5. **Tree marks:** a row shows no invariant mark when all its invariant checks are verified or
   unreachable; one red mark with a count when checks fail; one amber mark when inconclusive. The
   core claims keep their marks. A click on the mark opens *Invariants*, filtered to the path.
6. **Invariants tab:** each invariant once (name, owner, verdict counts, failing paths). A click
   on a path selects it in the tree.

## 3. Tests

- [x] Two runs on an unchanged project give byte-identical HTML.
- [x] A browser check of both viewers (small fixture): close, collapse and restore each pane;
      Focus tree; the layout survives a reload.
- [x] The tree mark counts match the trace for a fixture with a failing game invariant.

## 4. Acceptance

- [ ] All tests green (yes). The inline JS stays smaller than today's grid and splitter code together (not met: see the implementation report).

## 5. Inherited from story 42

- The debugger listing (`src/debug/ir.rs`) has no `{` or `}` line around an inlined call. The
  `invoke` line is the first line of the frame; the frame ends at its last body line, or at
  `end_<Inst>_<Oracle>:` after an early return. Line numbers of a debugger listing are one or two
  lower for each inlined call than before story 42.
- `InlStmt::label()` and `InlStmt::last_line()` give the first and last line of a statement;
  the field `InlStmt::Call::close_line` is the frame's own closing line (`end_…:` or the
  EasyCrypt result line), `None` for a frame with no early return.
- The EasyCrypt listing and the lockstep labels did not change.
