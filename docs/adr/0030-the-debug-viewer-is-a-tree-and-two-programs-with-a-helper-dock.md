# The debug viewer is a tree and two programs, with a helper dock

**Status:** accepted. Grilling of 2026-12-04 ("type support for debugging"), Questions 10 to 13.

Both viewers (`index.html` from `src/debug/report.rs`, and `lockstep_viewer.html`) use the 2×2
grid of story 48 (`GRID_CSS`): tree and detail on top, the two listings below. No pane can be
closed or collapsed, the two listings scroll independently, and the tree shows a mark for each
invariant verdict, which takes a lot of space. On a small screen, nothing puts the tree first.

We decided:

1. **One pane manager of our own, shared by both viewers** (Question 10). It replaces
   `GRID_CSS` and owns all layout state, kept in `localStorage`. A viewer only registers its
   panes (id, title, whether it can close). No viewer reads or sets layout state.
   - **Main row:** tree | left program | right program, with splitters. The tree cannot be
     closed. A one-sided run has one program pane.
   - **Helper dock** below the main row, with tabs: *Detail* (the selected path and its checks),
     *Invariants* (the package, game and subgame invariant verdicts, out of the tree) and
     *Overview* (the summary that is now in the header chips).
   - **Each pane** can collapse to a strip with its name, or close. A **Panes** menu opens a
     closed pane again. The dock can collapse as a whole. A **Focus tree** button collapses
     everything except the tree.
   - **No size limit on the inline code** (owner review, 2026-12-05, decision 6). The code that
     both viewers repeat (the `Panes.init` call, `showInvariants`, `pickPath`) moves into
     `panes.rs`, so that a viewer only registers its panes and gives its data.
2. **The programs scroll together through anchors** (Question 11). The anchors are the matched
   pairs of the selected path: in lockstep, its joint steps (`left_label`, `right_label`).
   **Only the lockstep viewer links its panes** (owner review, 2026-12-05, decision 7). The
   sequential trace has no matched pairs, so the sequential viewer has no anchors, no link and no
   toggle: its two panes scroll on their own. Scrolling one pane moves the other so that its position, interpolated between the
   two nearest anchors, is at the same height. A click on a line jumps the other pane to its
   partner. A *link* toggle turns this off. `Link` owns the toggle state, in its own
   `localStorage` key `domino.link.<layout key>`, not in the `Panes` state (decision 8): `Panes`
   would hold a value that it never reads. One function maps the position, at render time, so
   no scroll event loops back.
3. **The debugger listing has no braces around an inlined call** (Question 12). The `invoke` line
   is the frame header, and the argument bindings and the body are indented below it. Each
   early return stays a `goto`. Every labelled line stays. `SavedTree::VERSION` is 2 (story 42).
   **Every frame ends with its closing line `end_<Inst>_<Oracle>:`**, also without an early
   return (owner review, 2026-12-05, decision 5a). The EasyCrypt listing always closes a frame
   with its result line, so both listings then build one shape: `InlStmt::Call` holds the start
   (`label`) and the closing line, with no `Option`, no fallback to the last body line and no
   duplicate `frame_lines`. Saved trees and the lockstep fingerprint use EasyCrypt-listing labels
   only, so they do not change.
4. **The tree keeps one aggregate invariant mark for each row** (Question 13). A row shows no
   invariant mark when every invariant check on it is verified or unreachable. It shows one red
   mark with a count (`✗2`) when checks fail, and one amber mark when they are inconclusive. The
   core claims keep their marks. A click on the mark opens the *Invariants* tab, filtered to that
   path. The tab lists each invariant once (name, owner, verdict counts, failing paths), and a
   click on a path selects it in the tree. After ADR 0031, a hop tree has no invariant checks, so
   these marks remain only in the one-sided trees (`--game`, `--package`). Accepted from story 43
   (decision 6b): the tree cannot collapse; a row with failing and inconclusive checks shows only
   the red mark, with both counts in its title; the marks and the tab are computed in Rust
   (`InvariantView::of`), so that tests check them against the trace.

Rejected:

- **A docking library (dockview-core).** Each viewer file is self-contained, offline, and there
  are many on disk; the library would be copied into each one. Drag-anywhere was not needed.
- **Fixed *wide* and *narrow* presets.** One pane cannot be closed alone.
- **A closing line only after an early return** (the first version of point 3). The two listings
  then build two frame shapes, and `InlStmt::Call` needs an `Option`, a fallback rule and a
  duplicate start line.
- **Anchors in the sequential viewer** (the start, the randomness-mapping pairs and the two
  terminals). The mapping pairs need a new trace field, and with only the start and the
  terminals the panes are rarely level.
- **Padding rows to align matched lines** (as JetBrains diffs do). The padding depends on the
  selected path, so line positions would change on each selection.
- **Scroll both programs by the same pixel distance.** The panes stop being level after the
  first long one-sided block.
- **Keep the braces**, or **use the `view.rs` rendering in the debugger** (it removes lines that
  a path can go through).
- **No invariant marks in the tree.** With the dock collapsed, nothing would show that a check
  failed.
- **Per-invariant marks behind a toggle.** A setting for a choice the aggregate mark already
  makes.
