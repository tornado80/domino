# Story 48 — Every inlined frame has a closing line in both listings

**Epic:** `epic-invariants-once-and-one-frame-shape.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** —
**Decisions:** ADR 0030 point 3 (2026-12-05, decisions 5 and 5a).

---

## 0. Context (state after story 42)

- `InlStmt::Call` (`src/debug/ir.rs:160`) has `label`, `frame_lines: (Label, Label)` and
  `close_line: Option<Label>`. `frame_lines.0` always equals `label` (duplicate data).
- The **Domino listing** (`render_call`, `ir.rs` about line 970) prints `end_<Inst>_<Oracle>:`
  only after an early return; otherwise `close_line` is `None` and the frame ends at its last body
  line (`close_line.unwrap_or(self.line)`).
- The **EasyCrypt listing** (`src/writers/easycrypt/lower.rs` about line 1166) always closes a frame
  with the result line `ec_r<N> <- ec_result;`: `close_line: Some(close_label)`.
- The executor marks the closing line as visited when the call returns. The folded listing
  (story 28) uses `InlStmt::label` and `InlStmt::last_line`.
- `SavedTree::VERSION` is 2 and stays 2: saved trees and the lockstep fingerprint use only
  EasyCrypt-listing labels.

## 1. Work to do

1. The Domino listing always prints `end_<Inst>_<Oracle>:` after an inlined body, at the indent of
   the `invoke` line. Early returns stay `goto end_<Inst>_<Oracle>;`.
2. `InlStmt::Call` holds `label` (the start) and `close_line: Label` (no `Option`). Remove
   `frame_lines`. Both producers build this one shape; remove the fallback to the last body line
   and every branch on a missing closing line (executor, folded listing, renderers, tests).
3. Update the Domino-listing snapshots (`testdata/story03/inline-hello-world.txt` and others) and
   check that the EasyCrypt listings and goldens do not change.
4. `domino inline` / `domino html` (`view.rs`) do not change unless they use `InlStmt::Call`.

## 2. Tests first

- [x] A call without an early return ends with `end_<Inst>_<Oracle>:` in the Domino listing.
- [x] The closing line is visited on return in both listings (existing tests, adapted).
- [x] EasyCrypt goldens unchanged; lockstep fingerprint unchanged.

## 3. Acceptance

- [x] All touched tests green (filtered, capped, skip 4WHS and yao; list a filter first).
- [x] Complexity: gate or hand count; `render_call` stays under CC 15.
