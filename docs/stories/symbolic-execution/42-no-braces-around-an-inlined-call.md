# Story 42 — No braces around an inlined call in the debugger listing

**Epic:** `epic-type-parameters-and-subgames-in-the-debugger.md`.
**Branch:** `amir/easycrypt-export`
**Depends on:** nothing.
**Decisions:** ADR 0030, point 3.

---

## 1. Why this story exists

`src/debug/ir.rs` (`render_call`, about lines 886-937) prints an inlined call as the `invoke` line,
a `{` line, the argument bindings, the body, and a `}` line (or `end_<Inst>_<Oracle>:` after an
early return). The `domino html` view (`view.rs`) has no braces. The owner wants the braces gone.

## 2. Work to do

1. Do not emit the `{` line. Emit the closing line only when the frame has an early return: the
   label `end_<Inst>_<Oracle>:`. Otherwise emit nothing.
2. Keep the `invoke` line (it has the `Call` label), the argument binding lines and every body
   line. Keep the indentation of one level for the frame.
3. Early returns stay `goto end_<Inst>_<Oracle>;` (story 27).
4. Labels move: raise `SavedTree::VERSION` by one. An old tree gets the existing read error.
5. Update the snapshot tests and the folded listing (story 28), which maps lines back to this
   listing.

## 3. Tests first

- [ ] A snapshot of an inlined call with no early return: no `{` or `}` line.
- [ ] A snapshot with an early return: the `goto` and the `end_…:` label, no `{`.
- [ ] `assert_early_return_jumps` (`exec.rs`) still passes.
- [ ] An old saved tree gives the read error and the run starts again.

## 4. Acceptance

- [ ] All tests green. CRAP gate on `render_call`.
