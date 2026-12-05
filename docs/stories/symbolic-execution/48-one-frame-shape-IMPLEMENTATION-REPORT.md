# Story 48: implementation report. Every inlined frame has a closing line in both listings

A debugger story on branch `amir/easycrypt-export`, Rust only. ADR 0030 point 3.

## Result

Commits: the change and tests, the review fixes
(`0e79dd4a`), then this report.

- `src/debug/ir.rs::render_call`: the Domino listing always prints `end_<Inst>_<Oracle>:` after an
  inlined body, at the indent of the `invoke` line. The label comes from the same `Frame::end`
  cell that an early return fills (`get_or_init`), so the `goto` target and the closing line are
  always the same label, and `EndLabels::fresh` keeps the labels unique.
- `InlStmt::Call`: `frame_lines` is removed; `close_line` is a `Label` (no `Option`). The frame
  runs from `label` to `close_line`. `InlStmt::last_line` returns `close_line`.
- `src/writers/easycrypt/lower.rs`: builds the same shape (`close_line: close_label`). The
  EasyCrypt listing text does not change.
- `src/debug/exec.rs`: `FrameKind::Call::close_label` is a `Label`; a `Return` that resumes the
  caller always marks it visited (an abort does not). `frame_opening` (test) uses `close_line`.
- `view.rs` (`domino inline` / `domino html`) does not use `InlStmt::Call` and does not change
  (story point 4). See open decision 1.
- Docs: module doc of `ir.rs` and `lower.rs`, `Frame::end` comment, `docs/inlined-oracle-ir.md`.

Rejected options:
- Keep `close_line: Option<Label>` and print the line only after an early return: this keeps two
  frame shapes, which ADR 0030 point 3 removes.
- Allocate the `end_` label before the body for every frame: this changes the order of the
  `_2`/`_3` suffixes of early-return labels for no gain.

## Tests

- Changed: `debug::exec::tests::visited_lines_cover_the_whole_inlined_call_frame` (the listing
  now ends the frame with `end_rand_UsefulOracle:`; visited lines `(3, 8)`, terminal at line 8):
  this is the test "a call without an early return ends with `end_<Inst>_<Oracle>:`" and "the
  closing line is visited on return" for the Domino listing.
- Changed: `writers::easycrypt::lower::tests` call-frame check (uses `close_line`; the EasyCrypt
  closing line is the `<- ec_result` line and is after the argument lines).
- Snapshot: `testdata/story03/inline-hello-world.txt` (pinned by
  `debug::render::tests::snapshot_hello_world_useful_oracle`). No other snapshot holds an inlined
  Domino listing (grep for `// return from`).
- EasyCrypt goldens and lockstep fingerprint: no golden file changed, and the tests that pin them
  (in `debug::` and `writers::easycrypt::lower`) pass unchanged.
- Commands (each with `systemd-run --user --scope -p MemoryMax=6G timeout 1800`, `--test-threads=1
  --skip 4whs --skip 4WHS --skip yao --skip full4whs`; each filter listed first; the `debug::` list
  holds one `full_4whs` and one `yao` test, which the skips remove):
  - `cargo test -p sspverif --lib debug::`: 179 passed, 1 ignored.
  - `cargo test -p sspverif --lib writers::easycrypt::lower`: 21 passed.
- `cargo build --all-targets`, `cargo clippy --workspace --all-targets` and `cargo clippy -p
  domino --features cvc5-lib --all-targets`: 0 warnings.
- No test needs a big project.

## Complexity

**UNMEASURED.** `.sdlc-workspace/crap-coverage.sh debug::exec` ingested the coverage, but
`sdlc crap gate . --since-ref c408349a --threshold 15` refused (`bwrap: loopback: Failed
RTM_NEWADDR`). Hand count of CC for each edited function:

| Function | CC |
|---|---|
| `ir::Inliner::render_call` | 6 (one less: the `map` on a missing label is gone) |
| `ir::InlStmt::last_line` | 3 |
| `exec::Executor::enter_call` | 3 |
| `exec::Executor` return pop (`st.visited.push`) | unchanged |
| `exec::tests::frame_opening` | 4 |
| `lower` call builder | unchanged |

All are under 15.

## Review notes

Deterministic scan: UNMEASURED (`sdlc deterministic-scan` refused, bwrap). Complexity:
UNMEASURED (see above). Standards and Spec ran as sub-agents.

Fixed (2): the `Frame::end` comment said "set by the first early return"; `docs/inlined-oracle-ir.md`
still described `frame_lines` with braces.

Left open (judgement calls, 2):
- The EasyCrypt test checks the closing line with `contains(" <- ec_result")`, not an exact line
  (as before).
- No new test has an early return and a closing line in one frame; the existing early-return
  tests (`early_return_of_prf_eval_is_a_goto` and others) cover it and pass.

## Code review
- fixed-point: c408349a
- head: 0e79dd4a825ef9a457cf23b1f7810223749c2639
- patch-id: b0e47a2ff4258928b74c420e9318b26e01ae5f61
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 2
- findings-open: 2

## State handed to the next story

- `InlStmt::Call` has one frame shape: `label` opens the frame, `close_line` closes it, in both
  listings. No code branches on a missing closing line.

## Open decisions for the owner

1. `domino inline` / `domino html` (`view.rs`) have their own frame rendering and still print
   `end_<Inst>_<Oracle>:` only after an early return. Now they differ from the debugger listing.
   Make `view.rs` always print the closing line too (a small change in `view.rs` near the
   `callee.end.get()` line)?
