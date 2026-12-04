# Story 42: implementation report. No braces around an inlined call in the debugger listing

A prover story on branch `amir/easycrypt-export`, Rust only.

## Result

Commits: `2d977052` (the change, tests, fixture), `b9385eb2` (`Executor::enter_call` out of
`advance`), `25db3138` (review fix: `close_line` field), then this report.

- `render_call` (`src/debug/ir.rs`) does not emit the `{` line. It emits a closing line only
  after an early return: `end_<Inst>_<Oracle>:`. The `invoke` line, the argument lines and the
  body keep one level of indentation. Early returns stay `goto end_<Inst>_<Oracle>;`.
- `InlStmt::Call`: `frame_lines.0` is now the call line (as in the EasyCrypt listing).
  `frame_lines.1` is the closing line, or the last line of the frame when it has none. The new
  field `close_line: Option<Label>` is the frame's own closing line (`end_…:`, or the EasyCrypt
  result line). The executor marks it as visited when the call returns.
- `label_of` and `last_line` moved from `fold.rs` to `InlStmt::label` and
  `InlStmt::last_line`. The folded listing (story 28) uses them; it needs no other change.
- `SavedTree::VERSION` is 2. A version 1 tree is a read error, and the oracle is proved from the
  start.
- The EasyCrypt listing does not change. The lockstep fingerprint reads the EasyCrypt listing
  only (`lockstep_fingerprint.rs`), so no fingerprint changes. The golden EasyCrypt listings
  pass unchanged.

Rejected options:
- Find the closing line from `frame_lines.1 >` the last inner line (first commit). The review
  found that this is wrong for the EasyCrypt listing (the result line is also the last body
  statement). The producer knows the fact, so it is now a field.
- Not raise `SavedTree::VERSION`. A saved tree holds EasyCrypt-listing labels, which did not
  change; the story asks for the raise, so it is done. It costs one re-proof of an interrupted
  oracle.

## Tests

- Changed snapshot (no early return): `visited_lines_cover_the_whole_inlined_call_frame`
  (`exec.rs`) and `testdata/story03/inline-hello-world.txt` (`render.rs` snapshot).
- Early return: `assert_early_return_jumps` now also checks that no line is `{`;
  `early_return_of_kem_dem_dec_is_a_goto` green. `early_return_of_prf_eval_is_a_goto` (4WHS) not
  run (memory rule).
- Old tree: `a_tree_of_an_unknown_version_or_unreadable_is_an_error_not_a_tree` (job.rs, now
  also version 1) and the new live test
  `a_version_1_tree_is_a_read_error_and_the_oracle_is_proved_from_the_start` (with
  `DOMINO_EASYCRYPT`, TWO_BRANCHES fixture): green.
- EasyCrypt lowering test now checks `close_line == Some(frame_lines.1)`.
- Filtered runs (6 GB cap, `--test-threads=1`, 4WHS tests skipped): `debug::exec debug::ir
  debug::lockstep debug::view debug::render golden_ writers::easycrypt::lower::tests`: 83 passed;
  `debug::fold`, `debug::report`, `debug::claims`, `debug::sweep`, `debug::pkg_run`,
  `debug::package_run`, `debug::game_run`: green; live `a_stale_tree_is_walked`,
  `an_oracle_without_its_tree…`: green.
- `cargo clippy --workspace --all-targets`: 0 warnings.
- Incident: a run with the filter `tree` started a 4WHS EasyCrypt compile test. I stopped it.

## Complexity

UNMEASURED. `bwrap` fails (`loopback: Failed RTM_NEWADDR: Operation not permitted`) in
`sdlc crap gate` and in `deterministic_scan`. Coverage was ingested
(`.sdlc-workspace/crap-coverage.sh`), but the gate stops at `git rev-parse`. Hand CC:

| Symbol | CC |
|---|---|
| `Inliner::render_call` | 9 |
| `Executor::advance` | 12 (was 14) |
| `Executor::enter_call` | 3 |
| `InlStmt::label`, `InlStmt::last_line` | 1, 3 |
| `SavedTree::read` | unchanged |

## Review notes

- Deterministic scan: unmeasured (needs bubblewrap).
- Fixed (Standards, hard): the derived closing line was `None` for an EasyCrypt frame, so the
  result line was not marked as visited on a return. Now the field `close_line`.
- Open (judgement): `enter_call` takes any `&InlStmt` and has an `unreachable!` for a non-call;
  `frame_lines.0` now always equals `label` (duplicate data, kept so that the EasyCrypt and
  folded-listing code does not change).
- Spec: no missing item; refactors (`InlStmt::label`/`last_line`, `enter_call`) are small scope
  additions.

## Code review
- fixed-point: 55a53a83
- head: 25db3138b85d70470ad1ed0450f6d1e4c66aa1b1
- patch-id: 8555d33b45b9ac09d259064180d3d46c843c6533
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 1
- findings-open: 2

## State handed to the next story

- The debugger listing has no braces around an inlined call; line numbers are lower than before.
- `InlStmt::Call::close_line` is the one source of "this frame has a closing line".
- Stories 43 and 44 have an "Inherited from story 42" section.
