# Story 49: implementation report. Viewer clean-up: shared code, no sequential link, a browser test

A debugger story on branch `amir/easycrypt-export`, Rust and JS. ADR 0030 points 1 and 2.

## Result

Commits: the change and tests (`734812b7`), the review fixes (`13fadce0`), then this report.

- `src/debug/panes.rs` (`PANES_JS`): new `initViewer(key, programs, pickPath)`. It registers the
  tree pane, the program panes and the dock tabs Detail, Invariants and Overview, fills the
  Invariants tab and returns `showInvariants(pathId)`. Both viewers call it. A viewer gives only
  its layout key, its program panes and its `pickPath`.
- `pickPath` stays in each viewer: the two bodies are different (the sequential viewer finds a
  tree row and clicks it; the lockstep viewer maps a joint path to its node and selects it). Only
  the shape is shared, through the `pickPath` parameter.
- `src/debug/report.rs`: the sequential viewer has no scroll link. `LINK_JS` is not spliced, and
  `showListings` sets no anchors. There is no link toggle. The two panes scroll on their own.
- `src/debug/lockstep_viewer.html`: keeps `Link.init("lockstep", …)`. The invariant marks of the
  one-sided trees still work (checked in headless Chrome on `testdata/debug/se25 --game S`: 2
  marks, a click filters the Invariants tab, no script errors).
- `src/debug/scroll_link.rs`: the module doc says that only the lockstep viewer uses the link.
- New `crates/domino/tests/browser_link.rs` and its probe `crates/domino/tests/browser/link_probe.js`
  (see Tests).
- `00-overview.md`: no change. It does not describe a sequential link (only the story 44 row).

Rejected options:
- A `Viewer` object with its own state: `initViewer` needs no state, so one function is enough.
- Move `pickPath` into `panes.rs` with a flag for the viewer: this is a second code path in the
  shared code for two different tree models.
- A browser test with a local HTTP server that delays one image (the story 44 method to keep the
  page open): `--virtual-time-budget` keeps the page open with no server. Headless Chrome then runs
  timers but no animation frames and no scroll events, so the probe sends the scroll and wheel
  events itself and runs `requestAnimationFrame` on timers.

## Tests

- New unit tests: `debug::report::tests::the_sequential_page_has_no_scroll_link`,
  `the_sequential_page_keeps_no_private_viewer_start`,
  `debug::lockstep_viewer::tests::the_viewer_keeps_no_private_viewer_start`. Changed: the two
  "shared code" tests now check that each shared block is in the page exactly once, that the
  sequential page has no `LINK_JS` and that the lockstep page calls `Link.init("lockstep"`.
- New browser test `the_lockstep_link_keeps_matched_lines_level_in_chrome` (needs the `cvc5-lib`
  feature; runs only when `DOMINO_CHROME` is set and not empty). It writes the lockstep page of
  `simple-KEM-example` game hop 2, oracle `Run`, adds the probe, and loads it with
  `--headless=new --dump-dom --virtual-time-budget=10000 --window-size=1400,500` and a temporary
  profile. The probe checks the 8 `interpolate` cases and, for each anchor of the node with the
  most anchors (7 anchors), that the matched lines are level (1 pixel or less) or the other pane is
  at its scroll limit; at least one anchor must be level with no limit. Result: all 7 level, none
  at a limit. A mutation check (partner offset + 40 pixels) made the test fail.
- Commands (each with `systemd-run --user --scope -p MemoryMax=6G timeout 1800`; filters listed
  first, no 4WHS, yao, ~/ec4whs or SPQXDH test in them):
  - `cargo test -p sspverif --lib debug:: -- --test-threads=1 --skip 4whs --skip 4WHS --skip yao
    --skip full4whs`: 182 passed, 0 failed, 1 ignored.
  - `cargo test -p domino --features cvc5-lib --test debug_game --test debug_all_claims --test
    debug_package -- --test-threads=1 …skips`: 8 + 10 + 5 passed.
  - `DOMINO_CHROME=/opt/google/chrome/chrome cargo test -p domino --features cvc5-lib --test
    browser_link -- --test-threads=1`: 1 passed (1.7 s). Without the variable: passed, prints
    "skipped: DOMINO_CHROME is not set".
- `cargo build --all-targets`, `cargo clippy --workspace --all-targets` and `cargo clippy -p domino
  --features cvc5-lib --all-targets`: 0 warnings.
- No test needs a big project.
- Note: `cargo fmt --check` shows a format difference in `src/debug/lockstep_run.rs`
  (`hop_unchecked_line`). This file is not part of this story, and I did not change it.

## Complexity

**UNMEASURED.** `.sdlc-workspace/crap-coverage.sh debug::` ingested the coverage, but
`sdlc crap gate . --since-ref 351b0800 --threshold 15` refused (`bwrap: loopback: Failed
RTM_NEWADDR`). Hand count of CC for each edited function:

| Function | CC |
|---|---|
| JS `initViewer` (panes.rs) | 1 (the returned arrow: 1) |
| JS `showListings` (report.rs) | 2 (one less) |
| JS lockstep pane block (lockstep_viewer.html) | 5 |
| JS probe main function (link_probe.js) | 12 |
| Rust `browser_link::copy_dir` | 3 |
| Rust `browser_link::lockstep_page` | 1 |
| Rust `browser_link::dump_dom` | 1 |
| Rust `browser_link::the_lockstep_link_keeps_matched_lines_level_in_chrome` | 3 |
| Rust tests in `report.rs` / `lockstep_viewer.rs` | 2 or less |

All are under 15.

## Review notes

Deterministic scan: UNMEASURED (`sdlc deterministic-scan` refused, bwrap). Complexity:
UNMEASURED (see above). Standards and Spec ran as sub-agents.

Fixed (5): an empty `DOMINO_CHROME` now skips (as `DOMINO_EASYCRYPT`); the output tag length is a
constant, not `20`; a probe failure gives Chrome's exit status and stderr; a failing `interpolate`
case gives its index, got and want; the docs name the `cvc5-lib` feature and the wheel event.

Left open (judgement calls, 4):
- The probe uses page globals (`Link`, `T`, `select`, `listings`). A rename in the page breaks the
  test at run time only. This is normal for a browser probe.
- `"atLimit":false` needs only one anchor that moved freely (now all 7 do).
- The "no private viewer start" tests check that strings are absent, as the earlier tests do.
- The skipped browser test shows as passed, not ignored (the same pattern as the live EasyCrypt
  tests).

## Code review
- fixed-point: 351b0800
- head: 13fadce0ce87c373f17c0675b3e47d61403ff6b2
- patch-id: cac9dda85e34a7358409204e1777077448c2345b
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: pass
- findings-fixed: 5
- findings-open: 4

## State handed to the next story

- `initViewer` in `PANES_JS` is the one start of a viewer. A new viewer gives its key, its program
  panes and its `pickPath`.
- Only the lockstep viewer splices `LINK_JS`.
- The browser test runs with `DOMINO_CHROME=<chrome binary>` and the `cvc5-lib` feature.

## Open decisions for the owner

1. The browser test is not in any CI job (it needs Chrome and cvc5). Add a CI job, or keep it a
   local check?
2. Browsers keep an old `domino.link.sequential` key in `localStorage` from story 44. It does
   nothing now. Remove it from the page (one line in the sequential viewer), or leave it?
