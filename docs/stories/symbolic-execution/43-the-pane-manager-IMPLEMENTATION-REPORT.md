# Story SE 43 — The pane manager: implementation report

## What changed

- `src/debug/panes.rs` (new): `PANES_CSS`, `PANES_JS` and `INVARIANTS_JS`, shared by both viewers.
  The pane manager replaces `GRID_CSS`, `initGrid` and `bindSplitter`. A viewer calls
  `Panes.init(root, { key, main, dock })` once. The pane manager alone keeps the layout, in
  `localStorage` (`domino.panes.<key>`), and validates it against the panes of the page on load.
- Main row: tree | left program | right program, with splitters. The tree does not close or
  collapse. A one-sided run (`--game`, `--package`) registers one program pane.
- Helper dock with the tabs *Detail*, *Invariants* and *Overview*. The header chips moved to
  *Overview*. The dock collapses as a whole. Each program pane collapses to a strip with its name
  or closes. The *Panes* menu opens a closed pane. *Focus tree* collapses all but the tree.
- `src/debug/invariant_marks.rs` (new): `InvariantView::of` computes the tree marks and the rows of
  the *Invariants* tab in Rust, so that a test checks them against the trace. Both pages embed it
  at `__INVARIANTS_JSON__`. On a game hop, the invariant checks are the state-relation parts of
  `invariant`; on a one-sided run, every claim is an invariant of the subject.
- Tree marks: no mark when all invariant checks are verified or unreachable; `✗n` (red) when
  checks fail; `?n` (amber) when checks are inconclusive only. The core claims keep their marks.
  A click on the mark opens *Invariants*, filtered to the path. A click on a failing path in the
  tab selects it in the tree.
- `GRID_CSS` became `LISTING_CSS` (the listing styles only). The location hash no longer has
  `gc` and `gr`.

## Tests

- New unit tests: `debug::invariant_marks::tests` (4), and
  `debug::game_run::tests::the_tree_marks_count_the_failing_game_invariant_checks_of_the_trace`
  (fixture `testdata/debug/se25`, a failing game invariant: marks equal the failing claims of the
  trace, and the page embeds them).
- Filtered runs, all green: `debug::invariant_marks` 4, `debug::report` 14,
  `debug::lockstep_viewer` 11, `debug::game_run` 10, `story21` (cvc5-lib) 2. No 4WHS or yao test
  was selected (checked with `--list`). `cargo clippy --workspace --all-targets`: no warnings.
- Determinism: `html_is_byte_identical_across_runs` (sequential) and the lockstep byte-identity
  test pass; two `domino debug --game S` runs on se25 gave identical `index.html` (`cmp`).
- Browser check: the Chrome extension needs a browser selection that a subagent cannot ask for,
  so the check used local headless Chrome (`--headless=new --dump-dom`) with a probe script in a
  copy of each page (sequential and lockstep on `story21`, one-sided on `se25`). On each page:
  close left, reopen it from the *Panes* menu, collapse and restore it, *Focus tree*, click a mark
  (opens *Invariants* filtered), click a failing path (selects it). A second load with the same
  profile showed the stored layout (Focus tree state). No JS error. Not checked: a pointer drag of
  a splitter (synthetic pointer capture), and the small-screen layout.

## Complexity

UNMEASURED. `.sdlc-workspace/crap-coverage.sh` and `sdlc crap gate` fail in bwrap
(`loopback: Failed RTM_NEWADDR: Operation not permitted`). Hand-counted CC of each edited
symbol: `InvariantView::of` 5, `InvariantView::row` 2, `InvariantRow::add` 2, `checks_of` 4,
`part_names` 1, `part_verdict` 2, `report::invariant_view` 2, `report::render_html` 1,
`lockstep_viewer::invariant_view` 2, `lockstep_viewer::render_html` 1, tests 1 to 3. JS:
`render` 4, `splitter` 6, `resize` 2, `pane` 4, `init` 7, `show` 2, `focusTree` 2, `invMark` 4,
`renderInvariants` 6. All are below 15.

## Open decisions for the owner

- Acceptance "The inline JS stays smaller than today's grid and splitter code together" is NOT
  met: `PANES_JS` is 5.7 kB, `INVARIANTS_JS` 1.6 kB, `PANES_CSS` 3.8 kB, against 1.4 kB of old
  splitter JS and 3.0 kB of `GRID_CSS`. The box stays open.
- The tree cannot collapse (chosen: "puts the tree first"); rejected: a collapse button on the
  tree, which leaves no tree on the screen.
- A row with failing and inconclusive checks shows only the red `✗n`; the title gives both counts.
- The marks and the tab are computed in Rust; rejected: computing them in page JS (no Rust test
  could check them against the trace).

## State handed to the next story

- Story 44 gets the interface in its section 6: `Panes.onLayout(fn)` for anchor re-placement,
  the pane ids `left` and `right`, the scroll elements `listings.left.pre` /
  `listings.right.pre`, and the storage keys.

## Review notes

- Deterministic scan: unmeasured (bwrap refuses the `git` step). Standards: fixed the column drag
  that lost its pointer capture, the unvalidated stored layout, the 60-pixel clamp, two interface
  comments, the mark title and the filtered empty text. Left open (judgement): the `Panes.init`
  call and `showInvariants`/`pickPath` are similar in both viewers; `render_html` takes JSON text
  in `report.rs` and a value in `lockstep_viewer.rs`. Spec: the JS size acceptance (open, above).

## Code review
- fixed-point: ee04d982
- head: 871305140f563385c5b364ff06bed72ad4b149a1
- patch-id: 1f541d149be6a009c26312a623e7b86de83ab538
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: fail
- findings-fixed: 7
- findings-open: 3
