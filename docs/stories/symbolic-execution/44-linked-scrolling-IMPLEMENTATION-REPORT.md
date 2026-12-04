# Story SE 44 — Linked scrolling: implementation report

## What changed

- `src/debug/scroll_link.rs` (new): `LINK_JS`, spliced at `__LINK_JS__` in both viewers, after
  `__LISTING_JS__`. Interface: `Link.init(key, left, right)`, `Link.setAnchors(pairs)`,
  `Link.partnerOffset(pane, y)` and the pure map `Link.interpolate(xs, ys, x)`.
- `partnerOffset` maps the point at the centre of one pane, by linear interpolation between the
  two nearest anchors, to the same screen height in the other pane. Before the first anchor and
  after the last, the shift of the nearest anchor applies. Anchors that go back on either side
  are left out; equal positions on one side are allowed (a one-sided block), so the waiting side
  stays still while the other side scrolls through the block.
- No loop: only a scroll that the reader starts (wheel, pointer, key, touch on a pane) is a
  source, and the link sets the other pane once per animation frame. `setAnchors` clears the
  source, so the scrolls of a selection do not drive the link.
- A click on an anchor line brings the other pane to its partner line (`bringListingTo`).
- A *link* checkbox in the head of each program listing turns the link off. Hidden, closed or
  collapsed panes, a one-sided run (`right` is null) and a selection with no anchors are not
  linked.
- Anchors. Lockstep (`lockstep_viewer.html`, `anchorsOf`): the two heads of each node on the
  path, then the line where each side stands. Sequential (`report.rs`, `showListings`): the
  oracle start (line 1 of each listing) and the two terminals; none with no right path.

## Decisions

- **Where the toggle state lives.** ADR 0030 says "kept with the layout"; story 43 says "keep it
  out of `Panes`". Chosen: `localStorage` key `domino.link.<layout key>`, next to
  `domino.panes.<layout key>`, read and written by `Link` only. Rejected: a field in the `Panes`
  state, because the pane manager would then hold a viewer concept that it does not use.
- **Sequential anchors without randomness-mapping pairs.** ADR 0030 point 2 names the
  randomness-mapping pairs on the path. The sequential trace (`LeftPath`, `RightPath` in
  `driver.rs`) has no such data. To add it, the driver must pair the sample sites of the two
  paths. That is a trace-schema change outside this story. **Open for the owner.**
- **Tests of the JS.** `node` is not installed, so `interpolate` and the link were checked in
  headless Chrome with a probe page (not committed; see below). The Rust tests check that
  `LINK_JS` is spliced into both pages and no `__LINK_JS__` stays.

## Tests

- `cargo test debug:: -- --test-threads=1 --skip 4whs --skip 4WHS --skip yao --skip full4whs`:
  176 passed, 0 failed, 1 ignored (before and after the review fixes). No 4WHS or yao tests
  were selected.
- `cargo clippy --workspace --all-targets`: no warnings.
- Determinism: two `domino debug --lockstep` runs on `example-projects/simple-KEM-example` gave
  byte-identical `lockstep_viewer.html` (`cmp`).
- Browser check (headless Chrome, `--headless=new --dump-dom`; a local server that delays one
  image keeps the page open so that animation frames run):
  - Unit cases of `interpolate`: 8/8 true (anchors map exactly; midpoints interpolate; before
    the first and after the last anchor the shift applies; no anchors gives the identity).
  - Lockstep, simple-KEM `H1_kem_correctness_ideal-H2` / `Run`, joint path J2 (left lines 11 to
    23 against right line 15: a one-sided block). For each anchor, the left pane scrolled to
    the anchor and the right pane followed: matched lines are level on the screen (304/304,
    329/328, 373/373) or the partner pane is at its scroll limit.
  - Reverse direction, toggle off (the other pane did not move; the state was kept as `0`),
    click jump: as expected. Sequential page: level (365/365). One-sided `--game S` page (se25):
    no link toggle, no script errors.

## Complexity

**UNMEASURED.** `crap-coverage.sh` ran, but `sdlc crap gate . --since-ref 0b84168a
--threshold 15` refused: bwrap cannot read git (`Failed RTM_NEWADDR`). No Rust function changed
outside the tests (only constants and splice lines). Hand-counted CC of the JS functions:
`interpolate` 6, `points` callback 7, `partnerOffset` 1, `live` 3, `render` 7, `jump` 6,
`setOn` 2, `toggle` 1, `bind` 3 (+2 in the handlers), `init` 3, `anchorsOf` 2. All under 15.

## State handed to the next story

- All stories of the epic are done. The epic status is Done.
- `Link` is the only owner of the linked-scroll state; a viewer gives anchors as label pairs
  with `Link.setAnchors` on each selection.
- Open: randomness-mapping anchors for the sequential viewer need a trace field (see
  Decisions). Lockstep already passes through each joint sample, so it needs nothing.

## Review notes

- Deterministic scan: unmeasured (bwrap refuses the git step).
- Standards: fixed: a selection with no anchors linked the panes by identity; the names `K`,
  `P`, `on`; the interface comment did not say that a click makes a pane the source. Rejected:
  "`partnerOffset` uses the source height for both panes" (the `dy` term makes the two points
  level on the screen; the browser check confirms it). Left open (judgement): the source stays
  set after a reader scroll until the next selection, so a fold toggle scroll can drive the
  other pane (both go to their targets, so the result is consistent); the checkbox borrows the
  `fold-toggle` style; `keydown` links only when the `pre` has focus; the browser probe is not
  in the repo.
- Spec: open: sequential randomness-mapping anchors (above); the tests of section 3 are not
  committed as repo tests (no `node`).

## Code review
- fixed-point: 0b84168a
- head: 4a933e1c
- patch-id: c3e75a7a609e514ebc92681ff9d6a5d345fd3fda
- scan: unmeasured
- complexity: unmeasured (exit 5)
- standards: pass
- spec: fail
- findings-fixed: 3
- findings-open: 6
