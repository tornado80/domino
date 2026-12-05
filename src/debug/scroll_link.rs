// SPDX-License-Identifier: MIT OR Apache-2.0

//! Linked scrolling of the two program panes (ADR 0030 point 2, symbolic-execution story 44):
//! inline JS, spliced into the lockstep viewer at `__LINK_JS__`, after `__LISTING_JS__`. The
//! sequential viewer has no link (story 49): its two panes scroll on their own.
//!
//! The output is static text: a page stays byte-identical for an unchanged project.

/// The scroll link. Needs `el` and the listings of `LISTING_JS` (`bringListingTo`).
///
/// - `Link.init(key, left, right)`: once, by the viewer. `left` and `right` are listings;
///   `right` is null in a one-sided run, and then the link does nothing. With no anchors (no
///   right path selected) the link does nothing. `key` is the layout key
///   of the viewer: the *link* toggle is kept in `localStorage` under `domino.link.<key>`,
///   next to the layout `domino.panes.<key>`, and is on when nothing is kept.
/// - `Link.setAnchors(pairs)`: on each selection. `pairs` is a list of `[left label, right
///   label]` of the selected path, in path order.
/// - `Link.partnerOffset(pane, y)`: the scroll offset of the other pane for the offset `y` of
///   `pane` (`"left"` or `"right"`): the point at the centre of `pane` maps, by interpolation
///   between the two nearest anchors, to a point of the other pane at the same screen height.
/// - `Link.interpolate(xs, ys, x)`: the pure map under `partnerOffset`, for tests.
///
/// Only a scroll that the reader starts (wheel, pointer, key or touch on a pane) moves the
/// other pane, once per animation frame. A scroll that the link or a selection makes is never
/// a source, so no scroll event loops back. A hidden, closed or collapsed pane is not linked.
/// A click in a pane makes it the source. A click on a line that is an anchor brings the other
/// pane to its partner line.
pub(crate) const LINK_JS: &str = r##"const Link = (() => {
  let storeKey = null, panes = null, linked = true, pairs = [], active = null, queued = false;
  const boxes = [];
  // Piecewise-linear map through the points (xs[i], ys[i]); xs and ys do not decrease.
  // Before the first point and after the last, the shift of the nearest point applies.
  function interpolate(xs, ys, x) {
    if (!xs.length) return x;
    let i = 0;
    while (i < xs.length - 1 && xs[i + 1] <= x) i++;
    if (x <= xs[0] || i === xs.length - 1) return x + ys[i] - xs[i];
    return ys[i] + (x - xs[i]) * (ys[i + 1] - ys[i]) / (xs[i + 1] - xs[i]);
  }
  const centre = (L, label) => { const r = L.view.shown(label); return r ? r.offsetTop + r.offsetHeight / 2 : null; };
  // The anchors in pixels, now: a pair that goes back on either side is left out.
  function points() {
    const l = [], r = [];
    pairs.forEach(([a, b]) => {
      const x = centre(panes.left, a), y = centre(panes.right, b);
      if (x == null || y == null || (l.length && (x < l[l.length - 1] || y < r[r.length - 1]))) return;
      l.push(x); r.push(y);
    });
    return { left: l, right: r };
  }
  const other = pane => (pane === "left" ? "right" : "left");
  // The point at the centre of `pane` goes to the same height on the screen in the other pane.
  function partnerOffset(pane, y) {
    const pts = points(), to = other(pane), h = panes[pane].pre.clientHeight / 2;
    const c = interpolate(pts[pane], pts[to], y + h);
    const dy = panes[to].pre.getBoundingClientRect().top - panes[pane].pre.getBoundingClientRect().top;
    return Math.max(0, c - h + dy);
  }
  const live = L => L.pre.isConnected && L.pre.clientHeight > 0 && L.pre.offsetParent !== null;
  function render() {
    queued = false;
    if (!linked || !active || !pairs.length || !live(panes.left) || !live(panes.right)) return;
    panes[other(active)].pre.scrollTop = partnerOffset(active, panes[active].pre.scrollTop);
  }
  function jump(pane, e) {
    const row = linked && e.target.closest && e.target.closest(".row");
    const i = pane === "left" ? 0 : 1;
    const hit = row && pairs.find(p => p[i] === Number(row.dataset.line));
    if (hit && live(panes[other(pane)])) bringListingTo(panes[other(pane)], hit[1 - i]);
  }
  function setOn(v) {
    linked = v;
    try { localStorage.setItem(storeKey, v ? "1" : "0"); } catch (e) { /* not kept */ }
    boxes.forEach(b => { b.checked = v; });
  }
  function toggle(L) {
    const label = el("label", "fold-toggle");
    const box = el("input");
    box.type = "checkbox";
    box.checked = linked;
    box.onchange = () => setOn(box.checked);
    label.title = "scroll the two programs together";
    label.append(box, document.createTextNode(" link"));
    L.meta.parentNode.appendChild(label);
    boxes.push(box);
  }
  function bind(pane) {
    const pre = panes[pane].pre;
    ["wheel", "pointerdown", "keydown", "touchstart"].forEach(t =>
      pre.addEventListener(t, () => { active = pane; }, { passive: true }));
    pre.addEventListener("scroll", () => {
      if (active !== pane || queued) return;
      queued = true;
      requestAnimationFrame(render);
    });
    pre.addEventListener("click", e => jump(pane, e));
    toggle(panes[pane]);
  }
  function init(key, left, right) {
    if (!right) return;
    storeKey = "domino.link." + key;
    try { linked = localStorage.getItem(storeKey) !== "0"; } catch (e) { linked = true; }
    panes = { left, right };
    bind("left");
    bind("right");
  }
  const setAnchors = list => { pairs = list; active = null; };
  return { init, setAnchors, partnerOffset, interpolate };
})();
"##;
