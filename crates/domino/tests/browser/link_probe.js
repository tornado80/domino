// The browser probe of the scroll link (symbolic-execution story 49). The test splices it into a
// lockstep page; it writes its result as JSON into a new `<pre id="probe-out">`. A matched pair
// of lines is `ok` when the two lines are level (1 pixel or less) or the other pane is at its
// scroll limit.
// Headless Chrome with `--virtual-time-budget` runs timers but no animation frames and no
// scroll events, so the probe sends the scroll event itself and runs frames on timers.
window.requestAnimationFrame = cb => setTimeout(() => cb(performance.now()), 16);
(async () => {
  const out = { interpolate: [], level: [], errors: [] };
  window.addEventListener("error", e => out.errors.push(String(e.message)));
  const done = () => { const p = el("pre", null, JSON.stringify(out)); p.id = "probe-out"; document.body.appendChild(p); };
  const frames = n => new Promise(r => setTimeout(r, 20 * n));
  try {
    // [xs, ys, x, expected] of `Link.interpolate`.
    const cases = [
      [[], [], 5, 5],
      [[10, 20], [30, 50], 10, 30],
      [[10, 20], [30, 50], 20, 50],
      [[10, 20], [30, 50], 15, 40],
      [[10, 20], [30, 50], 0, 20],
      [[10, 20], [30, 50], 25, 55],
      [[10, 20, 40], [10, 30, 30], 30, 30],
      [[10], [15], 3, 8],
    ];
    // Only the failing cases are listed, with the value that `interpolate` gave.
    cases.forEach(([xs, ys, x, want], i) => {
      const got = Link.interpolate(xs, ys, x);
      if (got !== want) out.interpolate.push({ case: i, got, want });
    });
    let anchors = [];
    const set = Link.setAnchors;
    Link.setAnchors = list => { anchors = list; set(list); };
    // The node with the most anchors.
    let best = null;
    for (const p of T.pairs) {
      select(p.node, null);
      if (!best || anchors.length > best.n) best = { node: p.node, n: anchors.length };
    }
    select(best.node, null);
    await frames(2);
    const L = listings.left, R = listings.right;
    for (const [a, b] of anchors) {
      const lr = L.view.shown(a), rr = R.view.shown(b);
      if (!lr || !rr) continue;
      // A wheel event makes the left pane the source of the scroll, as a reader's scroll does.
      L.pre.dispatchEvent(new WheelEvent("wheel", { deltaY: 1 }));
      L.pre.scrollTop = Math.max(0, lr.offsetTop + lr.offsetHeight / 2 - L.pre.clientHeight / 2);
      L.pre.dispatchEvent(new Event("scroll"));
      await frames(4);
      const atLimit = R.pre.scrollTop <= 0 || R.pre.scrollTop + R.pre.clientHeight >= R.pre.scrollHeight - 1;
      const mid = r => { const b = r.getBoundingClientRect(); return b.top + b.height / 2; };
      const dy = Math.round(mid(lr) - mid(rr));
      out.level.push({ left: a, right: b, dy, atLimit, ok: Math.abs(dy) <= 1 || atLimit });
    }
  } catch (e) {
    out.errors.push(String(e && e.stack || e));
  }
  done();
})();
