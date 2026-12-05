// SPDX-License-Identifier: MIT OR Apache-2.0

//! The pane manager of both debug viewers (ADR 0030 point 1, symbolic-execution story 43):
//! inline CSS and JS, spliced into a page at `__PANES_CSS__` and `__PANES_JS__`.
//!
//! The layout is a main row (the tree, then one or two program panes, with splitters) and a
//! helper dock below it, with tabs. A viewer registers its panes and dock tabs; it does not
//! read or set layout state. The pane manager alone keeps the layout, in `localStorage`, and
//! the page works when the browser refuses storage. The output is static text: a page stays
//! byte-identical for an unchanged project.

/// The styles of [`PANES_JS`]. They replace the grid of story 48.
pub(crate) const PANES_CSS: &str = r##"header { display: flex; flex-wrap: wrap; align-items: center; gap: 4px 12px; padding: 6px 12px; }
header h1 { margin: 0; }
header .sub { font-size: 12px; }
.chips { gap: 4px; }
#panes { --dock: 35%; flex: 1; min-height: 0; display: flex; flex-direction: column; }
.pm-bar { display: flex; gap: 8px; align-items: center; padding: 3px 12px; border-bottom: 1px solid var(--border); flex: none; position: relative; }
.pm-bar button, .pm-menu > summary, .pm-head button, .pm-tabs button { font: 11px var(--mono); padding: 2px 8px; border: 1px solid var(--border); border-radius: 4px; background: var(--bg); color: var(--fg-muted); cursor: pointer; }
.pm-bar button:hover, .pm-head button:hover, .pm-tabs button:hover { color: var(--fg); border-color: var(--accent); }
.pm-menu > summary { list-style: none; }
.pm-menu > div { position: absolute; z-index: 5; margin-top: 4px; padding: 6px; display: flex; flex-direction: column; gap: 4px; background: var(--bg); border: 1px solid var(--border); border-radius: 6px; }
.pm-main { flex: 1; min-height: 0; display: flex; }
.pm-pane { min-width: 0; min-height: 0; display: flex; flex-direction: column; overflow: hidden; }
.pm-head { display: flex; gap: 6px; align-items: center; padding: 2px 8px; flex: none; border-bottom: 1px solid var(--border); background: var(--bg-alt); font: 600 11px var(--mono); }
.pm-head .pm-title { flex: 1; cursor: pointer; }
.pm-head button { padding: 0 6px; }
.pm-body { flex: 1; min-height: 0; display: flex; flex-direction: column; }
.pm-body > * { flex: 1; min-height: 0; }
.pm-pane.collapsed { flex: 0 0 26px !important; }
.pm-pane.collapsed > .pm-body, .pm-pane.collapsed .pm-head button { display: none; }
.pm-pane.collapsed > .pm-head { flex: 1; writing-mode: vertical-rl; border-bottom: 0; border-right: 1px solid var(--border); padding: 8px 2px; }
.pm-closed { display: none !important; }
.pm-split { flex: none; background: var(--border); }
.pm-split:hover, .pm-split:focus { background: var(--accent); outline: none; }
.pm-split.col { width: 6px; cursor: col-resize; }
.pm-split.row { height: 6px; cursor: row-resize; }
.pm-dock { flex: 0 0 var(--dock); min-height: 0; display: flex; flex-direction: column; }
.pm-dock.collapsed { flex: none; }
.pm-dock.collapsed > .pm-dockbody { display: none; }
.pm-tabs { display: flex; gap: 4px; align-items: center; padding: 3px 8px; flex: none; background: var(--bg-alt); border-bottom: 1px solid var(--border); }
.pm-tabs button.on { color: var(--fg); border-color: var(--accent); font-weight: 600; }
.pm-tabs .pm-fold { margin-left: auto; }
.pm-dockbody { flex: 1; min-height: 0; display: flex; flex-direction: column; }
.pm-dockbody > * { flex: 1; min-height: 0; overflow: auto; }
.cell { min-width: 0; min-height: 0; overflow: auto; }
#cell-tree { display: flex; flex-direction: column; overflow: hidden; }
#cell-detail, #cell-invariants, #cell-overview { padding: 10px 16px 40px; }
.lcell { display: flex; flex-direction: column; overflow: hidden; }
.invmark { font: 11px/1 var(--mono); padding: 3px 6px; border-radius: 4px; flex: none; cursor: pointer; border: 0; }
.invmark.fail { background: var(--fail-bg); color: var(--fail-fg); }
.invmark.amber { background: var(--amber-bg); color: var(--amber-fg); }
.inv-row { margin: 0 0 10px; font: 12px/1.5 var(--mono); }
.inv-row .inv-name { font-weight: 600; }
.inv-row .inv-owner, .inv-filter { color: var(--fg-muted); }
.inv-row a, .inv-filter a { color: var(--accent); cursor: pointer; margin-right: 8px; }
@media (max-width: 900px) {
  #panes { overflow: auto; }
  .pm-main { flex: none; flex-direction: column; }
  .pm-pane { flex: none !important; height: 70vh; }
  .pm-pane.collapsed { height: auto; }
  .pm-pane.collapsed > .pm-head { writing-mode: horizontal-tb; }
  .pm-dock { flex: none; height: 70vh; }
  .pm-split { display: none; }
}"##;

/// The pane manager. Spliced in at `__PANES_JS__`; needs an `el(tag, cls, text)` helper.
///
/// `Panes.init(root, { key, main, dock })` builds the layout in `root` once. `main` lists the
/// panes of the main row from left to right, each `{ id, title, el, canClose }`; the first one
/// is the tree: it does not close or collapse. `dock` lists the
/// dock tabs, each `{ id, title, el }`. `key` names the stored layout, one for each viewer.
/// `Panes.show(id)` brings a pane or a dock tab forward: it opens, expands and selects it.
/// `Panes.onLayout(fn)` calls `fn()` after each change of the layout (story 44 places its
/// anchors again there). No other code reads or writes the layout.
pub(crate) const PANES_JS: &str = r##"const Panes = (() => {
  let S, K, root, main, dock, panes, tabs;
  const hooks = [];
  const save = () => { try { localStorage.setItem(K, JSON.stringify(S)); } catch (e) { /* not kept */ } };
  const load = () => { try { return JSON.parse(localStorage.getItem(K)) || {}; } catch (e) { return {}; } };
  const btn = (text, title, fn) => { const b = el("button", null, text); b.type = "button"; b.title = title; b.onclick = fn; return b; };
  function changed() { save(); render(); hooks.forEach(f => f()); }
  // The sizes only: a splitter that is dragged keeps its pointer capture.
  function sizes() {
    panes.forEach(p => { p.box.style.flex = `${S.size[p.id] || 1} 1 0`; });
    root.style.setProperty("--dock", `${S.dockSize * 100}%`);
  }
  function render() {
    panes.forEach(p => {
      const st = S.state[p.id] || "open";
      p.box.classList.toggle("collapsed", st === "collapsed");
      p.box.classList.toggle("pm-closed", st === "closed");
    });
    sizes();
    main.querySelectorAll(".pm-split").forEach(s => s.remove());
    const open = panes.filter(p => (S.state[p.id] || "open") === "open");
    open.slice(1).forEach((p, i) => main.insertBefore(splitter("col", open[i], p), p.box));
    tabs.forEach(t => { t.btn.classList.toggle("on", t.id === S.tab); t.el.style.display = t.id === S.tab ? "" : "none"; });
    dock.classList.toggle("collapsed", S.dock === "collapsed");
    root.querySelector(".pm-split.row").style.display = S.dock === "collapsed" ? "none" : "";
    menu();
  }
  function menu() {
    const list = root.querySelector(".pm-menu > div");
    list.innerHTML = "";
    const closed = panes.filter(p => S.state[p.id] === "closed");
    closed.forEach(p => list.appendChild(btn(`open ${p.title}`, "", () => { S.state[p.id] = "open"; changed(); })));
    if (!closed.length) list.appendChild(el("span", "sec-meta", "no closed pane"));
  }
  // `axis` "col" moves the boundary of panes `a` and `b`; "row" moves the top of the dock.
  function splitter(axis, a, b) {
    const bar = el("div", "pm-split " + axis);
    bar.tabIndex = 0;
    bar.setAttribute("role", "separator");
    bar.setAttribute("aria-orientation", axis === "col" ? "vertical" : "horizontal");
    const move = axis === "col" ? (d => resize(a, b, d)) : (d => {
      S.dockSize = Math.round(Math.min(0.85, Math.max(0.1, S.dockSize - d / root.clientHeight)) * 100) / 100;
    });
    bar.onpointerdown = e => {
      e.preventDefault();
      bar.setPointerCapture(e.pointerId);
      let at = axis === "col" ? e.clientX : e.clientY;
      bar.onpointermove = m => {
        const now = axis === "col" ? m.clientX : m.clientY;
        move(now - at);
        at = now;
        sizes();
      };
      bar.onpointerup = () => { bar.onpointermove = null; changed(); };
    };
    const steps = axis === "col" ? { ArrowLeft: -24, ArrowRight: 24 } : { ArrowUp: -24, ArrowDown: 24 };
    bar.onkeydown = e => { if (steps[e.key]) { e.preventDefault(); move(steps[e.key]); changed(); } };
    return bar;
  }
  // Move `d` pixels from pane `b` to pane `a`; each keeps at least 60 pixels when the two
  // have 120 pixels or more together.
  function resize(a, b, d) {
    const wa = a.box.offsetWidth, wb = b.box.offsetWidth, sum = (S.size[a.id] || 1) + (S.size[b.id] || 1);
    if (wa + wb < 120) return;
    const na = Math.min(wa + wb - 60, Math.max(60, wa + d));
    S.size[a.id] = Math.round(sum * na / (wa + wb) * 1000) / 1000;
    S.size[b.id] = Math.round((sum - S.size[a.id]) * 1000) / 1000;
  }
  function pane(p, i) {
    const box = el("section", "pm-pane");
    box.dataset.pane = p.id;
    const head = el("div", "pm-head");
    const title = el("span", "pm-title", p.title);
    title.onclick = () => { if (S.state[p.id] === "collapsed") { S.state[p.id] = "open"; changed(); } };
    head.appendChild(title);
    if (i) head.appendChild(btn("–", `collapse ${p.title}`, () => { S.state[p.id] = "collapsed"; changed(); }));
    if (p.canClose && i) head.appendChild(btn("×", `close ${p.title}`, () => { S.state[p.id] = "closed"; changed(); }));
    const body = el("div", "pm-body");
    body.appendChild(p.el);
    box.append(head, body);
    main.appendChild(box);
    return { ...p, box };
  }
  function focusTree() {
    panes.slice(1).forEach(p => { if (S.state[p.id] !== "closed") S.state[p.id] = "collapsed"; });
    S.state[panes[0].id] = "open";
    S.dock = "collapsed";
    changed();
  }
  function show(id) {
    if (tabs.some(t => t.id === id)) { S.tab = id; S.dock = "open"; } else S.state[id] = "open";
    changed();
  }
  function init(at, spec) {
    root = at;
    K = "domino.panes." + spec.key;
    const s = load();
    // Keep only what is valid for the panes of this page: a stored value can be from an older page.
    const size = {}, state = {};
    spec.main.forEach((p, i) => {
      const w = Number((s.size || {})[p.id]);
      if (w > 0 && w < 100) size[p.id] = w;
      const st = (s.state || {})[p.id];
      if (i && (st === "collapsed" || (st === "closed" && p.canClose))) state[p.id] = st;
    });
    S = { size, state, dock: s.dock === "collapsed" ? "collapsed" : "open",
      dockSize: s.dockSize >= 0.1 && s.dockSize <= 0.85 ? s.dockSize : 0.35,
      tab: spec.dock.some(t => t.id === s.tab) ? s.tab : spec.dock[0].id };
    const bar = el("div", "pm-bar");
    const m = el("details", "pm-menu");
    m.append(el("summary", null, "Panes ▾"), el("div"));
    bar.append(m, btn("Focus tree", "collapse all panes but the tree", focusTree));
    main = el("div", "pm-main");
    panes = spec.main.map(pane);
    dock = el("div", "pm-dock");
    const bodies = el("div", "pm-dockbody");
    const tabBar = el("div", "pm-tabs");
    tabs = spec.dock.map(t => {
      const b = btn(t.title, `show ${t.title}`, () => show(t.id));
      tabBar.appendChild(b);
      bodies.appendChild(t.el);
      return { ...t, btn: b };
    });
    tabBar.appendChild(btn("▾", "collapse or expand the dock", () => {
      S.dock = S.dock === "collapsed" ? "open" : "collapsed";
      changed();
    })).classList.add("pm-fold");
    dock.append(tabBar, bodies);
    root.append(bar, main, splitter("row"), dock);
    render();
  }
  return { init, show, onLayout: fn => hooks.push(fn) };
})();
// The start of a viewer, the same for both viewers: the tree pane, then the program panes
// `programs` (each `{ id, title, el, canClose }`), and the dock tabs Detail, Invariants and
// Overview. `key` names the stored layout. Needs the cells `#panes`, `#cell-tree`,
// `#cell-detail`, `#cell-invariants` and `#cell-overview`, and `renderInvariants`. A click on a
// failing path in the Invariants tab calls `pickPath(pathId)`. Returns `showInvariants(pathId)`:
// it filters the Invariants tab to that path and shows the tab.
function initViewer(key, programs, pickPath) {
  const byId = id => document.getElementById(id);
  const box = byId("cell-invariants");
  Panes.init(byId("panes"), {
    key,
    main: [{ id: "tree", title: "tree", el: byId("cell-tree") }, ...programs],
    dock: [{ id: "detail", title: "Detail", el: byId("cell-detail") },
      { id: "invariants", title: "Invariants", el: box },
      { id: "overview", title: "Overview", el: byId("cell-overview") }],
  });
  renderInvariants(box, null, pickPath);
  return id => { renderInvariants(box, id, pickPath); Panes.show("invariants"); };
}
"##;

/// The tree's invariant mark and the *Invariants* tab (ADR 0030 point 4), shared by both
/// viewers. Spliced in at `__INVARIANTS_JS__`; needs `el`, `badgeClass` and `badgeText`.
/// `INV` is the embedded [`crate::debug::invariant_marks::InvariantView`].
///
/// `invMark(pathId, onOpen)` gives the mark of a tree row, or null when its invariant checks
/// are all verified or unreachable. `renderInvariants(box, filter, onPick)` lists each
/// invariant once in `box`; with `filter` (a path id) only the invariants that fail there.
/// A click on a failing path calls `onPick(pathId)`.
pub(crate) const INVARIANTS_JS: &str = r##"function invMark(pathId, onOpen) {
  const m = INV.marks[pathId];
  if (!m) return null;
  const b = el("button", "invmark " + (m.goal_fails ? "fail" : "amber"),
    m.goal_fails ? `✗${m.goal_fails}` : `?${m.inconclusive}`);
  b.type = "button";
  b.title = `invariant checks: ${m.goal_fails} fail, ${m.inconclusive} inconclusive. Click to show them.`;
  b.onclick = e => { e.stopPropagation(); onOpen(); };
  return b;
}
function renderInvariants(box, filter, onPick) {
  box.innerHTML = "";
  const rows = INV.invariants.filter(r => !filter || r.failing.some(f => f.pair === filter));
  if (filter) {
    const f = el("div", "inv-filter", `invariants that fail on path ${filter} · `);
    const all = el("a", null, "show all");
    all.onclick = () => renderInvariants(box, null, onPick);
    f.appendChild(all);
    box.appendChild(f);
  }
  if (!rows.length) box.appendChild(el("div", "empty", filter ? "No invariant fails on this path." : "No invariant check in this run."));
  rows.forEach(r => {
    const d = el("div", "inv-row");
    d.append(el("span", "inv-name", r.name), el("span", "inv-owner", ` · ${r.owner} · `));
    const c = r.counts;
    d.appendChild(document.createTextNode(`${c.verified} verified · ${c.unreachable} unreachable · ${c.goal_fails} fail · ${c.inconclusive} inconclusive`));
    if (r.failing.length) {
      const list = el("div");
      r.failing.forEach(f => {
        const a = el("a", null, f.pair);
        a.title = badgeText(f.verdict);
        a.onclick = () => onPick(f.pair);
        list.appendChild(a);
      });
      d.appendChild(list);
    }
    box.appendChild(d);
  });
}
"##;
