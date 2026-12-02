"""The page of the two open problems: the trees of `problems.py` as an interactive figure.

`problem_panel_html` is the panel that the page of the proof spine shows for `#p43` and `#p44`,
`PROBLEM_CSS` its style and `PROBLEM_SCRIPT` its behaviour. The script reads the payload of
`problems.build` from `<script id="problem-data">` and exposes `window.mlcProblems`
(`show(key, node)`, `hide()`), which the script of the page calls when the view changes.

The figure is a tree that grows to the right: the problem, the lemmas of the programme, and below
each lemma the statements into which the search split it, down to the leaves. Each node shows its
status (proved in Lean, published, provable, unclear, open, false), how its children combine
(AND or OR), the difficulty, the share of the live leaves of its subtree that are closed, and
a dot for each analogy found in another area of mathematics. A click opens the statement, the
Lean theorems, the sources (read or only named), the analogies with their verdicts and the
pitfalls. Below the tree, the process log lists the updates of the ledger that bear on the
problem; a click on an update marks the nodes it changed.
"""

from __future__ import annotations

import json

PROBLEM_CSS = r"""
:root {
  --g-groups: #8b5cf6; --g-comb: #d97706; --g-topology: #059669; --g-teich: #2563eb;
  --g-potential: #db2777; --g-dynamics: #0d9488; --g-number: #c2410c; --g-geometry: #0891b2;
  --g-other: #94a3b8;
}
:root[data-theme="dark"] {
  --g-groups: #a78bfa; --g-comb: #fbbf24; --g-topology: #34d399; --g-teich: #60a5fa;
  --g-potential: #f472b6; --g-dynamics: #2dd4bf; --g-number: #fb923c; --g-geometry: #22d3ee;
  --g-other: #94a3b8;
}
.problem-panel { display: none; padding: 16px 22px 40px; overflow: auto; min-height: 0; background: var(--bg); }
.pv-head { display: flex; flex-wrap: wrap; gap: 8px 28px; align-items: flex-start; }
.pv-head h2 { margin: 0 0 4px; font-size: 20px; }
.pv-head p { margin: 0; max-width: 62ch; color: var(--muted); font-size: 13.5px; line-height: 1.45; }
.pv-stats { flex: 1 1 380px; min-width: 300px; }
.pv-bar { display: flex; height: 12px; border-radius: 6px; overflow: hidden; background: var(--border); margin: 4px 0 6px; }
.pv-bar i { display: block; height: 100%; }
.pv-bar .b-lean { background: var(--checked); }
.pv-bar .b-pub { background: var(--published); }
.pv-bar .b-open { background: var(--open); opacity: 0.55; }
.pv-note { font-size: 12px; color: var(--muted); line-height: 1.4; }
.pv-chips { display: flex; flex-wrap: wrap; gap: 6px; margin: 8px 0 0; padding: 0; list-style: none; }
.pv-chips button {
  display: inline-flex; align-items: center; gap: 6px; font: inherit; font-size: 12px; color: var(--text);
  background: var(--button-bg); border: 1px solid var(--border); border-radius: 999px; padding: 3px 10px; cursor: pointer;
}
.pv-chips button:hover { border-color: var(--muted); }
.pv-chips button[aria-pressed="true"] { border-color: var(--c, var(--spine)); box-shadow: 0 0 0 2px color-mix(in srgb, var(--c, var(--spine)) 30%, transparent); }
.pv-chips .sw { width: 10px; height: 10px; border-radius: 50%; background: var(--c); display: inline-block; }
.pv-chips .cnt { color: var(--muted); font-variant-numeric: tabular-nums; }
.pv-tools { display: flex; flex-wrap: wrap; align-items: center; gap: 8px 12px; margin: 12px 0 8px; }
.pv-tools button, .pv-tools input[type="search"] {
  font: inherit; font-size: 12.5px; color: var(--text); background: var(--button-bg);
  border: 1px solid var(--border); border-radius: 6px; padding: 4px 9px;
}
.pv-tools button { cursor: pointer; }
.pv-tools button[aria-pressed="true"] { border-color: var(--spine); background: var(--spine-bg); }
.pv-tools label { font-size: 12.5px; color: var(--muted); display: inline-flex; align-items: center; gap: 5px; }
.pv-tools .sep { color: var(--border); }
.pv-main { display: grid; grid-template-columns: minmax(0, 1fr) 400px; gap: 14px; align-items: start; }
.pv-view { position: relative; height: min(74vh, 780px); overflow: auto; border: 1px solid var(--border); border-radius: 10px; background: var(--stage); }
.pv-canvas { position: relative; }
.pv-canvas svg { position: absolute; left: 0; top: 0; pointer-events: none; }
.pv-edge { fill: none; stroke: var(--link); stroke-width: 1.8; opacity: 0.7; }
.pv-edge.on { stroke: var(--spine); stroke-width: 3; opacity: 1; }
.pv-edge.ctx { stroke-dasharray: 5 4; }
.pv-node {
  position: absolute; height: 84px; padding: 6px 9px 6px 10px; border: 2px solid var(--c); border-radius: 10px;
  background: var(--cb); color: var(--text); cursor: pointer; overflow: hidden; transition: opacity .15s, box-shadow .15s;
}
.pv-node:hover { box-shadow: 0 0 0 3px color-mix(in srgb, var(--c) 35%, transparent); }
.pv-node.sel { box-shadow: 0 0 0 4px var(--c); }
.pv-node.dim { opacity: 0.22; }
.pv-node.ring { outline: 3px solid var(--spine); outline-offset: 2px; }
.pv-node.lemma { border-width: 3px; }
.pv-node.root { border-width: 3px; border-style: double; }
.pv-node.context { border-style: dashed; }
.pv-node.st-lean { --c: var(--checked); --cb: var(--checked-bg); }
.pv-node.st-pub { --c: var(--published); --cb: var(--published-bg); }
.pv-node.st-todo { --c: var(--spine); --cb: var(--spine-bg); }
.pv-node.st-unclear { --c: var(--informal); --cb: var(--informal-bg); }
.pv-node.st-open { --c: var(--open); --cb: var(--open-bg); }
.pv-node.st-false { --c: var(--axiom); --cb: var(--axiom-bg); border-style: dashed; }
.pv-node.st-false .ttl { text-decoration: line-through; }
.pv-node.st-moot { --c: var(--axiom); --cb: var(--axiom-bg); border-style: dashed; opacity: 0.7; }
.pv-node.st-retired { --c: var(--head); --cb: var(--head-bg); }
.pv-node .top { display: flex; align-items: center; gap: 6px; font-size: 10.5px; color: var(--muted); }
.pv-node .nid { font-family: "IBM Plex Mono", "SFMono-Regular", monospace; font-weight: 600; color: var(--c); }
.pv-node .kind { border: 1px solid var(--border); border-radius: 4px; padding: 0 4px; font-size: 9.5px; letter-spacing: 0.04em; }
.pv-node .new { border: 1px solid var(--head); color: var(--head); border-radius: 4px; padding: 0 4px; font-size: 9.5px; font-weight: 700; }
.pv-node .stl { margin-left: auto; color: var(--c); font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em; font-size: 9.5px; }
.pv-node .ttl { margin: 3px 0 2px; font-size: 12.5px; font-weight: 600; line-height: 1.25; display: -webkit-box; -webkit-line-clamp: 2; -webkit-box-orient: vertical; overflow: hidden; }
.pv-node .bot { display: flex; align-items: center; gap: 7px; font-size: 10.5px; color: var(--muted); }
.pv-node .share { flex: 0 0 60px; height: 6px; border-radius: 3px; background: var(--border); overflow: hidden; display: flex; }
.pv-node .share i:nth-child(1) { background: var(--checked); }
.pv-node .share i:nth-child(2) { background: var(--published); }
.pv-node .dots { display: inline-flex; gap: 2px; flex-wrap: wrap; max-width: 100px; }
.pv-dot { width: 7px; height: 7px; border-radius: 50%; background: var(--dc); opacity: 0.5; }
.pv-dot.yes { opacity: 1; box-shadow: 0 0 0 1.5px var(--cb), 0 0 0 2.5px var(--dc); }
.g-groups { --dc: var(--g-groups); } .g-comb { --dc: var(--g-comb); } .g-topology { --dc: var(--g-topology); }
.g-teich { --dc: var(--g-teich); } .g-potential { --dc: var(--g-potential); } .g-dynamics { --dc: var(--g-dynamics); }
.g-number { --dc: var(--g-number); } .g-geometry { --dc: var(--g-geometry); }
.g-other { --dc: var(--g-other); }
.pv-node .lean { color: var(--checked); font-weight: 700; }
.pv-node .tog {
  position: absolute; right: 5px; bottom: 4px; font: inherit; font-size: 10.5px; color: var(--text); background: var(--panel);
  border: 1px solid var(--border); border-radius: 10px; padding: 0 6px; cursor: pointer;
}
.pv-node .tog:hover { border-color: var(--spine); }
.pv-detail { border: 1px solid var(--border); border-radius: 10px; background: var(--panel); padding: 12px 14px; max-height: min(74vh, 780px); overflow: auto; font-size: 13px; line-height: 1.45; }
.pv-detail h3 { margin: 6px 0 8px; font-size: 15.5px; line-height: 1.3; }
.pv-detail h4 { margin: 14px 0 4px; font-size: 12px; text-transform: uppercase; letter-spacing: 0.05em; color: var(--muted); }
.pv-detail .st { white-space: pre-wrap; overflow-wrap: anywhere; }
.pv-detail a { color: var(--spine); }
.pv-detail code { font-family: "IBM Plex Mono", "SFMono-Regular", monospace; font-size: 11.5px; overflow-wrap: anywhere; }
.pv-pill { display: inline-block; border-radius: 999px; padding: 1px 8px; font-size: 11px; font-weight: 600; background: var(--cb, var(--button-bg)); color: var(--c, var(--text)); border: 1px solid var(--c, var(--border)); }
.pv-pill.st-lean { --c: var(--checked); --cb: var(--checked-bg); } .pv-pill.st-pub { --c: var(--published); --cb: var(--published-bg); }
.pv-pill.st-todo { --c: var(--spine); --cb: var(--spine-bg); } .pv-pill.st-unclear { --c: var(--informal); --cb: var(--informal-bg); }
.pv-pill.st-open { --c: var(--open); --cb: var(--open-bg); } .pv-pill.st-false, .pv-pill.st-moot { --c: var(--axiom); --cb: var(--axiom-bg); }
.pv-pill.st-retired { --c: var(--head); --cb: var(--head-bg); }
.pv-pill.read { --c: var(--checked); --cb: var(--checked-bg); } .pv-pill.named { --c: var(--informal); --cb: var(--informal-bg); }
.pv-pill.v-transfers { --c: var(--checked); --cb: var(--checked-bg); } .pv-pill.v-template { --c: var(--spine); --cb: var(--spine-bg); }
.pv-pill.v-caution { --c: var(--informal); --cb: var(--informal-bg); } .pv-pill.v-irrelevant { --c: var(--axiom); --cb: var(--axiom-bg); }
.pv-src, .pv-bfs, .pv-ev-item { border-top: 1px solid var(--border); padding: 6px 0; }
.pv-src:first-of-type, .pv-bfs:first-of-type { border-top: 0; }
.pv-bfs .f { display: flex; align-items: center; gap: 6px; font-weight: 600; font-size: 12.5px; }
.pv-bfs .f .sw { width: 10px; height: 10px; border-radius: 50%; background: var(--dc); }
.pv-call { margin: 8px 0; padding: 8px 10px; border-left: 4px solid var(--head); background: var(--head-bg); border-radius: 4px; }
.pv-kids { display: flex; flex-wrap: wrap; gap: 5px; }
.pv-kids button { font: inherit; font-size: 11.5px; border: 1px solid var(--border); background: var(--button-bg); color: var(--text); border-radius: 6px; padding: 2px 7px; cursor: pointer; }
.pv-review { margin: 10px 0; border: 1px solid var(--border); border-radius: 8px; padding: 6px 10px; background: var(--panel, var(--bg)); }
.pv-review summary { cursor: pointer; font-weight: 600; }
.pv-rev { border-collapse: collapse; font-size: 12px; margin: 6px 0; }
.pv-rev th, .pv-rev td { border: 1px solid var(--border); padding: 2px 8px; text-align: right; }
.pv-rev th:first-child, .pv-rev td:first-child { text-align: left; }
.pv-claims { font-size: 12px; margin: 4px 0 4px 18px; padding: 0; }
.pv-log { margin-top: 14px; }
.pv-jump { font: inherit; font-size: 12px; margin-left: 6px; border: 1px solid var(--border); background: var(--button-bg); color: var(--text); border-radius: 6px; padding: 1px 8px; cursor: pointer; }
.pv-group { margin: 8px 0; border: 1px solid var(--border); border-radius: 8px; padding: 4px 10px; background: var(--panel, var(--bg)); }
.pv-group > summary { cursor: pointer; font-weight: 600; padding: 3px 0; }
.pv-reg { border-top: 1px solid var(--border); padding: 8px 0; }
.pv-reg .st { margin: 4px 0; }
.pv-reg.flash { outline: 2px solid var(--spine); outline-offset: 2px; border-radius: 6px; }
.pv-pill.rk-analytic { --c: var(--spine); --cb: var(--spine-bg); } .pv-pill.rk-geometric { --c: var(--published); --cb: var(--published-bg); }
.pv-pill.rk-combinatorial { --c: var(--informal); --cb: var(--informal-bg); } .pv-pill.rk-definition { --c: var(--open); --cb: var(--open-bg); }
.pv-pill.rk-foundations { --c: var(--axiom); --cb: var(--axiom-bg); } .pv-pill.rk-literature-gap { --c: var(--head); --cb: var(--head-bg); }
.pv-pill.rk-formalization { --c: var(--checked); --cb: var(--checked-bg); } .pv-pill.rk-ill-posed { --c: var(--axiom); --cb: var(--axiom-bg); }
.pv-pill.rk-irr { --c: var(--open); --cb: var(--open-bg); }
.pv-pill.cl-closed { --c: var(--checked); --cb: var(--checked-bg); } .pv-pill.cl-partial { --c: var(--spine); --cb: var(--spine-bg); }
.pv-pill.cl-refuted { --c: var(--axiom); --cb: var(--axiom-bg); }
.pv-pill.ev-evidence-for { --c: var(--checked); --cb: var(--checked-bg); } .pv-pill.ev-evidence-against { --c: var(--axiom); --cb: var(--axiom-bg); }
.pv-pill.ev-inconclusive { --c: var(--informal); --cb: var(--informal-bg); }
.pv-findings { display: grid; gap: 8px; grid-template-columns: repeat(auto-fill, minmax(340px, 1fr)); }
.pv-finding { border: 1px solid var(--border); border-radius: 8px; padding: 8px 10px; background: var(--panel, var(--bg)); }
.pv-finding { font-size: 13px; }
.pv-finding .st { margin: 4px 0; }
.pv-pill.lv-lean { --c: var(--checked); --cb: var(--checked-bg); } .pv-pill.lv-referee { --c: var(--published); --cb: var(--published-bg); }
.pv-pill.lv-agent { --c: var(--informal); --cb: var(--informal-bg); }
.pv-log h3 { margin: 0 0 6px; font-size: 14px; }
.pv-events { display: flex; flex-wrap: wrap; gap: 6px; }
.pv-ev {
  font: inherit; font-size: 11.5px; text-align: left; color: var(--text); background: var(--panel); border: 1px solid var(--border);
  border-left: 5px solid var(--ec, var(--muted)); border-radius: 6px; padding: 3px 8px; cursor: pointer; max-width: 270px; line-height: 1.3;
}
.pv-ev b { font-variant-numeric: tabular-nums; margin-right: 4px; }
.pv-ev small { display: block; color: var(--muted); font-size: 10.5px; }
.pv-ev.on { box-shadow: 0 0 0 3px color-mix(in srgb, var(--ec) 40%, transparent); }
.pv-ev.rel { background: var(--spine-bg); }
.pv-ev.now { border-color: var(--head); }
.ev-setup, .ev-context { --ec: var(--axiom); } .ev-decompose { --ec: var(--spine); } .ev-lean { --ec: var(--checked); }
.ev-reduce { --ec: var(--lemma); } .ev-refute { --ec: var(--open); } .ev-correct, .ev-audit { --ec: var(--informal); }
.ev-literature { --ec: var(--published); } .ev-redundant { --ec: var(--head); }
.pv-legend { display: flex; flex-wrap: wrap; gap: 4px 14px; margin: 8px 0 0; font-size: 11.5px; color: var(--muted); }
.pv-legend span { display: inline-flex; align-items: center; gap: 5px; }
.pv-node .dep { color: var(--muted); font-variant-numeric: tabular-nums; }
.pv-profile { flex: 0 1 430px; min-width: 300px; }
.pv-profile h3 { margin: 0 0 4px; font-size: 13px; }
.pv-profile svg { display: block; width: 100%; height: auto; }
.pv-profile .row text { font-size: 10px; fill: var(--muted); font-variant-numeric: tabular-nums; }
.pv-profile .seg { cursor: default; }
.pv-profile .seg.lean { fill: var(--checked); } .pv-profile .seg.pub { fill: var(--published); }
.pv-profile .seg.todo { fill: var(--spine); } .pv-profile .seg.unclear { fill: var(--informal); }
.pv-profile .seg.open { fill: var(--open); opacity: 0.8; } .pv-profile .seg.other { fill: var(--axiom); opacity: 0.6; }
.pv-view.outline { background: var(--panel); }
.pv-canvas.outline { position: static; padding: 6px 4px 12px; width: auto !important; height: auto !important; }
.ol-row { display: flex; align-items: baseline; gap: 7px; padding: 2px 8px 2px 0; border-left: 3px solid var(--c); cursor: pointer; font-size: 12.5px; line-height: 1.35; }
.ol-row:hover { background: color-mix(in srgb, var(--c) 10%, transparent); }
.ol-row.sel { background: color-mix(in srgb, var(--c) 18%, transparent); outline: 1px solid var(--c); }
.ol-row.dim { opacity: 0.25; }
.ol-row.ring { outline: 2px solid var(--spine); }
.ol-row.st-lean { --c: var(--checked); } .ol-row.st-pub { --c: var(--published); } .ol-row.st-todo { --c: var(--spine); }
.ol-row.st-unclear { --c: var(--informal); } .ol-row.st-open { --c: var(--open); } .ol-row.st-false, .ol-row.st-moot { --c: var(--axiom); }
.ol-row.st-retired { --c: var(--head); }
.ol-row .tog { flex: 0 0 auto; font: inherit; font-size: 10.5px; min-width: 24px; color: var(--text); background: var(--panel); border: 1px solid var(--border); border-radius: 9px; padding: 0 5px; cursor: pointer; }
.ol-row .tog.none { visibility: hidden; }
.ol-row .nid { font-family: "IBM Plex Mono", "SFMono-Regular", monospace; font-size: 11px; font-weight: 600; color: var(--c); white-space: nowrap; }
.ol-row .stl { flex: 0 0 auto; color: var(--c); font-weight: 700; text-transform: uppercase; letter-spacing: 0.04em; font-size: 9.5px; min-width: 52px; }
.ol-row .ttl { flex: 1 1 auto; min-width: 0; }
.ol-row .meta { flex: 0 0 auto; color: var(--muted); font-size: 10.5px; white-space: nowrap; }
.ol-row.st-false .ttl { text-decoration: line-through; }
@media (max-width: 1100px) { .pv-main { grid-template-columns: minmax(0, 1fr); } .pv-detail { max-height: none; } }
"""

PROBLEM_SCRIPT = r"""
(function () {
  const dataEl = document.getElementById("problem-data");
  const panelEl = document.getElementById("problemPanel");
  if (!dataEl || !panelEl) return;
  const P = JSON.parse(dataEl.textContent);
  const S = JSON.parse(document.getElementById("spine-data").textContent);
  const N = P.nodes, C = P.children;
  const NODE_W = 304, NODE_H = 84, GAP_X = 58, ROW = 96, PAD = 16;
  const STATE_NAME = {
    lean: "proved in Lean", pub: "published", todo: "provable, not formalized", unclear: "unclear",
    open: "open", false: "false", moot: "no longer needed", retired: "retired",
  };
  const STATE_SHORT = {
    lean: "Lean", pub: "published", todo: "provable", unclear: "unclear", open: "open",
    false: "false", moot: "moot", retired: "retired",
  };
  const STATE_ORDER = ["lean", "pub", "todo", "unclear", "open", "false", "moot", "retired"];
  const KIND_NAME = { and: "AND: all children are needed", or: "OR: alternative routes", leaf: "leaf" };
  const FORMAL_NAME = {
    "lean-now": "can be formalized now", "lean-hard": "needs new definitions", "literature-only": "literature only",
  };
  const VERDICT_CLASS = {
    "transfers-as-theorem": "v-transfers", "template-only": "v-template", caution: "v-caution", irrelevant: "v-irrelevant",
  };
  const VERDICT_NAME = {
    "transfers-as-theorem": "transfers as a theorem", "template-only": "a template only", caution: "caution", irrelevant: "irrelevant",
  };
  const PROGRAMME_NAME = {
    proved: "proved in Lean", reduced: "reduced to a geometric statement (Lean); the statement is open",
    published: "published; a hypothesis about the dictionary", open: "open",
  };
  const GROUP_TITLE = {};
  P.groups.forEach((g) => { GROUP_TITLE[g.key] = g.title; });
  const view = { key: null, root: null, collapsed: new Set(), sel: null, stateFilter: null, group: null, theorems: false,
    frontier: false, query: "", event: null, mode: "tree" };
  let openCache = {};
  const lastNodes = new Set(P.events.length ? P.events[P.events.length - 1].nodes : []);

  const $ = (id) => document.getElementById(id);
  function esc(text) {
    return String(text == null ? "" : text).replace(/[&<>"']/g, (c) => (
      { "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
  }
  function pretty(text) {
    return String(text == null ? "" : text).replace(/<=>/g, "⇔").replace(/=>/g, "⇒")
      .replace(/<=/g, "≤").replace(/>=/g, "≥").replace(/->/g, "→");
  }
  function rich(text) { return esc(pretty(text)); }
  function sourceUrl(path, line) {
    return `${S.base}/blob/${S.commit}/${path}${line ? "#L" + line : ""}`;
  }
  function leanLink(name) {
    const found = P.lean[name];
    if (!found) return `<code>${esc(name)}</code>`;
    return `<a href="${esc(sourceUrl(found.file, found.line))}" target="_blank" rel="noopener"><code>${esc(name)}</code></a>`;
  }
  function parentOf(id) { return N[id].parent; }
  function ancestors(id) {
    const out = [];
    let cur = parentOf(id);
    while (cur) { out.push(cur); cur = parentOf(cur); }
    return out;
  }
  function depthOf(id) { return ancestors(id).length - ancestors(view.root).length; }
  function subtree(id, out) {
    out = out || [];
    out.push(id);
    (C[id] || []).forEach((kid) => subtree(kid, out));
    return out;
  }
  function inView(id) { return id === view.root || ancestors(id).includes(view.root); }
  function hasOpen(id) {
    if (id in openCache) return openCache[id];
    const kids = C[id] || [];
    const st = N[id].state;
    let result = kids.length ? kids.some(hasOpen) : (st === "open" || st === "todo" || st === "unclear");
    openCache[id] = result;
    return result;
  }
  function isMatch(id) {
    const n = N[id];
    let ok = true;
    if (view.stateFilter) ok = ok && n.state === view.stateFilter;
    if (view.group) {
      ok = ok && n.bfs.some((b) => b.group === view.group && (!view.theorems || b.verdict === "transfers-as-theorem"));
    }
    if (view.query) {
      const q = view.query.toLowerCase();
      ok = ok && (id.toLowerCase().includes(q) || n.title.toLowerCase().includes(q) || n.statement.toLowerCase().includes(q));
    }
    return ok;
  }
  const filtering = () => !!(view.stateFilter || view.group || view.query);
  let matchCache = {};
  function matchesBelow(id) {
    if (id in matchCache) return matchCache[id];
    const result = isMatch(id) || (C[id] || []).some(matchesBelow);
    matchCache[id] = result;
    return result;
  }
  function eventNodes() {
    if (view.event == null) return new Set();
    return new Set(P.events[view.event].nodes.filter(inView));
  }

  // The tree that is visible: collapsed nodes hide their children, the frontier hides closed subtrees.
  function visibleKids(id) {
    if (view.collapsed.has(id)) return [];
    let kids = C[id] || [];
    if (view.frontier) kids = kids.filter(hasOpen);
    return kids;
  }
  function layout() {
    const pos = {};
    let row = 0, maxDepth = 0;
    (function visit(id, depth) {
      maxDepth = Math.max(maxDepth, depth);
      const kids = visibleKids(id);
      if (!kids.length) {
        pos[id] = { x: PAD + depth * (NODE_W + GAP_X), y: PAD + row * ROW };
        row += 1;
        return;
      }
      kids.forEach((kid) => visit(kid, depth + 1));
      const top = pos[kids[0]].y, bottom = pos[kids[kids.length - 1]].y;
      pos[id] = { x: PAD + depth * (NODE_W + GAP_X), y: (top + bottom) / 2 };
    })(view.root, 0);
    return { pos, width: PAD * 2 + (maxDepth + 1) * (NODE_W + GAP_X) - GAP_X, height: PAD * 2 + row * ROW - (ROW - NODE_H) };
  }
  function hiddenCount(id) {
    return subtree(id).length - 1;
  }

  function nodeHtml(id, pos, ring, selPath) {
    const n = N[id];
    const p = pos[id];
    const kids = C[id] || [];
    const dim = filtering() && !matchesBelow(id);
    const share = n.live && !["retired", "moot", "false"].includes(n.state)
      ? `<span class="share" title="${n.lean_n} proved in Lean, ${n.pub_n} published, ${n.live - n.lean_n - n.pub_n} not yet, of ${n.live} live leaves"><i style="width:${(100 * n.lean_n / n.live).toFixed(1)}%"></i><i style="width:${(100 * n.pub_n / n.live).toFixed(1)}%"></i></span>`
      : "";
    const dots = n.bfs.slice(0, 12).map((b) => `<span class="pv-dot g-${esc(b.group)}${b.verdict === "transfers-as-theorem" ? " yes" : ""}" title="${esc(GROUP_TITLE[b.group] || b.group)}: ${esc(VERDICT_NAME[b.verdict] || b.verdict)}"></span>`).join("");
    let tog = "";
    if (kids.length) {
      const closed = view.collapsed.has(id);
      tog = `<button class="tog" type="button" data-tog="${esc(id)}" aria-expanded="${!closed}" title="${closed ? "Show" : "Hide"} the ${hiddenCount(id)} statements below">${closed ? "▸ " + hiddenCount(id) : "▾"}</button>`;
    }
    const classes = ["pv-node", "st-" + n.state];
    if (n.lemma) classes.push("lemma");
    if (id === view.root) classes.push("root");
    if (n.context) classes.push("context");
    if (id === view.sel) classes.push("sel");
    if (dim) classes.push("dim");
    if (ring.has(id)) classes.push("ring");
    const label = n.state === "false" && n.lean.length ? "false · Lean" : STATE_SHORT[n.state];
    const fresh = lastNodes.has(id) ? `<span class="new" title="bears on the latest update of the ledger, #${P.events[P.events.length - 1].n}">#${P.events[P.events.length - 1].n}</span>` : "";
    const tag = n.context ? `<span class="kind" title="context: the problem does not require it">context</span>` : (n.lemma ? `<span class="kind" title="${esc(PROGRAMME_NAME[n.lemma.status] || "")}">${esc(n.lemma.status)}</span>` : (n.kind !== "leaf" ? `<span class="kind" title="${esc(KIND_NAME[n.kind])}">${n.kind.toUpperCase()}</span>` : ""));
    return `<div class="${classes.join(" ")}" data-id="${esc(id)}" style="left:${p.x}px;top:${p.y}px;width:${NODE_W}px" tabindex="0" role="button" aria-label="${esc(id + ": " + n.title)}">`
      + `<div class="top"><span class="nid">${esc(id)}</span><span class="dep" title="level below the problem">L${depthOf(id)}</span>${tag}${fresh}<span class="stl">${esc(label)}</span></div>`
      + `<div class="ttl" title="${esc(n.title)}">${esc(pretty(n.title))}</div>`
      + `<div class="bot">${share}<span class="dots">${dots}</span>${n.lean.length ? '<span class="lean" title="proved by a Lean theorem">Lean ✓</span>' : (n.related.length ? '<span title="Lean theorems bear on it">Lean ~</span>' : "")}</div>`
      + tog + `</div>`;
  }

  function outlineRow(id, depth, ring) {
    const n = N[id];
    const kids = C[id] || [];
    const dim = filtering() && !matchesBelow(id);
    const closed = view.collapsed.has(id);
    const tog = kids.length
      ? `<button class="tog" type="button" data-tog="${esc(id)}" aria-expanded="${!closed}" title="${closed ? "Show" : "Hide"} the ${hiddenCount(id)} statements below">${closed ? "▸ " + hiddenCount(id) : "▾"}</button>`
      : `<button class="tog none" type="button" tabindex="-1" aria-hidden="true">·</button>`;
    const classes = ["ol-row", "st-" + n.state];
    if (id === view.sel) classes.push("sel");
    if (dim) classes.push("dim");
    if (ring.has(id)) classes.push("ring");
    const label = n.state === "false" && n.lean.length ? "false · Lean" : STATE_SHORT[n.state];
    const mark = n.lean.length ? " · Lean ✓" : (n.related.length ? " · Lean ~" : "");
    const kind = n.kind !== "leaf" ? ` ${n.kind.toUpperCase()}` : "";
    return `<div class="${classes.join(" ")}" data-id="${esc(id)}" style="margin-left:${depth * 18}px" tabindex="0" role="button">${tog}`
      + `<span class="nid">${esc(id)}</span><span class="stl">${esc(label)}</span>`
      + `<span class="ttl" title="${esc(n.title)}">${esc(pretty(n.title))}</span>`
      + `<span class="meta">d${n.difficulty}${esc(kind)}${esc(mark)}</span></div>`;
  }
  function renderOutline() {
    const ring = eventNodes();
    const rows = [];
    (function visit(id, depth) {
      rows.push(outlineRow(id, depth, ring));
      visibleKids(id).forEach((kid) => visit(kid, depth + 1));
    })(view.root, 0);
    $("pvView").classList.add("outline");
    $("pvCanvas").classList.add("outline");
    $("pvCanvas").innerHTML = rows.join("");
  }
  function render() {
    if (view.mode === "outline") { renderOutline(); return; }
    $("pvView").classList.remove("outline");
    $("pvCanvas").classList.remove("outline");
    const { pos, width, height } = layout();
    const ring = eventNodes();
    const selPath = new Set(view.sel ? [view.sel, ...ancestors(view.sel)] : []);
    let edges = "";
    Object.keys(pos).forEach((id) => {
      const parent = parentOf(id);
      if (!parent || !(parent in pos) || !inView(id)) return;
      const a = pos[parent], b = pos[id];
      const x1 = a.x + NODE_W, y1 = a.y + NODE_H / 2, x2 = b.x, y2 = b.y + NODE_H / 2, mid = (x1 + x2) / 2;
      edges += `<path class="pv-edge${selPath.has(id) && selPath.has(parent) ? " on" : ""}${N[id].context ? " ctx" : ""}" d="M${x1},${y1} C${mid},${y1} ${mid},${y2} ${x2},${y2}"/>`;
    });
    const nodes = Object.keys(pos).map((id) => nodeHtml(id, pos, ring, selPath)).join("");
    $("pvCanvas").style.width = width + "px";
    $("pvCanvas").style.height = height + "px";
    $("pvCanvas").innerHTML = `<svg width="${width}" height="${height}" viewBox="0 0 ${width} ${height}" aria-hidden="true">${edges}</svg>${nodes}`;
  }

  function counts() {
    const ids = subtree(view.root);
    const byState = {};
    ids.forEach((id) => { byState[N[id].state] = (byState[N[id].state] || 0) + 1; });
    return { ids, byState };
  }
  const PROFILE_KEYS = ["lean", "pub", "todo", "unclear", "open", "other"];
  function profile() {
    const rows = [];
    subtree(view.root).forEach((id) => {
      const d = depthOf(id);
      const st = PROFILE_KEYS.includes(N[id].state) ? N[id].state : "other";
      const row = rows[d] || (rows[d] = { lean: 0, pub: 0, todo: 0, unclear: 0, open: 0, other: 0 });
      row[st] += 1;
    });
    return rows;
  }
  function levelOptions() {
    let out = "";
    for (let d = 1; d < profile().length; d++) out += `<option value="${d}">${d}</option>`;
    return out;
  }
  function profileHtml() {
    const rows = profile();
    const total = (r) => PROFILE_KEYS.reduce((sum, k) => sum + r[k], 0);
    const most = Math.max(...rows.map(total));
    const W = 400, LEFT = 30, RIGHT = 38, H = 13, GAPY = 3;
    const scale = (W - LEFT - RIGHT) / most;
    let y = 0, body = "";
    rows.forEach((r, d) => {
      let x = LEFT;
      PROFILE_KEYS.forEach((k) => {
        if (!r[k]) return;
        const w = r[k] * scale;
        body += `<rect class="seg ${k}" x="${x.toFixed(1)}" y="${y}" width="${w.toFixed(1)}" height="${H}"><title>level ${d}: ${r[k]} ${k === "other" ? "moot, false or retired" : STATE_NAME[k]}</title></rect>`;
        x += w;
      });
      body += `<g class="row"><text x="${LEFT - 5}" y="${y + 10.5}" text-anchor="end">L${d}</text><text x="${x + 4}" y="${y + 10.5}">${total(r)}</text></g>`;
      y += H + GAPY;
    });
    return `<div class="pv-profile"><h3>The decomposition by level</h3><svg viewBox="0 0 ${W} ${y}" role="img" aria-label="Statements at each level of the tree, by status">${body}</svg>`
      + `<div class="pv-note">Statements at each level below the problem (L0), colored by status: Lean, published, provable, unclear, open. The tree is ${rows.length - 1} levels deep.</div></div>`;
  }
  function headHtml() {
    const root = N[view.root];
    const problem = P.problems.find((p) => p.key === view.key);
    const { ids, byState } = counts();
    const open = root.live - root.lean_n - root.pub_n;
    const bar = `<div class="pv-bar" role="img" aria-label="${root.lean_n} live leaves proved in Lean, ${root.pub_n} published, ${open} not yet"><i class="b-lean" style="width:${(100 * root.lean_n / root.live).toFixed(1)}%"></i><i class="b-pub" style="width:${(100 * root.pub_n / root.live).toFixed(1)}%"></i><i class="b-open" style="width:${(100 * open / root.live).toFixed(1)}%"></i></div>`;
    const lemmaNodes = (C[view.root] || []);
    const lemmaChips = lemmaNodes.map((id) => {
      const n = N[id];
      const label = n.lemma ? `${n.lemma.title.split(" · ")[0]} · ${n.lemma.status}` : n.title.split(" · ")[0];
      return `<li><button type="button" data-goto="${esc(id)}" class="pv-lemma st-${n.state}" style="--c:var(--${({ lean: "checked", pub: "published", todo: "spine", unclear: "informal", open: "open", false: "axiom", moot: "axiom", retired: "head" })[n.state]})" title="${esc(n.title)}"><span class="sw"></span>${esc(label)}</button></li>`;
    }).join("");
    const stateChips = STATE_ORDER.filter((s) => byState[s]).map((s) => `<li><button type="button" data-state="${s}" aria-pressed="${view.stateFilter === s}" style="--c:var(--${({ lean: "checked", pub: "published", todo: "spine", unclear: "informal", open: "open", false: "axiom", moot: "axiom", retired: "head" })[s]})"><span class="sw"></span>${esc(STATE_NAME[s])}<span class="cnt">${byState[s]}</span></button></li>`).join("");
    const groupCounts = {};
    ids.forEach((id) => N[id].bfs.forEach((b) => { groupCounts[b.group] = (groupCounts[b.group] || 0) + 1; }));
    const groupChips = P.groups.filter((g) => groupCounts[g.key]).map((g) => `<li><button type="button" data-group="${g.key}" aria-pressed="${view.group === g.key}" class="g-${g.key}" style="--c:var(--g-${g.key})"><span class="sw"></span>${esc(g.title)}<span class="cnt">${groupCounts[g.key]}</span></button></li>`).join("");
    return `<div><h2>${esc(problem.title)}</h2><p>${esc(problem.statement)}</p>`
      + `<p class="pv-note" style="margin-top:8px">${ids.length - 1} statements below the problem; ${root.live} live leaves: ${root.lean_n} proved in Lean, ${root.pub_n} published (literature, not formalized), ${open} not yet. Problems 4.3 and 4.4 stay open.${REG.entries.some((e) => e.leaves.some(inView)) ? ' <button type="button" class="pv-jump" data-jump="pvRegister">The open leaves as distinct statements ↓</button>' : ""}</p></div>`
      + `<div class="pv-stats">${bar}<ul class="pv-chips" aria-label="Lemmas of the programme">${lemmaChips}</ul>`
      + `<ul class="pv-chips" aria-label="Status filter">${stateChips}</ul>`
      + `<div class="pv-note" style="margin-top:10px">Analogies found in other areas of mathematics (the dot on a node, ringed when the result transfers as a theorem):</div>`
      + `<ul class="pv-chips" aria-label="Field filter">${groupChips}</ul></div>`
      + profileHtml();
  }
  function toolsHtml() {
    return `<button type="button" id="pvMode" aria-pressed="${view.mode === "outline"}" title="Switch between the tree and an indented outline (better for the deep levels)">${view.mode === "outline" ? "View: outline" : "View: tree"}</button>`
      + `<button type="button" id="pvExpand">Expand all</button><button type="button" id="pvCollapse">Collapse to the lemmas</button>`
      + `<label>open to level <select id="pvLevel" title="Expand every statement above this level of the decomposition"><option value="">…</option>${levelOptions()}</select></label>`
      + `<button type="button" id="pvFrontier" aria-pressed="${view.frontier}" title="Keep the nodes whose subtree has a leaf that is open, unclear or not yet formalized">Frontier only</button>`
      + `<label><input type="checkbox" id="pvTheorems" ${view.theorems ? "checked" : ""}> analogies that transfer as theorems only</label>`
      + `<span class="sep">|</span><input type="search" id="pvQuery" placeholder="search the statements" value="${esc(view.query)}" autocomplete="off">`
      + `<button type="button" id="pvClear">Clear the filters</button>`;
  }
  function reviewHtml() {
    const rows = Object.entries(P.reviews || {});
    if (!rows.length) return "";
    const sum = (key) => rows.reduce((total, [, r]) => total + r[key], 0);
    const table = rows.map(([name, r]) => `<tr><td>${esc(name)}</td><td>${r.closed}</td><td>${r.checked}</td><td>${r.checked - r.flagged}</td><td>${r.abstraction}</td><td>${r.vacuous + r.mismatch + r.unclear}</td><td>${r.demoted}</td><td>${r.edges}</td></tr>`).join("");
    const claims = Object.entries(P.claims || {}).map(([name, list]) => list.map((c) => `<li><b>${esc(name)}</b> ${rich(c)}</li>`).join("")).join("");
    return `<details class="pv-review"><summary>Referee pass over the closures of the wave: ${sum("checked")} of the ${sum("closed")} nodes that the agents closed in Lean were re-read; ${sum("flagged")} were flagged and ${sum("demoted")} demoted to partial</summary>`
      + `<p class="pv-note">A node that Lean proves is the claim of the agent that wrote the Lean. A referee, another agent, read the node, the statement of the theorem and the definitions that it uses. “Faithful”: the theorem states the node in the model of the towers or of the nests (an abstraction of the dynamics). “Abstraction”: a skeleton or a special case; “other”: vacuous, about something else, or unclear. A demoted node keeps its theorems as “bear on it”. The nodes of the clusters that no referee read keep the claim of their author.</p>`
      + `<table class="pv-rev"><thead><tr><th>cluster</th><th>closed</th><th>re-read</th><th>faithful</th><th>abstraction</th><th>other</th><th>demoted</th><th>edges flagged</th></tr></thead><tbody>${table}</tbody></table>`
      + (claims ? `<h4>Claims of the agents that the referees questioned</h4><ul class="pv-claims">${claims}</ul>` : "")
      + `</details>`;
  }
  function legendHtml() {
    return `<div class="pv-legend"><span><b>OR</b> routes: one of them suffices</span><span><b>AND</b> all children are needed</span>`
      + `<span>dashed card: context that the problem does not require</span><span><b>#n</b>: the latest update of the ledger bears on it</span>`
      + `<span>bar: share of the leaves proved in Lean (green) and published (teal)</span>`
      + `<span><span class="pv-dot yes g-groups"></span>analogy that transfers as a theorem</span><span><span class="pv-dot g-groups"></span>analogy as a template or a caution</span>`
      + `<span>“read”: an agent read the abstract or the statement; “named”: only cited</span></div>`
      + reviewHtml()
      + `<p class="pv-note">Closing a leaf leaves its lemma open. The searches are the work of research agents, and their claims are labelled as read or named; a node counts as proved only when a Lean theorem listed on it exists. The texts of the nodes were written before update 52: where they speak of Lemma TC′ or of the one-step contraction, read the notes on TC.2, TC.3 and V.2.</p>`;
  }

  function relatedEvents(id) {
    const anc = ancestors(id).filter((a) => a !== view.root);
    const own = new Set([id, ...anc]);
    return P.events.map((e, i) => ({ e, i })).filter(({ e }) => e.nodes.some((x) => own.has(x) && (x !== view.root || id === view.root)));
  }
  function logHtml() {
    const items = P.events.map((e, i) => ({ e, i })).filter(({ e }) => e.nodes.some(inView));
    const rel = view.sel ? new Set(relatedEvents(view.sel).map((x) => x.i)) : new Set();
    const last = P.events.length - 1;
    return `<h3>The process: the updates of the ledger that bear on ${esc(N[view.root].title.split(" · ")[0])}</h3><div class="pv-events">`
      + items.map(({ e, i }) => `<button type="button" class="pv-ev ev-${e.kind}${view.event === i ? " on" : ""}${rel.has(i) ? " rel" : ""}${i === last ? " now" : ""}" data-ev="${i}" title="${esc(e.subject)}"><b>#${e.n}</b>${esc(e.short)}<small>${esc(e.date)} · ${esc(e.kind)}${i === last ? " · this update" : ""}</small></button>`).join("")
      + `</div><p class="pv-note">A click on an update rings the nodes that it bears on. The number is the row of the Progress table.</p>`;
  }

  const LEVEL_NAME = { lean: "checked in Lean", referee: "confirmed by a referee", agent: "claim of an agent" };
  function findingsHtml() {
    const items = (P.findings || []).filter((f) => f.nodes.some(inView));
    if (!items.length) return "";
    return `<h3>What the decomposition and the referee pass found</h3><div class="pv-findings">`
      + items.map((f) => {
        const chips = f.nodes.filter(inView).map((id) => `<button type="button" data-goto="${esc(id)}" title="${esc(N[id].title)}"><span class="nid">${esc(id)}</span></button>`).join("");
        const lean = f.lean.length ? `<div class="pv-note">Lean: ${f.lean.map(leanLink).join(", ")}</div>` : "";
        return `<div class="pv-finding"><div><span class="pv-pill lv-${f.level}" title="how the finding was checked">${esc(LEVEL_NAME[f.level])}</span> <b>${esc(f.title)}</b></div>`
          + `<div class="st">${rich(f.text)}</div>${lean}<div class="pv-kids">${chips}</div></div>`;
      }).join("")
      + `</div><p class="pv-note">Corrections of the earlier statements, and what the referees found about the models of the wave. “Checked in Lean” means a theorem of the wave states it in the model of the towers or of the nests; “confirmed by a referee” means a referee re-read the claim and the Lean (a probe in Lean where the finding says so); “claim of an agent” was not re-read.</p>`;
  }

  const REG_KIND = {
    analytic: "analytic estimate", geometric: "planar geometry", combinatorial: "combinatorial",
    definition: "definition to build", foundations: "foundations (not in Mathlib)", "literature-gap": "literature gap",
    formalization: "formalization task", "ill-posed": "ill-posed as stated",
  };
  const REG = P.register || { groups: [], entries: [] };
  const REG_OF = {};
  REG.entries.forEach((e) => e.leaves.forEach((leaf) => { REG_OF[leaf] = e; }));
  function entryHtml(e) {
    const chips = e.leaves.filter(inView).map((id) => `<button type="button" data-goto="${esc(id)}" title="${esc(N[id].title)}"><span class="nid">${esc(id)}</span> ${esc(STATE_SHORT[N[id].state])}</button>`).join("");
    return `<div class="pv-reg" id="reg-${esc(e.key)}"><div><span class="pv-pill rk-${esc(e.kind)}">${esc(REG_KIND[e.kind] || e.kind)}</span> `
      + (e.status && e.status !== "open" ? `<span class="pv-pill cl-${esc(e.status)}" title="a theorem of the library ${e.status === "partial" ? "proves a part of" : e.status === "refuted" ? "refutes" : "proves"} the entry">${esc({ closed: "closed in Lean", partial: "partly in Lean", refuted: "refuted in Lean" }[e.status] || e.status)}</span> ` : "")
      + (e.irreducible ? `<span class="pv-pill rk-irr" title="no split with content is known">irreducible</span> ` : "")
      + `<b>${esc(e.key)} · ${esc(pretty(e.title))}</b> <span class="pv-note">difficulty ${e.difficulty}</span></div>`
      + `<div class="st">${rich(e.statement)}</div>`
      + (e.nearest ? `<div class="pv-note"><b>Closest result.</b> ${rich(e.nearest)}</div>` : "")
      + (e.needs ? `<div class="pv-note"><b>What would close it.</b> ${rich(e.needs)}</div>` : "")
      + (!e.irreducible && e.split ? `<div class="pv-note"><b>Still splits into.</b> ${rich(e.split)}</div>` : "")
      + (e.evidence || []).map((x) => `<div class="pv-note"><span class="pv-pill ev-${esc(x.verdict.replace(/ /g, "-"))}" title="a numerical experiment: it suggests and proves nothing">numerics: ${esc(x.verdict)}</span> ${rich(x.summary)} <a href="${esc(sourceUrl(x.report))}" target="_blank" rel="noopener">report</a>${x.figures.map((f) => ` · <a href="${esc(sourceUrl(f))}" target="_blank" rel="noopener">figure</a>`).join("")}</div>`).join("")
      + (e.closures || []).map((c) => `<div class="pv-note"><b>${esc({ closed: "Closed", partial: "In part", refuted: "Refuted" }[c.verdict] || c.verdict)} in Lean</b> (${esc(c.agent)}): ${c.lean.map(leanLink).join(", ")}${c.note ? " · " + rich(c.note) : ""}</div>`).join("")
      + `<div class="pv-kids">${chips}</div></div>`;
  }
  function registerHtml() {
    const entries = REG.entries.filter((e) => e.leaves.some(inView));
    if (!entries.length) return "";
    const irr = entries.filter((e) => e.irreducible).length;
    const shut = entries.filter((e) => e.status === "closed" || e.status === "refuted").length;
    const part = entries.filter((e) => e.status === "partial").length;
    const covered = entries.reduce((sum, e) => sum + e.leaves.filter(inView).length, 0);
    const gap = (P.register_gap || []).filter(inView).length;
    const groups = REG.groups.map((g) => ({ g, items: entries.filter((e) => e.group === g.key) })).filter((x) => x.items.length);
    return `<h3 id="pvRegister">Register of the open statements</h3>`
      + `<p class="pv-note">The ${covered + gap} leaves of this tree that are open, unclear or provable and not formalized are ${entries.length} distinct statements, and ${irr} of them are irreducible (no split with content is known).${shut || part ? ` The library of the foundations closes or refutes ${shut} and proves a part of ${part}.` : ""} An entry gives what is assumed and concluded, the closest published result and what would close it, and links the leaves that it covers. Problems 4.3 and 4.4 stay open.${gap ? ` ${gap} leaves are not in the register yet.` : ""}</p>`
      + groups.map(({ g, items }) => `<details class="pv-group"><summary>${esc(g.title)} <span class="pv-pill">${items.length}</span></summary>`
        + (g.summary ? `<p class="pv-note">${rich(g.summary)}</p>` : "") + items.map(entryHtml).join("") + `</details>`).join("");
  }
  function openRegister(key) {
    const el = document.getElementById("reg-" + key);
    if (!el) return;
    for (let cur = el.parentElement; cur && cur !== panelEl; cur = cur.parentElement) if (cur.tagName === "DETAILS") cur.open = true;
    el.scrollIntoView({ block: "center" });
    el.classList.add("flash");
    setTimeout(() => el.classList.remove("flash"), 1600);
  }

  function detailHtml(id) {
    const n = N[id];
    let html = `<div><span class="pv-id nid">${esc(id)}</span> <span class="pv-pill st-${n.state}">${esc(STATE_NAME[n.state])}${n.state === "false" && n.lean.length ? " · refuted in Lean" : ""}</span> `
      + `<span class="pv-pill" title="${esc(KIND_NAME[n.kind])}">${esc(n.kind)}</span> `
      + `<span class="pv-pill" title="difficulty of the node, from 1 (routine) to 5 (open research)">difficulty ${n.difficulty}/5</span> `
      + (n.synthetic ? "" : `<span class="pv-pill" title="whether a formalization is within reach">${esc(FORMAL_NAME[n.formal] || n.formal)}</span>`)
      + (n.ext ? ` <span class="pv-pill" title="the node was added by the decomposition wave; the file docs/problems/ext/${esc(n.ext)}.json">wave 1 · ${esc(n.ext)}</span>` : "") + `</div>`
      + `<h3>${esc(pretty(n.title))}</h3>`;
    if (n.retired) html += `<div class="pv-call"><b>Retired.</b> ${esc(n.retired)}</div>`;
    if (n.state === "moot") html += `<div class="pv-call"><b>Moot.</b> A route to Lemma TC′, which left the programme.</div>`;
    if (n.demoted) html += `<div class="pv-call"><b>Lean proves an abstraction.</b> The theorems listed under “Lean theorems that bear on it” prove a skeleton or a special case of the node: a statement below it is still to do.</div>`;
    if (n.derived) html += `<div class="pv-call"><b>Closed from its children.</b> ${n.state === "pub" ? "A theorem proves the node from its children, and a published result is among them" : "A theorem proves the node from its children, and Lean proves them"}.</div>`;
    if (n.lemma) {
      html += `<div class="pv-call" style="border-color:var(--lemma);background:var(--lemma-bg)"><b>${esc(n.lemma.title)}</b> in the programme: ${esc(PROGRAMME_NAME[n.lemma.status] || n.lemma.status)}.<br>Statement ${leanLink(n.lemma.lean)}`
        + (n.lemma.reduction ? `<br>Reduction ${leanLink(n.lemma.reduction)}` : "") + `</div>`;
    }
    html += `<div class="st">${rich(n.statement)}</div>`;
    if (n.lean_stmt) html += `<h4>Stated in Lean as</h4><div>${leanLink(n.lean_stmt)}</div>`;
    if (n.lean.length) html += `<h4>Proved in Lean by</h4><div>${n.lean.map(leanLink).join(", ")}</div>`;
    if (n.edge) html += `<h4>Closed from its children by</h4><div>${leanLink(n.edge)}${n.partial ? ' <span class="pv-pill st-unclear" title="the theorem proves an abstraction or a special case of the node">partial</span>' : ""}</div>`;
    if (n.related.length) html += `<h4>Lean theorems that bear on it</h4><div>${n.related.map(leanLink).join(", ")}</div>`;
    if (n.needs_def) html += `<h4>Missing definition</h4><div class="st">${rich(n.needs_def)}</div>`;
    if (n.pitfalls) html += `<h4>Pitfalls</h4><div class="st">${rich(n.pitfalls)}</div>`;
    if (n.referee) html += `<h4>Referee</h4><div class="st">${rich(n.referee)}</div>`;
    if (n.closure) html += `<div class="pv-call"><b>${esc({ closed: "Closed", partial: "In part", refuted: "Refuted" }[n.closure.verdict] || n.closure.verdict)} by the library of the foundations</b> (register entry ${esc(n.closure.entry)}, ${esc(n.closure.agent)}). ${rich(n.closure.note)}</div>`;
    if (REG_OF[id]) html += `<h4>Open statement</h4><div class="pv-kids"><button type="button" data-reg="${esc(REG_OF[id].key)}" title="${esc(REG_OF[id].title)}"><span class="nid">${esc(REG_OF[id].key)}</span> ${esc(pretty(REG_OF[id].title).slice(0, 60))}</button></div>`;
    if (n.bfs.length) {
      html += `<h4>Analogies from other areas (${n.bfs.length})</h4>` + n.bfs.map((b) => `<div class="pv-bfs g-${esc(b.group)}"><div class="f"><span class="sw"></span>${esc(b.field)} <span class="pv-pill ${VERDICT_CLASS[b.verdict] || ""}">${esc(VERDICT_NAME[b.verdict] || b.verdict)}</span></div>`
        + `<div class="st">${rich(b.analogy)}</div>${b.source ? `<div class="pv-note">${rich(b.source)}</div>` : ""}</div>`).join("");
    }
    if (n.sources.length) {
      html += `<h4>Sources (${n.sources.length})</h4>` + n.sources.map((s) => {
        const href = s.repo ? sourceUrl(s.repo) : s.url;
        const ref = href ? `<a href="${esc(href)}" target="_blank" rel="noopener">${esc(s.ref)}</a>` : esc(s.ref);
        return `<div class="pv-src"><span class="pv-pill ${s.read ? "read" : "named"}">${s.read ? "read" : "named"}</span> ${ref}<div class="pv-note st">${rich(s.what)}</div></div>`;
      }).join("");
    }
    const events = relatedEvents(id);
    if (events.length) {
      html += `<h4>Process</h4>` + events.map(({ e, i }) => `<div class="pv-ev-item"><button type="button" class="pv-ev ev-${e.kind}" data-ev="${i}"><b>#${e.n}</b>${esc(e.short)}<small>${esc(e.date)} · ${esc(e.kind)}</small></button></div>`).join("");
    }
    const kids = C[id] || [];
    if (kids.length) {
      html += `<h4>Statements below (${kids.length})</h4><div class="pv-kids">` + kids.map((k) => `<button type="button" data-goto="${esc(k)}" title="${esc(N[k].title)}"><span class="nid">${esc(k)}</span> ${esc(STATE_SHORT[N[k].state])}</button>`).join("") + `</div>`;
    }
    if (n.parent) html += `<h4>Parent</h4><div class="pv-kids"><button type="button" data-goto="${esc(n.parent)}"><span class="nid">${esc(n.parent)}</span> ${esc(N[n.parent].title.slice(0, 50))}</button></div>`;
    return html;
  }

  function refresh(full) {
    matchCache = {};
    if (full) {
      $("pvHead").innerHTML = headHtml();
      $("pvTools").innerHTML = toolsHtml();
      $("pvLegend").innerHTML = legendHtml();
    }
    render();
    $("pvLog").innerHTML = logHtml() + findingsHtml();
    $("pvDetail").innerHTML = view.sel ? detailHtml(view.sel) : `<p class="pv-note">Click a node to read its statement, the Lean theorems, the sources, the analogies from other areas and the pitfalls. A node with an arrow has statements below it.</p>`;
  }
  function defaultCollapsed() {
    const set = new Set();
    subtree(view.root).forEach((id) => { if ((C[id] || []).length && depthOf(id) >= 2) set.add(id); });
    return set;
  }
  function reveal(id) {
    ancestors(id).forEach((a) => view.collapsed.delete(a));
  }
  function scrollTo(id) {
    const node = $("pvCanvas").querySelector(`[data-id="${CSS.escape(id)}"]`);
    const box = $("pvView");
    if (!node) return;
    if (view.mode === "outline") {
      box.scrollTo({ left: 0, top: Math.max(0, node.offsetTop - box.clientHeight / 2 + 12) });
      return;
    }
    const x = node.offsetLeft - 24, y = node.offsetTop - box.clientHeight / 2 + NODE_H;
    box.scrollTo({ left: Math.max(0, x), top: Math.max(0, y) });
  }
  function select(id, focus) {
    if (!(id in N) || !inView(id)) return;
    view.sel = id;
    reveal(id);
    refresh(false);
    if (focus !== false) scrollTo(id);
    if (window.history && history.replaceState) history.replaceState(null, "", `#${view.key}=${encodeURIComponent(id)}`);
  }

  function show(key, nodeId) {
    const problem = P.problems.find((p) => p.key === key);
    if (!problem) return;
    const fresh = view.key !== key;
    if (fresh) {
      view.key = key;
      view.root = problem.root;
      view.collapsed = defaultCollapsed();
      view.sel = null;
      view.stateFilter = null; view.group = null; view.theorems = false; view.frontier = false; view.query = ""; view.event = null;
      openCache = {};
    }
    panelEl.style.display = "block";
    refresh(true);
    if (fresh) $("pvReg").innerHTML = registerHtml();
    if (fresh) scrollTo(view.root);
    if (nodeId) select(nodeId); else if (window.history && history.replaceState) history.replaceState(null, "", "#" + key);
  }
  function hide() { panelEl.style.display = "none"; }

  panelEl.innerHTML = `<div class="pv-head" id="pvHead"></div><div class="pv-tools" id="pvTools"></div>`
    + `<div class="pv-main"><div class="pv-view" id="pvView"><div class="pv-canvas" id="pvCanvas"></div></div><aside class="pv-detail" id="pvDetail"></aside></div>`
    + `<div id="pvLegend"></div><section class="pv-log" id="pvLog"></section><section class="pv-log" id="pvReg"></section>`;

  panelEl.addEventListener("click", (ev) => {
    const target = ev.target;
    const tog = target.closest("[data-tog]");
    if (tog) {
      const id = tog.dataset.tog;
      if (view.collapsed.has(id)) view.collapsed.delete(id); else view.collapsed.add(id);
      ev.stopPropagation();
      refresh(false);
      return;
    }
    const goto = target.closest("[data-goto]");
    if (goto) { select(goto.dataset.goto); return; }
    const reg = target.closest("[data-reg]");
    if (reg) { openRegister(reg.dataset.reg); return; }
    const jump = target.closest("[data-jump]");
    if (jump) {
      const el = document.getElementById(jump.dataset.jump);
      if (el) el.scrollIntoView({ block: "start", behavior: "smooth" });
      return;
    }
    const evBtn = target.closest("[data-ev]");
    if (evBtn) {
      const i = Number(evBtn.dataset.ev);
      view.event = view.event === i ? null : i;
      if (view.event != null) {
        const nodes = P.events[view.event].nodes.filter(inView);
        nodes.forEach(reveal);
        refresh(false);
        if (nodes.length) scrollTo(nodes[0]);
      } else {
        refresh(false);
      }
      return;
    }
    const st = target.closest("[data-state]");
    if (st) { view.stateFilter = view.stateFilter === st.dataset.state ? null : st.dataset.state; refresh(true); return; }
    const grp = target.closest("[data-group]");
    if (grp) { view.group = view.group === grp.dataset.group ? null : grp.dataset.group; refresh(true); return; }
    const node = target.closest(".pv-node, .ol-row");
    if (node && !target.closest(".tog")) { select(node.dataset.id, false); return; }
    if (target.id === "pvMode") { view.mode = view.mode === "tree" ? "outline" : "tree"; refresh(true); scrollTo(view.sel && inView(view.sel) ? view.sel : view.root); return; }
    if (target.id === "pvExpand") { view.collapsed.clear(); refresh(false); scrollTo(view.sel || view.root); return; }
    if (target.id === "pvCollapse") { view.collapsed = defaultCollapsed(); view.frontier = false; refresh(true); scrollTo(view.sel || view.root); return; }
    if (target.id === "pvFrontier") { view.frontier = !view.frontier; refresh(true); scrollTo(view.sel && inView(view.sel) ? view.sel : view.root); return; }
    if (target.id === "pvClear") {
      view.stateFilter = null; view.group = null; view.theorems = false; view.frontier = false; view.query = ""; view.event = null;
      refresh(true);
    }
  });
  panelEl.addEventListener("change", (ev) => {
    if (ev.target.id === "pvTheorems") { view.theorems = ev.target.checked; refresh(true); }
    if (ev.target.id === "pvLevel" && ev.target.value) {
      const level = Number(ev.target.value);
      view.collapsed = new Set(subtree(view.root).filter((id) => (C[id] || []).length && depthOf(id) >= level));
      refresh(true);
      scrollTo(view.sel && inView(view.sel) ? view.sel : view.root);
    }
  });
  panelEl.addEventListener("input", (ev) => {
    if (ev.target.id !== "pvQuery") return;
    view.query = ev.target.value.trim();
    if (view.query) {
      subtree(view.root).filter(isMatch).forEach(reveal);
    }
    refresh(false);
  });
  panelEl.addEventListener("keydown", (ev) => {
    if ((ev.key === "Enter" || ev.key === " ") && ev.target.classList && (ev.target.classList.contains("pv-node") || ev.target.classList.contains("ol-row"))) {
      ev.preventDefault();
      select(ev.target.dataset.id, false);
    }
  });

  window.mlcProblems = { show, hide, keys: P.problems.map((p) => p.key) };
})();
"""


def problem_panel_html() -> str:
    return '<section class="problem-panel" id="problemPanel"></section>'


def problem_data_json(payload: dict) -> str:
    text = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
    return text.replace("</", "<\\/")
