"""Collapsible cards of the Progress page.

A card is a `<details class="p-card p-fold">` whose summary holds the heading. The state of each
card is stored in the browser (`localStorage`), and a link to an anchor inside a closed card opens
the card. `FOLD_JS` runs in the single-page graph and in the standalone page: the fragment is
injected through `innerHTML`, and the scripts of an injected fragment do not run.
"""

from __future__ import annotations


def fold_card(
    sid: str,
    title_html: str,
    body_html: str,
    cls: str = "",
    *,
    opened: bool = True,
    sub: bool = False,
) -> str:
    """A collapsible card; `sid` is the stable id that keys the stored state and the anchors."""
    classes = ["p-fold"] if sub else ["p-card", "p-fold"]
    if sub:
        classes.append("p-sub")
    if cls:
        classes.append(cls)
    open_attr = " open" if opened else ""
    return (
        f'<details class="{" ".join(classes)}" id="{sid}"{open_attr}>'
        f'<summary><h{3 if sub else 2}>{title_html}</h{3 if sub else 2}></summary>'
        f'<div class="p-fold-body">{body_html}</div></details>'
    )


FOLD_BAR = (
    '<div class="p-fold-bar" role="group" aria-label="Sections of the report">'
    '<button type="button" data-fold="open">Expand all</button>'
    '<button type="button" data-fold="close">Collapse all</button></div>'
)

FOLD_CSS = """
.p-fold > summary {
  display: flex; align-items: center; gap: 10px; cursor: pointer; list-style: none;
  user-select: none;
}
.p-fold > summary::-webkit-details-marker { display: none; }
.p-fold > summary::before {
  content: ""; flex: none; width: 7px; height: 7px; margin: 0 4px 2px 2px;
  border-right: 2px solid var(--muted); border-bottom: 2px solid var(--muted);
  transform: rotate(-45deg); transition: transform 0.15s ease;
}
.p-fold[open] > summary::before { transform: rotate(45deg); margin-bottom: 4px; }
.p-fold > summary:hover::before { border-color: var(--p-accent); }
.p-fold > summary:focus-visible { outline: 2px solid var(--p-accent); outline-offset: 4px; border-radius: 6px; }
.p-fold > summary h2, .p-fold > summary h3 {
  margin: 0; font-size: 12px; font-weight: 600; letter-spacing: 0.08em;
  text-transform: uppercase; color: var(--muted);
}
.p-fold > summary h2 code, .p-fold > summary h3 code { text-transform: none; letter-spacing: 0; }
.p-fold[open] > summary { margin-bottom: 14px; }
.p-fold.p-sub { margin: 18px 0 0; padding-top: 14px; border-top: 1px solid var(--border); }
.p-fold.p-sub[open] > summary { margin-bottom: 10px; }
.p-fold-bar { display: flex; gap: 8px; justify-content: flex-end; margin: -8px 0 0; }
.p-fold-bar button {
  font: inherit; font-size: 12px; padding: 3px 10px; border-radius: 999px; cursor: pointer;
  color: var(--muted); background: transparent; border: 1px solid var(--border);
}
.p-fold-bar button:hover { color: var(--p-accent); border-color: var(--p-accent); }
"""

FOLD_JS = """
(function () {
  if (window.mlcFolds) return;
  const KEY = "mlc-progress-folds";
  function read() {
    try { return JSON.parse(localStorage.getItem(KEY) || "{}") || {}; } catch (_err) { return {}; }
  }
  function write(state) {
    try { localStorage.setItem(KEY, JSON.stringify(state)); } catch (_err) {}
  }
  function all(root) {
    return Array.from((root || document).querySelectorAll("details.p-fold[id]"));
  }
  window.mlcFolds = {
    restore(root) {
      const state = read();
      all(root).forEach((d) => { if (d.id in state) d.open = !!state[d.id]; });
    },
    openFor(el) {
      for (let n = el; n; n = n.parentElement) {
        if (n.matches && n.matches("details.p-fold") && !n.open) n.open = true;
      }
    },
  };
  document.addEventListener("toggle", (event) => {
    const d = event.target;
    if (!(d && d.matches && d.matches("details.p-fold[id]"))) return;
    const state = read();
    state[d.id] = d.open;
    write(state);
  }, true);
  document.addEventListener("click", (event) => {
    const b = event.target.closest && event.target.closest("[data-fold]");
    if (!b) return;
    const open = b.getAttribute("data-fold") === "open";
    all(document).forEach((d) => { d.open = open; });
  });
})();
"""
