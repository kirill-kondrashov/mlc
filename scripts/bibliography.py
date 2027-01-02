#!/usr/bin/env python3
"""The bibliography of the report, generated from `docs/literature/sources.json`.

The file `sources.json` merges the inventory of the former directory `refs/` (commit a14f52fb:
`refs/mlc_sources.json` and the table of `refs/README.md`, with the two PDFs that had no key)
with the sources that the report added. Every entry has a group, authors, title, venue, year, an
identifier, the role, what the report uses it for, the state of its storage and the chapter of the
earlier review (`docs/review` at the same commit) that digests it.

    python3 scripts/bibliography.py --tex docs/report/generated/bibliography.tex
    python3 scripts/bibliography.py --check

`--check` fails when an entry of the former inventory is missing from the bibliography, when keys
repeat, or when an entry lacks a required field.
"""
from __future__ import annotations

import argparse
import json
import os
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
SOURCES = os.path.join(ROOT, "docs", "literature", "sources.json")
REQUIRED = ("key", "group", "authors", "title", "venue", "role")


def load(path: str = SOURCES) -> dict:
    with open(path, encoding="utf-8") as handle:
        return json.load(handle)


def check(data: dict) -> list[str]:
    problems = []
    keys = [e["key"] for e in data["entries"]]
    for key in sorted({k for k in keys if keys.count(k) > 1}):
        problems.append(f"repeated key {key}")
    for entry in data["entries"]:
        for field in REQUIRED:
            if field not in entry or entry[field] is None:
                problems.append(f"{entry.get('key', '?')}: missing {field}")
        if entry["group"] not in data["groups"]:
            problems.append(f"{entry['key']}: unknown group {entry['group']}")
    inventory = data.get("refs_inventory", {})
    have = set(keys)
    for key in inventory.get("keys", []):
        if inventory.get("alias", {}).get(key, key) not in have:
            problems.append(f"the former refs inventory entry {key} is missing")
    for name, key in inventory.get("files_without_key", {}).items():
        if key not in have:
            problems.append(f"the file {name} of the former refs has no entry ({key})")
    return problems


def entry_tex(entry: dict) -> str:
    link = ""
    if entry.get("url"):
        label = entry.get("id") or "link"
        link = r" \href{%s}{[%s]}" % (entry["url"].replace("#", r"\#"), label.replace("_", r"\_"))
    elif entry.get("id"):
        link = " [%s]" % entry["id"]
    venue_text = entry.get("venue") or ""
    year = f" ({entry['year']})" if entry.get("year") and str(entry["year"]) not in venue_text else ""
    venue = f", {venue_text}" if venue_text else ""
    parts = [r"\item %s, \emph{%s}%s%s.%s" % (entry["authors"], entry["title"], venue, year, link)]
    notes = []
    if entry.get("role"):
        notes.append("role: " + entry["role"])
    if entry.get("used"):
        notes.append("used for: " + entry["used"])
    if entry.get("store"):
        notes.append("store: " + entry["store"])
    if entry.get("digest"):
        notes.append("digest: chapter " + entry["digest"] + " of the earlier review")
    if notes:
        parts.append(r"{\footnotesize\textit{(%s)}}" % "; ".join(notes))
    return " ".join(parts) + "\n"


def tex(data: dict) -> str:
    out = []
    for group, title in data["groups"].items():
        entries = [e for e in data["entries"] if e["group"] == group]
        if not entries:
            continue
        entries.sort(key=lambda e: (e.get("year") or 0, e["key"]))
        out.append("\\subsection*{%s}\n\\begin{itemize}[itemsep=2pt,topsep=2pt]\n" % title)
        out.extend(entry_tex(e) for e in entries)
        out.append("\\end{itemize}\n")
    return "".join(out)


def counts(data: dict) -> dict:
    entries = data["entries"]
    stored = sum(1 for e in entries if e.get("store", "").startswith(("pdf", "TeX")))
    digested = sum(1 for e in entries if e.get("digest"))
    inventory = len(data.get("refs_inventory", {}).get("keys", []))
    return {"entries": len(entries), "stored": stored, "digested": digested, "inventory": inventory}


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--tex", help="write the TeX of the bibliography here")
    ap.add_argument("--check", action="store_true")
    ap.add_argument("--counts", action="store_true", help="print the counts used in the text of the report")
    ap.add_argument("--counts-tex", help="write the sentence with the counts for the report here")
    args = ap.parse_args(argv)
    data = load()
    problems = check(data)
    for problem in problems:
        print("bibliography: " + problem, file=sys.stderr)
    if args.tex:
        with open(args.tex, "w", encoding="utf-8") as handle:
            handle.write(tex(data))
    if args.counts_tex:
        c = counts(data)
        with open(args.counts_tex, "w", encoding="utf-8") as handle:
            handle.write(
                f"The bibliography has {c['entries']} sources: {c['stored']} with a stored copy, {c['digested']} "
                f"digested in the earlier review, and the {c['inventory']} keys of the former reference store, all of "
                "which are covered.\n")
    if args.counts:
        print(json.dumps(counts(data)))
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
