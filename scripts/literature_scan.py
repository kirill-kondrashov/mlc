#!/usr/bin/env python3
"""Scan of the recent literature for the open statements of the programme.

The procedure (documented in the report, Section "Related mathematics"):

1. `docs/literature/queries.json` lists the author queries and the keyword queries. A keyword query
   carries the statements of the programme (`lemmas`: T, G, D, VT1, VD1, VG2, VD2, VT, or `area` for
   a field other than complex dynamics) that a hit is expected to bear on.
2. This script asks the arXiv API (politely: one request every few seconds, back-off on HTTP 429),
   keeps the entries submitted on or after `--since`, merges the queries that returned the same
   entry and writes `docs/literature/scan.json`.
3. A person (or a later run of the programme) triages the new entries into
   `docs/literature/triage.json`: the depth of reading (`title`, `abstract`, `intro`, `proofs`), the
   statements that the entry bears on, what it gives, and a verdict (`theorem`: applies as it
   stands; `template`: a method; `calibration`: numerical or heuristic input; `none`).
4. `--tex` writes the table of the triaged entries for the report from `triage.json`; entries of
   `scan.json` without a triage record are counted as `unread`, so that the report states how much
   of the scan has been read.

    python3 scripts/literature_scan.py --since 2025-10-01 [--queries ...] [--out ...] [--tex ...]
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET

from programme_questions import tex_text

API = "https://export.arxiv.org/api/query"
ATOM = {"a": "http://www.w3.org/2005/Atom", "x": "http://arxiv.org/schemas/atom"}
AGENT = "mlc-literature-scan/1.0 (https://github.com/kirill-kondrashov/mlc)"
PAUSE = 6.0  # seconds between requests: the API terms of use ask for one request every three seconds


def parse(xml: bytes) -> list[dict]:
    """The entries of an Atom response of the arXiv API."""
    root = ET.fromstring(xml)
    out = []
    for e in root.findall("a:entry", ATOM):
        ident = e.find("a:id", ATOM).text.split("/abs/")[-1]
        ident = re.sub(r"v\d+$", "", ident)
        primary = e.find("x:primary_category", ATOM)
        out.append({
            "id": ident,
            "date": e.find("a:published", ATOM).text[:10],
            "title": re.sub(r"\s+", " ", e.find("a:title", ATOM).text).strip(),
            "authors": [a.find("a:name", ATOM).text for a in e.findall("a:author", ATOM)],
            "category": primary.get("term") if primary is not None else "",
            "summary": re.sub(r"\s+", " ", e.find("a:summary", ATOM).text).strip(),
        })
    return out


def fetch(query: str, max_results: int, retries: int = 4) -> list[dict]:
    params = {"search_query": query, "start": 0, "max_results": max_results,
              "sortBy": "submittedDate", "sortOrder": "descending"}
    url = API + "?" + urllib.parse.urlencode(params)
    delay = 30.0
    for attempt in range(retries + 1):
        try:
            request = urllib.request.Request(url, headers={"User-Agent": AGENT})
            with urllib.request.urlopen(request, timeout=90) as response:
                return parse(response.read())
        except urllib.error.HTTPError as error:
            if error.code not in (429, 500, 502, 503, 504) or attempt == retries:
                raise
            print(f"HTTP {error.code} for {query!r}: waiting {delay:.0f} s", file=sys.stderr)
            time.sleep(delay)
            delay *= 2
    return []


def merge(results: list[tuple[dict, dict]], since: str) -> list[dict]:
    """The entries of all the queries from `since` on, each once, with the queries that found it."""
    merged: dict[str, dict] = {}
    for query, entry in results:
        if entry["date"] < since:
            continue
        item = merged.setdefault(entry["id"], {**entry, "queries": []})
        for key in ("name", "lemmas", "area"):
            value = query.get(key)
            if value and value not in item["queries"]:
                item["queries"].append(value if isinstance(value, str) else ",".join(value))
    return sorted(merged.values(), key=lambda item: item["date"], reverse=True)


def scan(queries: dict, since: str, max_results: int) -> list[dict]:
    found: list[tuple[dict, dict]] = []
    failed: list[str] = []
    for query in queries["authors"] + queries["keywords"]:
        print(f"query {query['name']}: {query['q']}", file=sys.stderr)
        try:
            for entry in fetch(query["q"], query.get("max", max_results)):
                found.append((query, entry))
        except (urllib.error.URLError, TimeoutError) as error:  # keep what the other queries found
            failed.append(query["name"])
            print(f"query {query['name']} failed: {error}", file=sys.stderr)
        time.sleep(PAUSE)
    if failed:
        print("failed queries (run again): " + ", ".join(failed), file=sys.stderr)
    return merge(found, since)


def tex_escape(text: str) -> str:  # plain text (titles of the entries)
    for a, b in (("\\", r"\textbackslash{}"), ("&", r"\&"), ("%", r"\%"), ("_", r"\_"),
                 ("#", r"\#"), ("$", r"\$"), ("{", r"\{"), ("}", r"\}")):
        text = text.replace(a, b)
    return text


def tex_title(text: str) -> str:
    """A title from arXiv: the parts between dollar signs are TeX math and stay, the rest is escaped."""
    parts = text.split("$")
    return "$".join(p if i % 2 else tex_escape(p) for i, p in enumerate(parts))


def triage_tex(scan_entries: list[dict], triage: dict) -> tuple[str, int, int, int]:
    """The records (`\\rec`) of the triaged entries, newest first, and the count of the unread ones."""
    by_id = {e["id"]: e for e in scan_entries}
    noise = set(triage.get("_noise", []))  # hits of the author queries that are other people or other fields
    triage = {k: v for k, v in triage.items() if k != "_noise"}
    rows = []
    for ident, record in triage.items():
        entry = by_id.get(ident) or {"title": record.get("title", ""), "authors": record.get("authors", []),
                                      "date": record.get("date", "")}
        authors = entry["authors"]
        names = ", ".join(a.split()[-1] for a in authors[:3]) + (" et al." if len(authors) > 3 else "")
        rows.append((entry["date"], ident, names, entry["title"], record))
    rows.sort(reverse=True)
    out = []
    for date, ident, names, title, r in rows:
        link = (("https://doi.org/10.5281/zenodo." + ident[7:]) if ident.startswith("zenodo:")
                else "https://arxiv.org/abs/" + ident)
        fields = [tex_escape(names), "read: " + tex_escape(r.get("read", "")),
                  "bears on: " + tex_escape(", ".join(r.get("bears_on", []))),
                  "verdict: " + tex_escape(r.get("verdict", ""))]
        out.append(
            "\\rec{\\href{%s}{%s}\\enspace %s}\n  {%s}\n  {%s}\n"
            % (link, tex_escape(ident), tex_title(title), "\\recsep ".join(fields), tex_text(r.get("gives", "")))
        )
    unread = [e for e in scan_entries if e["id"] not in triage and e["id"] not in noise]
    out.append("%% unread entries of the scan: %d\n" % len(unread))
    return "".join(out), len(unread), len(rows), len(noise)


def main(argv: list[str]) -> int:
    here = os.path.dirname(os.path.abspath(__file__))
    root = os.path.dirname(here)
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--queries", default=os.path.join(root, "docs", "literature", "queries.json"))
    ap.add_argument("--out", default=os.path.join(root, "docs", "literature", "scan.json"))
    ap.add_argument("--triage", default=os.path.join(root, "docs", "literature", "triage.json"))
    ap.add_argument("--since", default="2025-10-01")
    ap.add_argument("--max", type=int, default=40, help="results per query")
    ap.add_argument("--tex", help="write the table of the triaged entries here")
    ap.add_argument("--no-fetch", action="store_true", help="only rebuild the table from the saved scan")
    args = ap.parse_args(argv)

    if not args.no_fetch:
        with open(args.queries, encoding="utf-8") as handle:
            queries = json.load(handle)
        entries = scan(queries, args.since, args.max)
        os.makedirs(os.path.dirname(args.out), exist_ok=True)
        with open(args.out, "w", encoding="utf-8") as handle:
            json.dump({"since": args.since, "fetched": time.strftime("%Y-%m-%d"), "entries": entries},
                      handle, indent=1, ensure_ascii=False)
        print(f"{len(entries)} entries since {args.since}", file=sys.stderr)
    if args.tex:
        with open(args.out, encoding="utf-8") as handle:
            scan_entries = json.load(handle)["entries"]
        with open(args.triage, encoding="utf-8") as handle:
            triage = json.load(handle)
        text, unread, read, noise = triage_tex(scan_entries, triage)
        with open(args.tex, "w", encoding="utf-8") as handle:
            handle.write(text)
        print(f"{read} triaged, {noise} name collisions or other fields, {unread} unread", file=sys.stderr)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
