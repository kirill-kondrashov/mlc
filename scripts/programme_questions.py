#!/usr/bin/env python3
"""The state diagram of the programme and its questions, for the report.

The method has four steps (1: a form of MLC that is comfortable to work with, the necklace
statement; 2: its connection to the open Problems 4.3 and 4.4; 3: the proof by sequential
questions, each answered and then formalized in Lean and added to the tree; 4: every question
enters a mathematical area that has not been covered, in the standard way of research, by
generalization, corner cases and dual forms). `docs/programme/questions.json` holds the
questions with their status. This script validates the file and writes

  * the state diagram (TikZ) with the counts of the questions in each state, and the lemmas of
    the programme that are closed, and
  * the table of the questions grouped by area.

    python3 scripts/programme_questions.py --tex docs/report/generated/programme.tex
    python3 scripts/programme_questions.py --check

The report updates when the file changes: a question moves from `posed` to `answered` when the
literature, a computation or a proof answers it, to `formalized` when a Lean declaration of the
tree states and proves the answer, and to `closed` when the answer discharges a lemma of
`ProgrammeInput`.
"""
from __future__ import annotations

import argparse
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
QUESTIONS = os.path.join(ROOT, "docs", "programme", "questions.json")
STATUSES = ("posed", "answered", "formalized", "conditional", "subclass", "closed")
KINDS = ("main", "generalization", "corner", "dual", "new-area", "audit")
LEMMAS = ("T", "G", "D", "VT1", "VD1", "VG2", "VD2", "VT")


def load(path: str = QUESTIONS) -> dict:
    with open(path, encoding="utf-8") as handle:
        return json.load(handle)


def check(data: dict, root: str = ROOT) -> list[str]:
    problems = []
    ids = [q["id"] for q in data["questions"]]
    for ident in sorted({i for i in ids if ids.count(i) > 1}):
        problems.append(f"repeated id {ident}")
    for q in data["questions"]:
        where = q.get("id", "?")
        if q["status"] not in STATUSES:
            problems.append(f"{where}: unknown status {q['status']}")
        if q["kind"] not in KINDS:
            problems.append(f"{where}: unknown kind {q['kind']}")
        if q["area"] not in data["areas"]:
            problems.append(f"{where}: unknown area {q['area']}")
        for child in q.get("children", []):
            if child not in ids:
                problems.append(f"{where}: unknown child {child}")
        for lemma in q.get("bears_on", []):
            if lemma not in LEMMAS:
                problems.append(f"{where}: unknown lemma {lemma}")
        for path in q.get("lean", []):
            if not os.path.exists(os.path.join(root, path)):
                problems.append(f"{where}: the Lean file {path} does not exist")
        if q["status"] in ("formalized", "conditional", "subclass", "closed") and not q.get("lean"):
            problems.append(f"{where}: {q['status']} needs a Lean declaration or file")
        if q["status"] != "posed" and q.get("by", "none") == "none":
            problems.append(f"{where}: answered without a source")
        if q["status"] == "conditional" and q.get("condition") not in ids:
            problems.append(f"{where}: a conditional closure names the question of its condition")
        if q["status"] == "subclass" and not q.get("subclass"):
            problems.append(f"{where}: a closure on a subclass names the subclass")
        if q["status"] in ("conditional", "subclass") and not q.get("bears_on"):
            problems.append(f"{where}: a closure names its lemma")
    return problems


def counts(data: dict) -> dict:
    out = {s: 0 for s in STATUSES}
    for q in data["questions"]:
        out[q["status"]] += 1
    closed = {lemma for q in data["questions"] if q["status"] == "closed" for lemma in q.get("bears_on", [])}
    out["lemmas_closed"] = len(closed & set(data.get("lemmas_open", LEMMAS)))
    part = {lemma for q in data["questions"] if q["status"] == "subclass" for lemma in q.get("bears_on", [])}
    cond = {lemma for q in data["questions"] if q["status"] == "conditional" for lemma in q.get("bears_on", [])}
    out["lemmas_subclass"] = len(part & set(data.get("lemmas_open", LEMMAS)))
    out["lemmas_conditional"] = len(cond & set(data.get("lemmas_open", LEMMAS)))
    out["lemmas_total"] = len(data.get("lemmas_open", LEMMAS))
    return out


_MATH = [
    (re.compile(r"C\^\{1\+delta\}"), r"$C^{1+\\delta}$"),
    (re.compile(r"\|rho\(([^)]*)\)\|"), r"$|\\rho($1)|$"),
    (re.compile(r"\|rho\|"), r"$|\\rho|$"),
    (re.compile(r"\|([a-zA-Z])\^(-?\d+|[a-z])\s*-\s*r\|"), r"$|\1^{\2}-r|$"),
    (re.compile(r"\|(Z|z\^\d) - r\|"), r"$|\1-r|$"),
    (re.compile(r"\b([a-zA-Z])\^(-?\d+|[a-z])\b"), r"$\1^{\2}$"),
    (re.compile(r"\brho\b"), r"$\\rho$"),
    (re.compile(r"\bkappa\b"), r"$\\kappa$"),
    (re.compile(r"\balpha\b"), r"$\\alpha$"),
    (re.compile(r"\bbeta\b"), r"$\\beta$"),
    (re.compile(r"\bdelta\b"), r"$\\delta$"),
    (re.compile(r"<="), r"$\\le$"),
    (re.compile(r"(?<=\s)~(?=\s)"), r"$\\sim$"),
]


def tex_text(text: str) -> str:
    """Plain text of the questions to TeX: the few mathematical fragments become math, the rest is escaped."""
    saved: list[str] = []

    def keep(match: re.Match, template: str) -> str:
        saved.append(match.expand(template))
        return f"\x00{len(saved) - 1}\x00"

    for pattern, template in _MATH:
        text = pattern.sub(lambda m, t=template: keep(m, t), text)
    for a, b in (("\\", r"\textbackslash{}"), ("&", r"\&"), ("%", r"\%"), ("_", r"\_"), ("#", r"\#"),
                 ("{", r"\{"), ("}", r"\}"), ("^", r"\^{}"), ("~", r"\~{}")):
        text = text.replace(a, b)
    return re.sub(r"\x00(\d+)\x00", lambda m: saved[int(m.group(1))], text)


def diagram(data: dict) -> str:
    c = counts(data)
    n = len(data["questions"])
    answered_or_more = n - c["posed"]
    done = {"fill": "green!12", "draw": "green!45!black"}
    active = {"fill": "orange!16", "draw": "orange!70!black"}
    todo = {"fill": "gray!10", "draw": "gray!60"}

    def style(kind: dict) -> str:
        return f"fill={kind['fill']}, draw={kind['draw']}"

    s5 = done if c["lemmas_closed"] == c["lemmas_total"] else todo
    # explicit grid: the steps 1--2 on the top row, the loop of the questions on the middle row
    nodes = [
        ("s0", "1. Necklace form|equivalent to MLC", "proved in Lean, both directions", done, "0,0"),
        ("s1", "2. Connection to|Problems 4.3, 4.4", "eight lemmas; dictionary heuristic", done, "5.4,0"),
        ("s2", "3a. Question posed", f"{c['posed']} questions", active, "5.4,-3"),
        ("s3", "3b. Answered", f"{c['answered']} (literature, numerics, proof)", active, "10.8,-3"),
        ("s4", "3c. Formalized in Lean", f"{c['formalized']} added to the tree", todo, "16.2,-3"),
        ("s5", "3d. Lemma closed", f"{c['lemmas_closed']} of {c['lemmas_total']} lemmas", s5, "16.2,-6"),
        ("s6", "MLC", "proved, by the necklace form", done, "10.8,-6"),
        ("s7", "3e. Closed on a subclass", f"{c['subclass']} closures, {c['lemmas_subclass']} lemmas",
         active if c["subclass"] else todo, "22.6,-3"),
        ("s8", "3f. Conditionally closed", f"{c['conditional']} closures, {c['lemmas_conditional']} lemmas",
         active if c["conditional"] else todo, "22.6,-6"),
    ]
    lines = [r"\begin{tikzpicture}[>=Stealth, font=\footnotesize,",
             r"  state/.style={rounded corners=3pt, thick, align=center, minimum width=35mm, minimum height=12mm, inner sep=3pt},",
             r"  edge/.style={->, thick}, lab/.style={font=\scriptsize\itshape, fill=white, inner sep=1pt}]"]
    for name, title, sub, kind, pos in nodes:
        heading = r"\\".join(rf"\textbf{{{part}}}" for part in title.split("|"))
        lines.append(rf"  \node[state, {style(kind)}] ({name}) at ({pos}) {{{heading}\\[-1pt]{{\scriptsize {sub}}}}};")
    lines += [
        r"  \draw[edge] (s0) -- node[lab, above] {reduction} (s1);",
        r"  \draw[edge] (s1) -- node[lab, right] {pose a question from a gap} (s2);",
        r"  \draw[edge] (s2) -- node[lab, above] {answer} (s3);",
        r"  \draw[edge] (s3) -- node[lab, above] {formalize} (s4);",
        r"  \draw[edge] (s4) -- node[lab, right] {closes a field} (s5);",
        r"  \draw[edge, dashed] (s5) -- node[lab, above] {not needed} (s6);",
        r"  \draw[edge, ultra thick, green!45!black] (s0.south) |- node[lab, below, pos=0.75] {estimates of the size of the copies (Jaswal, Kurik)} (s6.west);",
        r"  \draw[edge, dashed] (s3.north) to[bend right=35] node[lab, above=1pt, pos=0.45] {refuted: restate} (s1.east);",
        r"  \draw[edge, dashed] (s4.south west) to[bend left=22] node[lab, below, pos=0.5] {new questions: generalization, corner case, dual form, new area} (s2.south east);",
        r"  \draw[edge] (s4) -- node[lab, above] {split the class} (s7);",
        r"  \draw[edge] (s7) -- node[lab, right] {from a named claim} (s8);",
        r"  \draw[edge] (s7.south west) -- node[lab, below, sloped] {all subclasses} (s5.north east);",
        r"  \draw[edge, dashed] (s8.south) .. controls (22.6,-8.2) and (5.4,-8.2) .. node[lab, below, pos=0.5] {the claim becomes a question} (s2.south);",
        r"  \draw[edge, dashed] (s7.north) to[bend right=25] node[lab, above, pos=0.5] {tight: the lemma is MLC on its class; restate by class} (s1.north east);",
        r"\end{tikzpicture}",
    ]
    return "\n".join(lines) + "\n"


def questions_table(data: dict) -> str:
    """The questions as records (`\\rec`, defined in the report), grouped by area: the identifier
    and kind, then status and the lemmas they bear on, then the question at full width."""
    out = [r"\begin{records}{The sequential questions of the programme, by area: the identifier and kind, "
           r"the status and the lemmas each bears on, then the question.}{tab:questions}"]
    for area, title in data["areas"].items():
        rows = [q for q in data["questions"] if q["area"] == area]
        if not rows:
            continue
        out.append(rf"  \par\addvspace{{6pt}}\noindent{{\small\bfseries {tex_text(title)}}}\par\nopagebreak")
        for q in rows:
            by = "" if q.get("by", "none") == "none" else f" ({tex_text(q['by'])})"
            lemmas = ", ".join(q.get("bears_on", [])) or "calibration"
            out.append(f"  \\rec{{{q['id']}\\enspace {q['kind']}}}\n    {{status: {q['status']}{by}\\recsep "
                       f"bears on: {tex_text(lemmas)}}}\n    {{{tex_text(q['text'])}}}")
    out += [r"\end{records}"]
    return "\n".join(out) + "\n"


def tex(data: dict) -> str:
    return diagram(data) + "%%TABLE%%\n" + questions_table(data)


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--tex", help="write the diagram and the table of the questions here")
    ap.add_argument("--diagram", help="write only the diagram here")
    ap.add_argument("--table", help="write only the table of the questions here")
    ap.add_argument("--check", action="store_true")
    args = ap.parse_args(argv)
    data = load()
    problems = check(data)
    for problem in problems:
        print("programme_questions: " + problem, file=sys.stderr)
    if args.diagram:
        open(args.diagram, "w", encoding="utf-8").write(diagram(data))
    if args.table:
        open(args.table, "w", encoding="utf-8").write(questions_table(data))
    if args.tex:
        open(args.tex, "w", encoding="utf-8").write(tex(data))
    print(json.dumps(counts(data)), file=sys.stderr)
    return 1 if problems else 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
