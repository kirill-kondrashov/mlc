#!/usr/bin/env python3
"""Tests of the programme questions (scripts/programme_questions.py)."""
from __future__ import annotations

import copy

import programme_questions as pq


def test_questions_are_consistent() -> None:
    data = pq.load()
    assert pq.check(data) == []
    c = pq.counts(data)
    assert sum(c[s] for s in pq.STATUSES) == len(data["questions"])
    assert c["lemmas_total"] == 8


def test_check_detects_problems() -> None:
    data = pq.load()
    bad = copy.deepcopy(data)
    bad["questions"][0]["children"].append("Q99")
    assert any("unknown child" in p for p in pq.check(bad))
    bad = copy.deepcopy(data)
    bad["questions"][0]["status"] = "formalized"
    bad["questions"][0]["lean"] = []
    assert any("needs a Lean" in p for p in pq.check(bad))
    bad = copy.deepcopy(data)
    bad["questions"][5]["bears_on"] = ["X"]
    assert any("unknown lemma" in p for p in pq.check(bad))


def test_closing_a_lemma_is_counted() -> None:
    data = pq.load()
    before = pq.counts(data)["lemmas_closed"]
    assert before == 2  # T and VT follow from MLC (Q43)
    data["questions"][5]["status"] = "closed"
    data["questions"][5]["bears_on"] = ["G"]
    data["questions"][5]["lean"] = ["Mlc/Dudko.lean"]
    data["questions"][5]["by"] = "proof"
    assert pq.counts(data)["lemmas_closed"] == before + 1


def test_tex_text_keeps_math_and_escapes() -> None:
    assert pq.tex_text("|rho| = kappa q^-2 & x_1") == r"$|\rho|$ = $\kappa$ $q^{-2}$ \& x\_1"
    assert "\\begin{tikzpicture}" in pq.diagram(pq.load())

def test_conditional_and_subclass_closures_name_their_data() -> None:
    data = copy.deepcopy(pq.load())
    q = next(x for x in data["questions"] if x["status"] == "conditional")
    q.pop("condition")
    assert any("condition" in p for p in pq.check(data))
    data = copy.deepcopy(pq.load())
    q = next(x for x in data["questions"] if x["status"] == "subclass")
    q.pop("subclass")
    assert any("subclass" in p for p in pq.check(data))


if __name__ == "__main__":
    test_questions_are_consistent()
    test_check_detects_problems()
    test_closing_a_lemma_is_counted()
    test_tex_text_keeps_math_and_escapes()
    test_conditional_and_subclass_closures_name_their_data()
    print("test_programme_questions: ok")
