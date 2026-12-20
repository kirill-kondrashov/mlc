#!/usr/bin/env python3
"""Tests of the bibliography generator (scripts/bibliography.py)."""
from __future__ import annotations

import copy

import bibliography


def test_sources_are_consistent() -> None:
    data = bibliography.load()
    assert bibliography.check(data) == []
    counts = bibliography.counts(data)
    assert counts["entries"] >= counts["inventory"]  # the former refs inventory is covered


def test_check_detects_problems() -> None:
    data = bibliography.load()
    broken = copy.deepcopy(data)
    broken["entries"] = [e for e in broken["entries"] if e["key"] != "efimov-devissage"]
    assert any("efimov-devissage" in p for p in bibliography.check(broken))
    repeated = copy.deepcopy(data)
    repeated["entries"].append(dict(repeated["entries"][0]))
    assert any("repeated key" in p for p in bibliography.check(repeated))


def test_tex_lists_every_entry() -> None:
    data = bibliography.load()
    text = bibliography.tex(data)
    for entry in data["entries"]:
        assert entry["title"] in text, entry["key"]
    assert text.count("\\begin{itemize}") == text.count("\\end{itemize}")


if __name__ == "__main__":
    test_sources_are_consistent()
    test_check_detects_problems()
    test_tex_lists_every_entry()
    print("test_bibliography: ok")
