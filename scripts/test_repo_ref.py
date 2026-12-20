#!/usr/bin/env python3
"""Tests of the reference of the report links (scripts/repo_ref.py)."""
from __future__ import annotations

import os
import tempfile

import repo_ref

SHA = "0123456789abcdef0123456789abcdef01234567"


def test_render_and_read() -> None:
    with tempfile.TemporaryDirectory() as tmp:
        path = os.path.join(tmp, "ref.tex")
        for ref, branch in ((SHA, "necklace_heuristics_4_3_4_4"), ("main", "main")):
            text = repo_ref.render(ref, branch)
            open(path, "w", encoding="utf-8").write(text)
            assert repo_ref.read_ref(path) == ref
            assert f"blob/{ref}}}" in text
        assert repo_ref.read_ref(os.path.join(tmp, "missing.tex")) is None


def test_check() -> None:
    present = lambda sha: True
    absent = lambda sha: False
    assert repo_ref.check("main", "main", present) == []
    assert repo_ref.check(SHA, "feature", present) == []
    assert repo_ref.check("main", "feature", present) == []
    assert len(repo_ref.check(SHA, "main", present)) == 1  # a commit reference is refused on main
    assert len(repo_ref.check(SHA, "feature", absent)) == 1
    assert len(repo_ref.check(None, "feature", present)) == 1


if __name__ == "__main__":
    test_render_and_read()
    test_check()
    print("test_repo_ref: ok")
