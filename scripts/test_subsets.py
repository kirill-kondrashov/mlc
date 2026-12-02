#!/usr/bin/env python3
"""Checks of the subsets of M that the formalization introduces: the hierarchy is a tree, every Lean
name exists, every picture is well-formed, and the cards and the TeX table are complete."""

from __future__ import annotations

import re
import xml.etree.ElementTree as ET
from pathlib import Path

import subsets as ss
from gallery import Context
from progress_ledger import ledger_rows
from test_typology import Balance, declared_names

ROOT = Path(__file__).resolve().parents[1]


def test_the_hierarchy_is_a_tree_with_the_set_M_at_the_root() -> None:
    keys = [s.key for s in ss.SUBSETS]
    assert len(set(keys)) == len(keys) and len(keys) >= 14
    roots = [s for s in ss.SUBSETS if s.parent is None]
    assert [s.key for s in roots] == ["m"]
    for s in ss.SUBSETS:
        assert s.status in ss.STATUS_LABEL
        assert s.parent is None or s.parent in ss.SUBSET
        seen, key = set(), s.key
        while key is not None:  # every chain of parents ends at the root, with no cycle
            assert key not in seen, s.key
            seen.add(key)
            key = ss.SUBSET[key].parent
        assert seen & {"m"}
    # every set is shown in exactly one group of the card, and the groups follow the hierarchy
    shown = [k for _, _, group in ss.GROUPS for k in group]
    assert sorted(shown) == sorted(keys)
    order = {k: i for i, k in enumerate(shown)}
    for s in ss.SUBSETS:
        if s.parent is not None:
            assert order[s.parent] < order[s.key], (s.parent, s.key)


def test_every_lean_name_of_a_subset_exists() -> None:
    names = declared_names()

    def exists(cite: str) -> bool:
        return any(name == cite or name.endswith("." + cite) for name in names)

    cited = [cite for s in ss.SUBSETS for cite in s.lean]
    assert len(cited) >= 25
    for cite in cited:
        assert exists(cite), cite


def test_the_pictures_are_well_formed_and_typeset() -> None:
    ctx = Context(ROOT, ledger_rows(ROOT))
    ids: list[str] = []
    for s in ss.SUBSETS:
        root = ET.fromstring(s.draw(ctx))
        assert root.get("viewBox") and root.get("role") == "img" and root.get("aria-label"), s.key
        ids += [e.get("id") for e in root.iter() if e.get("id")]
        for text in root.iter():
            if text.tag.endswith("text"):
                assert not re.search(r"[\\^$]|_[A-Za-z0-9{]", "".join(text.itertext())), s.key
    assert len(ids) == len(set(ids)), "the clip ids of the panels must be unique in a page"


def test_the_card_and_the_table_are_complete() -> None:
    html = ss.subsets_html(ROOT, ledger_rows(ROOT))
    balance = Balance()
    balance.feed(html)
    assert not balance.problems and not balance.stack, (balance.problems, balance.stack)
    assert html.count("<figure") == len(ss.SUBSETS)
    for s in ss.SUBSETS:
        assert f'id="sub-ss-{s.key}"' in html and f'href="#sub-ss-{s.key}"' in html
    assert "$" not in re.sub(r"<[^>]*>", "", html)  # the math became MathML
    tex = ss.subsets_tex()
    assert tex.startswith("% Generated") and tex.rstrip().endswith(r"\end{xltabular}")
    assert tex.count(r"\\") == len(ss.SUBSETS) + 3  # the rows, the caption and the two copies of the header
    plain = tex.replace(r"\allowbreak{}", "")
    for s in ss.SUBSETS:
        for name in s.lean:
            assert name.replace("_", r"\_") in plain, name


def test_the_texts_are_worded_affirmatively() -> None:
    for s in ss.SUBSETS:
        for text in (s.definition, s.role, s.caption):
            assert not re.search(r"(^|[.;:] )[Nn]ot an? ", text), s.key


if __name__ == "__main__":
    for name, function in sorted(globals().items()):
        if name.startswith("test_"):
            function()
            print(f"ok {name}")
