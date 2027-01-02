#!/usr/bin/env python3
"""Checks of the necklace statement: the numerics of the towers and of the components, the
figures, the claims and the TeX of the appendix."""

from __future__ import annotations

import cmath
import math
import re
import xml.etree.ElementTree as ET
from pathlib import Path

import necklace as nk
import typology as ty
from test_typology import Balance, declared_names

ROOT = Path(__file__).resolve().parents[1]


def test_the_feigenbaum_tower_reaches_the_known_constants() -> None:
    t = nk.tower(2)
    assert abs(t.centres[1] - (-1)) < 1e-9
    assert abs(t.centres[2] - (-1.3107026413)) < 1e-9
    assert abs(t.centres[3] - (-1.3815474)) < 1e-6
    # the Feigenbaum point, from the extrapolation of the last three centres
    assert abs(t.limit - (-1.4011551890920506)) < 1e-7
    # the ratio of successive differences is 1/delta, delta = 4.669201609...
    assert abs(abs(t.ratio) - 1 / 4.669201609102990) < 2e-3


def test_every_center_of_a_tower_has_its_exact_period() -> None:
    for q in nk.LEVELS:
        for j, c in enumerate(nk.tower(q).centres):
            assert nk.exact_period(c, q**j), (q, j)


def test_the_rabbit_is_a_root_of_its_polynomial() -> None:
    c = nk.tower(3).centres[1]
    assert abs(c**3 + 2 * c**2 + c + 1) < 1e-12
    assert c.imag > 0.7


def test_the_towers_converge_geometrically() -> None:
    for q in (2, 3, 4):
        t = nk.tower(q)
        d = [t.centres[k + 1] - t.centres[k] for k in range(len(t.centres) - 1)]
        ratios = [d[k + 1] / d[k] for k in range(len(d) - 1)]
        assert abs(ratios[-1] - ratios[-2]) < 0.02 * abs(ratios[-1]) + 1e-3, q
        assert abs(t.ratio - ratios[-1]) < 1e-9
        # the limit is closer to the last center than the last center to the one before
        assert abs(t.limit - t.centres[-1]) < abs(t.centres[-1] - t.centres[-2])


def test_a_limit_lies_on_the_boundary_of_the_set() -> None:
    # a window around Z_q holds parameters whose critical orbit escapes and parameters whose
    # orbit stays bounded
    def escapes(c: complex) -> bool:
        z = 0j
        for _ in range(3000):
            z = z * z + c
            if abs(z) > 2:
                return True
        return False

    for q, radius in ((3, 2e-3), (4, 1e-3)):
        z = nk.tower(q).limit
        points = [
            z + radius * complex(a, b) / 4
            for a in range(-4, 5)
            for b in range(-4, 5)
        ]
        flags = [escapes(c) for c in points]
        assert any(flags) and not all(flags), q


def test_the_polygon_is_symmetric_and_ordered_by_the_wakes() -> None:
    poly = nk.polygon()
    for v in poly:
        assert min(abs(v.conjugate() - w) for w in poly) < 1e-9
    qs = sorted(nk.LEVELS)
    # the vertices after the cusp are Z_8, ..., Z_2: the wake angles increase
    assert poly[0] == nk.CUSP
    assert [abs(v - nk.tower(q).limit) < 1e-12 for v, q in zip(poly[1:], reversed(qs))] == [True] * len(qs)
    wakes = [nk.wake_angles(q)[0] for q in reversed(qs)]
    assert wakes == sorted(wakes)
    for q in qs:
        low, high = nk.wake_angles(q)
        assert math.isclose(low * (2**q - 1), 1) and math.isclose(high * (2**q - 1), 2)


def test_the_centers_of_the_components_follow_the_census() -> None:
    rows = ty.census(8)
    for row in rows:
        n = row["period"]
        assert len(nk.component_centres(n)) == row["total"], n
    # every center is a root of the Gleason polynomial of its exact period
    for n in range(1, 7):
        for c in nk.component_centres(n):
            assert nk.exact_period(c, n)


def test_the_boundary_curves_of_the_components() -> None:
    # period 1: the cardioid, c = mu/2 - mu^2/4 with |mu| = 1; period 2: the circle |c + 1| = 1/4
    for c in nk.boundary_curve(0j, 1):
        s = cmath.sqrt(1 - 4 * c)
        assert min(abs(abs(1 - s) - 1), abs(abs(1 + s) - 1)) < 1e-9
    for c in nk.boundary_curve(-1 + 0j, 2):
        assert abs(abs(c + 1) - 0.25) < 1e-9
    for n in (3, 4, 5):
        for c0 in nk.component_centres(n):
            curve = nk.boundary_curve(c0, n, 48)
            assert abs(curve[0] - curve[-1]) < 1e-12
            # the curve goes once around the center
            turn = sum(
                cmath.phase((curve[k + 1] - c0) / (curve[k] - c0)) for k in range(len(curve) - 1)
            )
            assert abs(abs(turn) - 2 * math.pi) < 1e-6, (n, c0)
            # and its points are parameters of M: the critical orbit does not escape
            for c in curve[::6]:
                z = 0j
                for _ in range(3000):
                    z = z * z + c
                assert abs(z) < 2.5


def test_the_figures_are_well_formed() -> None:
    global_svg = nk.global_svg(200)
    zoom_svg = nk.zoom_svg(120)
    for text, images in ((global_svg, 1), (zoom_svg, 2)):
        root = ET.fromstring(text)
        assert len([e for e in root.iter() if e.tag.endswith("image")]) == images
    # the compact form has no notes
    assert "dots: centers" in global_svg and "dots: centers" not in nk.global_svg(200, compact=True)


def test_every_claim_cites_existing_lean_names_and_has_a_known_status() -> None:
    names = declared_names()

    def exists(cite: str) -> bool:
        return any(name == cite or name.endswith("." + cite) for name in names)

    assert len(nk.CLAIMS) == 7
    assert [claim.label for claim in nk.CLAIMS] == ["(N0)", "(N1)", "(N2)", "(N3)", "(N4)", "(N5)", "(N6)"]
    for claim in nk.CLAIMS:
        assert claim.status in nk.STATUS_LABEL
        for cite in claim.lean:
            assert exists(cite), cite
    # the honest statuses: the claims that mix a Lean part with a literature or derived part say
    # so, and the figure is derived from published results
    assert {claim.status for claim in nk.CLAIMS} >= {"mixed", "derived"}
    assert not exists("exists_unique_limit_of_nothing")


def test_the_card_and_the_tex_of_the_appendix() -> None:
    card = nk.necklace_card_html()
    balance = Balance()
    balance.feed(card)
    assert not balance.problems and not balance.stack, (balance.problems, balance.stack)
    assert card.count('class="nk-claim"') == len(nk.CLAIMS)
    assert card.count("<tr>") == len(nk.LEVELS) + 1
    assert 'id="sec-necklace"' in card and "draft" not in card.lower()
    claims, towers = nk.necklace_tex()
    for claim in nk.CLAIMS:
        for name in claim.lean:
            assert name.replace("_", r"\_") in claims, name
    assert claims.count(r"\item") == len(nk.CLAIMS)
    assert claims.startswith("% Generated") and claims.rstrip().endswith(r"\end{itemize}")
    assert towers.count(r"\begin{tabularx}") == 1 and towers.rstrip().endswith(r"\end{tabularx}")
    assert towers.count(r"\\") == len(nk.LEVELS) + 1
    # the report takes the two files, the figures and the table through the generated names
    tex = (ROOT / "docs" / "report" / "progress.tex").read_text(encoding="utf-8")
    for needle in ("report/generated/necklace_claims", "report/generated/necklace_towers",
                   "report/generated/necklace_global", "report/generated/necklace_zoom"):
        assert needle in tex, needle


def test_the_statement_is_worded_affirmatively_and_math_is_typeset() -> None:
    # no sentence starts with the negation of an article, and no text is left as a draft
    for claim in nk.CLAIMS:
        for text in (claim.statement, claim.proof):
            assert not re.search(r"(^|[.;:] )[Nn]ot an? ", text), claim.label
            assert "false as stated" not in text.lower() and "draft" not in text.lower()
    # the labels of the figures are typeset: scripts are tspans, not plain `z_q^j`
    svg = nk.global_svg(200)
    assert "z_q^j" not in svg and "<tspan" in svg


if __name__ == "__main__":
    for name, function in sorted(globals().items()):
        if name.startswith("test_"):
            function()
            print(f"ok {name}")
