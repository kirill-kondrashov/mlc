#!/usr/bin/env python3
"""Checks of the gallery of the objects: every object has a picture, the pictures are well-formed
and their numbers are right (the angles, the domains of the levels, the preimages, the tower of
unbounded type), and the cards are complete."""

from __future__ import annotations

import cmath
import math
import re
import xml.etree.ElementTree as ET
from pathlib import Path

import numpy as np

import gallery as g
import necklace as nk
import typology as ty
from plane import grid
from progress_ledger import ledger_rows
from test_typology import Balance, declared_names

ROOT = Path(__file__).resolve().parents[1]


def context() -> g.Context:
    return g.Context(ROOT, ledger_rows(ROOT))


def test_every_object_has_exactly_one_picture() -> None:
    keys = [picture.key for picture in g.PICTURES]
    assert len(set(keys)) == len(keys)
    assert set(keys) == set(ty.OBJECT), set(ty.OBJECT) ^ set(keys)
    assert [obj.key for obj in ty.OBJECTS] == keys  # the order of the table
    for picture in g.PICTURES:
        assert picture.plane in g.PLANE_LABEL
        assert picture.title and picture.caption


def test_the_lean_names_of_the_pictures_exist() -> None:
    names = declared_names()

    def exists(cite: str) -> bool:
        return any(name == cite or name.endswith("." + cite) for name in names)

    cited = [cite for picture in g.PICTURES for cite in picture.lean]
    assert len(cited) > 25
    for cite in cited:
        assert exists(cite), cite


def test_the_pictures_are_well_formed_svg_with_unique_ids() -> None:
    ctx = context()
    ids: list[str] = []
    for picture in g.PICTURES:
        root = ET.fromstring(picture.draw(ctx))
        assert root.tag.endswith("svg")
        assert root.get("viewBox") and root.get("role") == "img" and root.get("aria-label")
        ids += [e.get("id") for e in root.iter() if e.get("id")]
        # a raster is embedded as an image whose data is a PNG
        for image in root.iter():
            if image.tag.endswith("image"):
                href = image.get("href") or image.get("{http://www.w3.org/1999/xlink}href")
                assert href.startswith("data:image/png;base64,")
    assert len(ids) == len(set(ids)), "the clip ids of the panels must be unique in a page"


def test_the_angle_of_a_point_of_a_tower_is_the_fixed_point_of_the_substitution() -> None:
    from fractions import Fraction

    # q = 2: the Thue-Morse constant
    assert abs(g.fixed_angle(2) - 0.4124540336401075977833613682) < 1e-12
    # the angle lies in the wake: exactly, with the digits as an integer (a float cannot tell the
    # angle of Z_8 from the lower wake angle 1/255, which agree up to 2^-64)
    for q in range(2, 9):
        word = g.fixed_word(q)
        angle = Fraction(int("".join(map(str, word)), 2), 2 ** len(word))
        assert Fraction(1, 2**q - 1) < angle < Fraction(2, 2**q - 1), q
        # the word is a fixed point: the substitution of its prefix is a prefix of it
        image = [b for d in word[:12] for b in ([0] * (q - 1) + [1] if d == 0 else [0] * (q - 2) + [1, 0])]
        assert word[: len(image)] == image, q
    # the digits of q = 2 are the Thue-Morse word (the prefix is proved in TuningWords.lean)
    assert g.fixed_word(2, 8) == [0, 1, 1, 0, 1, 0, 0, 1]
    assert abs(g.fixed_angle(3) - 0.14481414) < 1e-8


def test_the_siegel_parameter_is_the_one_of_the_fragment() -> None:
    mu, c, alpha = g._siegel_data()
    assert abs(abs(mu) - 1) < 1e-15
    assert abs(alpha * alpha + c - alpha) < 1e-15 and abs(2 * alpha - mu) < 1e-15
    x, y = ty.FRAGMENT["siegel"].center
    assert abs(c - complex(x, y)) < 1e-4


def test_the_domains_of_the_levels_lie_inside_their_ranges() -> None:
    # f^(2^k) : U_k -> V_k is quadratic-like: the component U_k of the preimage of the disk V_k
    # that contains 0 lies inside V_k (so the disks and windows of the picture are those of a level)
    c = g.FEIGENBAUM
    for k in (1, 2):
        rho = 2.25 / g.FEIGENBAUM_ALPHA**k
        Z = grid(0j, 1.22 * rho, 220)
        U = g._domain(Z, c, 2**k, rho)
        assert U[110, 110] and U.sum() > 500
        assert np.abs(Z[U]).max() < 0.97 * rho
        # the critical value of f^(2^k) lies in V_k
        z = 0j
        for _ in range(2**k):
            z = z * z + c
        assert abs(z) < rho


def test_the_pullback_gives_two_to_the_p_preimages() -> None:
    c, w0, r_out, r_in = -1.0, 0.9 + 0.45j, 0.45, 0.2
    levels = g.pullback_levels(c, w0, r_out, r_in, 3)
    for p, level in enumerate(levels):
        assert len(level) == 2**p
        centres = [centre for centre, _, _ in level]
        assert all(abs(a - b) > 1e-6 for i, a in enumerate(centres) for b in centres[i + 1:])
        for centre, outer, inner in level:
            for curve, radius in ((outer, r_out), (inner, r_in)):
                for z in curve:
                    w = z
                    for _ in range(p):
                        w = w * w + c
                    assert abs(abs(w - w0) - radius) < 1e-9
            # the preimage of the ring is a ring: the inner curve lies inside the outer one
            assert max(abs(z - centre) for z in inner) < min(abs(z - centre) for z in outer)
    # the ring avoids the post-critical set {-1, 0} of the basilica, so each branch is univalent
    assert min(abs(w0 - v) for v in (-1, 0)) > r_out


def test_the_tower_of_unbounded_type_has_exact_periods_and_shrinks_fast() -> None:
    tower = g.unbounded_tower(5)
    assert len(tower) == 6
    for k, c in enumerate(tower):
        assert nk.exact_period(c, math.factorial(k + 1)), k
    steps = [abs(tower[k + 1] - tower[k]) for k in range(len(tower) - 1)]
    ratios = [steps[k + 1] / steps[k] for k in range(len(steps) - 1)]
    assert all(r < 0.3 for r in ratios), ratios
    assert ratios == sorted(ratios, reverse=True)  # the shrinking accelerates: no bounded type


def test_the_clusters_of_the_critical_orbit() -> None:
    for c, period, p in ((nk.tower(2).centres[2], 4, 2), (nk.tower(3).centres[2], 9, 3)):
        groups = g._critical_clusters(c, period, p)
        assert len(groups) == p
        # the rings of the picture (outer radius 1.6 times the inner one) are disjoint
        radii = [1.5 * spread + 0.07 for _, spread in groups]
        for i in range(p):
            for j in range(i + 1, p):
                assert abs(groups[i][0] - groups[j][0]) > 1.6 * (radii[i] + radii[j])


def test_the_chart_has_the_dilatation_of_the_caption() -> None:
    a = 0.2
    worst = 0.0
    for r in (0.35, 0.67, 1.0):
        for k in range(24):
            w = r * cmath.exp(2j * math.pi * k / 24)
            x, y = w.real, w.imag
            jac = np.array([[1 + 2 * a * x, -2 * a * y], [-2 * a * y, 1 - 2 * a * x]])
            s = np.linalg.svd(jac, compute_uv=False)
            worst = max(worst, s[0] / s[1])
    assert abs(worst - 1.4 / 0.6) < 1e-9


def test_the_cantor_set_of_the_hull_picture_has_gaps() -> None:
    parts = g._cantor(4, -1.5, 1.2)
    assert len(parts) == 16 and parts[0][0] == -1.5 and abs(parts[-1][1] - 1.2) < 1e-12
    assert all(parts[i][1] < parts[i + 1][0] for i in range(len(parts) - 1))


def test_the_cards_are_well_formed_and_grouped() -> None:
    ctx = context()
    facts = ty.object_facts(ROOT, ctx.rows, None)
    html = g.gallery_html(ctx, facts)
    balance = Balance()
    balance.feed(html)
    assert not balance.problems and not balance.stack, (balance.problems, balance.stack)
    assert html.count("<figure") == len(ty.OBJECTS)
    for obj in ty.OBJECTS:
        assert f'id="gal-{obj.key}"' in html
    # the pictures sit in the cards, grouped by the plane in folds; the matrix of the objects has no
    # links to pictures that it would not show
    table = ty.objects_html(ROOT, ctx.rows, [], None)
    assert "href=" not in table and "picture ↓" not in table
    for plane in g.PLANE_LABEL:
        assert f'id="sub-gal-{plane}"' in html
    # every card says how large its object is
    assert html.count("gal-facts") == len(ty.OBJECTS)
    # the captions are typeset (the math became MathML) and the planes are named
    assert "<math" in html and "$" not in re.sub(r"<[^>]*>", "", html)
    for label in g.PLANE_LABEL.values():
        assert label in html


def test_the_labels_inside_the_pictures_are_typeset() -> None:
    from plane import math_tspans

    # a script becomes a smaller shifted run, and the next run shifts back
    out = math_tspans("$z_q^j$ of", 14)
    assert out.count("<tspan") == 4 and 'dy="3.08"' in out and 'dy="-8.40"' in out
    assert 'dy="5.32"' in out and 'font-style="italic"' in out
    # nested scripts shrink further, and commands name symbols
    assert "font-size=\"7.26\"" in math_tspans("$f^{2^k}$", 14)
    assert "≤" in math_tspans(r"$q\le 14$", 14) and "ρ" in math_tspans(r"$\rho$", 14)
    for bad in ("$unclosed", r"$\nosuchcommand$"):
        try:
            math_tspans(bad, 14)
        except ValueError:
            continue
        raise AssertionError(bad)
    # no label of any picture is left as plain text with a script or a command in it
    ctx = context()
    for picture in g.PICTURES:
        root = ET.fromstring(picture.draw(ctx))
        for text in root.iter():
            if text.tag.endswith("text"):
                content = "".join(text.itertext())
                assert not re.search(r"[\\^$]|_[A-Za-z0-9{]", content), (picture.key, content)


if __name__ == "__main__":
    for name, function in sorted(globals().items()):
        if name.startswith("test_"):
            function()
            print(f"ok {name}")
