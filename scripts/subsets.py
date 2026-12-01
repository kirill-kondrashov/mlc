"""The subsets of the parameter plane that the formalization introduces, beyond the characteristic
fragments.

`typology.FRAGMENTS` lists named regions of `M` (the cardioid, the rabbit, the Seahorse Valley, ...).
The sets here are those that Lean statements are about: `M` and its envelope, the interior and the
cores of the windows, the boundary (`Unresolved`), the layers of the grid, the skeleton and the wild
part, the classes of the dictionary, the eligible set and its residual, the little copies, the
chains and their kernels, the necklace points, the Molecule and the pieces of a nest. They form a
hierarchy (`SUBSETS`: every set has a parent), each has a picture in the parameter plane, and each
names the Lean declarations that define it or that state a property of it; `scripts/test_subsets.py`
checks that the names exist and that the hierarchy is a tree. The pictures are numerical renderings
with overlays that are computed (the components, their centers and roots, the towers) or drawn
schematically, as the caption says; no Lean statement uses them.
"""

from __future__ import annotations

import cmath
import math
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Callable

from plane import c_panel, note, svg_open

SIZE = 220  # the side of a thumbnail, in the pixels of the figure
FEIGENBAUM = -1.4011551890920506

STATUS_LABEL = {
    "exact": "defined in Lean",
    "family": "a family given as an argument",
    "dictionary": "assigned by the dictionary",
    "stage": "a finite stage",
}


@dataclass(frozen=True)
class Subset:
    key: str
    name: str  # rich text
    parent: str | None  # the key of the set that contains it in the hierarchy
    status: str  # a key of STATUS_LABEL
    definition: str  # rich text: what the set is
    role: str  # rich text: what the formalization does with it
    lean: tuple[str, ...]  # declarations that define it or state a property of it
    draw: Callable[["Context"], str]
    caption: str  # rich text: what the picture shows


# ---------------------------------------------------------------------------------------------
# The pictures.
# ---------------------------------------------------------------------------------------------


def _open(label: str) -> list[str]:
    return [svg_open(SIZE, SIZE, label)]


def _close(out: list[str]) -> str:
    out.append("</svg>")
    return "".join(out)


def _colors() -> tuple[str, ...]:
    from gallery import PERIOD_COLORS

    return PERIOD_COLORS


@lru_cache(maxsize=None)
def _curve(c0: complex, period: int) -> tuple[complex, ...]:
    """The boundary of the hyperbolic component of center `c0` and period `period`."""
    from necklace import boundary_curve

    return tuple(boundary_curve(c0, period, 48))


@lru_cache(maxsize=None)
def _root(c0: complex, period: int) -> complex:
    """The root of the component: the boundary point where the multiplier of the cycle is 1."""
    from necklace import bifurcation_point

    return bifurcation_point(c0, period, 0, 1)


def _legend(out: list[str], periods: range) -> None:
    colors = _colors()
    for i, period in enumerate(periods):
        x = 10 + 24 * i
        out.append(f'<rect x="{x}" y="{SIZE - 22}" width="10" height="3" fill="{colors[period - 1]}"/>')
        out.append(note(x + 13, SIZE - 16, str(period), 10))


def _t_m(ctx) -> str:
    panel = c_panel(complex(-0.5, 0), 2.3, SIZE, 300)
    out = _open("The Mandelbrot set inside the closed disk of radius 2")
    out.append(panel.image())
    out.append(panel.clipped(panel.circle(0j, 2.0, "#ffd166", 1.6, "6 4")))
    out.append(note(8, 20, r"$M\subset\overline B(0,2)$", 13))
    out.append(note(8, SIZE - 8, r"area of the disk: $4\pi$", 12))
    return _close(out)


def _t_interior(ctx) -> str:
    from necklace import component_centres

    colors = _colors()
    panel = c_panel(complex(-0.7, 0), 1.45, SIZE, 300)
    out = _open("The hyperbolic components of period at most 6, colored by the period")
    out.append(panel.image())
    body = []
    for period in range(1, 7):
        for c0 in component_centres(period):
            body.append(panel.region([list(_curve(c0, period))], colors[period - 1], 0.7,
                                     colors[period - 1], 0.8))
    out.append(panel.clipped("".join(body)))
    out.append(note(8, 20, r"cores $H_W$, period $\le 6$", 13))
    _legend(out, range(1, 7))
    return _close(out)


def _t_boundary(ctx) -> str:
    panel = c_panel(complex(-0.7453, 0.1127), 0.012, SIZE, 1500)
    out = _open("A window of the Seahorse Valley: the boundary of the set has structure at every scale")
    out.append(panel.image())
    out.append(note(8, 20, r"$\partial M$ at the scale $0.012$", 13))
    out.append(note(8, SIZE - 8, "glow: boundary; dark: interior", 11))
    return _close(out)


def _t_layers(ctx) -> str:
    from gallery import grid_crop

    out = [svg_open(SIZE, SIZE, "The cusp of the cardioid in the map of the certified regions: the "
                    "unresolved cells that cover the boundary are brown", xlink=True)]
    out.append(grid_crop(ctx, (0.12, 0.40, -0.14, 0.14), 0.0, SIZE))
    out.append(note(8, 20, "the cusp of the cardioid", 13))
    out.append(note(8, SIZE - 8, "colors: certified; brown: unresolved cells", 11))
    return _close(out)


def _t_skeleton(ctx) -> str:
    from necklace import component_centres

    colors = _colors()
    panel = c_panel(complex(-0.7, 0), 1.45, SIZE, 300)
    out = _open("The boundaries of the hyperbolic components of period at most 8")
    out.append(panel.image())
    body = []
    for period in range(1, 9):
        for c0 in component_centres(period):
            body.append(panel.line(list(_curve(c0, period)), colors[period - 1], 1.7, opacity=0.95))
    out.append(panel.clipped("".join(body)))
    out.append(note(8, 20, r"loops, period $\le 8$", 13))
    _legend(out, range(1, 9))
    return _close(out)


def _t_wild(ctx) -> str:
    from necklace import component_centres

    colors = _colors()
    center, half = complex(FEIGENBAUM, 0.0), 0.06
    panel = c_panel(center, half, SIZE, 1500)
    out = _open("The Feigenbaum point is on none of the loops of period at most 8")
    out.append(panel.image())
    body = []
    for period in range(1, 9):
        for c0 in component_centres(period):
            if abs(c0 - center) < 1.6 * half:
                body.append(panel.line(list(_curve(c0, period)), colors[period - 1], 1.4,
                                       opacity=0.95))
    body.append(panel.star(center, "#ffffff", 5))
    out.append(panel.clipped("".join(body)))
    out.append(panel.label(center, "$F$", dx=8, dy=-8, size=14))
    out.append(note(8, 20, "wild relative to the loops", 13))
    out.append(note(8, SIZE - 8, r"loops: period $\le 8$; $F$: Feigenbaum", 11))
    return _close(out)


def _t_noindiff(ctx) -> str:
    center, half = complex(0, 1), 0.035
    panel = c_panel(center, half, SIZE, 1500)
    out = _open("A window around the Misiurewicz parameter i: no cycle is indifferent there")
    out.append(panel.image())
    out.append(panel.clipped(panel.star(center, "#ffffff", 5)))
    out.append(panel.label(center, "$i$", dx=8, dy=-8, size=14))
    out.append(note(8, 20, "a Misiurewicz parameter", 13))
    out.append(note(8, SIZE - 8, "no component of period $\\le 8$ here", 11))
    return _close(out)


def _t_parabolic(ctx) -> str:
    from necklace import component_centres

    colors = _colors()
    panel = c_panel(complex(-0.7, 0), 1.45, SIZE, 300)
    out = _open("The roots of the hyperbolic components of period at most 8")
    out.append(panel.image())
    body = []
    for period in range(1, 9):
        for c0 in component_centres(period):
            body.append(panel.line(list(_curve(c0, period)), colors[period - 1], 0.8, opacity=0.5))
    for period in range(1, 9):
        body.append(panel.points([_root(c0, period) for c0 in component_centres(period)],
                                 "#ffffff", 1.8, 0.95))
    out.append(panel.clipped("".join(body)))
    out.append(note(8, 20, r"roots, period $\le 8$", 13))
    out.append(note(8, SIZE - 8, "multiplier 1: parabolic parameters", 11))
    return _close(out)


def _t_classes(ctx) -> str:
    from gallery import CLASS_COLORS, _siegel_data, unbounded_tower
    from necklace import tower

    _, siegel, _ = _siegel_data()
    z_u = unbounded_tower()[-1]
    examples = (
        ("$i$", complex(0, 1), "finite"),
        ("$S$", siegel, "neutral"),
        ("$F$", complex(FEIGENBAUM, 0), "bounded"),
        ("$Z_3$", tower(3).limit, "bounded"),
        ("$U$", z_u, "unbounded"),
    )
    panel = c_panel(complex(-0.75, 0), 1.4, SIZE, 400)
    out = _open("One parameter of each of four classes of the dictionary")
    out.append(panel.image())
    body = []
    for name, c, cls in examples:
        body.append(panel.star(c, CLASS_COLORS[cls], 6))
        body.append(panel.label(c, name, dx=8, dy=-6, size=13, color=CLASS_COLORS[cls]))
    out.append(panel.clipped("".join(body)))
    out.append(note(8, 20, "examples of classes", 13))
    return _close(out)


def _t_eligible(ctx) -> str:
    panel = c_panel(complex(-0.5, 0), 2.3, SIZE, 300)
    out = _open("The residual lies in the closed disk of radius 2 minus the disk of radius 1/4")
    out.append(panel.image())
    body = [
        panel.ring(0j, 0.25, 2.0, "#ffd166", 0.13, "#ffd166", 1.2),
        panel.circle(0j, 0.25, "#7ee787", 1.5, "", 0.95, "#7ee787", 0.25),
    ]
    out.append(panel.clipped("".join(body)))
    out.append(note(8, 20, r"$\overline B(0,2)\setminus B(0,1/4)$", 13))
    out.append(note(8, SIZE - 8, "amber: where the residual can lie", 11))
    return _close(out)


def _t_copies(ctx) -> str:
    from necklace import satellite_centre

    c0 = satellite_centre(0j, 1, 3, 1)  # the center of the rabbit component
    assert c0 is not None
    root = _root(c0, 3)
    center, half = complex(-0.12, 0.76), 0.17
    panel = c_panel(center, half, SIZE, 1000)
    inset = c_panel(complex(-0.7, 0), 1.45, 56, 200, x0=SIZE - 62, y0=6)
    out = _open("The little copy of M at the rabbit: its core is the image of the main cardioid")
    out.append(panel.image())
    out.append(inset.image())
    body = [
        panel.line(list(_curve(c0, 3)), "#ffd166", 1.8, opacity=0.95),
        panel.points([c0], "#ffd166", 3.2),
        panel.star(root, "#ffffff", 5),
    ]
    out.append(panel.clipped("".join(body)))
    out.append(panel.label(c0, "$c_W$", dx=7, dy=16, size=13, color="#ffd166"))
    out.append(panel.label(root, "root", dx=8, dy=-6, size=12))
    out.append(note(8, 20, r"$M_W=\tau_W(M)$", 13))
    out.append(note(SIZE - 62, 76, r"$M$", 12))
    out.append(note(8, SIZE - 8, r"core $H_W$: the image of the cardioid", 11))
    return _close(out)


def _t_chains(ctx) -> str:
    from necklace import tower

    t = tower(2)
    z = t.limit
    half = 0.1
    panel = c_panel(z, half, SIZE, 1500)
    out = _open("A chain of copies shrinking to the Feigenbaum point")
    out.append(panel.image())
    body = []
    centres = [c for j, c in enumerate(t.centres) if j >= 2]
    for c in centres[:4]:
        body.append(panel.circle(z, abs(c - z), "#ffd166", 1.1, "4 3", 0.8))
    body.append(panel.line(centres[:5] + [z], "#ffd166", 1.0, "", 0.8))
    body.append(panel.points(centres[:5], "#ffd166", 3.0))
    body.append(panel.star(z, "#ffffff", 5))
    out.append(panel.clipped("".join(body)))
    out.append(note(8, 20, r"$M_{w^j}\ni z_w^j\to Z_w$", 13))
    out.append(note(8, SIZE - 8, "circles: schematic sizes of the copies", 11))
    return _close(out)


def _t_necklace(ctx) -> str:
    from necklace import global_svg

    return global_svg(SIZE, compact=True)


def _t_molecule(ctx) -> str:
    from necklace import satellite_centre

    panel = c_panel(complex(-0.5, 0), 1.5, SIZE, 300)
    out = _open("The main cardioid and the cores of its satellite components of period at most 6")
    out.append(panel.image())
    body = [panel.region([list(_curve(0j, 1))], "#7ee787", 0.5, "#7ee787", 1.2)]
    roots = []
    for q in range(2, 7):
        for p in range(1, q):
            if math.gcd(p, q) != 1:
                continue
            c0 = satellite_centre(0j, 1, q, p)
            if c0 is None:
                continue
            body.append(panel.region([list(_curve(c0, q))], "#ffd166", 0.6, "#ffd166", 1.0))
            roots.append(_root(c0, q))
    body.append(panel.points(roots, "#ffffff", 2.0))
    out.append(panel.clipped("".join(body)))
    out.append(note(8, 20, "the main Molecule", 13))
    out.append(note(8, SIZE - 8, r"cores of the satellite copies $M_{p/q}$, $q\le 6$", 11))
    return _close(out)


def _t_pieces(ctx) -> str:
    multiplier = 4 * (1 + 1j)
    rho = 1 / abs(multiplier)
    center, half = complex(0, 1), 0.03
    panel = c_panel(center, half, SIZE, 1500)
    out = _open("Two rings of equal modulus around the Misiurewicz parameter i")
    out.append(panel.image())
    colors = ("#ffd166", "#ff7b72")
    body = []
    for k in range(2):
        r_out = 0.92 * half * rho**k
        body.append(panel.ring(center, r_out * rho, r_out, colors[k], 0.22, colors[k], 1.3))
    body.append(panel.star(center, "#ffffff", 4))
    out.append(panel.clipped("".join(body)))
    out.append(note(8, 20, r"annuli $A_j=D_j\setminus\overline D_{j+1}$", 13))
    out.append(note(8, SIZE - 8, r"each has the modulus $\log(1/\rho)/2\pi$", 11))
    return _close(out)


# ---------------------------------------------------------------------------------------------
# The hierarchy.
# ---------------------------------------------------------------------------------------------

SUBSETS: tuple[Subset, ...] = (
    Subset(
        "m",
        r"$M$ and the envelope $\overline B(0,2)$",
        None,
        "exact",
        "The Mandelbrot set, the parameters $c$ for which the orbit of $0$ under $z\\mapsto z^2+c$ "
        "is bounded, is a compact subset of the closed disk of radius $2$.",
        "The space of the root theorem (local connectivity of $M$); the area $4\\pi$ of the disk is "
        "the baseline of the resolved share.",
        ("isCompact_mandelbrot", "mandelbrot_subset_closedBall"),
        _t_m,
        "$M$ inside the dashed circle $|c|=2$.",
    ),
    Subset(
        "interior",
        r"$\operatorname{int}M$ and the cores of the windows",
        "m",
        "exact",
        "The interior of $M$ contains every hyperbolic component. The core $H_W$ of a window $W$ is "
        "its component, the image of the main cardioid under the tuning $\\tau_W$; distinct cores "
        "are disjoint open sets. The disk $B(0,1/4)$ lies in the interior.",
        "Interior points are locally connected without further work. The area argument of the "
        "survey compares the area of a core with the diameter of its copy (Conjecture 1.2).",
        ("ball_quarter_subset_interior_mandelbrot", "finite_large_of_fat_cores"),
        _t_interior,
        "The cores of the windows of period at most $6$, colored by the period.",
    ),
    Subset(
        "boundary",
        r"$\partial M=M\setminus\operatorname{int}M$, the unresolved set",
        "m",
        "exact",
        "The parameters of $M$ that are not interior points. Lean calls the set `Unresolved`: it is "
        "measurable and symmetric under conjugation, and it is the frontier of $M$.",
        "The set that the dictionary partitions into classes and whose area the grid certificate "
        "bounds. Every open problem of the survey is a statement about its points.",
        ("Unresolved", "measurableSet_unresolved", "conj_preimage_unresolved"),
        _t_boundary,
        "A window of the Seahorse Valley: the glow is the boundary.",
    ),
    Subset(
        "layers",
        r"The grid layers $U_N\supset\partial M$",
        "boundary",
        "stage",
        "The cells of the dyadic grid that the kernel certificates leave unresolved (neither "
        "certified exterior nor certified interior) cover $\\partial M$; their union $U_N$ is a "
        "finite-stage outer set.",
        "The area of $U_N$ bounds the area of $\\partial M$ from above. No statement of the "
        "programme depends on it.",
        ("Sq.set", "Sq.openSet", "unresolved_up_subset", "unresolved_volume_le_grid"),
        _t_layers,
        "Crop of the map of the certified regions: colors mark the update that certified a region; "
        "brown cells are unresolved.",
    ),
    Subset(
        "skeleton",
        "The skeleton: loops through the boundary parameters with an indifferent cycle",
        "boundary",
        "family",
        "The boundary of a hyperbolic component is a Jordan curve, real-analytic away from its "
        "root, and the parameters with an indifferent cycle (`HasIndifferentCycle`: roots, Siegel "
        "and Cremer parameters) lie on countably many such loops.",
        "A countable family of loops has dimension at most $1$; the families enter the dimension "
        "statements as arguments.",
        ("HasIndifferentCycle", "dimH_wildPart_eq"),
        _t_skeleton,
        "The loops of the components of period at most $8$ (computed).",
    ),
    Subset(
        "parabolic",
        "The roots: parabolic parameters",
        "skeleton",
        "exact",
        "The point of the boundary of a component where the multiplier of its cycle is $1$; the "
        "roots form a countable set, so they have Hausdorff dimension $0$.",
        "They separate the satellite and the primitive copies and carry the near-parabolic scales "
        "of the survey (Seahorse and Elephant Valley).",
        ("HasIndifferentCycle",),
        _t_parabolic,
        "The roots of the components of period at most $8$ (computed).",
    ),
    Subset(
        "wild",
        "The wild part relative to a family of loops",
        "boundary",
        "exact",
        "$\\partial M\\setminus\\bigcup_i\\gamma_i(\\mathbb R)$: what the loops of the family miss. It "
        "depends on the family and, given Shishikura's theorem, has Hausdorff dimension $2$ for "
        "every countable family.",
        "Shows that no countable family of smooth curves carries the boundary, so the dimension of "
        "the boundary lies off the loops.",
        ("wildPart", "wildPart_subset_unresolved", "dimH_wildPart_eq_two"),
        _t_wild,
        "The Feigenbaum point $F$ is a limit of towers and lies on none of the drawn loops.",
    ),
    Subset(
        "noindiff",
        "Boundary parameters with no indifferent cycle",
        "boundary",
        "exact",
        "The set of $c\\in\\partial M$ such that no cycle of $z\\mapsto z^2+c$ has a multiplier of "
        "modulus $1$. The set does not depend on a family; it contains the Misiurewicz "
        "parameters.",
        "Given the skeleton hypothesis it has dimension $2$, so the extra dimension of the "
        "boundary lies in parameters of this kind.",
        ("dimH_noIndifferentCycle_eq_two", "HasIndifferentCycle"),
        _t_noindiff,
        "A window around the Misiurewicz parameter $i$.",
    ),
    Subset(
        "classes",
        "The classes of the dictionary",
        "boundary",
        "dictionary",
        "A dictionary `Geometry` assigns to each parameter one of the eight classes of "
        "`BoundaryClass`: finitely renormalizable, neutral, bounded type, anti-Molecule, "
        "quadratic growth, unbounded satellite (Problem 4.3), virtual bounded and virtual "
        "near-neutral (Problem 4.4).",
        "The classes cover the boundary; each has a chain of statements, and the colour of a class "
        "in the tree above is the weakest status of its chain.",
        ("BoundaryClass", "Geometry"),
        _t_classes,
        "One parameter of each of four classes; the others have no example here.",
    ),
    Subset(
        "eligible",
        "The eligible set and the residual",
        "boundary",
        "exact",
        "A candidate system calls a parameter eligible when an admissible return budget with "
        "linear loss control exists. The residual is the set of boundary parameters that are neither "
        "eligible nor equipped with a virtual-Molecule a priori control.",
        "Coverage says that every point is interior or eligible; the residual is what Problems 4.3 "
        "and 4.4 must still cover, and Lean bounds it by the disk of radius $2$ minus the disk of "
        "radius $1/4$.",
        ("CandidateSystem.Eligible", "CandidateSystem.VirtualMoleculeResidual",
         "CandidateSystem.residualSubsetClosedBallMinusQuarter"),
        _t_eligible,
        "Amber: the region that Lean allows for the residual; green: the disk $B(0,1/4)$.",
    ),
    Subset(
        "copies",
        r"The little copies $M_W$ and their cores $H_W$",
        "m",
        "family",
        "Each window $W$ is the center of a little copy $M_W\\subset M$, the image of $M$ under the "
        "tuning $\\tau_W$; the copies of a monoid of tunings are nested along products.",
        "Yoccoz's reduction says that MLC holds exactly when every strictly nested sequence of "
        "copies shrinks; the copies are arguments of the statements.",
        ("copyOf", "finite_large_iff_exists_period"),
        _t_copies,
        "The rabbit: the copy contains its core $H_W$ (amber loop), its center $c_W$ and its root.",
    ),
    Subset(
        "chains",
        "Chains of copies and their kernels",
        "copies",
        "family",
        "A chain is a sequence of windows with $M_{W_{j+1}}\\subsetneq M_{W_j}$; its kernel "
        "$\\bigcap_j M_{W_j}$ is a compact continuum, and it is a point exactly when the diameters "
        "tend to $0$.",
        "The centers of a chain converge exactly when the chain shrinks; this is the topological "
        "core of the necklace statement.",
        ("Nest.exists_unique_limit", "copyChain_const_or_shrinks", "ConnectedNest.kernel"),
        _t_chains,
        "The iterated tunings of the $1/2$ bulb: the centers $z_w^j$ converge to the Feigenbaum "
        "point $Z_w$.",
    ),
    Subset(
        "necklace",
        r"The necklace points $Z_w$ and the polygons $P_N$",
        "copies",
        "stage",
        "$Z_w$ is the fixed point of the tuning $\\tau_w$ (the limit of its iterates); "
        "$Z=\\{Z_w\\}$ is countable and dense in $\\partial M$, and the points with $\\operatorname{per}w"
        "\\le N$ in the order of the angles of the wakes form a closed polygon $P_N$.",
        "The finite stages of the figure of the necklace statement; the points are the kernels of "
        "the chains of single windows.",
        ("exists_unique_fixedPoint_of_shrinking", "finite_large_iff_exists_period"),
        _t_necklace,
        "The towers of the $1/q$ bulbs, their limits $Z_q$ (diamonds) and the polygon (dashed).",
    ),
    Subset(
        "molecule",
        "The Molecule and the satellite chain",
        "copies",
        "dictionary",
        "The main Molecule is the closed main cardioid with the satellite copies attached to it. A "
        "parameter in a primitive copy near it has a canonical chain $M=M^{(0)}\\supsetneq "
        "M^{(1)}\\supsetneq\\cdots$ of maximal satellite subcopies (survey §4.5).",
        "The two subcases of Problem 4.4 (virtual bounded and virtual near-neutral) are the cases "
        "of this chain; the virtual levels carry partially invariant virtual Julia sets.",
        ("CandidateSystem.VirtualMoleculeResidual", "VirtualMoleculeAPrioriControl"),
        _t_molecule,
        "The cardioid (green) and the cores of the satellite components $p/q$ with $q\\le 6$ "
        "(amber) that mark the attached copies; the copies and their limbs are not shaded.",
    ),
    Subset(
        "pieces",
        "Pieces of a nest around a parameter, its annuli and the fibre",
        "copies",
        "family",
        "A connected nest $D_0\\supset D_1\\supset\\cdots$ of neighbourhoods of $c$ has annuli "
        "$A_j=D_j\\setminus\\overline D_{j+1}$ and the kernel $\\bigcap_j\\overline{D_j}$ (the fibre "
        "of Yoccoz's criterion); divergent moduli give local connectivity at $c$.",
        "The parameter pieces that the transfer lemma (Lemma T) produces from a bound on the "
        "widths of the tower.",
        ("ConnectedNest", "ConnectedNest.annulus", "ConnectedNest.DivergentModuli"),
        _t_pieces,
        "Two round annuli of equal modulus around $i$ (a model).",
    ),
)
SUBSET = {s.key: s for s in SUBSETS}

GROUPS = (
    ("sub-ss-sets", "The set and its two parts", ("m", "interior", "boundary")),
    (
        "sub-ss-boundary",
        "The boundary split by dimension, by the dictionary and by coverage",
        ("layers", "skeleton", "parabolic", "wild", "noindiff", "classes", "eligible"),
    ),
    (
        "sub-ss-copies",
        "Copies, chains and nests",
        ("copies", "chains", "necklace", "molecule", "pieces"),
    ),
)


def children(key: str | None) -> list[Subset]:
    return [s for s in SUBSETS if s.parent == key]


def depth(key: str) -> int:
    d = 0
    while SUBSET[key].parent is not None:
        key, d = SUBSET[key].parent, d + 1
    return d


# ---------------------------------------------------------------------------------------------
# HTML.
# ---------------------------------------------------------------------------------------------


def _tree(key: str | None = None) -> str:
    from progress_report import esc, html_rich

    items = []
    for s in children(key):
        sub = _tree(s.key)
        items.append(
            f'<li><a href="#sub-ss-{s.key}">{html_rich(s.name)}</a> '
            f'<span class="chip ss-st {s.status}">{esc(STATUS_LABEL[s.status])}</span>{sub}</li>'
        )
    return f"<ul>{''.join(items)}</ul>" if items else ""


def _rich(text: str) -> str:
    """`html_rich` with `` `name` `` shown as code."""
    import re

    from progress_report import html_rich

    return re.sub(r"`([^`]+)`", r"<code>\1</code>", html_rich(text))


def _card(ctx, s: Subset) -> str:
    from progress_report import esc, html_rich

    lean = "".join(f"<code>{esc(name)}</code> " for name in s.lean)
    parent = SUBSET[s.parent].name if s.parent else None
    where = f'<span class="gal-note ss-in">in {html_rich(parent)}</span>' if parent else ""
    return (
        f'<figure class="ss-card" id="sub-ss-{s.key}">'
        f'<div class="gal-fig">{s.draw(ctx)}<span class="ss-cap">{html_rich(s.caption)}</span></div>'
        f'<figcaption><span class="gal-head"><b>{html_rich(s.name)}</b> '
        f'<span class="chip ss-st {s.status}">{esc(STATUS_LABEL[s.status])}</span></span>{where}'
        f'<span class="gal-note">{_rich(s.definition)}</span>'
        f'<span class="gal-note"><b>Used for.</b> {_rich(s.role)}</span>'
        f'<span class="gal-lean">{lean}</span></figcaption></figure>'
    )


def subsets_html(repo_root: Path, rows: list[dict[str, object]]) -> str:
    from fold import fold_card
    from gallery import Context
    from progress_report import html_rich

    ctx = Context(repo_root, rows)
    lead = html_rich(
        "The fragments above are named regions of $M$. The sets below are the ones that the "
        "Lean statements are about, in the order of the hierarchy: every set lies in the one it "
        "is listed under. A set is defined in Lean, is a family that a statement receives as an "
        "argument, is assigned by the dictionary, or is a finite stage (a certified or a computed "
        "approximation). Each picture is an example in the parameter plane: a numerical "
        "rendering, with overlays that are computed or, where the caption says so, drawn "
        "schematically; no Lean statement uses it."
    )
    groups = []
    for sid, title, keys in GROUPS:
        cards = "".join(_card(ctx, SUBSET[k]) for k in keys)
        groups.append(fold_card(sid, title, f'<div class="ss-grid">{cards}</div>', sub=True))
    return (
        f'<p class="p-foot ty-lead">{lead}</p>'
        f'<div class="ss-tree">{_tree()}</div>' + "".join(groups)
    )


def _tex_rich(text: str) -> str:
    """`tex_rich` with `` `name` `` set in typewriter."""
    from progress_report import tex_escape, tex_rich

    parts = text.split("`")
    return "".join(
        r"\texttt{" + tex_escape(p) + "}" if i % 2 else tex_rich(p) for i, p in enumerate(parts)
    )


TABLE_CAPTION = (
    "Subsets of $M$ introduced by the formalization, in the order of the hierarchy (indented under "
    "the set that contains them). The kind says whether Lean defines the set, receives it as an "
    "argument, takes it from the dictionary, or uses a finite stage."
)


def subsets_tex() -> str:
    """The table of the subsets for the report: the hierarchy with the status and the Lean names."""
    from progress_report import tex_escape, tex_rich

    lines = [
        r"\begin{xltabular}{\linewidth}{@{}>{\raggedright\arraybackslash}p{0.19\linewidth}"
        r">{\raggedright\arraybackslash}p{0.10\linewidth}X"
        r">{\raggedright\arraybackslash}p{0.22\linewidth}@{}}",
        r"\caption{" + tex_rich(TABLE_CAPTION) + r"}\label{tab:subsets}\\",
        r"\toprule",
        r"Set & Kind & Definition and use & Lean \\",
        r"\midrule",
        r"\endfirsthead",
        r"\toprule",
        r"Set & Kind & Definition and use & Lean \\",
        r"\midrule",
        r"\endhead",
        r"\bottomrule",
        r"\endfoot",
    ]
    for s in SUBSETS:
        indent = r"\hspace{" + f"{0.9 * depth(s.key):.1f}" + r"em}"
        names = ", ".join(
            r"\texttt{"
            + tex_escape(n).replace(r"\_", r"\_\allowbreak{}").replace(".", r".\allowbreak{}")
            + "}"
            for n in s.lean
        )
        lines.append(
            " & ".join(
                [
                    indent + tex_rich(s.name),
                    tex_escape(STATUS_LABEL[s.status]),
                    _tex_rich(s.definition) + " " + _tex_rich(s.role),
                    r"\footnotesize " + names,
                ]
            )
            + r" \\"
        )
    lines.append(r"\end{xltabular}")
    return "% Generated by scripts/subsets.py; do not edit.\n" + "\n".join(lines) + "\n"
