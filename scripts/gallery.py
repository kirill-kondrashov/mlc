"""Pictures of the objects that the formalization adds: an example of each, in the plane.

Every object of `typology.OBJECTS` has a picture here (a test checks it). The pictures are of three
kinds: the parameter plane (`c`), the dynamical plane of one polynomial `z -> z^2 + c` (`z`), and
diagrams of a model situation (`model`). Each picture is an example of the object and makes no claim
about it: the rasters are numerical renderings and the overlays are computed numerically or drawn
schematically, as the caption of each says. No Lean statement uses them.
"""

from __future__ import annotations

import cmath
import math
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from typing import Callable

from plane import Panel, c_panel, hex_color, note, svg_open, sub, z_panel

PANEL = 220  # the side of a window, in the pixels of the figure
GAP = 8
FEIGENBAUM = -1.4011551890920506
FEIGENBAUM_DELTA = 4.669201609102990  # the parameter scaling at the Feigenbaum point
FEIGENBAUM_ALPHA = 2.502907875095893  # the dynamical scaling (in absolute value)
COLORS = ("#ffd166", "#ff7b72", "#7ee787", "#d2a8ff", "#ffa657", "#f778ba", "#79c0ff")


def strip(n: int) -> tuple[float, float]:
    """The width and the height of a figure of `n` windows in a row."""
    return n * PANEL + (n - 1) * GAP, PANEL


def x_of(k: int) -> float:
    return k * (PANEL + GAP)


# ---------------------------------------------------------------------------------------------
# The parameter plane: towers, nests, the end point.
# ---------------------------------------------------------------------------------------------


@lru_cache(maxsize=None)
def tower_picture() -> str:
    """Tower of copies: three windows around the Feigenbaum point, each smaller by the factor
    `delta` of the previous one, with the centers of the components of period `2^j`."""
    from necklace import tower

    t = tower(2)
    centres = [(j, c) for j, c in enumerate(t.centres) if j >= 1]
    width, height = strip(3)
    out = [svg_open(width, height, "Three windows around the Feigenbaum point, each "
                    "smaller by the Feigenbaum factor")]
    for k in range(3):
        half = 0.2 / FEIGENBAUM_DELTA**k
        panel = c_panel(complex(FEIGENBAUM, 0), half, PANEL, 3000, x0=x_of(k))
        out.append(panel.image())
        body = []
        shown = [(j, c) for j, c in centres if abs(c.real - FEIGENBAUM) < 0.96 * half]
        body.append(panel.line([c for _, c in shown] + [complex(FEIGENBAUM, 0)], "#ffd166", 1.0,
                               "4 3", 0.8))
        for j, c in shown:
            body.append(panel.points([c], "#ffd166", 3.6))
            if abs(c.real - FEIGENBAUM) > 0.12 * half:
                body.append(panel.label(c, f"{2**j}", dx=-4, dy=-9, size=13, color="#ffd166",
                                        anchor="middle"))
        body.append(panel.star(complex(FEIGENBAUM, 0), "#ffffff", 5))
        out.append(panel.clipped("".join(body)))
        scale = "$\\times 1$" if k == 0 else ("$\\times\\delta$" if k == 1 else "$\\times\\delta^2$")
        out.append(note(x_of(k) + 8, 20, f"{scale}  ·  half-width {half:.4f}", 13))
    out.append(note(8, height - 8, "dots: centers of the components of period $2,4,8,\\ldots$ (the "
                    "number is the period)", 12))
    out.append("</svg>")
    return "".join(out)


@lru_cache(maxsize=None)
def nest_picture() -> str:
    """Parameter nest: round annuli around the self-similar point `Z_3` of the tuning of the 1/3
    bulb; the window of each annulus is the previous one scaled by `rho` (and turned)."""
    from necklace import tower

    t3 = tower(3)
    z3, rho = t3.limit, t3.ratio
    base = 0.13
    width, height = strip(3)
    out = [svg_open(width, height, "Three nested round annuli around the point Z3 with equal "
                    "moduli, in windows scaled by rho")]
    for k in range(3):
        half = base * abs(rho) ** k
        rotation = k * cmath.phase(rho)
        panel = c_panel(z3, half, PANEL, 1500 + 700 * k, x0=x_of(k), rotation=rotation)
        out.append(panel.image())
        r_out, r_in = 0.92 * half, 0.92 * half * abs(rho)
        body = [panel.ring(z3, r_in, r_out, COLORS[k], 0.22, COLORS[k], 1.4),
                panel.star(z3, "#ffffff", 5)]
        out.append(panel.clipped("".join(body)))
        out.append(note(x_of(k) + 8, 20, f"annulus $A_{{{k}}}$", 14, COLORS[k]))
    mod = math.log(1 / abs(rho)) / (2 * math.pi)
    out.append(note(8, height - 8, rf"each annulus has the modulus $\log(1/|\rho|)/2\pi = {mod:.3f}$; "
                    "the sum over the nest diverges", 12))
    out.append("</svg>")
    return "".join(out)


@lru_cache(maxsize=None)
def criterion_picture() -> str:
    """Yoccoz criterion: rings of equal modulus around the Misiurewicz point `c = i`. The critical
    orbit `0, i, -1+i, -i, -1+i, ...` lands on a cycle of multiplier `4(1+i)`, and `M` is
    asymptotically self-similar at `c` under the multiplication by this number (Tan Lei), so the
    window of each ring is the previous one scaled by `1/|4(1+i)|` and turned."""
    multiplier = 4 * (1 + 1j)
    rho = 1 / multiplier
    c0 = complex(0, 1)
    width, height = strip(3)
    out = [svg_open(width, height, "Three rings of equal modulus around the Misiurewicz point "
                    "c = i, in windows scaled by 1/(4(1+i))")]
    for k in range(3):
        half = 0.03 * abs(rho) ** k
        rotation = k * cmath.phase(rho)
        panel = c_panel(c0, half, PANEL, 1500 + 1200 * k, x0=x_of(k), rotation=rotation)
        out.append(panel.image())
        r_out, r_in = 0.92 * half, 0.92 * half * abs(rho)
        out.append(panel.clipped(panel.ring(c0, r_in, r_out, COLORS[k], 0.20, COLORS[k], 1.4)
                                 + panel.star(c0, "#ffffff", 5)))
        out.append(note(x_of(k) + 8, 20, f"ring $R_{{{k}}}$", 14, COLORS[k]))
    mod = math.log(abs(multiplier)) / (2 * math.pi)
    out.append(note(8, height - 8, rf"each ring has the modulus $\log|4(1+i)|/2\pi = {mod:.3f}$; the "
                    "sum diverges", 12))
    out.append("</svg>")
    return "".join(out)


# ---------------------------------------------------------------------------------------------
# The dynamical plane: levels, the Siegel disk, the pullback, the small Julia sets.
# ---------------------------------------------------------------------------------------------


def _dilate(mask, steps: int):
    """The mask grown by `steps` pixels in every direction (a thin set stays visible in a raster)."""
    import numpy as np

    grown = mask.copy()
    for _ in range(steps):
        step = grown.copy()
        step[1:, :] |= grown[:-1, :]
        step[:-1, :] |= grown[1:, :]
        step[:, 1:] |= grown[:, :-1]
        step[:, :-1] |= grown[:, 1:]
        grown = step
    return grown


def _component(mask, seed: tuple[int, int]):
    """The connected component (4-neighbourhood) of `seed` in a boolean mask, by growing a pixel."""
    import numpy as np

    grown = np.zeros_like(mask)
    grown[seed] = bool(mask[seed])
    while True:
        bigger = _dilate(grown, 1) & mask
        if (bigger == grown).all():
            return grown
        grown = bigger


def _edge(mask):
    """The pixels of a mask that touch the outside of it."""
    import numpy as np

    inner = mask.copy()
    inner[1:, :] &= mask[:-1, :]
    inner[:-1, :] &= mask[1:, :]
    inner[:, 1:] &= mask[:, :-1]
    inner[:, :-1] &= mask[:, 1:]
    return mask & ~inner


def _domain(Z, c: complex, n: int, rho: float):
    """The component `U` that contains 0 of `{z : |f_c^n(z)| < rho}`, on the grid `Z` of a window.
    When `U` lies inside the disk `|z| < rho` and `f_c^n` maps it onto the disk with degree 2,
    `f_c^n : U -> D(0, rho)` is quadratic-like and its filled Julia set lies in `U`."""
    import numpy as np

    W = Z.copy()
    with np.errstate(all="ignore"):
        for _ in range(n):
            W = W * W + c
    mask = np.abs(W) < rho
    size = Z.shape[0]
    return _component(mask, (size // 2, size // 2))


@lru_cache(maxsize=None)
def level_picture() -> str:
    """Levels of the tower of the Feigenbaum polynomial: the windows are scaled by the dynamical
    scaling `alpha`; the disk `V_k` of radius `2.25/alpha^k` (dashed) is the range of the
    quadratic-like restriction `f^(2^k) : U_k -> V_k` (the domain `U_k`, the component of the
    preimage of `V_k` that contains 0, is painted and lies inside `V_k`), and the filled Julia
    set `K_k` of the restriction is the part of the Julia set that stays in `U_k`."""
    c = FEIGENBAUM
    width, height = strip(3)
    out = [svg_open(width, height, "Three levels of the tower of the Feigenbaum polynomial in the "
                    "dynamical plane")]
    for k in range(3):
        rho = 2.25 / FEIGENBAUM_ALPHA**k

        def layers(Z, k=k, rho=rho):
            U = _domain(Z, c, 2**k, rho)
            return [(U, hex_color(COLORS[k]), 0.22), (_edge(U), hex_color(COLORS[k]), 0.95)]

        panel = z_panel(complex(c), 0j, 1.22 * rho, PANEL, 1500, x0=x_of(k), layers=layers)
        out.append(panel.image())
        out.append(panel.clipped(panel.circle(0j, rho, COLORS[k], 1.6, "5 4")
                                 + panel.points([0j], "#ffffff", 3)))
        out.append(note(x_of(k) + 8, 20, rf"level {k}: $V_{{{k}}}$ = disk of radius {rho:.3f}", 13,
                        COLORS[k]))
    out.append(note(8, height - 8, r"solid: the domain $U_k$ of $f^{2^k}\colon U_k\to V_k$; dashed: its "
                    r"range $V_k$; $K_k$ = the part of the Julia set inside $U_k$", 11))
    out.append("</svg>")
    return "".join(out)


SIEGEL_THETA = (math.sqrt(5) - 1) / 2  # the golden mean


def _siegel_data():
    mu = cmath.exp(2j * math.pi * SIEGEL_THETA)
    return mu, mu / 2 - mu * mu / 4, mu / 2  # the multiplier, the parameter and the fixed point


def _invariant_radius(Z, c: complex, alpha: complex, steps: int = 1500, bound: float = 0.75):
    """The largest distance from the fixed point that the orbit of each point reaches in `steps`
    iterations (infinity where the orbit leaves the disk of radius `bound`): the level sets are
    the invariant curves of the Siegel disk."""
    import numpy as np

    W = Z.copy()
    reach = np.abs(W - alpha)
    with np.errstate(all="ignore"):
        for _ in range(steps):
            W = W * W + c
            reach = np.maximum(reach, np.abs(W - alpha))
            reach = np.where(reach > bound, np.inf, reach)
    return reach


@lru_cache(maxsize=None)
def collar_picture() -> str:
    """A Siegel disk, the model of a collar: the golden-mean quadratic polynomial has a disk around
    its fixed point on which `f` is a rotation in a conformal coordinate, so every annulus between
    two invariant curves is exactly round in that coordinate (dilatation 1, modulus log(R/r)/2pi).
    The bands are the sets where the largest distance of the orbit from the fixed point is
    between two thresholds (numerical)."""
    import numpy as np

    _, c, alpha = _siegel_data()
    width, height = strip(2)
    out = [svg_open(width, height, "The Siegel disk of the golden-mean quadratic polynomial with "
                    "its invariant curves and an annulus between two of them")]

    def layers_for(lo: float, hi: float):
        def layers(Z):
            reach = _invariant_radius(Z, c, alpha)
            inside = np.isfinite(reach)
            band = 0.5 + 0.5 * np.sin(2 * math.pi * np.where(inside, reach, 0.0) / 0.045)
            shade = np.where(np.isfinite(reach), band, 0.0)
            colors = np.zeros(Z.shape + (3,))
            colors[..., 0] = 30 + 30 * shade
            colors[..., 1] = 110 + 70 * shade
            colors[..., 2] = 120 + 60 * shade
            collar = inside & (reach >= lo) & (reach <= hi)
            return [(inside, colors, 0.9), (collar, hex_color("#ffd166"), 0.45)]

        return layers

    left = z_panel(c, 0j, 1.7, PANEL, 600, x0=0, layers=layers_for(0.16, 0.34))
    right = z_panel(c, alpha, 0.62, PANEL, 600, x0=x_of(1), layers=layers_for(0.16, 0.34))
    out += [left.image(), right.image()]
    out.append(left.clipped(left.points([alpha], "#ffffff", 3)))
    out.append(right.clipped(right.points([alpha], "#ffffff", 3)
                             + right.points([0j], "#ff7b72", 3.5)
                             + right.label(0j, "critical point", dx=-6, dy=18, size=12,
                                           color="#ff7b72", anchor="middle")))
    out.append(note(8, 20, r"Julia set of $z^2 + c$, $c = \mu/2 - \mu^2/4$", 13))
    out.append(note(x_of(1) + 8, 20, "the Siegel disk, zoomed", 13))
    out.append(note(8, height - 8, r"amber: an annulus between two invariant curves (a collar); "
                    r"$\theta$ = golden mean", 12))
    out.append("</svg>")
    return "".join(out)


def _circle(center: complex, radius: float, n: int = 96) -> list[complex]:
    return [center + radius * cmath.exp(2j * math.pi * k / n) for k in range(n)]


def pullback_levels(c: complex, center: complex, r_out: float, r_in: float, depth: int):
    """The preimages of the ring `r_in < |w - center| < r_out` under `f_c^p`, `p = 0, ..., depth`:
    for each `p` the list of `2^p` triples (center, outer curve, inner curve). The ring and its
    successive preimages must avoid the critical values of the iterates (here the post-critical set
    of `c = -1` is `{-1, 0}`), so every branch of the square root is univalent on them and is
    chosen by closeness to the preimage of the center."""
    def root(w: complex, ref: complex) -> complex:
        s = cmath.sqrt(w - c)
        return s if abs(s - ref) <= abs(-s - ref) else -s

    levels = [[(center, _circle(center, r_out), _circle(center, r_in))]]
    for _ in range(depth):
        nxt = []
        for ctr, outer, inner in levels[-1]:
            for sign in (1, -1):
                u = sign * cmath.sqrt(ctr - c)
                nxt.append((u, [root(w, u) for w in outer], [root(w, u) for w in inner]))
        levels.append(nxt)
    return levels


@lru_cache(maxsize=None)
def pullback_picture() -> str:
    """Pullback along the iterates: a round ring and its `2^p` preimages under `f^p` for the
    basilica `c = -1`, `p = 1, 2, 3`: every point of the ring has exactly `2^p` preimages, one in
    each of the rings (area multiplicity `2^p`)."""
    c = -1.0
    levels = pullback_levels(c, 0.9 + 0.45j, 0.45, 0.2, 3)
    width, height = strip(3)
    out = [svg_open(width, height, "A ring and its preimages under the first three iterates of "
                    "z squared minus one: two, four and eight rings")]
    for k in range(3):
        panel = z_panel(complex(c), 0j, 1.75, PANEL, 600, x0=x_of(k))
        out.append(panel.image())
        body = []
        for p in range(k + 2):
            for ctr, outer, inner in levels[p]:
                body.append(panel.region([outer, inner], COLORS[p], 0.55, COLORS[p], 0.8))
                body.append(panel.points([ctr], COLORS[p], 1.8))
        out.append(panel.clipped("".join(body)))
        out.append(note(x_of(k) + 8, 20, rf"$p = {k + 1}$: ${2 ** (k + 1)}$ preimages", 14))
    out.append(note(8, height - 8, r"amber: the ring; then the preimages under $f$, $f^2$, $f^3$ "
                    r"($c = -1$, the basilica)", 12))
    out.append("</svg>")
    return "".join(out)


def _critical_clusters(c: complex, period: int, p: int):
    """The `p` groups of points of the critical orbit of a center of period `period` that lie in the
    same small Julia set: the points `z_j, z_{j+p}, ...`, with the center and the spread."""
    z = 0j
    orbit = []
    for _ in range(period):
        orbit.append(z)
        z = z * z + c
    groups = []
    for j in range(p):
        pts = [orbit[i] for i in range(j, period, p)]
        mean = sum(pts) / len(pts)
        groups.append((mean, max(abs(a - mean) for a in pts)))
    return groups


@lru_cache(maxsize=None)
def stacking_picture() -> str:
    """The `p` small filled Julia sets of a renormalizable polynomial, around the points of the
    critical orbit: two for the center of period 4 (the basilica of the basilica) and three for the
    center of period 9 (the rabbit of the rabbit). The rings are schematic round annuli around them,
    pairwise disjoint, so by the parallel law their moduli add up."""
    from necklace import tower

    cases = ((tower(2).centres[2], 4, 2, 1.9, 0j), (tower(3).centres[2], 9, 3, 1.5, -0.3 + 0.1j))
    width, height = strip(2)
    out = [svg_open(width, height, "Julia sets with two and three small Julia sets, each with a "
                    "round annulus around it")]
    for k, (c, period, p, half, ctr) in enumerate(cases):
        panel = z_panel(c, ctr, half, PANEL, 800, x0=x_of(k))
        out.append(panel.image())
        body = []
        for j, (mean, spread) in enumerate(_critical_clusters(c, period, p)):
            r_in = 1.5 * spread + 0.07
            body.append(panel.ring(mean, r_in, r_in * 1.6, COLORS[j], 0.28, COLORS[j], 1.4))
        out.append(panel.clipped("".join(body)))
        out.append(note(x_of(k) + 8, 20, f"$p = {p}$: the center of period ${period}$", 14))
    out.append(note(8, height - 8, r"rings: schematic annuli, disjoint; the small Julia sets "
                    r"hold $z_j, z_{j+p}, \ldots$", 11))
    out.append("</svg>")
    return "".join(out)


# ---------------------------------------------------------------------------------------------
# Diagrams of the model situations: extremal length, charts, the hull of a Cantor set.
# ---------------------------------------------------------------------------------------------


def _panel_bg(k: int) -> str:
    return (
        f'<rect x="{x_of(k)}" y="0" width="{PANEL}" height="{PANEL}" fill="#101a2d" '
        f'stroke="#20304d"/>'
    )


@lru_cache(maxsize=None)
def extremal_picture() -> str:
    """Moduli as extremal lengths in the two model domains: the round annulus (radial segments and
    circles, reciprocal) and the rectangle (horizontal segments)."""
    width, height = strip(3)
    out = [svg_open(width, height, "The round annulus with its radial segments and its circles, "
                    "and a rectangle with its horizontal segments")]
    ring = (92.0, 38.0)  # outer and inner radius in pixels
    for k in (0, 1):
        out.append(_panel_bg(k))
        cx, cy = x_of(k) + PANEL / 2, PANEL / 2 - 4
        for radius in ring:
            out.append(f'<circle cx="{cx}" cy="{cy}" r="{radius}" fill="none" stroke="#e6edf3" '
                       f'stroke-width="1.6"/>')
        if k == 0:
            for j in range(18):
                a = 2 * math.pi * j / 18
                out.append(f'<line x1="{cx + ring[1] * math.cos(a):.1f}" '
                           f'y1="{cy + ring[1] * math.sin(a):.1f}" '
                           f'x2="{cx + ring[0] * math.cos(a):.1f}" '
                           f'y2="{cy + ring[0] * math.sin(a):.1f}" stroke="{COLORS[0]}" '
                           f'stroke-width="1.3"/>')
            out.append(note(x_of(0) + 8, 20, "radial segments", 14, COLORS[0]))
            out.append(note(x_of(0) + 8, height - 8, r"length $\log(R/r)/2\pi$", 13, COLORS[0]))
        else:
            for j in range(1, 7):
                radius = ring[1] + (ring[0] - ring[1]) * j / 7
                out.append(f'<circle cx="{cx}" cy="{cy}" r="{radius:.1f}" fill="none" '
                           f'stroke="{COLORS[1]}" stroke-width="1.3"/>')
            out.append(note(x_of(1) + 8, 20, "circles around", 14, COLORS[1]))
            out.append(note(x_of(1) + 8, height - 8, r"length $2\pi/\log(R/r)$", 13, COLORS[1]))
    out.append(_panel_bg(2))
    x0, x1, y0, y1 = x_of(2) + 24, x_of(2) + PANEL - 24, 62.0, 156.0
    out.append(f'<rect x="{x0}" y="{y0}" width="{x1 - x0}" height="{y1 - y0}" fill="none" '
               f'stroke="#e6edf3" stroke-width="1.6"/>')
    for j in range(1, 8):
        y = y0 + (y1 - y0) * j / 8
        out.append(f'<line x1="{x0}" y1="{y:.1f}" x2="{x1}" y2="{y:.1f}" stroke="{COLORS[2]}" '
                   f'stroke-width="1.3"/>')
    out.append(note(x_of(2) + 8, 20, "horizontal segments", 14, COLORS[2]))
    out.append(note(x_of(2) + 8, height - 8, r"length $(x_1-x_0)/(y_1-y_0)$", 13, COLORS[2]))
    out.append("</svg>")
    return "".join(out)


@lru_cache(maxsize=None)
def chart_picture() -> str:
    """A C¹ chart of bounded dilatation: the polar grid of an annulus and its image under
    `phi(w) = w + 0.2 conj(w)^2`. The ellipses are the images of small circles; their axes
    are `1 +- 0.4 |w|`, so the dilatation is at most `K = 1.4/0.6` on `|w| <= 1`."""
    a = 0.2
    scale = 82.0

    def phi(w: complex) -> complex:
        return w + a * w.conjugate() ** 2

    width, height = strip(2)
    out = [svg_open(width, height, "A polar grid and its image under a smooth map of bounded "
                    "dilatation, with the images of small circles")]
    for k in (0, 1):
        out.append(_panel_bg(k))
        cx, cy = x_of(k) + PANEL / 2, PANEL / 2 - 4

        def at(w: complex) -> str:
            z = w if k == 0 else phi(w)
            return f"{cx + scale * z.real:.1f},{cy - scale * z.imag:.1f}"

        radii = (0.35, 0.5, 0.65, 0.8, 1.0)
        for r in radii:
            pts = " ".join(at(r * cmath.exp(2j * math.pi * j / 120)) for j in range(121))
            out.append(f'<polyline points="{pts}" fill="none" stroke="#e6edf3" '
                       f'stroke-width="1.2" stroke-opacity="0.85"/>')
        for j in range(16):
            e = cmath.exp(2j * math.pi * j / 16)
            pts = " ".join(at(r * e) for r in (0.35 + 0.65 * s / 20 for s in range(21)))
            out.append(f'<polyline points="{pts}" fill="none" stroke="#e6edf3" '
                       f'stroke-width="1.0" stroke-opacity="0.6"/>')
        for j in range(8):
            theta = 2 * math.pi * (j + 0.5) / 8
            w0 = 0.67 * cmath.exp(1j * theta)
            ring = []
            for s in range(41):
                dw = 0.07 * cmath.exp(2j * math.pi * s / 40)
                ring.append(at(w0 + dw))
            out.append(f'<polygon points="{" ".join(ring)}" fill="{COLORS[1 if k else 0]}" '
                       f'fill-opacity="0.45" stroke="{COLORS[1 if k else 0]}" stroke-width="1"/>')
    out.append(note(x_of(0) + 8, 20, "the annulus (round)", 14))
    out.append(note(x_of(1) + 8, 20, r"its image under $\varphi$", 14))
    out.append(note(8, height - 8, r"dilatation $\le 1.4/0.6 \approx 2.33$: moduli change by at most "
                    "that factor", 12))
    out.append("</svg>")
    return "".join(out)


def _cantor(depth: int, lo: float, hi: float) -> list[tuple[float, float]]:
    """The intervals of the `depth`-th stage of the middle-thirds Cantor set on `[lo, hi]`."""
    parts = [(lo, hi)]
    for _ in range(depth):
        parts = [piece for a, b in parts
                 for piece in ((a, a + (b - a) / 3), (b - (b - a) / 3, b))]
    return parts


@lru_cache(maxsize=None)
def virtual_picture() -> str:
    """The hull of a Cantor set in a filled Julia set, at `c = -2`, where the filled Julia set is
    the segment `[-2, 2]`: the minimal connected set that contains the Cantor set is the segment
    between its extreme points, which contains the gaps."""
    width, height = strip(2)
    out = [svg_open(width, height, "The segment minus two to two as a filled Julia set, a Cantor "
                    "set in it and its hull")]
    panel = z_panel(-2.0 + 0j, 0j, 2.4, PANEL, 800, x0=0)
    out.append(panel.image())
    out.append(panel.clipped(panel.points([complex(-2, 0), complex(2, 0)], "#ffffff", 3)))
    out.append(note(8, 20, r"$z$-plane, $c = -2$: $K = J = [-2, 2]$", 13))
    out.append(_panel_bg(1))
    left, right = x_of(1) + 14.0, x_of(1) + PANEL - 14.0
    y = 108.0

    def px(x: float) -> float:
        return left + (x + 2) / 4 * (right - left)

    lo, hi = -1.5, 1.2
    out.append(f'<line x1="{px(-2)}" y1="{y}" x2="{px(2)}" y2="{y}" stroke="#e6edf3" '
               f'stroke-width="2" stroke-opacity="0.5"/>')
    out.append(f'<rect x="{px(lo):.1f}" y="{y - 14}" width="{px(hi) - px(lo):.1f}" height="28" '
               f'fill="{COLORS[0]}" fill-opacity="0.22" stroke="{COLORS[0]}" '
               f'stroke-dasharray="5 4"/>')
    for a, b in _cantor(4, lo, hi):
        out.append(f'<rect x="{px(a):.2f}" y="{y - 9}" width="{max(px(b) - px(a), 1.2):.2f}" '
                   f'height="18" fill="{COLORS[1]}"/>')
    out.append(note(x_of(1) + 8, 20, r"a Cantor set $A$ and its hull", 13))
    out.append(note(x_of(1) + 8, y + 40, r"hull $= [\min A, \max A] \supsetneq A$", 13, COLORS[0]))
    out.append(note(x_of(1) + 8, y + 58, r"it contains the gaps of $A$", 13, COLORS[0]))
    out.append(note(8, height - 8, r"the constant nest of hulls violates the separation estimate "
                    r"(Lean, $c = -2$)", 11))
    out.append("</svg>")
    return "".join(out)


# ---------------------------------------------------------------------------------------------
# The parameter plane again: the dictionary, the skeleton, the traversal.
# ---------------------------------------------------------------------------------------------

CLASS_COLORS = {
    "finite": "#ffd166",
    "neutral": "#79c0ff",
    "bounded": "#7ee787",
    "unbounded": "#ff7b72",
}


@lru_cache(maxsize=None)
def unbounded_tower(levels: int = 6) -> tuple[complex, ...]:
    """The centers `c_0 = 0, c_1, ..., c_levels` of the tower in which the level `k` is the `1/(k+1)`
    satellite of the level `k - 1`: the relative periods `2, 3, 4, ...` are unbounded, and the
    periods `2, 6, 24, 120, ...` are the factorials. Its limit is a parameter of unbounded
    satellite type that lies in no class of bounded type or of quadratic growth."""
    from necklace import satellite_centre

    out = [0j]
    n = 1
    for q in range(2, levels + 2):
        c = satellite_centre(out[-1], n, q)
        if c is None:
            break
        out.append(c)
        n *= q
    return tuple(out)


@lru_cache(maxsize=None)
def assembly_picture() -> str:
    """The dictionary at four examples: a parameter of each of four classes, in the parameter plane,
    and the tower of the class of Problem 4.3 (the relative periods 2, 3, 4, 5, ...) in two
    zooms. Other classes have no example here: no parameter of their type is known to this code."""
    from necklace import tower

    _, siegel, _ = _siegel_data()
    tower_u = unbounded_tower()
    z_u = tower_u[-1]
    examples = (
        ("$i$", complex(0, 1), "finite", "i"),
        ("$S$", siegel, "neutral", "S"),
        ("$F$", complex(FEIGENBAUM, 0), "bounded", "F"),
        ("$Z_3$", tower(3).limit, "bounded", "Z₃"),
        ("$U$", z_u, "unbounded", "U"),
    )
    width, height = strip(3)
    out = [svg_open(width, height, "The parameter plane with one example of four classes of the "
                    "dictionary, and two zooms at the tower of unbounded satellite type")]
    p0 = c_panel(complex(-0.75, 0), 1.4, PANEL, 400, x0=0)
    out.append(p0.image())
    body = []
    for name, c, cls, _ in examples:
        body.append(p0.star(c, CLASS_COLORS[cls], 6))
        body.append(p0.label(c, name, dx=8, dy=-6, size=13, color=CLASS_COLORS[cls]))
    out.append(p0.clipped("".join(body)))
    out.append(note(8, 20, "$M$ with examples", 13))
    legend = (("finite", "$i$: Misiurewicz"), ("neutral", "$S$: Siegel, golden mean"),
              ("bounded", "$F$, $Z_3$: bounded type"),
              ("unbounded", r"$U$: relative periods $2, 3, 4, \ldots$"))
    for j, (cls, text) in enumerate(legend):
        y = PANEL - 80 + 15 * j
        out.append(f'<circle cx="14" cy="{y - 4}" r="4.5" fill="{CLASS_COLORS[cls]}"/>')
        out.append(note(24, y, text, 12))
    for k, half in ((1, 0.07), (2, 0.0035)):
        panel = c_panel(z_u, half, PANEL, 2000 + 2000 * k, x0=x_of(k))
        out.append(panel.image())
        shown = [c for c in tower_u[1:-1] if abs(c - z_u) < 0.92 * half]
        body = [panel.line(shown + [z_u], CLASS_COLORS["unbounded"], 1.0, "4 3", 0.8)]
        for c in shown:
            j = tower_u.index(c)
            body.append(panel.points([c], CLASS_COLORS["unbounded"], 3.4))
            if abs(c - z_u) > 0.12 * half:
                body.append(panel.label(c, f"{math.factorial(j + 1)}", dx=0, dy=-8, size=12,
                                        color=CLASS_COLORS["unbounded"], anchor="middle"))
        body.append(panel.star(z_u, "#ffffff", 5))
        out.append(panel.clipped("".join(body)))
        out.append(note(x_of(k) + 8, 20, f"$U$: half-width {half:g}", 13))
    out.append(note(8, height - 8, r"dots: centers of the tower with the $1/2, 1/3, 1/4, \ldots$ "
                    "satellites (the number is the period)", 12))
    out.append("</svg>")
    return "".join(out)


PERIOD_COLORS = ("#ffd166", "#ff7b72", "#7ee787", "#d2a8ff", "#ffa657", "#f778ba", "#79c0ff",
                 "#e6edf3")


@lru_cache(maxsize=None)
def dimension_picture() -> str:
    """The skeleton of the boundary: the boundaries of the hyperbolic components of period at most
    8 (computed, colored by the period), over the boundary of M. What the curves do not cover
    (the hairs, the Misiurewicz points, the limits of the towers) is the wild part, relative to the
    countable family of these curves."""
    from necklace import boundary_curve, component_centres

    size = 330
    width, height = 2 * size + GAP, size
    out = [svg_open(width, height, "The Mandelbrot set with the boundaries of the hyperbolic "
                    "components of period at most 8 drawn over its boundary")]
    windows = ((complex(-0.7, 0), 1.45, 300), (complex(-0.17, 0.95), 0.26, 1500))
    for k, (center, half, max_iter) in enumerate(windows):
        panel = c_panel(center, half, size, max_iter, x0=k * (size + GAP))
        out.append(panel.image())
        body = []
        for period in range(1, 9):
            for c0 in component_centres(period):
                if abs(c0 - center) > 1.5 * half + 0.25:
                    continue
                curve = boundary_curve(c0, period)
                body.append(panel.line(curve, PERIOD_COLORS[period - 1], 1.7 if k else 1.3,
                                       opacity=0.95))
        out.append(panel.clipped("".join(body)))
    for period in range(1, 9):
        x = 10 + 41 * (period - 1)
        out.append(f'<rect x="{x}" y="{size - 22}" width="10" height="3" '
                   f'fill="{PERIOD_COLORS[period - 1]}"/>')
        out.append(note(x + 13, size - 16, str(period), 11))
    out.append(note(8, 20, "whole $M$", 13))
    out.append(note(size + GAP + 8, 20, "a window above the rabbit", 13))
    out.append(note(size + GAP + 8, size - 8, r"curves: skeleton, period $\le 8$; glow: wild part", 11))
    out.append("</svg>")
    return "".join(out)


def fixed_word(q: int, bits: int = 128) -> list[int]:
    """The first `bits` digits of the fixed point of the substitution `0 -> 0^(q-1) 1`,
    `1 -> 0^(q-2) 1 0`: the blocks of the angles `1/(2^q - 1)` and `2/(2^q - 1)` that bound the wake
    of the `1/q` bulb."""
    word = [0]
    while len(word) < bits:
        word = [
            bit for b in word for bit in ([0] * (q - 1) + [1] if b == 0 else [0] * (q - 2) + [1, 0])
        ]
    return word[:bits]


def fixed_angle(q: int, bits: int = 128) -> float:
    """The external angle of the self-similar point `Z_q` of the tuning of the `1/q` bulb: the
    binary number with the digits `fixed_word(q)`. For `q = 2` it is the Thue-Morse constant
    `0.41245...`. The sum of the digits is exact in integers and rounded once."""
    return int("".join(map(str, fixed_word(q, bits))), 2) / 2**bits


def _hue(t: float) -> str:
    """A colour for the position `t` in `[0, 1]` of a traversal (the hue circle)."""
    import colorsys

    r, g, b = colorsys.hsv_to_rgb(t, 0.62, 1.0)
    return f"#{int(r * 255):02x}{int(g * 255):02x}{int(b * 255):02x}"


@lru_cache(maxsize=None)
def peano_picture() -> str:
    """A finite stage of the traversal of the boundary: the circle of angles on the left, the
    polygon through the cusp and the points `Z_q` (`q <= 8`) on the right, with the same colours.
    The vertex `Z_q` has the external angle `fixed_angle(q)`; the arc between the two angles of the
    real point `Z_2` is collapsed to that point."""
    from necklace import polygon, tower

    qs = sorted(tower_levels())
    upper = [fixed_angle(q) for q in reversed(qs)]  # u_8, ..., u_2
    lower = [1 - fixed_angle(q) for q in qs]  # 1 - u_2, ..., 1 - u_8
    stops = [0.0] + upper + lower + [1.0]  # the angles of the vertices, in order
    vertices = [complex(0.25, 0)] + [tower(q).limit for q in reversed(qs)]
    vertices += [tower(q).limit.conjugate() for q in qs] + [complex(0.25, 0)]
    size = 330
    out = [svg_open(2 * size + GAP, size, "The circle of angles and the polygon through the cusp "
                    "and the self-similar points of the towers, in the same colours")]
    cx, cy, radius = size / 2, size / 2 + 4, 118.0

    def on_circle(turns: float, r: float = radius) -> tuple[float, float]:
        a = 2 * math.pi * turns  # counterclockwise from the east
        return cx + r * math.cos(a), cy - r * math.sin(a)

    for i in range(len(stops) - 1):
        a0, a1 = stops[i], stops[i + 1]
        n = max(2, int(abs(a1 - a0) * 120))
        pts = " ".join(f"{x:.1f},{y:.1f}" for x, y in (on_circle(a0 + (a1 - a0) * s / n)
                                                       for s in range(n + 1)))
        out.append(f'<polyline points="{pts}" fill="none" stroke="{_hue(i / (len(stops) - 1))}" '
                   f'stroke-width="6" stroke-linecap="round"/>')
    names = (["cusp"] + [f"$Z_{{{q}}}$" for q in reversed(qs)]
             + [rf"$\overline{{Z}}_{{{q}}}$" for q in qs] + [""])
    for i, turns in enumerate(stops[:-1]):
        x, y = on_circle(turns)
        out.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="3.6" fill="#ffffff"/>')
        if names[i] in ("cusp", "$Z_{2}$", "$Z_{3}$", "$Z_{4}$", r"$\overline{Z}_{2}$",
                        r"$\overline{Z}_{3}$", r"$\overline{Z}_{4}$"):
            lx, ly = on_circle(turns, radius + 17)
            out.append(note(lx, ly + 4, names[i], 12, anchor="middle"))
    out.append(note(8, 20, "angles of the rays, in turns", 13))
    out.append(note(8, size - 8, r"$Z_2$: both angles $0.4124\ldots$ and $0.5875\ldots$ land at one "
                    "point", 11))
    panel = c_panel(complex(-0.7, 0), 1.45, size, 400, x0=size + GAP)
    out.append(panel.image())
    body = []
    for i in range(len(vertices) - 1):
        body.append(panel.line([vertices[i], vertices[i + 1]], _hue(i / (len(vertices) - 1)), 3.0,
                               opacity=0.95))
    for v in vertices[:-1]:
        body.append(panel.points([v], "#ffffff", 2.6))
    out.append(panel.clipped("".join(body)))
    out.append(note(size + GAP + 8, 20, "the polygon in the parameter plane", 13))
    out.append("</svg>")
    return "".join(out)


def tower_levels() -> tuple[int, ...]:
    from necklace import LEVELS

    return tuple(LEVELS)


@lru_cache(maxsize=None)
def copies_picture() -> str:
    """The towers of the `1/q` bulbs and their limits (the figure of the necklace statement)."""
    from necklace import global_svg

    return global_svg(330, compact=True)


# ---------------------------------------------------------------------------------------------
# The certified grid: crops of the map of the Progress page.
# ---------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Context:
    """What the pictures of the page need besides the code: the repository and the ledger rows
    (the certified regions of the map come from them)."""

    repo_root: Path
    rows: list


_GRID_CACHE: dict[tuple[str, int], str] = {}


def grid_crop(ctx: Context, box: tuple[float, float, float, float], x0: float = 0.0,
              size: int = PANEL) -> str:
    """The crop `box = (x0, x1, y0, y1)` (real and imaginary ranges) of the map of the certified
    regions as a nested SVG of the side `size` at `x0`; the colours are the masks of the ledger."""
    import progress_report as pr

    left, right, low, high = box
    gx0, gy0 = pr.grid_point(left, high)
    gx1, gy1 = pr.grid_point(right, low)
    crop = (int(gx0), int(gy0), math.ceil(gx1), math.ceil(gy1))
    elements = pr.map_painting(ctx.repo_root, ctx.rows, crop)
    w, h = crop[2] - crop[0], crop[3] - crop[1]
    return (
        f'<svg x="{x0}" y="0" width="{size}" height="{size}" '
        f'viewBox="{crop[0]} {crop[1]} {w} {h}" preserveAspectRatio="xMidYMid slice">'
        f'<rect x="{crop[0]}" y="{crop[1]}" width="{w}" height="{h}" fill="#07111f"/>'
        f'{"".join(elements)}</svg>'
    )


def grid_picture(ctx: Context) -> str:
    """Two crops of the map of the certified regions (the map of the page): the cusp of the cardioid
    and the seahorse valley. Every colour is the update that certified a region; the brown band is
    the unresolved layer of the depth-13 grid. The crops use the masks of the ledger."""
    key = (str(ctx.repo_root), len(ctx.rows))
    if key in _GRID_CACHE:
        return _GRID_CACHE[key]
    windows = ((0.12, 0.40, -0.14, 0.14, "the cusp of the cardioid"),
               (-0.85, -0.55, 0.0, 0.3, "the seahorse valley"))
    width, height = strip(2)
    out = [svg_open(width, height, "Two crops of the map of the certified regions: the cusp of "
                    "the cardioid and the seahorse valley", xlink=True)]
    for k, (x0, x1, y0, y1, name) in enumerate(windows):
        out.append(grid_crop(ctx, (x0, x1, y0, y1), x_of(k)))
        out.append(note(x_of(k) + 8, 20, name, 13))
    out.append(note(8, height - 8, "colors: the update that certified the cells; brown: "
                    "unresolved cells", 12))
    out.append("</svg>")
    _GRID_CACHE[key] = "".join(out)
    return _GRID_CACHE[key]


STATE_COLORS = (
    ("lean", "proved in Lean", "#7ee787"),
    ("published", "published", "#79c0ff"),
    ("provable", "provable", "#d2a8ff"),
    ("unclear", "unclear", "#ffd166"),
    ("open", "open", "#ff7b72"),
    ("false", "false", "#8b949e"),
)


@lru_cache(maxsize=None)
def foundations_picture() -> str:
    """Three statements of the library of the foundations, drawn exactly: geodesics and a
    hyperbolic circle of the Poincaré disc (circles orthogonal to the unit circle; the hyperbolic
    centre of a circle is off its Euclidean centre), the round annulus with its core geodesic of
    hyperbolic length 2π²/log R, and two paths of the disc between interleaved boundary points,
    which meet (the corollary of the Brouwer fixed point theorem)."""
    width, height = strip(3)
    rad = 88.0
    out = [svg_open(width, height, "Geodesics of the Poincaré disc, the core geodesic of a round "
                    "annulus, and two crossing paths between interleaved boundary points")]

    def pt(k: int, z: complex) -> str:
        return f"{x_of(k) + PANEL / 2 + rad * z.real:.1f},{PANEL / 2 + 6 - rad * z.imag:.1f}"

    def poly(k: int, zs: list[complex], color: str, w: float = 1.6, close: bool = False,
             dash: str = "") -> str:
        tag = "polygon" if close else "polyline"
        extra = f' stroke-dasharray="{dash}"' if dash else ""
        return (f'<{tag} points="{" ".join(pt(k, z) for z in zs)}" fill="none" stroke="{color}" '
                f'stroke-width="{w}"{extra}/>')

    def dot(k: int, z: complex, color: str, r: float = 3.2) -> str:
        x, y = pt(k, z).split(",")
        return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}"/>'

    def geodesic(a: float, b: float, n: int = 80) -> list[complex]:
        p, q = cmath.exp(1j * a), cmath.exp(1j * b)
        half = abs((b - a + math.pi) % (2 * math.pi) - math.pi) / 2
        if abs(half - math.pi / 2) < 1e-9:
            return [p + (q - p) * t / n for t in range(n + 1)]
        centre = (p + q) / abs(p + q) / math.cos(half)  # on the bisector of the short arc
        r = math.tan(half)
        t0, t1 = cmath.phase(p - centre), cmath.phase(q - centre)
        d = (t1 - t0 + math.pi) % (2 * math.pi) - math.pi
        return [centre + r * cmath.exp(1j * (t0 + d * t / n)) for t in range(n + 1)]

    unit = _circle(0j, 1.0, 160)
    # the Poincaré disc
    out.append(poly(0, unit, "#8b949e", 1.4, close=True))
    for a, b, color in ((0.3, 2.4, "#79c0ff"), (2.4, 4.3, "#79c0ff"), (4.3, 0.3, "#79c0ff"),
                        (1.2, 3.6, "#7ee787"), (-1.1, 1.9, "#d2a8ff")):
        out.append(poly(0, geodesic(a, b), color))
    a0, tt = 0.45 + 0.25j, math.tanh(0.9 / 2)
    centre = a0 * (1 - tt ** 2) / (1 - tt ** 2 * abs(a0) ** 2)
    radius = tt * (1 - abs(a0) ** 2) / (1 - tt ** 2 * abs(a0) ** 2)
    out.append(poly(0, _circle(centre, radius, 90), "#ffd166", 1.4, close=True, dash="4 3"))
    out.append(dot(0, a0, "#ffd166"))
    out.append(note(8, 20, "the Poincaré disc", 13))
    out.append(note(8, height - 8, r"geodesics; a circle of radius $0.9$ about $a$", 11))
    # the round annulus
    big = 1.0
    small = big / math.e ** 1.4
    core = math.sqrt(small * big)
    out.append(poly(1, _circle(0j, big, 160), "#8b949e", 1.4, close=True))
    out.append(poly(1, _circle(0j, small, 120), "#8b949e", 1.4, close=True))
    out.append(poly(1, _circle(0j, core, 140), "#ffd166", 2.0, close=True))
    for k in range(6):
        ray = cmath.exp(1j * (math.pi * k / 3 + 0.3))
        out.append(poly(1, [small * ray + (big - small) * ray * t / 20 for t in range(21)],
                        "#79c0ff", 1.0, dash="3 3"))
    out.append(note(x_of(1) + 8, 20, r"$1 < |z| < R$", 13))
    out.append(note(x_of(1) + 8, height - 8,
                    r"core $|z| = R^{1/2}$: length $2\pi^2/\log R$", 11))
    # interleaved paths
    out.append(poly(2, unit, "#8b949e", 1.4, close=True))
    pa, pb, pc, pd = (cmath.exp(1j * math.radians(t)) for t in (210, 30, 320, 140))

    def wiggle(p: complex, q: complex, amp: float, waves: float, n: int = 120) -> list[complex]:
        normal = (q - p) * 1j / abs(q - p)
        return [p + (q - p) * (t / n) + normal * amp * math.sin(math.pi * t / n)
                * math.sin(waves * math.pi * t / n) for t in range(n + 1)]

    path1, path2 = wiggle(pa, pb, 0.32, 3.0), wiggle(pc, pd, 0.28, 2.0)
    out.append(poly(2, path1, "#79c0ff", 1.8))
    out.append(poly(2, path2, "#7ee787", 1.8))
    meets = []
    for i in range(len(path1) - 1):
        for j in range(len(path2) - 1):
            p, r = path1[i], path1[i + 1] - path1[i]
            q, s = path2[j], path2[j + 1] - path2[j]
            den = r.real * s.imag - r.imag * s.real
            if abs(den) < 1e-14:
                continue
            u = ((q - p).real * s.imag - (q - p).imag * s.real) / den
            v = ((q - p).real * r.imag - (q - p).imag * r.real) / den
            if 0 <= u <= 1 and 0 <= v <= 1:
                meets.append(p + u * r)
    out += [dot(2, z, "#ff7b72", 3.6) for z in meets]
    for z, name in ((pa, "a"), (pc, "c"), (pb, "b"), (pd, "d")):
        out.append(dot(2, z, "#e6edf3", 3.0))
        x, y = pt(2, z * 0.86).split(",")
        out.append(note(float(x) - 4, float(y) + 4, f"${name}$", 12))
    out.append(note(x_of(2) + 8, 20, "interleaved paths meet", 13))
    out.append(note(x_of(2) + 8, height - 8, r"red: the points where they cross", 11))
    out.append("</svg>")
    return "".join(out)


def wave_picture(repo_root: Path) -> str:
    """The levels of the trees of Problems 4.3 and 4.4: for each level below the problem, the
    number of statements by the status that the search assigned (`problems.levels_profile`). A
    model diagram, not a picture of the plane: the width of a bar is a count."""
    from problems import levels_profile

    profile = levels_profile(repo_root)
    panels = (("p43", "Problem 4.3"), ("p44", "Problem 4.4"))
    width, height = strip(3)
    out = [svg_open(width, height, "The number of statements at each level of the trees of "
                    "Problems 4.3 and 4.4, by status")]
    half = (width - GAP) / 2
    for k, (key, name) in enumerate(panels):
        rows = profile[key]
        x0 = k * (half + GAP)
        out.append(f'<rect x="{x0:.1f}" y="0" width="{half:.1f}" height="{height}" '
                   'fill="#0f1a2e"/>')
        out.append(note(x0 + 8, 20, f"{name}: {len(rows) - 1} levels", 13))
        biggest = max(sum(r.values()) for r in rows)
        row_h = min(11.0, (height - 56) / len(rows))
        scale = (half - 70) / biggest
        for d, counts in enumerate(rows):
            y = 30 + d * row_h
            out.append(note(x0 + 8, y + row_h - 2, f"L{d}", 9))
            x = x0 + 34
            for state, label, color in STATE_COLORS:
                n = counts.get(state, 0)
                if not n:
                    continue
                w = n * scale
                out.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{w:.1f}" height="{row_h - 2:.1f}" '
                           f'fill="{color}"><title>L{d}: {n} {label}</title></rect>')
                x += w
            out.append(note(x + 4, y + row_h - 2, str(sum(counts.values())), 9))
    for j, (state, label, color) in enumerate(STATE_COLORS):
        x = 8 + 110 * j
        out.append(f'<rect x="{x}" y="{height - 20}" width="9" height="9" fill="{color}"/>')
        out.append(note(x + 13, height - 11, label, 10))
    out.append("</svg>")
    return "".join(out)


# ---------------------------------------------------------------------------------------------
# The registry: one picture for each object.
# ---------------------------------------------------------------------------------------------

PLANE_LABEL = {
    "c": "parameter plane",
    "z": "dynamical plane",
    "model": "model diagram",
}


@dataclass(frozen=True)
class Picture:
    key: str  # the key of the object in `typology.OBJECTS`
    plane: str  # a key of PLANE_LABEL
    title: str  # what is drawn, in a few words
    caption: str  # rich text: what the example shows and how it relates to the object
    draw: Callable[[Context], str]
    lean: tuple[str, ...] = ()  # Lean declarations that the object is made of (checked to exist)


PICTURES: tuple[Picture, ...] = (
    Picture(
        "assembly",
        "c",
        "five parameters and the class of each",
        "The dictionary gives each parameter a class and a tower. $i$ is a Misiurewicz parameter "
        "(finitely renormalizable, Lemma Y), $S$ is the Siegel parameter of the golden mean "
        "(neutral, Lemma N), $F$ and $Z_3$ are infinitely renormalizable of bounded type (satellite "
        "levels of relative period 2 and 3, Theorem 4.1). $U$ is the limit of the tower whose "
        "level $k$ is the $1/(k+1)$ satellite of level $k-1$: the relative periods "
        "$2,3,4,5,\\ldots$ are unbounded, and $U$ lies in neither the class of bounded type nor the "
        "class of quadratic growth, so it is a case of Problem 4.3 as the programme reads it (the "
        "two windows on the right show its first copies, of periods $6,24,120,\\ldots$). The "
        "classes anti-Molecule, quadratic growth and the virtual ones have no example here.",
        lambda ctx: assembly_picture(),
        ("mlc_of_programme", "mlc_iff_exists_programme"),
    ),
    Picture(
        "grid",
        "c",
        "crops of the map of the certified regions",
        "Two crops of the map above, at the cusp of the cardioid and in the seahorse valley. Each "
        "colour is the update that certified the cells; the brown band is the unresolved layer of "
        "the grid, whose area bounds the area of $\\partial M$. The cells are found by a search "
        "program and checked by the Lean kernel; no statement of the programme depends on them.",
        grid_picture,
    ),
    Picture(
        "tower",
        "c",
        "the nest of copies at the Feigenbaum point",
        "Three windows around the Feigenbaum point, each smaller than the previous one by the "
        "factor $\\delta=4.669\\ldots$; the centers of the components of period $2,4,8,\\ldots$ "
        "(dots) converge to it with the ratio $1/\\delta$ and the picture repeats. In the model "
        "the tower $M \\supset M_1 \\supset M_2 \\supset \\dots$ is the sequence of relative "
        "periods (here $2,2,2,\\ldots$) and of degenerations of the levels; the copies themselves "
        "are not constructed in Lean.",
        lambda ctx: tower_picture(),
        ("WidthTower.aPrioriBounds_of_bounded", "WidthTower.aPrioriBounds_of_jumpCap"),
    ),
    Picture(
        "extremal",
        "model",
        "the round annulus and the rectangle",
        "The two domains where a modulus is computed exactly: in the round annulus the radial "
        "segments have extremal length $\\log(R/r)/2\\pi$ and the circles around it "
        "$2\\pi/\\log(R/r)$ (reciprocal), in the rectangle the horizontal segments have "
        "$(x_1-x_0)/(y_1-y_0)$. The series and the parallel laws give Grötzsch's inequality.",
        lambda ctx: extremal_picture(),
        ("extLength_radialFamily", "extLength_circleFamily", "extLength_horizFamily",
         "extLength_series"),
    ),
    Picture(
        "nest",
        "c",
        "a round nest around the point $Z_3$",
        "A round model of a parameter nest: the annuli $A_0, A_1, A_2$ around $Z_3$, the "
        "self-similar point of the tuning of the $1/3$ bulb, in windows that are scaled by $\\rho$ "
        "and turned. They have equal moduli $\\log(1/|\\rho|)/2\\pi$, so the moduli add up to "
        "infinity and the pieces shrink to $Z_3$. The nest of the programme has connected pieces "
        "of $M$; here the annuli are round.",
        lambda ctx: nest_picture(),
        ("ConnectedNest.sum_extWidth_loops_le", "Geometry.transfer_iff_phaseParameter"),
    ),
    Picture(
        "pullback",
        "z",
        "a ring and its preimages under $f$, $f^2$, $f^3$",
        "The ring (amber) and its preimages under $f_c$, $f_c^2$, $f_c^3$ for the basilica "
        "$c=-1$: 2, 4 and 8 rings. Every point of the ring has exactly $2^p$ preimages under "
        "$f_c^p$, so the pullback has area multiplicity $2^p$ and the width of a family of curves "
        "is multiplied by at most $2^p$.",
        lambda ctx: pullback_picture(),
        ("extWidth_pullback_le", "extWidth_le_pow_two_mul_fc_iterate_of_loops"),
    ),
    Picture(
        "chart",
        "model",
        "a polar grid and its image under a $C^1$ chart",
        "The chart $\\varphi(w)=w+0.2\\bar w^2$ of an annulus and the images of small circles: "
        "ellipses with the axes $1\\pm0.4|w|$, so the dilatation is at most $1.4/0.6\\approx2.33$. "
        "A chart of dilatation at most $K$ multiplies the width of a family of curves by at "
        "most $K$, which is why such charts carry divergent moduli from one neighbourhood to "
        "another.",
        lambda ctx: chart_picture(),
        ("ConnectedNest.DivergentModuli.map", "QcEmbedding.of_holomorphic"),
    ),
    Picture(
        "collar",
        "z",
        "the Siegel disk of the golden mean",
        "The model of a collar. On the Siegel disk of the golden-mean quadratic polynomial, $f$ "
        "is a rotation in a conformal coordinate, so the invariant curves (rings) are round, and "
        "every annulus between two of them (amber) has dilatation 1 and modulus "
        "$\\log(R/r)/2\\pi$. A pseudo-Siegel disk is only almost invariant, so its annuli are "
        "quasi-round; Lemma G asks for collars of uniformly bounded dilatation and definite "
        "modulus, which is open.",
        lambda ctx: collar_picture(),
        ("IsCollar.ofReal_le_extWidth", "ConnectedNest.divergentModuli_of_collars"),
    ),
    Picture(
        "level",
        "z",
        "three levels of the Feigenbaum polynomial",
        "The restriction $f^{2^k}:U_k\\to V_k$ is quadratic-like: $U_k$ (solid) is the component "
        "of the preimage of the disk $V_k$ (dashed) that contains 0, and lies inside $V_k$; the "
        "windows are scaled by $\\alpha=2.5029\\ldots$ and the pictures repeat. A level of the tower in "
        "Lean is a pair, the filled set and its range domain, and the annulus between them "
        "carries the degeneration $W_k$.",
        lambda ctx: level_picture(),
        ("LevelTower", "LevelTower.largePeriodJumpCap_of_collars"),
    ),
    Picture(
        "stacking",
        "z",
        "Julia sets with two and three small Julia sets",
        "The centers of period 4 and 9 (the basilica of the basilica, the rabbit of the rabbit) "
        "have $p=2$ and $p=3$ small filled Julia sets. The rings are schematic round annuli "
        "around them, disjoint, so by the parallel law their moduli add up. Lemma D asks that "
        "the annulus of the deeper level contain such $p$ stacked annuli, with a loss at most "
        "linear in $p$.",
        lambda ctx: stacking_picture(),
        ("LevelTower.linearDichotomy_of_stacked", "extWidth_parallel_finset",
         "sum_extWidth_loopFamily_le"),
    ),
    Picture(
        "criterion",
        "c",
        "rings of equal modulus at the Misiurewicz point $i$",
        "The critical orbit of $c=i$ is $0,i,-1+i,-i,-1+i,\\dots$ and lands on a cycle of "
        "multiplier $4(1+i)$; $M$ is asymptotically self-similar there (Tan Lei), so the three "
        "windows, each scaled by $1/|4(1+i)|$ and turned, look the same and the rings have the "
        "same modulus. Divergent moduli give local connectivity at $c$ with a logarithmic bound "
        "on the depth.",
        lambda ctx: criterion_picture(),
        ("ConnectedNest.locallyConnectedAt_of_collars",
         "Geometry.locallyConnectedAt_of_collars_and_comparison"),
    ),
    Picture(
        "virtual",
        "z",
        "the hull of a Cantor set in the Julia set of $z^2-2$",
        "At $c=-2$ the filled Julia set is the segment $[-2,2]$. A Cantor set $A$ in it has the "
        "minimal connected hull $[\\min A,\\max A]$ in the segment, which contains the gaps of $A$. "
        "The survey's route to Problem 4.4 stores such hulls of the Cantor small Julia sets; "
        "the statement for every nest of hulls is false (the constant nest violates the "
        "separation estimate, checked in Lean at $c=-2$), so the nest has to be chosen.",
        lambda ctx: virtual_picture(),
        ("exists_minimal_connected_hull", "not_forall_virtualJuliaNest_separation_neg_two"),
    ),
    Picture(
        "dimension",
        "c",
        "the skeleton and the wild part of the boundary",
        "The boundaries of the hyperbolic components of period at most 8 (computed, colored by "
        "the period) over the boundary of $M$: countably many analytic curves, of dimension at "
        "most 1. What they do not cover (hairs, Misiurewicz points, limits of towers) is the "
        "wild part relative to this family; it has Hausdorff dimension 2 (Shishikura), so no "
        "countable family of curves covers the boundary.",
        lambda ctx: dimension_picture(),
        ("ShishikuraDimension.dimH_wildPart_eq_two", "ShishikuraDimension.not_countable_wildPart"),
    ),
    Picture(
        "peano",
        "c",
        "the circle of angles and a polygon through the boundary",
        "A finite stage of the traversal of the boundary. Left: the circle of external angles; the "
        "vertex $Z_q$ (the self-similar point of the $1/q$ bulb) has the angle given by the fixed "
        "point of a substitution of binary words, for $q=2$ the Thue–Morse constant $0.4124\\ldots$, "
        "and the arc between the two angles of the real point $Z_2$ collapses to it. Right: the "
        "polygon through the cusp and the points $Z_q$ in the same colours. A continuous "
        "traversal of the whole boundary exists exactly when $M$ is locally connected.",
        lambda ctx: peano_picture(),
        ("mlc_iff_peano", "mlc_iff_regularEpi"),
    ),
    Picture(
        "copies",
        "c",
        "the towers of the $1/q$ bulbs and their limits",
        "The figure of the necklace statement, below: the iterated tunings of the $1/q$ bulbs "
        "for $q\\le8$ (dots: centers; diamonds: the limits $Z_q$) and the closed polygon through "
        "the limits and the cusp.",
        lambda ctx: copies_picture(),
        ("Nest.exists_unique_limit", "exists_unique_limit_of_fat_cores",
         "TuningWords.eq_id_or_swap_of_inverse"),
    ),
    Picture(
        "wave",
        "model",
        "the levels of the trees of Problems 4.3 and 4.4",
        "Each bar counts the statements at one level below the problem, by the status that the "
        "search assigned: proved in Lean (an exact Lean proof is named on the node), published, "
        "provable, unclear, open or false. The levels below the lemmas of the programme are the "
        "decomposition: a statement is split into the statements that together imply it, and "
        "the Lean modules of the wave prove the splits and the leaves that they can.",
        lambda ctx: wave_picture(ctx.repo_root),
    ),
    Picture(
        "foundations",
        "z",
        "geodesics of the disc, the core of an annulus, crossing paths",
        "Three theorems of the library, drawn exactly. Left: geodesics of the Poincaré disc are "
        "arcs of circles orthogonal to the unit circle (an ideal triangle and two more), and a "
        "hyperbolic circle of radius $0.9$, whose hyperbolic centre $a$ lies off its Euclidean "
        "centre. Middle: the round annulus $1 < |z| < R$, whose core circle $|z| = R^{1/2}$ is the "
        "closed geodesic of hyperbolic length $2\\pi^2/\\log R$. Right: paths of the disc between "
        "interleaved boundary points $a, c, b, d$ meet (a corollary of Brouwer's fixed point "
        "theorem).",
        lambda ctx: foundations_picture(),
        ("Hyp.hypDist_triangle", "Hyp.isDiscAut_iff", "Hyp.core_geodesic",
         "Wind.interleaved_paths_meet_closedBall", "Wind.brouwer_closedBall"),
    ),
)
PICTURE = {picture.key: picture for picture in PICTURES}


def gallery_html(ctx: Context, facts: dict[str, dict[str, object]] | None = None) -> str:
    """The figures of the objects, one card each, grouped by the plane they are drawn in; the
    card of an object has the anchor `gal-<key>`. `facts` (see `typology.object_facts`) adds the
    size of the object, the update of its first milestone and the classes that depend on it."""
    from fold import fold_card
    from progress_report import esc, html_rich
    from typology import OBJECT

    def card(picture: Picture) -> str:
        obj = OBJECT[picture.key]
        lean = "".join(f"<code>{esc(name)}</code> " for name in picture.lean)
        line = ""
        if facts is not None:
            fact = facts[picture.key]
            parts = [esc(str(fact["size"]))]
            if fact["first"] is not None:
                parts.append(f"first milestone: update {fact['first']}")
            classes = fact["classes"]
            if classes is not None:
                parts.append(
                    "used by " + ", ".join(esc(c.split(" (")[0]) for c in classes)
                    if classes
                    else "no statement of the programme depends on it"
                )
            line = f'<span class="gal-facts">{" · ".join(parts)}</span>'
        return (
            f'<figure class="gal-card" id="gal-{picture.key}">'
            f'<div class="gal-fig">{picture.draw(ctx)}</div>'
            f'<figcaption><span class="gal-head"><b>{esc(obj.title)}</b> '
            f'<span class="chip gal-plane">{esc(PLANE_LABEL[picture.plane])}</span></span>'
            f'<span class="gal-ex">{html_rich(picture.title)}</span>'
            f'<span class="gal-note">{html_rich(picture.caption)}</span>{line}'
            f'{"<span class=gal-lean>" + lean + "</span>" if lean else ""}</figcaption></figure>'
        )

    groups = []
    for plane, label in PLANE_LABEL.items():
        cards = [card(p) for p in PICTURES if p.plane == plane]
        if cards:
            groups.append(
                fold_card(
                    f"sub-gal-{plane}",
                    f"{esc(label)} · {len(cards)} objects",
                    '<div class="gal">' + "".join(cards) + "</div>",
                    sub=True,
                )
            )
    return "".join(groups)
