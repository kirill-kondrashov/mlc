"""The necklace statement: iterated tunings of the 1/q bulbs, their limit points, and the claims.

The statement (traverse the boundary of M, record the little copies met, and take the limits of
the sequences of their centers) is made precise in `CLAIMS`. The windows that the figure uses are the
1/q bulbs of the main cardioid. For each q the iterated tuning of the window has centers `z_q^j`
(the center of the j-th iterate: `z_q^0 = 0`, `z_q^1` the center of the 1/q bulb, `z_q^2` the
center of the 1/q satellite of that component, and so on, of period `q^j`) and these converge to
the self-similar point `Z_q` of the tuning, a fixed point of `tau_w`.

The centers are computed by Newton's method. The root of a component is found by following the
multiplier of the attracting cycle from the center to the value `exp(2 pi i / q)` along an internal
ray, and the center of the satellite is the root of `f_c^{q n}(0)` that is nearest to that point.
The limits are Aitken extrapolations of the last three centers. This is a numerical illustration:
the Lean files `CopyChains.lean` and `TuningWords.lean` do not use it.

`CLAIMS` lists the parts of the statement with the proof of each in brief; the Progress page and the
report both read it, and `scripts/test_necklace.py` checks that every Lean name that it cites exists.
"""

from __future__ import annotations

import argparse
import cmath
import math
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from plane import Panel, c_panel, note, sub, svg_open

# The windows of the figure: the 1/q bulbs, with the number of iterations that are computed.
LEVELS = {2: 7, 3: 5, 4: 4, 5: 3, 6: 3, 7: 3, 8: 3}
# The centers of the 1/q bulbs themselves (one level) for the accumulation at the cusp.
ACCUMULATION = tuple(range(2, 15))
CUSP = 0.25 + 0j


def _orbit(c: complex, n: int) -> complex:
    z = 0j
    for _ in range(n):
        z = z * z + c
    return z


def centre_newton(c: complex, n: int, iterations: int = 80, tol: float = 1e-14) -> complex:
    """A root of `f_c^n(0)` by damped Newton iteration from the parameter `c`."""
    for _ in range(iterations):
        z = 0j
        d = 0j
        for _ in range(n):
            d = 2 * z * d + 1
            z = z * z + c
        if abs(z) < tol:
            return c
        step = z / d
        t = 1.0
        while t > 1e-6:
            if abs(_orbit(c - t * step, n)) < abs(z):
                break
            t *= 0.5
        c = c - t * step
        if abs(t * step) < tol:
            return c
    return c


def _cycle_state(c: complex, z0: complex, n: int):
    """`f_c^n(z0)`, its partial derivatives in `z0` and `c`, the multiplier `(f_c^n)'(z0)` and
    the partial derivatives of the multiplier."""
    z, a, b, D, Dz, Dc = z0, 1 + 0j, 0j, 1 + 0j, 0j, 0j
    for _ in range(n):
        Dz, Dc, D = 2 * (a * D + z * Dz), 2 * (b * D + z * Dc), 2 * z * D
        a, b = 2 * z * a, 2 * z * b + 1
        z = z * z + c
    return z, a, b, D, Dz, Dc


def bifurcation_point(c0: complex, n: int, p: int, q: int, steps: int = 80) -> complex:
    """The boundary point of the hyperbolic component of center `c0` and period `n` at which the
    attracting cycle has the multiplier `exp(2 pi i p / q)`: the multiplier is followed along an
    internal ray from `0` to `exp(2 pi i p / q)`, with Newton's method in `(z, c)`."""
    z, c = 0j, c0
    phase = cmath.exp(2j * math.pi * p / q)
    for k in range(1, steps + 1):
        mu = phase * (k / steps)
        for _ in range(30):
            zn, a, b, D, Dz, Dc = _cycle_state(c, z, n)
            e1, e2 = zn - z, D - mu
            if abs(e1) + abs(e2) < 1e-13:
                break
            # Cramer's rule for [[a - 1, b], [Dz, Dc]] (dz, dc) = (-e1, -e2)
            det = (a - 1) * Dc - b * Dz
            z += (-e1 * Dc + b * e2) / det
            c += (-(a - 1) * e2 + Dz * e1) / det
    return c


def exact_period(c: complex, n: int, tol: float = 1e-7) -> bool:
    """`f_c^n(0)` vanishes and no proper divisor of `n` makes it vanish."""
    if abs(_orbit(c, n)) > 1e-9:
        return False
    return all(abs(_orbit(c, d)) > tol for d in range(1, n) if n % d == 0)


def _solve_multiplier(c: complex, z: complex, n: int, mu: complex) -> tuple[complex, complex]:
    """Newton's method in `(z, c)` for a cycle `z` of period `n` of `f_c` with the multiplier `mu`,
    from the starting values `(z, c)`."""
    for _ in range(30):
        zn, a, b, D, Dz, Dc = _cycle_state(c, z, n)
        e1, e2 = zn - z, D - mu
        if abs(e1) + abs(e2) < 1e-13:
            break
        det = (a - 1) * Dc - b * Dz
        z += (-e1 * Dc + b * e2) / det
        c += (-(a - 1) * e2 + Dz * e1) / det
    return z, c


def boundary_curve(c0: complex, n: int, steps: int = 72) -> list[complex]:
    """The boundary of the hyperbolic component of center `c0` and period `n`, as `steps + 1` points
    of the closed curve `t -> c(t)` where the attracting cycle has the multiplier
    `exp(2 pi i t)`: the multiplier is followed from `0` to a point of the unit circle along an
    internal ray, and then around the circle (the points avoid the root, `t = 0`)."""
    if n == 1:
        mus = [cmath.exp(2j * math.pi * (k + 0.5) / steps) for k in range(steps)]
        return [mu / 2 - mu * mu / 4 for mu in mus + mus[:1]]
    t0 = 0.5 / steps
    z, c = 0j, c0
    for k in range(1, 61):
        z, c = _solve_multiplier(c, z, n, cmath.exp(2j * math.pi * t0) * (k / 60))
    points = [c]
    for k in range(1, steps):
        z, c = _solve_multiplier(c, z, n, cmath.exp(2j * math.pi * (k + 0.5) / steps))
        points.append(c)
    return points + points[:1]


def _aberth(roots, n: int):
    """Aberth's simultaneous refinement of all the roots of `c -> f_c^n(0)`, evaluating the
    polynomial and its derivative by the orbit (stabler than the coefficients)."""
    import numpy as np

    z = np.array(roots, dtype=complex)
    for _ in range(200):
        w = np.zeros_like(z)
        d = np.zeros_like(z)
        for _ in range(n):
            d = 2 * w * d + 1
            w = w * w + z
        ratio = w / d
        diff = z[:, None] - z[None, :]
        np.fill_diagonal(diff, 1.0)
        inv = 1.0 / diff
        np.fill_diagonal(inv, 0.0)
        step = ratio / (1.0 - ratio * inv.sum(axis=1))
        z = z - step
        if np.max(np.abs(step)) < 1e-15:
            break
    return z


@lru_cache(maxsize=None)
def component_centres(period: int) -> tuple[complex, ...]:
    """The centers of the hyperbolic components of exact period `period`: the roots of
    `f_c^period(0)` of that exact period, from the roots of the polynomial (numpy) refined by
    Aberth's method. Their number is the sum over the divisors `d` of `period` of
    `mu(period/d) 2^(d-1)`."""
    from numpy.polynomial import polynomial as P
    import numpy as np

    poly = np.array([0.0])
    for _ in range(period):
        poly = P.polyadd(P.polymul(poly, poly), [0.0, 1.0])
    found: list[complex] = []
    for root in _aberth(P.polyroots(poly), period):
        c = complex(root)
        if exact_period(c, period) and all(abs(c - other) > 1e-9 for other in found):
            found.append(c)
    return tuple(sorted(found, key=lambda value: (value.real, value.imag)))


def satellite_centre(c_prev: complex, n: int, q: int, p: int = 1) -> complex | None:
    """The center of the `p/q` satellite of the component of center `c_prev` and period `n`."""
    b = bifurcation_point(c_prev, n, p, q)
    radius = abs(b - c_prev)
    u = (b - c_prev) / radius
    best = None
    for kappa in (0.6, 0.4, 0.3, 0.2, 0.15, 0.1, 0.07, 0.05, 0.03, 0.02):
        cand = centre_newton(b + kappa * radius / q * u, n * q)
        if exact_period(cand, n * q) and abs(cand - b) < 0.9 * radius:
            if best is None or abs(cand - b) < abs(best - b):
                best = cand
        if best is not None and abs(best - b) < 0.5 * radius:
            break
    return best


@dataclass(frozen=True)
class Tower:
    """The iterated tuning of the 1/q bulb: the centers `z^0 = 0, z^1, z^2, ...` of period
    `q^j`, the limit `Z` (Aitken) and the last ratio of successive differences."""

    q: int
    centres: tuple[complex, ...]
    limit: complex
    ratio: complex

    @property
    def periods(self) -> tuple[int, ...]:
        return tuple(self.q**j for j in range(len(self.centres)))


@lru_cache(maxsize=None)
def tower(q: int) -> Tower:
    centres = [0j]
    n = 1
    for _ in range(LEVELS[q]):
        c = satellite_centre(centres[-1], n, q)
        if c is None:
            break
        centres.append(c)
        n *= q
    d1, d2 = centres[-2] - centres[-3], centres[-1] - centres[-2]
    limit = centres[-3] - d1 * d1 / (d2 - d1)
    return Tower(q, tuple(centres), limit, d2 / d1)


@lru_cache(maxsize=None)
def accumulation_centres() -> tuple[complex, ...]:
    """The centers of the 1/q bulbs, `q = 2, ..., 14`: they accumulate at the cusp `1/4`."""
    return tuple(satellite_centre(0j, 1, q) for q in ACCUMULATION)  # type: ignore[misc]


def polygon() -> list[complex]:
    """The closed polygon through the cusp and the limits `Z_q` in the order of the angles of their
    wakes: the wake of the 1/q bulb has the angles `1/(2^q - 1)` and `2/(2^q - 1)`, which decrease
    with `q`, so counterclockwise from the cusp the points come in the order `Z_8, ..., Z_2`, then
    the conjugates of `Z_3, ..., Z_8`."""
    qs = sorted(LEVELS)
    upper = [tower(q).limit for q in reversed(qs)]
    lower = [tower(q).limit.conjugate() for q in qs if q != 2]
    return [CUSP, *upper, *lower]


def wake_angles(q: int) -> tuple[float, float]:
    """The external angles of the two rays that land at the root of the 1/q bulb."""
    return 1 / (2**q - 1), 2 / (2**q - 1)


# ---------------------------------------------------------------------------------------------
# The figure.
# ---------------------------------------------------------------------------------------------

COLORS = {
    2: "#ffd166",
    3: "#ff7b72",
    4: "#7ee787",
    5: "#d2a8ff",
    6: "#ffa657",
    7: "#f778ba",
    8: "#e6edf3",
}


def _Panel(center: complex, half: float, size: int, max_iter: int, x0: int = 0,
           rotation: float = 0.0) -> Panel:
    """A square window of the parameter plane drawn as an image with an overlay."""
    return c_panel(center, half, size, max_iter, x0=x0, rotation=rotation)


_sub = sub
_note = note


def global_svg(size: int = 720, compact: bool = False) -> str:
    """The whole set with the towers of the 1/q bulbs: the centers `z_q^j` for `j >= 1` (dots), the
    limits `Z_q` (diamonds), the closed polygon through the limits and the cusp in the order of the
    angles of the wakes (dashed), and the centers of the 1/q bulbs, `q <= 14`, that accumulate at
    the cusp. The picture is symmetric under conjugation (the lower half is drawn fainter). The
    compact form has smaller labels and no notes, for a figure of a few hundred pixels."""
    towers = {q: tower(q) for q in sorted(LEVELS)}
    panel = _Panel(complex(-0.775, 0.0), 1.4, size, 400)
    big, small = (11, 12) if compact else (14, 18)
    out = [
        svg_open(size, size, "Towers of iterated tunings of the 1/q bulbs and their limit points"),
        panel.image(),
        panel.line(polygon(), "#ffffff", 1.4, "7 5", 0.65, close=True),
    ]
    acc = accumulation_centres()
    out.append(panel.points(acc, "#e6edf3", 2.4, 0.9))
    out.append(panel.points([c.conjugate() for c in acc], "#e6edf3", 2.4, 0.5))
    for q, t in towers.items():
        color = COLORS[q]
        path = [*t.centres[1:], t.limit]
        out.append(panel.line(path, color, 1.3, "", 0.9))
        out.append(panel.line([c.conjugate() for c in path], color, 1.0, "", 0.45))
        out.append(panel.points(t.centres[1:], color, 3.4))
        out.append(panel.points([c.conjugate() for c in t.centres[1:]], color, 2.6, 0.5))
        out.append(panel.star(t.limit, color))
        if q != 2:
            out.append(panel.star(t.limit.conjugate(), color, 5))
    out.append(panel.points([0j], "#e6edf3", 3.4))
    out.append(panel.label(0j, "$z_q^0 = 0$", dx=-30, dy=22, size=big))
    out.append(panel.star(CUSP, "#ffffff", 5))
    out.append(panel.label(CUSP, "cusp $1/4$", dx=10, dy=24, size=big))
    out.append(panel.label(towers[2].limit, "$Z_2$", dx=-8, dy=28, color=COLORS[2], size=small))
    for q in (3, 4, 5):
        out.append(panel.label(towers[q].limit, f"$Z_{q}$", dx=10, dy=-8, color=COLORS[q],
                               size=small))
    if not compact:
        out.append(_note(14, 26, "dots: centers $z_q^j$ of the iterated tuning of the $1/q$ bulb", 14))
        out.append(_note(14, 46, "diamonds: limits $Z_q$; dashed: polygon through them", 14))
        out.append(_note(14, 66, r"white dots: the centers of the $1/q$ bulbs, $q \le 14$", 14))
    out.append("</svg>")
    return "".join(out)


def zoom_svg(size: int = 430, gap: int = 12, base: float = 0.13) -> str:
    """Two windows around `Z_3` that show the self-similarity: on the left `M - Z_3` in the window
    of half-side `base`, on the right the same set divided by `rho`, the last ratio of successive
    differences of the centers (the window has the half-side `|rho| * base` and is turned by
    `arg rho`). The center `z_3^1` of the left window and `z_3^2` of the right one lie at the same
    place of their windows, as the centers spiral into `Z_3`."""
    t3 = tower(3)
    z3, rho = t3.limit, t3.ratio
    left = _Panel(z3, base, size, 1500)
    right = _Panel(z3, base * abs(rho), size, 2500, x0=size + gap, rotation=cmath.phase(rho))
    out = [
        svg_open(2 * size + gap, size, "Two windows around the limit point Z3 of the tuning of the "
                 "1/3 bulb that show the self-similarity of the set at that point"),
        left.image(),
        right.image(),
    ]
    out.append(left.line([t3.centres[1], t3.centres[2], z3], COLORS[3], 1.3, "", 0.95))
    out.append(left.points(t3.centres[1:3], COLORS[3], 4.4))
    out.append(left.label(t3.centres[1], "$z^1$", dx=9, dy=-7, color=COLORS[3], size=17))
    out.append(left.label(t3.centres[2], "$z^2$", dx=-26, dy=-8, color=COLORS[3], size=17))
    out.append(left.star(z3, COLORS[3], 8))
    out.append(left.label(z3, "$Z_3$", dx=12, dy=24, color=COLORS[3], size=19))
    out.append(right.line([t3.centres[2], t3.centres[3], z3], COLORS[3], 1.3, "", 0.95))
    out.append(right.points(t3.centres[2:4], COLORS[3], 4.4))
    out.append(right.label(t3.centres[2], "$z^2$", dx=9, dy=-7, color=COLORS[3], size=17))
    out.append(right.label(t3.centres[3], "$z^3$", dx=-26, dy=-8, color=COLORS[3], size=17))
    out.append(right.star(z3, COLORS[3], 8))
    out.append(_note(12, 24, f"$M - Z_3$, half-width {base:g}", 15))
    out.append(_note(right.x0 + 12, 24, r"$(M - Z_3)/\rho$: half-width "
                     f"{base * abs(rho):.4f}, turned by {math.degrees(cmath.phase(rho)):+.1f}°", 15))
    out.append(
        _note(size + gap / 2, size - 14,
              rf"$\rho = {rho.real:+.4f}\,{rho.imag:+.4f}\,i$,  $|\rho| = {abs(rho):.4f}$", 15,
              anchor="middle")
    )
    out.append("</svg>")
    return "".join(out)


def tower_table() -> list[dict[str, object]]:
    """One row per tower for the tables: the first centers, the limit and the last ratio."""
    rows = []
    for q in sorted(LEVELS):
        t = tower(q)
        rows.append(
            {
                "q": q,
                "levels": len(t.centres) - 1,
                "limit": t.limit,
                "ratio": t.ratio,
                "modulus": abs(t.ratio),
                "angle": math.degrees(cmath.phase(t.ratio)),
                "wake": wake_angles(q),
            }
        )
    return rows


# ---------------------------------------------------------------------------------------------
# The statement: its parts, the proof of each in brief, and the Lean names that carry them.
# ---------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Claim:
    label: str  # `(N1)`
    title: str  # a few words
    statement: str  # the exact statement
    proof: str  # the proof in brief
    status: str  # lean | mixed | literature | derived | open
    lean: tuple[str, ...] = ()  # the Lean names that carry the formal part


STATUS_LABEL = {
    "lean": "checked in Lean",
    "mixed": "partly checked in Lean",
    "literature": "from the literature",
    "derived": "derived here, not formalized",
    "open": "open",
}

LEAD = (
    "Traverse $\\partial M$, record the little copies of $M$ in the order met, and take the limits "
    "of the sequences of their centers."
)

SETTING = (
    "A window is a hyperbolic component $W$ of $M$ other than the main cardioid, of period "
    "$\\operatorname{per}W$, with root angles $\\theta_W^-<\\theta_W^+$ and center $c_W$. "
    "It is the center of a little copy $M_W\\subset M$ of $M$ (tuning, Douady–Hubbard), and "
    "$\\tau_W\\colon M\\to M_W$ with $\\tau_W(0)=c_W$ is its tuning. A chain is a sequence "
    "of windows $W_1,W_2,\\dots$ with $M_{W_{j+1}}\\subsetneq M_{W_j}$."
)

CLAIMS: tuple[Claim, ...] = (
    Claim(
        "(N0)",
        "Enumeration",
        "The windows are enumerated by $\\mathbb N$ in the order of $(\\operatorname{per}W,\\theta_W^-)$, "
        "and the cyclic order of the angles $\\theta_W^\\pm$ is the order of the traversal of "
        "$\\partial M$. A continuous traversal of $\\partial M$ exists exactly when $M$ is locally "
        "connected.",
        "There are finitely many windows of each period (the roots of $f_c^{p}(0)$), so the key "
        "(period, angle) is injective into $\\mathbb N$. The root angles are dense in the circle, "
        "so no window is the first one met after a given angle, and the order of encounter is "
        "the order by period. A continuous traversal is the Carathéodory loop of $\\partial M$.",
        "mixed",
        ("not_exists_first_of_dense", "encounterIndex_injective", "mlc_iff_peano"),
    ),
    Claim(
        "(N1)",
        "Convergence",
        "For every chain the centers $c_{W_j}$ converge. For one window $w$, "
        "$\\tau_w^{\\,j}(0)\\to Z_w$, the unique fixed point of $\\tau_w$, and $Z_{w^k}=Z_w$.",
        "A nest of compact sets has a one-point kernel exactly when its diameters tend to $0$, and "
        "then every sequence $z_j\\in M_{W_j}$ converges to that point. For the iterates of one "
        "window all relative periods equal $\\operatorname{per}w$, so the combinatorics has bounded "
        "type, a priori bounds and MLC hold (Dudko–Lyubich, Theorem 4.1 of the survey), the nest "
        "shrinks, and the tuning has the unique fixed point $Z_w$. For an arbitrary chain the "
        "shrinking is Yoccoz's reduction (2.1): it is MLC. The shrinking cannot be dropped: an "
        "injective continuous self-map of the square with nested images and a fixed point can "
        "have orbits that do not converge.",
        "mixed",
        (
            "tendsto_diam_zero_iff",
            "exists_unique_limit",
            "isConnected_compl_iInter",
            "exists_unique_fixedPoint_of_shrinking",
            "not_tendsto_orbit_skewSquare",
        ),
    ),
    Claim(
        "(N2)",
        "The figure",
        "$Z=\\{Z_w\\}$ is a countable dense subset of $\\partial M$. For every $N$ the finite set "
        "$Z_N=\\{Z_w:\\operatorname{per}w\\le N\\}$, joined in the order of the angles of the "
        "wakes, is a closed polygon $P_N$; the polygons are the finite stages of the figure.",
        "Every boundary point is a limit of little copies of $M$ (Kawahira–Kisaka, 2025), and "
        "every copy contains its point $Z_w$, which lies on $\\partial M$ as the limit of the "
        "roots of a shrinking nest; hence $Z$ is dense in $\\partial M$ (a deduction from "
        "published results). $Z_N$ is finite because each period has finitely many windows. In "
        "the picture the angles $1/(2^q-1)$ of the wakes of the $1/q$ bulbs are monotone in "
        "$q$, which fixes the order of the vertices.",
        "derived",
        ("finite_large_iff_exists_period",),
    ),
    Claim(
        "(N3)",
        "Symmetry",
        "The Euclidean similarities of $\\mathbb C$ that preserve $\\partial M$ form the group "
        "$\\{\\mathrm{id},z\\mapsto\\bar z\\}\\cong C_2$. The tunings form a monoid whose only "
        "unit is $1$; in Douady's model (a tuning is a substitution of binary words) the "
        "invertible substitutions are the identity and the exchange of the digits, that is, "
        "$\\theta\\mapsto 1-\\theta$.",
        "A similarity that preserves $\\partial M$ preserves $M$ and its area, so it is an "
        "isometry that fixes the centroid, and the point of $M$ farthest from the centroid is "
        "the tip $-2$; only the identity and the conjugation remain (derived here). The image of "
        "a tuning is a proper copy, so a tuning is not surjective and a unit is trivial; "
        "conjugation carries $Z_w$ to $Z_{\\bar w}$. The full group of homeomorphisms of $M$ is "
        "much larger and does not preserve the centers; scalings exist only asymptotically at "
        "each $Z_w$ (McMullen, Tan Lei).",
        "mixed",
        (
            "units_eq_one_of_proper_copies",
            "smul_fixed_of_equivariant",
            "eq_id_or_swap_of_inverse",
            "card_units",
        ),
    ),
    Claim(
        "(N4)",
        "Equivalence with MLC",
        "(N1) for all chains $\\iff$ MLC, and each is equivalent to: for every $\\varepsilon>0$ "
        "only finitely many little copies of $M$ have diameter at least $\\varepsilon$.",
        "(N1 for all chains $\\Rightarrow$ MLC) is Yoccoz's reduction, equation (2.1) of the survey. "
        "(MLC $\\Rightarrow$ N1) Under MLC the landing map of the rays is uniformly continuous, "
        "and the tuned angles of a window of period $p$ lie within $2^{-p}$ of the two root "
        "angles, which land together, so $\\operatorname{diam}M_W\\to0$ with the period; finitely "
        "many windows have a given period, so only finitely many copies are large, and then "
        "every chain is constant or shrinks. Conjecture 1.2 of the survey (the area of a window "
        "is comparable to the square of the diameter of its copy) gives the finiteness by "
        "packing disjoint cores. The equivalence of MLC with the shrinking of all nests of copies of $M$ "
        "is proved in Lean in both directions (theorem necklace_iff_locallyConnected of the library "
        "MlcUnconditional), and so is the shrinking itself, with the estimates of the external proof of "
        "MLC; the finiteness is checked for the primitive copies (theorem finite_large_primitive).",
        "mixed",
        (
            "finite_large_of_fat_cores",
            "exists_unique_limit_of_fat_cores",
            "finite_large_iff_exists_period",
            "finite_large_iff_chains_shrink",
            "tendsto_diam_zero_iff_volume_kernel_zero",
        ),
    ),
    Claim(
        "(N5)",
        "Fast and generic words",
        "For every finite word $u$ and every $n$ there is $\\delta(u,n)>0$ such that "
        "$\\operatorname{diam}M_v<\\delta(u,n)$ implies $\\operatorname{diam}M_{uv}<1/(n+1)$. "
        "A chain that infinitely often appends a window $v$ with "
        "$\\operatorname{diam}M_v<\\delta(u,n)$ after its prefix $u$ shrinks, and its centers "
        "converge. If the windows of a family $S$ have copies of arbitrarily small diameter, the "
        "chains over $S$ that shrink form a residual subset of $S^{\\mathbb N}$.",
        "The tuning $\\tau_u$ is continuous (Douady–Hubbard), hence uniformly continuous on the "
        "compact set $M$; this gives $\\delta(u,n)$. The diameters of a nest decrease, so one "
        "step below the threshold at a level $n\\ge N$ makes every later copy smaller than "
        "$1/(N+1)$. The words that reach diameter $1/(k+1)$ form an open set (the condition reads "
        "a finite prefix) that is dense (append a small window after any prefix); the shrinking "
        "words contain the intersection over $k$. For the $p/q$-satellites the small copies are "
        "given by the Yoccoz bound $\\operatorname{diam}L_{p/q}=O(1/q)$. The threshold is not "
        "effective, so Problem 4.3 is needed only on the slow words.",
        "mixed",
        (
            "exists_diam_copyOf_mul_lt",
            "tendsto_diam_of_frequently_fast",
            "exists_limit_of_frequently_fast",
            "shrinking_mem_residual",
            "convergent_centre_mem_residual",
        ),
    ),
    Claim(
        "(N6)",
        "Zero or one",
        "Whether a chain shrinks does not depend on its first windows. Hence either every chain "
        "over a family $S$ of windows shrinks or the chains that do not are dense in "
        "$S^{\\mathbb N}$, and for independent random windows the probability that the chain "
        "shrinks is $0$ or $1$.",
        "The tuning $\\tau_u$ is a homeomorphism of $M$ onto its copy (Douady–Hubbard), so the "
        "diameters of $\\tau_u(K_n)$ tend to $0$ exactly when those of the nest $K_n$ do. A bad "
        "chain placed after any finite word stays bad, which gives the density. The set of the "
        "shrinking chains is a measurable tail event, and Kolmogorov's law applies.",
        "mixed",
        (
            "shrinking_drop_iff",
            "shrinking_forall_or_dense_compl",
            "shrinking_eq_iInter_reaches",
            "shrinking_measure_zero_or_one",
        ),
    ),
)


def claims_lean_names() -> list[str]:
    return [name for claim in CLAIMS for name in claim.lean]


def _number(value: float, digits: int = 6) -> str:
    """A signed decimal with a clean zero (no `-0.000000` from a rounding residue)."""
    text = f"{value:+.{digits}f}"
    return text.replace("-0." + "0" * digits, "+0." + "0" * digits)


# ---------------------------------------------------------------------------------------------
# HTML and TeX.
# ---------------------------------------------------------------------------------------------


def necklace_card_html() -> str:
    """The card of the Progress page: the statement, the proof in brief, the figures."""
    from fold import fold_card
    from progress_report import esc, html_rich

    items = []
    for claim in CLAIMS:
        names = "".join(f"<code>{esc(name)}</code> " for name in claim.lean)
        items.append(
            '<li class="nk-claim">'
            f'<div class="nk-head"><b>{esc(claim.label)} {esc(claim.title)}</b>'
            f'<span class="nk-tag {claim.status}">{esc(STATUS_LABEL[claim.status])}</span></div>'
            f'<p class="nk-stmt">{html_rich(claim.statement)}</p>'
            f'<p class="nk-proof"><span class="nk-pf">Proof in brief.</span> '
            f"{html_rich(claim.proof)}</p>"
            f'{"<div class=nk-lean>Lean: " + names + "</div>" if names else ""}</li>'
        )
    numbers = "".join(
        f"<tr><td>{r['q']}</td><td>{r['levels']}</td>"
        f"<td>{_number(r['limit'].real)} {_number(r['limit'].imag)}i</td>"
        f"<td>{r['modulus']:.4f}</td><td>{_number(r['angle'], 1)}°</td>"
        f"<td>1/{2 ** r['q'] - 1}, 2/{2 ** r['q'] - 1}</td></tr>"
        for r in tower_table()
    )
    data = fold_card(
        "sub-necklace-data",
        "Numerical data of the towers",
        '<p class="p-foot">The limit is an Aitken extrapolation of the last three centers; '
        f"{html_rich('$\\rho$')} is the last ratio of successive differences.</p>"
        '<div class="table-wrap"><table class="ctable nk-table"><thead><tr>'
        f"<th>{html_rich('$q$')}</th><th>levels</th><th>{html_rich('$Z_q$')}</th>"
        f"<th>{html_rich('$|\\rho|$')}</th><th>{html_rich('$\\arg\\rho$')}</th>"
        "<th>angles of the wake</th></tr></thead><tbody>"
        + numbers
        + "</tbody></table></div>",
        sub=True,
        opened=False,
    )
    caption = html_rich(
        "The figures show the iterated tunings of the $1/q$ bulbs: the centers $z_q^j$ of period "
        "$q^j$ (dots) converge to the self-similar point $Z_q$ (diamonds), the dashed polygon "
        "runs through the limits in the order of the angles of their wakes, and the bulbs "
        "accumulate at the cusp. On the right the centers spiral into $Z_3$. The pictures are "
        "numerical illustrations that the Lean proofs do not use."
    )
    body = (
        f'<p class="p-foot ty-lead">{html_rich(LEAD)}</p>'
        f'<p class="nk-setting">{html_rich(SETTING)}</p>'
        f'<ol class="nk-claims">{"".join(items)}</ol>'
        f'<p class="p-foot">{caption}</p>'
        f'<div class="nk-wrap">{global_svg()}</div>'
        f'<div class="nk-wrap nk-zoom">{zoom_svg()}</div>' + data
    )
    return fold_card("sec-necklace", "The necklace statement", body, "p-necklace")


def _tex_item(claim: Claim) -> str:
    from progress_report import tex_escape, tex_rich

    names = ", ".join(r"\texttt{" + tex_escape(name) + "}" for name in claim.lean)
    lean = (
        r"\par\smallskip\noindent{\footnotesize Lean: " + names + ".}" if claim.lean else ""
    )
    return (
        rf"\item \textbf{{{tex_escape(claim.label)} {tex_rich(claim.title)}}}"
        rf"\hfill\textit{{[{STATUS_LABEL[claim.status]}]}}"
        "\n"
        rf"\\ {tex_rich(claim.statement)}"
        "\n"
        rf"\par\smallskip\noindent\textit{{Proof in brief.}} {tex_rich(claim.proof)}{lean}"
    )


def necklace_tex() -> tuple[str, str]:
    """The TeX of the appendix: the parts of the statement as a list, and the table of the towers.
    The table is a whole `tabularx` environment, so that `\\input` can place it anywhere."""
    items = "\n".join(_tex_item(claim) for claim in CLAIMS)
    rows = []
    for r in tower_table():
        q = int(r["q"])
        limit = r["limit"]
        rows.append(
            " & ".join(
                [
                    str(q),
                    str(r["levels"]),
                    f"${_number(limit.real)}{_number(limit.imag)}\\,i$",
                    f"{r['modulus']:.4f}",
                    f"${_number(r['angle'], 1)}^{{\\circ}}$",
                    rf"$\frac{{1}}{{{2**q - 1}}},\ \frac{{2}}{{{2**q - 1}}}$",
                ]
            )
            + r" \\"
        )
    table = "\n".join(
        [
            r"\begin{tabularx}{\linewidth}{@{}rrXrrl@{}}",
            r"\toprule",
            r"$q$ & levels & $Z_q$ & $|\rho|$ & $\arg\rho$ & angles of the wake \\",
            r"\midrule",
            *rows,
            r"\bottomrule",
            r"\end{tabularx}",
        ]
    )
    from progress_report import tex_rich

    return (
        "% Generated by scripts/necklace.py; do not edit.\n"
        + tex_rich(SETTING) + "\n\n"
        r"\begin{itemize}[label={},leftmargin=*,itemsep=8pt]" + "\n"
        + items
        + "\n"
        r"\end{itemize}" + "\n"
    ), "% Generated by scripts/necklace.py; do not edit.\n" + table + "\n"


def write_necklace_assets(output_dir: Path) -> None:
    """The two figures (for the conversion to PDF) and the two TeX files of the appendix."""
    output_dir.mkdir(parents=True, exist_ok=True)
    (output_dir / "progress_necklace_global.svg").write_text(global_svg(), encoding="utf-8")
    (output_dir / "progress_necklace_zoom.svg").write_text(zoom_svg(), encoding="utf-8")
    claims, towers = necklace_tex()
    (output_dir / "progress_necklace_claims.tex").write_text(claims, encoding="utf-8")
    (output_dir / "progress_necklace_towers.tex").write_text(towers, encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    write_necklace_assets(args.output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
