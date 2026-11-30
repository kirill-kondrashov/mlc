"""The necklace statement: iterated tunings of the 1/q bulbs, their limit points, and the claims.

A draft statement (traverse the boundary of M, record the little copies met, and take the limits of
the sequences of their centers) is made precise here. The windows that the figure uses are the
1/q bulbs of the main cardioid. For each q the iterated tuning of the window has centers `z_q^j`
(the center of the j-th iterate: `z_q^0 = 0`, `z_q^1` the center of the 1/q bulb, `z_q^2` the
center of the 1/q satellite of that component, and so on, of period `q^j`) and these converge to
the self-similar point `Z_q` of the tuning, a fixed point of `tau_w`.

The centers are computed by Newton's method. The root of a component is found by following the
multiplier of the attracting cycle from the center to the value `exp(2 pi i / q)` along an internal
ray, and the center of the satellite is the root of `f_c^{q n}(0)` that is nearest to that point.
The limits are Aitken extrapolations of the last three centers. This is a numerical illustration:
the Lean files `CopyChains.lean` and `TuningWords.lean` do not use it.

`CLAIMS` is the table of the parts of the draft with their verdicts; the Progress page and the
report both read it, and `scripts/test_necklace.py` checks that every Lean name that it cites exists.
"""

from __future__ import annotations

import argparse
import cmath
import math
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path

from plane import Panel, c_panel, note, sub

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


def satellite_centre(c_prev: complex, n: int, q: int) -> complex | None:
    """The center of the 1/q satellite of the component of center `c_prev` and period `n`."""
    b = bifurcation_point(c_prev, n, 1, q)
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
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {size} {size}" class="nk-fig" '
        f'role="img" aria-label="Towers of iterated tunings of the 1/q bulbs and their limit '
        f'points">',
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
    out.append(panel.label(0j, "z⁰ = 0", dx=-26, dy=22, size=big))
    out.append(panel.star(CUSP, "#ffffff", 5))
    out.append(panel.label(CUSP, "cusp 1/4", dx=10, dy=24, size=big))
    out.append(panel.label(towers[2].limit, "Z₂", dx=-8, dy=28, color=COLORS[2], size=small))
    for q in (3, 4, 5):
        out.append(panel.label(towers[q].limit, f"Z{_sub(q)}", dx=10, dy=-8, color=COLORS[q],
                               size=small))
    if not compact:
        out.append(_note(14, 26, "dots: centers z_q^j of the iterated tuning of the 1/q bulb", 14))
        out.append(_note(14, 46, "diamonds: limits Z_q; dashed: polygon through them", 14))
        out.append(_note(14, 66, "white dots: the centers of the 1/q bulbs, q ≤ 14", 14))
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
        f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {2 * size + gap} {size}" '
        f'class="nk-fig" role="img" aria-label="Two windows around the limit point Z3 of the '
        f'tuning of the 1/3 bulb that show the self-similarity of the set at that point">',
        left.image(),
        right.image(),
    ]
    out.append(left.line([t3.centres[1], t3.centres[2], z3], COLORS[3], 1.3, "", 0.95))
    out.append(left.points(t3.centres[1:3], COLORS[3], 4.4))
    out.append(left.label(t3.centres[1], "z¹", dx=9, dy=-7, color=COLORS[3], size=17))
    out.append(left.label(t3.centres[2], "z²", dx=-26, dy=-8, color=COLORS[3], size=17))
    out.append(left.star(z3, COLORS[3], 8))
    out.append(left.label(z3, "Z₃", dx=12, dy=24, color=COLORS[3], size=19))
    out.append(right.line([t3.centres[2], t3.centres[3], z3], COLORS[3], 1.3, "", 0.95))
    out.append(right.points(t3.centres[2:4], COLORS[3], 4.4))
    out.append(right.label(t3.centres[2], "z²", dx=9, dy=-7, color=COLORS[3], size=17))
    out.append(right.label(t3.centres[3], "z³", dx=-26, dy=-8, color=COLORS[3], size=17))
    out.append(right.star(z3, COLORS[3], 8))
    out.append(_note(12, 24, f"M − Z₃, half-width {base:g}", 15))
    out.append(_note(right.x0 + 12, 24, "(M − Z₃)/ρ: half-width "
                     f"{base * abs(rho):.4f}, turned by {math.degrees(cmath.phase(rho)):+.1f}°", 15))
    out.append(
        _note(size + gap / 2, size - 14,
              f"ρ = {rho.real:+.4f} {rho.imag:+.4f}i,  |ρ| = {abs(rho):.4f}", 15, anchor="middle")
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
# The claims: the parts of the draft and what each of them is.
# ---------------------------------------------------------------------------------------------


@dataclass(frozen=True)
class Claim:
    part: str  # the part of the draft, in its words
    verdict: str  # one line
    text: str  # the analysis
    status: str  # lean | literature | derived | open | false
    lean: tuple[str, ...] = ()  # the Lean names that carry the formal part


STATUS_LABEL = {
    "lean": "checked in Lean",
    "mixed": "partly checked in Lean",
    "literature": "from the literature",
    "derived": "derived here, not formalized",
    "open": "open",
    "false": "false as stated",
}

CLAIMS: tuple[Claim, ...] = (
    Claim(
        "Traverse the boundary clockwise from a good point of a countable set",
        "meaningful as an order of angles; a continuous traversal is MLC",
        "The circle of external angles is cyclically ordered, so the starting angle can be any "
        "angle and the sense of the walk is a convention. The rays of the rational angles land "
        "(periodic angles at the roots of hyperbolic components, preperiodic angles at "
        "Misiurewicz parameters), and distinct angles can land at one point: the walk goes "
        "through angles, and through points after the angles that land together are identified. "
        "A continuous traversal of the boundary, the Carathéodory loop, exists exactly when $M$ "
        "is locally connected.",
        "literature",
        ("mlc_iff_peano",),
    ),
    Claim(
        "The first mini-copy met",
        "false as stated; an enumeration by period repairs it",
        "The angles of the roots of the copies are dense in the circle (the periodic angles are "
        "dense, and each lands at a root); for example the $1/q$ bulbs accumulate at the cusp "
        "$1/4$ as $q\\to\\infty$. Hence no copy is the first one met after a starting angle. "
        "There are finitely many hyperbolic components of each period, so listing the copies by "
        "period, and by angle within a period, enumerates all of them by the natural numbers: "
        "this is the repair.",
        "false",
        ("not_exists_first_of_dense", "encounterIndex_injective"),
    ),
    Claim(
        "The sequences of centers $z_i^j$ converge to points $Z_i$",
        "true for the iterates of one window; for every nest it is MLC",
        "Let $z_w^j$ be the center of the $j$-th iterate of the tuning of a window $w$. The "
        "relative periods of this nest all equal the period of $w$, so it has bounded type, and "
        "Theorem 4.1 of the survey (Dudko–Lyubich, MLC at Feigenbaum points) gives a priori "
        "bounds and MLC for such combinatorics; in the form (2.1) of Yoccoz's reduction this "
        "says that the nest shrinks, so $z_w^j$ converges to the fixed point $Z_w$ of the "
        "tuning, and $Z_{w^k}=Z_w$ (published; the reading of Theorem 4.1 as the shrinking of "
        "the nest is ours). For the nest along an arbitrary sequence of windows the same "
        "statement is (2.1), that is, MLC. Lean proves the topology: the centers of a nest "
        "converge exactly when the diameters of its copies tend to 0, and then to the only "
        "point of the kernel; the kernel of a nest of full continua is a full continuum; and "
        "shrinking cannot be dropped, since an injective continuous map of the square with "
        "nested images and a fixed point can have orbits that do not converge.",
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
        "The points $Z_i$ form a figure $Z$, a closed polyhedron",
        "a countable dense set; its finite stages are polygons",
        "The set $Z=\\{Z_w\\}$ is countable and infinite. Every point of $\\partial M$ is a limit "
        "of small copies of $M$ (Kawahira–Kisaka, 2025), each copy contains its point $Z_w$, and "
        "$Z_w\\in\\partial M$ since it is the limit of the roots of the copies of its nest, "
        "which shrink; so $Z$ is dense in the boundary (a deduction from published results). "
        "Its closure is the boundary, which has Hausdorff dimension 2, and $Z$ itself is no "
        "polyhedron. The points with $w$ of period at most $N$ form a finite set, and the polygon "
        "through them in the order of the angles of their wakes is closed. The figure shows the "
        "polygon through the cusp and the points $Z_q$ of the $1/q$ bulbs for $q\\le 8$; the "
        "angles $1/(2^q-1)$ of their wakes are monotone in $q$, which fixes the order of the "
        "vertices.",
        "derived",
        ("finite_large_iff_exists_period",),
    ),
    Claim(
        "Symmetries described by a group $G$",
        "the cyclic group of order 2 (conjugation); the tunings form a monoid whose only unit "
        "is the identity",
        "Complex conjugation carries the window $w$ to the conjugate window and $Z_w$ to its "
        "conjugate. The only Euclidean similarities that preserve $M$, hence the closure of $Z$, "
        "are the identity and conjugation (derived: such a similarity preserves the area, so it "
        "is an isometry that fixes the centroid of $M$, and the point of $M$ farthest from the "
        "centroid is the tip $-2$). A tuning has a proper copy as its image, so it is not "
        "invertible: the monoid of tunings has no unit but the identity (checked in Lean). In "
        "the model of Douady's tuning of angles, where a tuning is a substitution of binary "
        "words, the invertible substitutions are exactly the identity and the exchange of the "
        "digits, which is conjugation $\\theta\\mapsto 1-\\theta$ (checked in Lean). The full "
        "group of homeomorphisms of $M$ is much larger (Jung: it has the cardinality of the "
        "continuum) and does not preserve the centers; scalings exist only asymptotically at "
        "each $Z_w$, as a discrete group of the tangent figure (McMullen, Tan Lei).",
        "mixed",
        (
            "units_eq_one_of_proper_copies",
            "smul_fixed_of_equivariant",
            "eq_id_or_swap_of_inverse",
            "card_units",
        ),
    ),
    Claim(
        "What the statement is worth",
        "Yoccoz's reduction with the area argument of the survey",
        "Convergence of all the sequences is MLC (Yoccoz, (2.1)); conversely, MLC gives it "
        "(derived: the landing map of the rays is uniformly continuous, and the tuned angles "
        "lie within $2^{-p}$ of the two root angles, which land together, so the copy of a "
        "window of period $p$ has diameter at most twice the modulus of continuity at "
        "$2^{-p}$). Conjecture 1.2 of the survey, that the area of a hyperbolic component is "
        "comparable to the square of the diameter of its copy, gives finitely many copies of "
        "diameter at least $\\varepsilon$ for every $\\varepsilon$ (the components are disjoint "
        "and the total area is finite), hence the shrinking of every nest: this is formalized, "
        "with the conjecture as a hypothesis. So the draft is equivalent to MLC, and its "
        "content is that the diameter of the copy of a window tends to 0 with the period.",
        "mixed",
        (
            "finite_large_of_fat_cores",
            "exists_unique_limit_of_fat_cores",
            "finite_large_iff_exists_period",
            "finite_large_iff_chains_shrink",
            "tendsto_diam_zero_iff_volume_kernel_zero",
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
    """The card of the Progress page: the figure, the claims and the numbers."""
    from progress_report import esc, html_rich

    rows = []
    for claim in CLAIMS:
        names = "".join(f"<code>{esc(name)}</code> " for name in claim.lean)
        rows.append(
            f'<tr><td class="nk-part"><b>{html_rich(claim.part)}</b>'
            f'<span class="sub">{html_rich(claim.verdict)}</span></td>'
            f'<td class="nk-st"><span class="nk-tag {claim.status}">'
            f"{esc(STATUS_LABEL[claim.status])}</span></td>"
            f'<td class="nk-text">{html_rich(claim.text)}'
            f'{"<div class=nk-lean>" + names + "</div>" if names else ""}</td></tr>'
        )
    numbers = "".join(
        f"<tr><td>{r['q']}</td><td>{r['levels']}</td>"
        f"<td>{_number(r['limit'].real)} {_number(r['limit'].imag)}i</td>"
        f"<td>{r['modulus']:.4f}</td><td>{_number(r['angle'], 1)}°</td>"
        f"<td>1/{2 ** r['q'] - 1}, 2/{2 ** r['q'] - 1}</td></tr>"
        for r in tower_table()
    )
    return (
        '<section class="p-card p-necklace"><h2>The necklace statement · a draft made precise</h2>'
        '<p class="p-foot ty-lead">Draft: traverse the boundary of M, record the little copies '
        "of M in the order met, take the limits of the sequences of their centers, and call the "
        "limit points a figure with symmetries. The figure shows the iterated tunings of the 1/q "
        "bulbs: the centers z<sub>q</sub><sup>j</sup> of period q<sup>j</sup> (dots) converge to "
        "the self-similar point Z<sub>q</sub> (diamonds), the polygon runs through the limits in "
        "the order of the angles of their wakes, and the bulbs accumulate at the cusp, so no "
        "copy is the first one met. On the right the centers spiral into Z₃. The picture is a "
        "numerical illustration that the Lean proofs do not use.</p>"
        f'<div class="nk-wrap">{global_svg()}</div>'
        f'<div class="nk-wrap nk-zoom">{zoom_svg()}</div>'
        '<div class="table-wrap"><table class="ctable nk-table"><thead><tr><th>Part of the draft'
        "</th><th>Status</th><th>Analysis</th></tr></thead><tbody>"
        + "".join(rows)
        + "</tbody></table></div>"
        '<p class="p-foot">Numerical data of the towers (the limit is an Aitken extrapolation of '
        "the last three centers; ρ is the last ratio of successive differences):</p>"
        '<div class="table-wrap"><table class="ctable nk-table"><thead><tr><th>q</th>'
        "<th>levels</th><th>Z<sub>q</sub></th><th>|ρ|</th><th>arg ρ</th><th>angles of the wake"
        "</th></tr></thead><tbody>"
        + numbers
        + "</tbody></table></div></section>"
    )


def _tex_item(claim: Claim) -> str:
    from progress_report import tex_escape, tex_rich

    names = ", ".join(r"\texttt{" + tex_escape(name) + "}" for name in claim.lean)
    lean = (
        r"\par\smallskip\noindent{\footnotesize Lean: " + names + ".}" if claim.lean else ""
    )
    verdict = claim.verdict[0].upper() + claim.verdict[1:]
    if not verdict.endswith("."):
        verdict += "."
    return (
        rf"\item \textbf{{{tex_rich(claim.part)}}}\hfill\textit{{[{STATUS_LABEL[claim.status]}]}}"
        "\n"
        rf"\\ \emph{{{tex_rich(verdict)}}} {tex_rich(claim.text)}{lean}"
    )


def necklace_tex() -> tuple[str, str]:
    """The TeX of the appendix: the parts of the draft as a list, and the table of the towers.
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
    return (
        "% Generated by scripts/necklace.py; do not edit.\n"
        r"\begin{enumerate}[label=\textbf{D\arabic*.},leftmargin=*,itemsep=6pt]" + "\n"
        + items
        + "\n"
        r"\end{enumerate}" + "\n"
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
