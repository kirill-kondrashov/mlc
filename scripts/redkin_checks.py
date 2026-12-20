#!/usr/bin/env python3
"""Numerical checks of the estimates of Redkin's Proposition 2.1 on chains with angles `1/q_j`.

Preprint: D. Redkin, "Shrinking satellite copies of the Mandelbrot set with angles +-1/q and growing
denominators" (Zenodo, doi:10.5281/zenodo.25247529), Section 2.1, estimates (2.1)--(2.3), and the scale ratio (3.2). The checks
use the centers `z^j` of the chain (the center of the `j`-th satellite component, period
`P_j = q_1 ... q_j`) and the roots `r_j` (the bifurcation point from the component `j - 1`):

* `s_j` is the scale of (2.1): `log s_j = -2 log P_j - log q_1 + O(1 + sum 1/q_(l-1))`;
* `L_j` is the logarithm of the multiplier of the period `P_j` cycle that divides at the next
  attachment, at the center `z^n`, `n >= j + 2`, obtained by following the cycle from `z^j` along the
  straight segment; (2.2) predicts `0 <= Re L <= C |L|^2` and `|z^n - r_j| <= C s_j |L|`.

The ratio `|z^n - r_j| / (s_j |L_j|)` and the ratio of consecutive scales are printed; they are numerical
evidence (double precision, periods up to 720) and no verification of the proofs.

    cd scripts && python3 redkin_checks.py > ../docs/redkin/checks.json
"""
from __future__ import annotations

import cmath
import json
import math
import sys

from necklace import bifurcation_point, satellite_centre

CHAINS = {
    "q = 2,3,4,5,6": [2, 3, 4, 5, 6],
    "q = 3,3,3,3": [3, 3, 3, 3],
    "q = 5,5,5": [5, 5, 5],
}


def orbit_state(c: complex, x: complex, period: int) -> tuple[complex, complex]:
    """`f_c^period(x)` and its derivative in `x`."""
    d = 1.0 + 0j
    for _ in range(period):
        d *= 2 * x
        x = x * x + c
    return x, d


def multiplier(c_from: complex, c_to: complex, period: int, steps: int = 4000) -> complex:
    """The multiplier of the period `period` cycle through the critical point at `c_from`, followed to
    `c_to` along the segment (Newton's method in `x`)."""
    x = 0j
    for k in range(1, steps + 1):
        c = c_from + (c_to - c_from) * (k / steps)
        for _ in range(40):
            y, d = orbit_state(c, x, period)
            step = (y - x) / (d - 1)
            x -= step
            if abs(step) < 1e-14:
                break
    return orbit_state(c_to, x, period)[1]


def log_small(lam: complex) -> complex:
    """The nearest logarithm: `L` with `exp L = lam` of the least modulus."""
    return cmath.log(lam)


def run(qs: list[int]) -> dict:
    centres, roots, periods = [0j], [0j], [1]
    n = 1
    for q in qs:
        c_prev = centres[-1]
        roots.append(bifurcation_point(c_prev, n, 1, q))
        centres.append(satellite_centre(c_prev, n, q))
        n *= q
        periods.append(n)
    rows = []
    last = len(qs)
    for j in range(1, last - 1):  # the mark of level j on X_n, n >= j + 2
        for m in range(j + 2, last + 1):
            lam = multiplier(centres[j], centres[m], periods[j])
            L = log_small(lam)
            s = periods[j] ** -2 / qs[0]
            rows.append({
                "j": j, "n": m, "P_j": periods[j], "q_next": qs[j],
                "L": [L.real, L.imag], "abs_L": abs(L), "re_L": L.real,
                "re_L_over_abs_L2": L.real / abs(L) ** 2 if abs(L) > 0 else None,
                "dist_to_root": abs(centres[m] - roots[j]),
                "s_j": s,
                "dist_over_s_abs_L": abs(centres[m] - roots[j]) / (s * abs(L)),
                "abs_L_q_next": abs(L) * qs[j] / (2 * math.pi),
            })
    scales = [periods[j] ** -2 / qs[0] for j in range(1, last + 1)]
    spacing = [abs(centres[j + 1] - centres[j]) for j in range(1, last)]
    ratios = [{"j": j + 1, "q": qs[j], "spacing_ratio_times_q2": spacing[j] / spacing[j - 1] * qs[j] ** 2}
              for j in range(1, last - 1)]
    return {"q": qs, "rows": rows, "scale_ratio_times_q2": ratios, "scales": scales}


def main() -> int:
    out = {name: run(qs) for name, qs in CHAINS.items()}
    json.dump(out, sys.stdout, indent=1)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
