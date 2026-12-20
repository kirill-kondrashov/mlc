#!/usr/bin/env python3
"""The analytic form of the series of centers of the necklace towers.

For a window `p/q` (a satellite component of the main cardioid, that is, a component of the main
Molecule) let `z^1` be its center (period `q`), and `z^{j+1}` the center of the `p/q` satellite of
the component of center `z^j` (period `q^{j+1}`): the iterated tuning of `p/q` by itself. The
necklace statement says that the sequence converges to a limit point `Z_{p/q}`; the repository
shows the convergence is geometric. This script measures, for every `p/q` with `q <= QMAX`,

  * the limit `Z` (Aitken's extrapolation of the last three centers),
  * the ratio `rho = (z^{j+1} - z^j) / (z^j - z^{j-1})` of the last differences,
  * the amplitude `A` in `z^j = Z + A rho^j (1 + o(1))`,

and compares `|rho|` and `arg rho` with the near-parabolic model suggested by the size of the
`p/q` limb: `|rho| ~ kappa sin(pi p/q)^a / q^2` and `arg rho ~ pi (2 p / q - 1)`.

The numbers are numerical evidence, in double precision (the error of `rho` is of the order of
`|rho|` itself at three levels); nothing here is a proof.

The second mode, `mixed`, replaces the constant window by a sequence of windows `w_1, w_2, ...`
(the center `z^{j+1}` is the `w_{j+1}` satellite of the component of center `z^j`) and compares the
ratio `(z^{j+1} - z^j) / (z^j - z^{j-1})` with the constant-window ratios `rho(w)` of the table.

    (cd scripts && python3 necklace_analytic.py [QMAX]) > docs/necklace/tower_data.json
    (cd scripts && python3 necklace_analytic.py mixed) > docs/necklace/mixed_chains.json
"""
from __future__ import annotations

import cmath
import json
import math
import os
import sys

from necklace import satellite_centre

LEVELS_FOR = {2: 6, 3: 5, 4: 4}  # more levels where the period q^j stays small
DEFAULT_LEVELS = 3
# `centre_newton` accumulates the derivative of f_c^n(0), which grows like 2^n; in double precision
# it overflows or locks onto a wrong component from about n = 1000 on (q = 11 at three levels gives
# |rho| q^2 = 0.06, an artefact that breaks the smooth trend), so the periods are capped.
MAX_PERIOD = 1000


def chain(p: int, q: int) -> list[complex]:
    """The centers `z^0 = 0, z^1, z^2, ...` of the iterated tuning of the window `p/q`."""
    levels = LEVELS_FOR.get(q, DEFAULT_LEVELS)
    while levels > 3 and q ** levels > MAX_PERIOD:
        levels -= 1
    if q ** levels > MAX_PERIOD:
        return []
    centres, n = [0j], 1
    for _ in range(levels):
        c = satellite_centre(centres[-1], n, q, p)
        if c is None:
            break
        centres.append(c)
        n *= q
    return centres


def analyse(p: int, q: int) -> dict | None:
    z = chain(p, q)
    if len(z) < 4:
        return None
    d1, d2 = z[-2] - z[-3], z[-1] - z[-2]
    limit = z[-3] - d1 * d1 / (d2 - d1)
    rho = d2 / d1
    amp = (z[-1] - limit) / rho ** (len(z) - 1)
    ratios = [(z[j + 1] - z[j]) / (z[j] - z[j - 1]) for j in range(1, len(z) - 1)]
    phase = cmath.phase(rho)
    model_phase = math.pi * (2 * p / q - 1)
    delta = (phase - model_phase + math.pi) % (2 * math.pi) - math.pi
    return {
        "p": p, "q": q, "levels": len(z) - 1,
        "centre1": [z[1].real, z[1].imag],
        "limit": [limit.real, limit.imag],
        "rho": [rho.real, rho.imag], "abs_rho": abs(rho), "arg_rho_deg": math.degrees(phase),
        "ratios_abs": [abs(r) for r in ratios],
        "amp": [amp.real, amp.imag],
        "q2_abs_rho": q * q * abs(rho),
        "q2_abs_rho_over_sin": q * q * abs(rho) / math.sin(math.pi * p / q),
        "arg_minus_model_deg": math.degrees(delta),
    }


MIXED_WINDOWS = (
    [(1, 2), (1, 3)] * 3 + [(1, 2)],
    [(1, 3), (1, 2)] * 3,
    [(1, 2), (1, 2), (1, 3), (1, 3), (1, 2), (1, 2)],
    [(1, 2), (1, 3), (1, 4), (1, 5)],
    [(1, 2), (1, 3), (2, 5), (1, 2), (1, 3)],
    [(1, 5), (1, 3), (1, 2), (1, 3)],
)


def mixed_chains(table_path: str) -> list[dict]:
    """Chains of satellites with varying windows; the ratio of successive differences against
    `rho(w_j)` (the window that made the previous center) and `rho(w_{j+1})` (the next one)."""
    with open(table_path, encoding="utf-8") as handle:
        rho = {(r["p"], r["q"]): complex(*r["rho"]) for r in json.load(handle)}
    out = []
    for windows in MIXED_WINDOWS:
        centres, n = [0j], 1
        for p, q in windows:
            c = satellite_centre(centres[-1], n, q, p)
            if c is None:
                break
            centres.append(c)
            n *= q
        steps = []
        for j in range(1, len(centres) - 1):
            ratio = (centres[j + 1] - centres[j]) / (centres[j] - centres[j - 1])
            prev, nxt = windows[j - 1], windows[j]
            steps.append({
                "j": j, "prev": prev, "next": nxt, "abs_ratio": abs(ratio),
                "arg_ratio_deg": math.degrees(cmath.phase(ratio)),
                "abs_rho_prev": abs(rho[prev]), "abs_rho_next": abs(rho[nxt]),
                "arg_rho_next_deg": math.degrees(cmath.phase(rho[nxt])),
                "abs_ratio_over_abs_rho_prev": abs(ratio) / abs(rho[prev]),
            })
        out.append({"windows": windows[: len(centres) - 1], "steps": steps})
    return out


def main(argv: list[str]) -> int:
    if argv and argv[0] == "mixed":
        json.dump(mixed_chains(os.path.join(os.path.dirname(__file__), "..", "docs", "necklace",
                                            "tower_data.json")), sys.stdout, indent=1)
        return 0
    qmax = int(argv[0]) if argv else 10
    rows = []
    for q in range(2, qmax + 1):
        for p in range(1, q):
            if math.gcd(p, q) != 1:
                continue
            row = analyse(p, q)
            if row is not None:
                rows.append(row)
                print(f"p/q={p}/{q}  |rho|q^2={row['q2_abs_rho']:.4f}  arg={row['arg_rho_deg']:7.2f}  "
                      f"d={row['arg_minus_model_deg']:6.2f}", file=sys.stderr)
    json.dump(rows, sys.stdout, indent=1)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
