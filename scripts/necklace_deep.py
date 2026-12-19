#!/usr/bin/env python3
"""High-precision centers of the tower of the `1/q` bulb and its limit point.

`necklace.satellite_centre` works in double precision and is reliable only for cycle periods up to
about 1000 (`MAX_PERIOD` of `necklace_analytic.py`): Newton's method accumulates the derivative of
`f_c^n(0)` in double precision. Here the same Newton iteration runs in `mpmath` with `dps` digits, so
the period is limited only by time. The centers `z^1, ..., z^L` (period `q^j`) are refined starting
from the double-precision centers (`j <= 6`) and then from the extrapolation
`z^j = z^{j-1} + (z^{j-1} - z^{j-2}) rho`, with `rho` the last ratio of successive differences.

`Z` is the limit of the tower. The points `Z_k` (Aitken's extrapolation of `z^{k-2}, z^{k-1}, z^k`) converge
much faster than the centers: the differences `|Z_k - Z_{k-1}|` shrink by about `0.0086` per level for
`q = 3`, so that `Z_10` is accurate to about `10^{-17}` and `Z_11` to about `10^{-19}`; the printed table
shows this. The slices of `necklace_slices.py` beyond the sixth need `Z` to this accuracy, because their
half-width is `0.13 |rho|^j`.

    cd scripts && python3 necklace_deep.py [Q] [LEVELS] > ../docs/necklace/tower_hp.json
"""
from __future__ import annotations

import json
import sys
import time

import mpmath as mp

from necklace import satellite_centre

DPS = 60


def newton_centre(c0: mp.mpc, n: int, tol: mp.mpf) -> mp.mpc:
    """The center of period `n` near `c0`: Newton's method for `f_c^n(0) = 0`."""
    c = c0
    for _ in range(40):
        z = mp.mpc(0)
        d = mp.mpc(0)
        for _ in range(n):
            d = 2 * z * d + 1
            z = z * z + c
        step = z / d
        c -= step
        if abs(step) < tol:
            return c
    raise RuntimeError(f"Newton's method did not converge for the period {n}")


def aitken(a: mp.mpc, b: mp.mpc, c: mp.mpc) -> mp.mpc:
    d1, d2 = b - a, c - b
    return a - d1 * d1 / (d2 - d1)


def tower_hp(q: int, levels: int, dps: int = DPS) -> dict:
    mp.mp.dps = dps
    tol = mp.mpf(10) ** (-(dps - 12))
    centres: list[mp.mpc] = [mp.mpc(0)]
    n = 1
    timings = []
    for j in range(1, levels + 1):
        n *= q
        t0 = time.time()
        if j <= 6:
            guess = satellite_centre(complex(centres[-1]), n // q, q)
            c0 = mp.mpc(guess.real, guess.imag)
        else:
            rho = (centres[-1] - centres[-2]) / (centres[-2] - centres[-3])
            c0 = centres[-1] + (centres[-1] - centres[-2]) * rho
        centres.append(newton_centre(c0, n, tol))
        timings.append(time.time() - t0)
        print(f"level {j}: period {n}, {timings[-1]:.1f} s", file=sys.stderr)
    limits = [aitken(centres[k - 2], centres[k - 1], centres[k]) for k in range(3, levels + 1)]
    rho = (centres[-1] - centres[-2]) / (centres[-2] - centres[-3])
    table = []
    for k in range(1, len(limits)):
        table.append({"k": k + 3, "abs_diff": mp.nstr(abs(limits[k] - limits[k - 1]), 5)})
    return {
        "q": q, "levels": levels, "dps": dps,
        "centres": [[mp.nstr(c.real, dps - 5), mp.nstr(c.imag, dps - 5)] for c in centres],
        "limit": [mp.nstr(limits[-1].real, dps - 5), mp.nstr(limits[-1].imag, dps - 5)],
        "rho": [mp.nstr(rho.real, 20), mp.nstr(rho.imag, 20)],
        "limit_convergence": table,
    }


def main(argv: list[str]) -> int:
    q = int(argv[0]) if argv else 3
    levels = int(argv[1]) if len(argv) > 1 else 11
    json.dump(tower_hp(q, levels), sys.stdout, indent=1)
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
