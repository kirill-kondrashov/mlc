#!/usr/bin/env python3
"""Lemniscates of G_q(x) = f_x^q(0) (f_x^{q-1})'(x) along satellite nests of bounded type (MlcUnconditional/Lemniscates.lean).

    python3 scripts/lemniscates.py

For a nest with the rotation numbers p_1/s_1, p_2/s_2, ... let q_n = s_1 ... s_n, and let c be (numerically) its limit. For every level n: the component Omega_n of {|G_{q_n}| < 8 rho} at c, its size,
the degree of G there (area formula), and the least k with |G_{q_n}| <= rho on Omega_{n+k}. The criterion needs a bound for the degrees and for k that does not depend on n.
Double precision on a grid: this is evidence and not a proof.

Result of 2026-12-27: negative. The component at c has the full degree 2^q - 1 of the polynomial for q = 2, 3, 4 (and nearly so, by the grid, for q = 5, 6), so it contains all the zeros of G_q, also those far from c;
for larger q no component is inside the window. These functions do not give rings around the copies."""
import cmath
import sys
from multiprocessing import Pool

import numpy as np
from scipy.ndimage import label


def orbit(c, q):
    """f^q(0) and its derivative in c."""
    z, d = 0j, 0j
    for _ in range(q):
        z, d = z * z + c, 2 * z * d + 1
    return z, d


def newton_center(c, q):
    for _ in range(60):
        z, d = orbit(c, q)
        step = z / d
        c -= step
        if abs(step) < 1e-16:
            break
    return c


def cycle_step(z, c, q, lam):
    """Newton for f^q(z) = z, (f^q)'(z) = lam in (z, c)."""
    for _ in range(40):
        w, wz, wc, m, mz, mc = z, 1, 0, 1, 0, 0
        for _ in range(q):
            m, mz, mc = 2 * w * m, 2 * (wz * m + w * mz), 2 * (wc * m + w * mc)
            w, wz, wc = w * w + c, 2 * w * wz, 2 * w * wc + 1
        a, b = w - z, m - lam
        det = (wz - 1) * mc - wc * mz
        dz, dc = (a * mc - wc * b) / det, ((wz - 1) * b - mz * a) / det
        z, c = z - dz, c - dc
        if abs(dz) + abs(dc) < 1e-15:
            break
    return z, c


def satellite(c, q, p, s):
    """The center of the p/s satellite of the component of period q with center c."""
    z, lam1 = 0j, cmath.exp(2j * cmath.pi * p / s)
    prev = c
    steps = 60
    for k in range(1, steps + 1):
        prev = c
        z, c = cycle_step(z, c, q, lam1 * k / steps * (1 if k < steps else 1 - 1e-9))
    return newton_center(c + (c - prev) * steps / s ** 2, q * s)


def G(x, q):
    """G_q and its derivative on an array."""
    z, d, m, md = np.zeros_like(x), np.zeros_like(x), np.ones_like(x), np.zeros_like(x)
    with np.errstate(all="ignore"):
        for j in range(q):
            if j:
                m, md = 2 * z * m, 2 * (d * m + z * md)
            z, d = z * z + x, 2 * z * d + 1
        return z * m, d * m + z * md


def component(c, q, R, h, N=700):
    """The component of {|G_q| < R} at c on a grid of half width h, or None if it meets the edge."""
    t = np.linspace(-h, h, N)
    x = c + t[None, :] + 1j * t[:, None]
    g, dg = G(x, q)
    lab, _ = label(np.nan_to_num(np.abs(g), nan=np.inf) < R)
    k = lab[N // 2, N // 2]
    if k == 0:
        return "off"
    o = lab == k
    if o[0].any() or o[-1].any() or o[:, 0].any() or o[:, -1].any():
        return None
    deg = float((np.abs(dg[o]) ** 2).sum() * (t[1] - t[0]) ** 2 / (np.pi * R * R))
    return x[o], deg


def nest(job):
    name, rots, rho = job
    centers, qs = [0j], [1]
    k = 0
    while qs[-1] * rots[k % len(rots)][1] <= 1100 and len(qs) < 12:
        p, s = rots[k % len(rots)]
        centers.append(satellite(centers[-1], qs[-1], p, s))
        qs.append(qs[-1] * s)
        k += 1
    c = centers[-1]
    out, omegas = [], []
    for n in range(len(qs) - 2):
        scale = abs(centers[n + 1] - centers[n])
        got = None
        for f in (1, 2, 4, 8, 16, 32, 64):
            got = component(c, qs[n], 8 * rho, scale * f)
            if got is not None:
                break
        omegas.append(got)
    for n, o in enumerate(omegas):
        if o is None or o == "off":
            out.append((n, qs[n], None, None, None))
            continue
        pts, deg = o
        need = None
        for j in range(n + 1, len(omegas)):
            if omegas[j] not in (None, "off") and np.abs(G(omegas[j][0], qs[n])[0]).max() <= rho:
                need = j - n
                break
        out.append((n, qs[n], np.abs(pts - c).max(), deg, need))
    return name, rho, c, out


NESTS = [("1/2", [(1, 2)]), ("1/3", [(1, 3)]), ("1/4", [(1, 4)]), ("2/5", [(2, 5)]), ("1/2, 1/3", [(1, 2), (1, 3)]), ("1/3, 2/3", [(1, 3), (2, 3)])]

if __name__ == "__main__":
    jobs = [(a, b, rho) for a, b in NESTS for rho in (2.0, 4.0, 8.0)]
    with Pool(min(12, len(jobs))) as pool:
        for name, rho, c, out in pool.imap(nest, jobs, chunksize=1):
            print(f"nest {name}, rho = {rho}, c = {c:.10f}")
            for n, q, size, deg, need in out:
                print(f"  level {n}, q = {q}: " + ("no component" if size is None else f"radius {size:.3e}, degree {deg:.2f}, k = {need if need else '-'}"))
