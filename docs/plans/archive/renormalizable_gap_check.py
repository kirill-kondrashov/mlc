"""Numerical test of section 3 of finitely_renormalizable.md (floating point, no proof).

For real c let Q be a union of one or two real repelling cycles. A real point is inner if both ends of its interval of
R minus (Q u -Q) are in -Q and not in Q. The set Q is good if the critical orbit is inner infinitely often, and if no shift of the
critical orbit has the same intervals as the orbit itself (tested for shifts up to 120, 4000 steps).
Usage: renormalizable_gap_check.py {sat|prim|base} SEED   (below one minute; run the kinds and seeds in parallel)
"""
import itertools
import sys

import numpy as np


def cycles(c, nmax):
    b = (1 + np.sqrt(1 - 4 * c)) / 2
    xs = np.linspace(-b + 1e-9, b - 1e-9, 200001)
    out, seen = [], []
    for n in range(1, nmax + 1):
        def g(x):
            y = x
            for _ in range(n):
                y = y * y + c
            return y - x
        v = g(xs)
        for i in np.nonzero(v[:-1] * v[1:] < 0)[0]:
            lo, hi, s = xs[i], xs[i + 1], v[i]
            for _ in range(60):
                m = (lo + hi) / 2
                lo, hi = (m, hi) if g(m) * s > 0 else (lo, m)
            x = (lo + hi) / 2
            if any(abs(x - t) < 1e-7 for t in seen):
                continue
            cyc = [x]
            for _ in range(n - 1):
                cyc.append(cyc[-1] ** 2 + c)
            seen += cyc
            if abs(np.prod([2 * t for t in cyc])) > 1.0001 and abs(x - b) > 1e-6:
                out.append((n, np.array(cyc)))
    return out


def good(full, q):
    pts, neg = np.concatenate([q, -q]), np.repeat([False, True], len(q))
    o = np.argsort(pts)
    pts, neg = pts[o], neg[o]
    k = np.searchsorted(pts, full)
    inside = (k > 0) & (k < len(pts))
    share = (inside & neg[np.maximum(k - 1, 0)] & neg[np.minimum(k, len(pts) - 1)])[200:].mean()
    return share if share > 1e-3 and all((k[:-j] != k[j:])[:4000].any() for j in range(1, 121)) else 0.0


def main():
    kind, rng = sys.argv[1], np.random.default_rng(int(sys.argv[2]))
    a, b, nmax = {"sat": (-1.5436, -1.44, 10), "prim": (-1.7903, -1.7812, 9), "base": (-1.99, -1.60, 7)}[kind]
    for _ in range(4):
        c, z, full = rng.uniform(a, b), 0.0, [0.0]
        for _ in range(30000):
            z = z * z + c
            full.append(z)
        full, cyc = np.array(full), cycles(c, nmax)
        res = [([cyc[i][0] for i in s], round(float(f), 3)) for r in (1, 2) for s in itertools.combinations(range(len(cyc)), r)
               if (f := good(full, np.concatenate([cyc[i][1] for i in s]))) > 0]
        print(f"{kind} c={c:.6f} cycles {len(cyc)} good sets {len(res)}: {res[:4]}", flush=True)


main()
