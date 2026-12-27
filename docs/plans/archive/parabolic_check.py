#!/usr/bin/env python3
"""Numerical checks for docs/plans/archive/parabolic_parameters.md (floating point; not a proof).

1. Residu iteratif of f^q at the parabolic fixed point alpha of the root p/q of the main cardioid, against 1/log 2: the inequality of Yoccoz
   alone excludes the bad parameters near the root iff Re resit < 1/log 2.
2. The primitive root c = -7/4: for real c a little to the right of it c is in M and both cycles of period 3 are repelling, with multipliers near 1.
"""
from math import gcd, log
from mpmath import mp, mpc, mpf, expjpi, sqrt, polyroots

mp.dps = 60


def mul(a, b, d):
    r = [mpc(0)] * (d + 1)
    for i, x in enumerate(a):
        if x:
            for j in range(min(len(b), d + 1 - i)):
                r[i + j] += x * b[j]
    return r


def resit(p, q):
    """(q+1)/2 - Res_0 1/(u - F(u)), F the q-th iterate of u -> l u + u^2."""
    l, d = expjpi(mpf(2) * p / q), 2 * q + 2
    F = [mpc(0), mpc(1)] + [mpc(0)] * (d - 1)
    for _ in range(q):
        s = mul(F, F, d)
        F = [l * x + y for x, y in zip(F, s)]
    g = [-x for x in F]
    g[1] += 1
    assert all(abs(x) < mpf(10) ** -35 for x in g[: q + 1]) and abs(g[q + 1]) > mpf(10) ** -10, (p, q)
    h = g[q + 1:]  # u - F(u) = u^(q+1) h(u); the residue is the coefficient q of 1/h
    inv = [1 / h[0]]
    for k in range(1, q + 1):
        inv.append(-sum(h[j] * inv[k - j] for j in range(1, k + 1)) / h[0])
    return mpf(q + 1) / 2 - inv[q]


bound = 1 / log(2)
print(f"1/log 2 = {bound:.4f}")
worst = {}
for q in range(1, 25):
    vals = [(float(resit(p, q).real), p) for p in range(1, q + 1) if gcd(p, q) == 1]
    worst[q] = max(vals)
    print(f"q = {q:2d}: Re resit from {min(vals)[0]:8.4f} to {max(vals)[0]:8.4f} (p = {max(vals)[1]})", "" if max(vals)[0] < bound else " ABOVE")

print("primitive root -7/4:")
for e in ("1e-3", "1e-4", "1e-5"):
    c = mpf(-7) / 4 + mpf(e)
    # (f^3(z) - z)/(f(z) - z), a polynomial of degree 6
    co = [1, 1, 3 * c + 1, 2 * c + 1, 3 * c**2 + 3 * c + 1, c**2 + 2 * c + 1, c**3 + 2 * c**2 + c + 1]
    ms = sorted({complex(round(complex(8 * z * (z * z + c) * ((z * z + c) ** 2 + c)).real, 12),
                         round(complex(8 * z * (z * z + c) * ((z * z + c) ** 2 + c)).imag, 12)) for z in polyroots(co, maxsteps=200, extraprec=200)},
                key=lambda w: w.imag)
    print(f"  c = -7/4 + {e}: multipliers", ms, "moduli", [round(abs(m), 7) for m in ms])
