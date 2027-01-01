#!/usr/bin/env python3
"""Numerical checks for docs/plans/archive/primitive_roots.md (floating point and exact angles; not a proof).

Notation: t_k = 3/7 - 1/(84*8^k), t'_k = 1 - t_k; the pair 0 is (5/12, 7/12).
1. Exact angles: 8 t_{k+1} = t_k mod 1, and the pairs (2^j t_1, 2^j t'_1), j = 1, 2, are disjoint from the pair 0.
2. The parameter rays t_k, t'_k: end points near the real axis, going down to -7/4.
3. For real c slightly above -7/4 the dynamical rays 3/7, 4/7 end at different points (complex conjugate), for c slightly below at one real point.
"""
from cmath import exp, pi
from fractions import Fraction as F


def t(k):
    return F(3, 7) - F(1, 84 * 8**k)


assert t(0) == F(5, 12)
for k in range(12):
    assert (8 * t(k + 1) - t(k)).denominator == 1
for j in (1, 2):
    a, b = 2**j * t(1), 2**j * (1 - t(1))
    a, b = a - (a // 1), b - (a // 1)
    print(f"pair 2^{j}(t_1, t'_1) = ({a}, {b}), length {float(b - a):.4f}")
    for m in (0, 1):  # translates that can meet (a, b)
        assert b <= t(0) + m or 1 - t(0) + m <= a


def dyn_ray(c, th, depth=48, S=16):
    """End of the dynamical ray th: Newton steps for f^n(z) = R^(2^s) e(2^n th) along decreasing potentials."""
    R = 1e4
    z = R * exp(2j * pi * float(th))
    for n in range(1, depth):
        ang = 2j * pi * float((2**n * th) % 1)
        for s in range(S):
            target = R ** (2 ** (1 - (s + 1) / S)) * exp(ang)
            for _ in range(12):
                w, d = z, 1
                for _ in range(n):
                    d = 2 * w * d
                    w = w * w + c
                step = (w - target) / d
                z -= step
                if abs(step) < 1e-14:
                    break
    return z


def par_ray(th, depth=40, S=16):
    R = 1e4
    c = R * exp(2j * pi * float(th))
    for n in range(1, depth):
        ang = 2j * pi * float((2**n * th) % 1)
        for s in range(S):
            target = R ** (2 ** (1 - (s + 1) / S)) * exp(ang)
            for _ in range(12):
                w, d = c, 1
                for _ in range(n):
                    d = 2 * w * d + 1
                    w = w * w + c
                step = (w - target) / d
                c -= step
                if abs(step) < 1e-14:
                    break
    return c


prev = 0
for k in range(6):
    c = par_ray(t(k))
    print(f"parameter ray t_{k} = {t(k)}: {c.real:.8f} {c.imag:+.1e}i,  distance to -7/4: {c.real + 1.75:.6f}")
    assert abs(c.imag) < 1e-4 and -1.75 < c.real < prev
    prev = c.real
for e in (1e-2, 1e-3):
    for c in (-1.75 + e, -1.75 - e):
        depth = 320 if c > -1.75 and e == 1e-3 else 100  # above -7/4 the way through the gate has about 1/sqrt(e) periods
        a, b = dyn_ray(c, F(3, 7), depth, 6), dyn_ray(c, F(4, 7), depth, 6)
        w = a
        for _ in range(3):
            w = w * w + c
        print(f"c = {c:.4f}: ray 3/7 ends at {a:.6f}, ray 4/7 at {b:.6f}, |f^3(z) - z| = {abs(w - a):.1e}, multiplier modulus "
              f"{abs(8 * a * (a * a + c) * ((a * a + c) ** 2 + c)):.5f}")
        assert abs(w - a) < 1e-6 and (abs(a - b) < 1e-3) == (c < -1.75)
# 4. At c = -2 the ray t lands at 2 cos(2 pi t): 3/7 and 4/7 together, 3/7 not with 6/7 or 0.
e2 = lambda x: (exp(2j * pi * float(x)) + exp(-2j * pi * float(x))).real
assert abs(e2(F(3, 7)) - e2(F(4, 7))) < 1e-12 and abs(e2(F(3, 7)) - e2(F(6, 7))) > 1 and abs(e2(F(3, 7)) - e2(0)) > 1
# 5. At c = -7/4: (f^3(z) - z)/(f(z) - z) is the square of a cubic, so besides the parabolic cycle f^3 has only the fixed points alpha, beta.
c = F(-7, 4)
co = [1, 1, 3 * c + 1, 2 * c + 1, 3 * c**2 + 3 * c + 1, c**2 + 2 * c + 1, c**3 + 2 * c**2 + c + 1]
a1 = F(1, 2)
a2 = (co[2] - a1 * a1) / 2
a3 = (co[3] - 2 * a1 * a2) / 2
assert co[4:] == [2 * a1 * a3 + a2 * a2, 2 * a2 * a3, a3 * a3]
print(f"c = -7/4: (f^3 - z)/(f - z) = (z^3 + {a1} z^2 + ({a2}) z + ({a3}))^2")
