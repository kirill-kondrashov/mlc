"""Floating-point test for docs/plans/archive/preperiodic_rays.md; real c only; it proves nothing.

Real points only: a star at a real point cuts the line there; stars at points off the line are not seen.
Test 1. c renormalizable, R = f^p the last renormalization found (p <= PMAX), b the beta and a the alpha fixed point of R.
  Gamma = cycle(b) + f^{-l}(cycle(a)). Count the n for which the interval of z_n cut out by f^{-1}(Gamma) has no end in Gamma.
Test 2. a c that is not renormalizable, with the critical orbit ending on the cycle of period 2: all pieces of depth 1 touch alpha.
Test 3. c in the copy of period 2: the good n for cycle(a), for the 8 rays of RealTwoOrbit.lean, and for the periodic graph cycle(a) + the cycle of f of period 4.
Test 4. (python3 preperiodic_graph_check.py 4 [processes]) every period p <= 7 of the last renormalization R, p = 1 included: the good n for the
  periodic graph cycle(a) + O_m of section 8 of the plan, where O_m is the cycle of x in (-e, |a|) with R^2(x) = psi^m(x).
"""
import bisect, math, multiprocessing, random, sys

PMAX, ITER = 16, 1500


def it(c, x, n):
    for _ in range(n):
        x = x * x + c
    return x


def bisect_root(h, lo, hi):
    s = h(lo) > 0
    for _ in range(70):
        m = (lo + hi) / 2
        if (h(m) > 0) == s:
            lo = m
        else:
            hi = m
    return (lo + hi) / 2


def roots(h, lo, hi, n=3000):
    xs = [lo + (hi - lo) * i / n for i in range(n + 1)]
    vs = [h(x) for x in xs]
    return [bisect_root(h, xs[i], xs[i + 1]) for i in range(n) if vs[i] * vs[i + 1] < 0]


def renorm(c, p):
    """(b, a) if f^p maps [-|b|, |b|] into itself, one fold, with p disjoint interiors; else None."""
    top = (1 + math.sqrt(1 - 4 * c)) / 2
    for r in roots(lambda x: it(c, x, p) ** 2 - x * x, 1e-7, top * (1 - 1e-9)):
        b = it(c, r, p)
        if abs(it(c, b, p) - b) > 1e-6 * (1 + 4 ** p * 1e-9) or abs(it(c, 0, p)) > r:
            continue
        ivs, u, v = [], c, r * r + c
        ivs.append((min(u, v), max(u, v)))
        ok = True
        for _ in range(p - 1):
            lo, hi = ivs[-1]
            if lo < 0 < hi:
                ok = False
                break
            q = sorted((lo * lo + c, hi * hi + c))
            ivs.append(tuple(q))
        if not ok:
            continue
        s = sorted(ivs)
        if any(s[i][1] > s[i + 1][0] + 1e-9 for i in range(p - 1)):
            continue
        fx = [x for x in roots(lambda x: it(c, x, p) - x, -r * (1 - 1e-6), r * (1 - 1e-6), 800)]
        if len(fx) == 1:
            d = 1.0
            x = fx[0]
            for _ in range(p):
                d *= 2 * x
                x = x * x + c
            if d < -1.02:
                return b, fx[0]
    return None


def cycle(c, x, p):
    return [it(c, x, j) for j in range(p)]


def pre(c, pts):
    return [s * math.sqrt(x - c) for x in pts if x > c for s in (1, -1)]


def merge(pts):
    out = []
    for x in sorted(pts):
        if not out or x - out[-1] > 1e-9:
            out.append(x)
    return out


def good(c, gamma, orbit, m=1):
    gamma = merge(gamma)
    cuts = gamma
    for _ in range(m):
        cuts = merge(cuts + pre(c, cuts))
    near = lambda x: any(abs(x - g) < 1e-7 for g in gamma[max(0, bisect.bisect(gamma, x) - 1):bisect.bisect(gamma, x) + 1])
    flag = [near(x) for x in cuts]
    n = 0
    for z in orbit:
        i = bisect.bisect(cuts, z)
        n += (i == 0 or not flag[i - 1]) and (i == len(cuts) or not flag[i])
    return n


def test1(num, seed=1):
    rng, rows = random.Random(seed), []
    boxes = [(-1.43, -1.4303576), (-1.5436, -1.4304), (-1.7903, -1.7812), (-1.6254, -1.63), (-1.7728, -1.7864)]
    while len(rows) < num:
        lo, hi = rng.choice(boxes)
        c = rng.uniform(min(lo, hi), max(lo, hi))
        ps = [(p, r) for p in range(2, PMAX + 1) for r in [renorm(c, p)] if r]
        if not ps:
            continue
        orbit = [c]
        for _ in range(ITER):
            orbit.append(orbit[-1] ** 2 + c)
        if len(set(round(x, 7) for x in orbit[-300:])) < 100:
            continue  # an attracting cycle
        p, (b, a) = ps[-1]
        if it(c, 0, 2 * p) * math.copysign(1, b) <= abs(a):
            continue  # R^2(0) is not behind -a: R is renormalizable again, with the period 2
        B, A = cycle(c, b, p), cycle(c, a, p)
        lA = A
        for _ in range(p):
            lA = merge(lA + pre(c, lA))
        lB = B
        for _ in range(p):
            lB = merge(lB + pre(c, lB))
        o = orbit[50:]
        rows.append((c, [q for q, _ in ps], good(c, A, o), good(c, B + A, o), good(c, A + lB, o), good(c, B + lA, o)))
    return rows


def test2():
    # z_3 = -b, where b < alpha is on the cycle of period 2; so z_4 = f(b) is on the cycle
    h = lambda c: it(c, 0, 4) + (-1 - math.sqrt(-3 - 4 * c)) / 2
    for c in roots(h, -1.99999, -1.55, 4000):
        al = (1 - math.sqrt(1 - 4 * c)) / 2
        t = [it(c, 0, 5 + j) for j in range(2)]
        print("test 2: c = %.10f  alpha = %.6f  tail %.6f %.6f  tail below -alpha: %s  period of a renormalization: %s"
              % (c, al, t[0], t[1], max(t) < -al, [p for p in range(2, 9) if renorm(c, p)]))
        print("  good points of the tail (of 2) for the graph at alpha, depth m = 1..4:", [good(c, [al], t, m) for m in range(1, 5)])


def test3(num=14, seed=5):
    rng, rows = random.Random(seed), []
    while len(rows) < num:
        c = rng.uniform(-1.5436, -1.4304)
        r = renorm(c, 2)
        if not r or it(c, 0, 4) >= -abs(r[1]):
            continue
        orbit = [c]
        for _ in range(ITER):
            orbit.append(orbit[-1] ** 2 + c)
        if len(set(round(x, 7) for x in orbit[-300:])) < 100:
            continue
        A, al = cycle(c, r[1], 2), (1 - math.sqrt(1 - 4 * c)) / 2
        a, o = max(A), orbit[50:]
        four = [x for x in roots(lambda x: it(c, x, 4) - x, al * (1 - 1e-6), -al * (1 - 1e-6)) if abs(it(c, x, 2) - x) > 1e-6]
        P = cycle(c, four[0], 4) if four else []
        rows.append((c, good(c, A, o), good(c, A + [-a, -math.sqrt(-a - c)], o), good(c, A + P, o) if P else 0))
    return rows


def cycle_m(c, p, al, m):
    """The f-cycle O_m. In the coordinate u = s x the fixed point a of R is -A < 0; psi is the inverse of R^2 : [-A, 0] -> [-A, R^2(0)]."""
    s, A = -math.copysign(1, al), abs(al)
    R2 = lambda u: s * it(c, u, 2 * p)
    psi = lambda t: bisect_root(lambda u: R2(u) - t, -A, 0)

    def psis(t):
        out = []
        for _ in range(m):
            t = psi(t)
            out.append(t)
        return out
    e = psi(A)
    x = bisect_root(lambda x: R2(x) - psis(x)[-1], -e, A)
    return [y for u in [x] + psis(x) for y in cycle(c, s * u, 2 * p)]


def windows(p):
    """Intervals of c with a renormalization of period p: from the centre to the left, from the root of the period doubling up to the tip."""
    if p == 1:
        return [(-2.0, -1.5437)]
    out = []
    for c0 in roots(lambda c: it(c, 0, p), -1.99999, -0.5, 20000):
        if any(abs(it(c0, 0, d)) < 1e-6 for d in range(1, p)):
            continue
        h = 1e-7
        while c0 - h > -2 and not renorm(c0 - h, p):  # up to the end of the hyperbolic component: there a is attracting
            h *= 1.3
        if c0 - h <= -2:
            continue
        while renorm(c0 - h, p):
            h *= 1.1
        lo, hi = h / 1.1, h
        for _ in range(12):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if renorm(c0 - mid, p) else (lo, mid)
        out.append((c0 - lo, c0))
    return out


def job4(args):
    p, lo, hi, seed = args
    rng = random.Random(seed)
    for _ in range(60):
        c = rng.uniform(lo, hi)
        if p == 1:
            al = (1 - math.sqrt(1 - 4 * c)) / 2
        else:
            r = renorm(c, p)
            if not r:
                continue
            al = r[1]
        if -math.copysign(1, al) * it(c, 0, 2 * p) <= abs(al):
            continue  # R is renormalizable with the period 2
        if any(renorm(c, k * p) for k in range(3, 1 + max(PMAX // p, 3))):
            continue
        orbit = [c]
        for _ in range(ITER):
            orbit.append(orbit[-1] ** 2 + c)
        if len(set(round(x, 7) for x in orbit[-300:])) < 100:
            continue
        A, o = cycle(c, al, p), orbit[50:]
        return (p, c, good(c, A, o), [good(c, A + cycle_m(c, p, al, m), o) for m in range(1, 7)])
    return (p, None, 0, [])


def test4(per=60, procs=8):
    with multiprocessing.Pool(procs) as pool:
        ws = dict(zip(range(1, 8), pool.map(windows, range(1, 8), chunksize=1)))
        jobs = [(p, *ws[p][i % len(ws[p])], 1000 * p + i) for p in ws for i in range(per if ws[p] else 0)]
        rows = pool.map(job4, jobs, chunksize=1)
    print("test 4: period, windows, parameters | no good time for: cycle(a) | + O_m, m = 1..6 | every m || least of the best counts")
    for p in ws:
        r = [x for x in rows if x[0] == p and x[1] is not None]
        if r:
            print(p, len(ws[p]), len(r), "|", sum(x[2] == 0 for x in r), "|", [sum(x[3][m] == 0 for x in r) for m in range(6)],
                  "|", sum(max(x[3]) == 0 for x in r), "||", min(max(x[3]) for x in r), [x[1] for x in r if max(x[3]) == 0][:5])


if __name__ == "__main__":
    if sys.argv[1:2] == ["4"]:
        test4(procs=int(sys.argv[2]) if len(sys.argv) > 2 else 8)
        sys.exit()
    print("c, periods, good times of: cycle(a) | cycle(b)+cycle(a) | cycle(a)+f^-p cycle(b) | cycle(b)+f^-p cycle(a)")
    rows = test1(60)
    for r in rows:
        print("%.9f %-14s %5d %5d %5d %5d" % (r[0], r[1], *r[2:]))
    print("no good time for the last graph:", sum(r[-1] == 0 for r in rows), "of", len(rows))
    test2()
    print("test 3: c, good times of: cycle(a) | the 8 rays | cycle(a) + cycle of period 4")
    for r in test3():
        print("%.7f %5d %5d %5d" % r)
