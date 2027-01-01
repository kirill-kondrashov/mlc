#!/usr/bin/env python3
"""Test of section 8.11 of preperiodic_rays.md: the chain of satellites and the cycles O_i, for complex c.

c is given by an external angle theta of the critical value, as in complex_rays_check.py.  With a tuning the chain is built
for the inner parameter, all rays are tuned at the end, cycle(beta) is added, and only the times n = p t are counted.
p_1 = alpha, and p_(i+1) is the root point of the satellite limb of the component of p_i that contains c.
(a, b) are the rays of p_i around theta, m is their period, e the itinerary of p_i.  p_i is good if c is not in
the strip A: theta and p_i have different itineraries before the place m, or 2^m theta is not in (a, b).
For the first good p_i the cycle O has the itinerary e^i e_1 ... e_(m-1) (1 - e_m).
Then the good n of Gamma = cycle(alpha) + cycle(p) + O are counted (good_count of complex_rays_check.py).

usage: taskset -c 1-20 satellite_chain_check.py [samples per family] [jobs] [tunings, e.g. 2,3s,3p,4,2*3s]
"""
import random
import sys
from collections import Counter
from math import gcd
from multiprocessing import Pool

import complex_rays_check as crc
from complex_rays_check import LEAST, LIMBS, STEPS, TUNE, deeper, good_count, per, ranks, root, sample, tuned

BITS = crc.BITS = 1900                                  # enough for the tuned rays of the cycles O_i
crc.HALF, crc.MASK = 1 << (BITS - 1), (1 << BITS) - 1
B, SMAX, IMAX = 1500, 40, 6
HALF = 1 << (B - 1)


def limb_words(r, s):
    """The two rays of the r/s-limb of the main cardioid, as words of the length s."""
    w = "".join("1" if (j * r) % s >= s - r else "0" for j in range(1, s - 1))
    return w + "01", w + "10"


LIMB = {(r, s): limb_words(r, s) for s in range(2, SMAX + 1) for r in range(1, s) if gcd(r, s) == 1}


def frac(word):
    return int((word * (B // len(word) + 1))[:B], 2)


def side(t, lo, hi):
    return "1" if lo < t < hi else "0"


def rays(it, lo, hi, starts):
    """The periodic rays, as words, with the itinerary (it)^infinity; ray periods up to 3 |it|."""
    L, out = len(it), set()
    for t in starts:
        for _ in range(B // L + 12):
            for e in reversed(it):
                t >>= 1
                t = t if side(t, lo, hi) == e else t | HALF
        for q in (1, 2, 3):
            n = (1 << q * L) - 1
            k = (t * n + HALF) >> B
            if abs(t * n - (k << B)) < n << 8:
                word = format(k % n, "0%db" % (q * L))
                if all(side(frac(word[j:] + word[:j]), lo, hi) == it[j % L] for j in range(q * L)):
                    out.update(word[j * L:] + word[:j * L] for j in range(q))
                break
    return out


def stars(words, L):
    """The stars of an R-cycle of the period L, as sets of words."""
    return {frozenset(root(w[j:] + w[:j]) for w in words) for j in range(L)}


def tuned_stars(cycle_words, tune):
    """The stars of the f-cycle of an R-cycle, given by the stars (sets of words) of the R-cycle."""
    return sorted({tuple(sorted({per(tuned(x, tune), i) for x in star}))
                   for star in cycle_words for i in range(len(TUNE[tune][0]))})


def beta_stars(tune):
    """The cycle of beta; stars with a common ray are one star (satellite copies)."""
    out = []
    for i in range(len(TUNE[tune][0])):
        new = {per(x, i) for x in TUNE[tune]}
        for s in [s for s in out if s & new]:
            out.remove(s)
            new |= s
        out.append(new)
    return sorted(tuple(sorted(s)) for s in out)


def run(job):
    family, limb, seed, tune = job
    w = sample(family, limb, random.Random(repr(job[:3])), STEPS)
    theta = int(w[:B], 2)
    lo, hi = theta >> 1, (theta >> 1) | HALF
    shift = [int(w[j:j + B], 2) for j in range(1500)]
    low, up, chain = "0", "1", []
    while True:
        for (r, s), (x, y) in LIMB.items():
            lw, uw = ("".join((low, up)[int(d)] for d in z) for z in (x, y))
            if frac(lw) < theta < frac(uw):
                break
        else:
            return job, "limb not found", chain
        low, up, m = lw, uw, len(lw)
        if m > 300:
            return job, "deeper" if deeper(w) else "long chain", chain
        it = "".join(side(frac(low[j:] + low[:j]), lo, hi) for j in range(m))
        same = all(side(shift[j], lo, hi) == it[j] for j in range(m - 1))
        chain.append(m)
        if not (same and frac(low) < shift[m] < frac(up)):
            break
    size_f, wt = len(TUNE[tune][0]), tuned(w, tune)       # wt[n:] is the angle of z_(n+1), so x_t = z_(pt) is wt[pt-1:]
    orbit = [int(wt[n:n + BITS], 2) for n in range(STEPS // 2 * size_f - 1, STEPS * size_f - 1, size_f)]
    rng = random.Random(1)
    starts = [rng.getrandbits(B) for _ in range(12)] + [theta + 1, theta - 1, frac(low), frac(up)]
    a = LIMBS[limb]
    alpha = stars([a[j:] + a[:j] for j in range(len(a))], len(a))
    size = len(root(it))                                  # the period of p_i; f^size permutes its rays
    p = stars({x[j:] + x[:j] for x in (low, up) for j in range(0, m, size)}, size)
    base = tuned_stars(alpha | p, tune) + (beta_stars(tune) if tune != "-" else [])
    best = 0
    for i in range(1, IMAX + 1):
        o = it * i + it[:-1] + "10"[int(it[-1])]
        if len(o) > 250 or len(o) * size_f > 900:
            break
        found = rays(o, lo, hi, starts)
        if len(found) < 2:
            return job, "one ray", chain + [i]
        (g,), orb = ranks([base + tuned_stars(stars(found, len(o)), tune)], orbit)
        best = max(best, good_count(g, orb))
        if best >= LEAST:
            return job, "good", chain, i
    return job, "O fails", chain, best


def main():
    num, jobs = (list(map(int, sys.argv[1:3])) + [20, 20][len(sys.argv[:3]) - 1:])
    tunes = sys.argv[3].split(",") if len(sys.argv) > 3 else ["-"]
    todo = [(f, l, s, t) for t in tunes for f in ("free", "random", "sturmian", "thue-morse") for l in LIMBS for s in range(num)]
    kinds, steps, least, rows = Counter(), Counter(), Counter(), []
    with Pool(jobs) as pool:
        for r in pool.imap_unordered(run, todo):
            kinds[r[0][3], r[1]] += 1
            if r[1] == "good":
                steps[len(r[2])] += 1
                least[r[3]] += 1
            elif r[1] != "deeper":
                rows.append(r)
    print(dict(kinds))
    print("length of the chain:", sorted(steps.items()))
    print("least i that suffices:", sorted(least.items()))
    for r in sorted(rows, key=str)[:25]:
        print(*r)


if __name__ == "__main__":
    main()
