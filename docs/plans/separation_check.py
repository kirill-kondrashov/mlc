#!/usr/bin/env python3
"""Test of Theorem (S) of finite_renormalization.md: for every d >= 1 rational rays separate 0 from z_d = f^d(0).

For c with the external angle theta, and every d <= DMAX: the rays at the fixed points of f^d are found from their
itineraries (all words of the length d with respect to theta/2, theta/2 + 1/2), by pulling back an angle.  Gamma is the
union of the stars with at least two rays.  Then the puzzle of Gamma is built from the depth 0 on, as an equivalence
relation on z_0, z_1, ..., and the least depth n <= DEPTH with z_d not in P_n(0) is recorded.

This is stronger than (S), which allows the rays at any repelling cycles.
Families: a random angle; random angles tuned one to four times, so that c is renormalizable with several periods; the
Feigenbaum point (Thue-Morse angle).  A star with more than TURNS rays per orbit is not found ("many rays").

Checks of the test itself: the stars are unlinked and 2^d maps them to themselves; and a control: for a c with the
renormalization periods p_1 | p_2 | ..., the rays at the fixed points of f^e for all e < p_i must NOT separate 0 from
z_(p_i) at any depth ("control").

usage: taskset -c 1-20 separation_check.py [samples per family] [jobs] [largest d]
"""
import random
import sys
from collections import Counter, defaultdict
from multiprocessing import Pool

import numpy as np

BITS, DEPTH, TIMES, SETTLE, TURNS = 200, 60, 140, 200, 48     # with 61 bits rays closer than 2^-57 are confused
HALF, MASK = 1 << (BITS - 1), (1 << BITS) - 1
TOL = 1 << 14
WORDS = {"2": ("01", "10"), "3s": ("001", "010"), "3p": ("011", "100"), "4": ("0011", "0100"), "5p": ("01111", "10000")}
FAMILIES = ["-", "2", "3s", "3p", "4", "2.2", "2.3s", "3s.2", "3p.2", "2.2.2", "2.3p.2", "2.2.2.2", "feigenbaum"]


def word(family, seed):
    if family == "feigenbaum":
        s = "0"
        while len(s) < 4096:
            s += s.translate(str.maketrans("01", "10"))
        return s
    rng = random.Random("%s %d" % (family, seed))
    w = "".join(rng.choice("01") for _ in range(4 * TIMES))
    for t in reversed(family.split(".")) if family != "-" else []:
        w = "".join(WORDS[t][int(b)] for b in w)
    return w


def stars(theta, d):
    """The rays at the fixed points of f^d with at least two rays, one star for every point."""
    lo, hi = theta >> 1, (theta >> 1) | HALF
    words = np.arange(1 << d, dtype=object)
    t = np.full(1 << d, int(0.3141592 * (1 << BITS)), object)
    seen = []
    for r in range(SETTLE + TURNS):
        for i in range(d):                                # one preimage with the digit i of the word
            t = t >> 1
            t = np.where(((lo < t) & (t < hi)) == ((words >> i) & 1 == 1), t, t | HALF)
        if r >= SETTLE:
            seen.append(t)
    seen = np.sort(np.array(seen), axis=0)
    out, many = [], 0
    for k in range(1 << d):
        a = seen[:, k]
        star = a[np.concatenate(([True], np.diff(a) > TOL))]
        if len(star) > 1 and star[0] + (MASK - star[-1]) < TOL:
            star = star[:-1]
        if len(star) == TURNS:
            many += 1
        elif len(star) > 1:
            out.append(star)
    return out, many


def check(st, d):
    """The stars are unlinked, and 2^d maps every star to itself."""
    for i, s in enumerate(st):
        for t in st[i + 1:]:
            assert len(set((np.searchsorted(s, t) % len(s)).tolist())) == 1, "linked stars"
        image = np.array([(int(a) << d) & MASK for a in s.tolist()], object)
        for a in image:
            gap = np.abs(s - a)
            assert np.minimum(gap, MASK - gap).min() < TOL << d, "not invariant"


def separation(st, z, side, d):
    """The least depth at which z_0 and z_d are in different pieces of the puzzle of the stars, or None."""
    base = np.ones((len(z), len(z)), bool)
    for s in st:
        v = np.searchsorted(s, z) % len(s)
        base &= v[:, None] == v[None, :]
    same = base
    for n in range(DEPTH + 1):
        if not same[0, d]:
            return n
        k = len(same) - 1
        crit = same[1, 1:]
        new = base[:k, :k] & same[1:, 1:] & (crit[:, None] | (side[:k, None] == side[None, :k]))
        new[0], new[:, 0] = base[0, :k] & crit, base[:k, 0] & crit
        same = new
    return None


def run(job):
    family, seed, dmax = job
    w = word(family, seed)
    theta = int(w[:BITS], 2)
    z = np.array([theta >> 1] + [int(w[n:n + BITS], 2) for n in range(TIMES)], object)       # z[j] = the angle of z_j
    lo, hi = theta >> 1, (theta >> 1) | HALF
    side = (lo < z) & (z < hi)
    result, below = [], []
    periods = np.cumprod([len(WORDS[t][0]) for t in family.split(".")]).tolist() if family in FAMILIES[1:-1] else []
    periods = [2, 4, 8] if family == "feigenbaum" else periods
    for d in range(1, dmax + 1):
        st, many = stars(theta, d)
        check(st, d)
        if d in periods:
            result.append((d, "control ok" if separation(below, z, side, d) is None else "CONTROL FAILS", None))
        n = separation(st, z, side, d)
        result.append((d, "sep" if n is not None else "many rays" if many else "FAILS", n))
        below += st
    return job, result


def main():
    num, jobs, dmax = (list(map(int, sys.argv[1:4])) + [20, 20, 9][len(sys.argv[:4]) - 1:])
    todo = [(f, s, dmax) for f in FAMILIES for s in range(1 if f == "feigenbaum" else num)]
    table, depth, bad = defaultdict(Counter), defaultdict(int), []
    with Pool(jobs) as pool:
        for job, result in pool.imap_unordered(run, todo):
            for d, kind, n in result:
                table[job[0]][kind] += 1
                if kind == "sep":
                    depth[job[0]] = max(depth[job[0]], n)
                elif kind != "control ok":
                    bad.append((kind, job[0], job[1], d))
    for f in FAMILIES:
        print("%-12s %s  largest depth %d" % (f, dict(table[f]), depth[f]))
    for b in sorted(bad)[:25]:
        print(*b)


if __name__ == "__main__":
    main()
