#!/usr/bin/env python3
"""Test of section 8.14 of preperiodic_rays.md: the tableau with rings P_p(0) - P_(p+m)(0) of any depth m.

Gamma = cycle(alpha) + cycle(beta), as in depth_check.py; m is the least depth found there.  h[j] is the number of the n
with z_j in P_n(0) (cut off at DEPTH).  An m-child of p is N >= 1 with z_N in P_(p+m)(0) and z_j not in P_(p+N-j)(0) for
0 < j < N.  p is m-excellent if no z_j is in P_p(0) - P_(p+m)(0).  p0: z_r is not in P_p0(0) for 0 < r < m.
Checked for p0 <= p, for times below the cut-off only:
 A  the first return to P_(p+m)(0) is an m-child;
 B  the weight 2^-#{j : z_j in P_(q-j)(0)} of a child q = p + N is at least half of that of p, and q has one parent only;
 C  a child of an excellent p is excellent;
 D  if q = p + N1 (first return) is not excellent, by the least witness j, there is a second child not later than the
    first return to P_(p+m)(0) after j;
 E  if p is excellent, there is a second child not later than the return number h[N1]/N1 + 2;
 G  a child of a p in N_m is in N_m.

usage: taskset -c 1-20 tableau_depth_check.py [samples per family] [jobs] [tunings, e.g. 2,3s]
"""
import random
import sys
from bisect import bisect_right
from collections import Counter
from multiprocessing import Pool

import numpy as np

from complex_rays_check import LIMBS, STEPS, TUNE, deeper, sample, tuned
from depth_check import B, HALF, MASK, gaps, graph, lift, near, run as least_depth

DEPTH, TIMES = 240, 560


def orbit_data(job, m):
    """h, and the times n < DEPTH in N_m."""
    family, limb, tune, seed, _ = job
    w = tuned(sample(family, limb, random.Random(repr(job[:4])), STEPS), tune)
    theta = int(w[:B], 2)
    lo, hi = theta >> 1, (theta >> 1) | HALF
    z = [lo] + [int(w[n:n + B], 2) for n in range(TIMES + DEPTH)]     # z[0] is an angle at the critical point
    alpha, beta = graph(limb, tune)
    pos, num = gaps(sorted(alpha + beta))
    gap = np.array([num[bisect_right(pos, a) - 1] for a in z])
    side = np.array([lo < a < hi for a in z])
    same, inside = gap[:, None] == gap[None, :], side[:, None] == side[None, :]
    h = np.zeros(len(z), int)
    alive = np.ones(len(z), bool)
    for n in range(DEPTH):                                            # same = "in one piece of the depth n"
        k = len(same)
        alive = alive[:k] & same[0]
        h[:k] += alive
        crit = same[1, 1:]                                            # z_(i+1) is in the piece of the critical value
        new = same[1:, 1:] & (crit[:, None] | inside[:k - 1, :k - 1])
        new[0], new[:, 0] = crit, crit
        same = new
    piece0 = {}
    for n, a in enumerate(pos):
        piece0.setdefault(num[n], []).append((a, pos[(n + 1) % len(pos)]))
    touch = {a: piece0[num[n]] for n, a in enumerate(pos)}
    image = {a: next(b for b in pos if near((2 * a) & MASK, b)) for a in pos}
    for _ in range(m):
        touch = {a: lift(touch[image[a]], a, theta) for a in pos}
    inner = [not any(((x - a) & MASK) < ((b - a) & MASK) for piece in touch.values() for a, b in piece) for x in z[:DEPTH]]
    return h[:TIMES], inner


def run(job):
    if deeper(sample(job[0], job[1], random.Random(repr(job[:4])), STEPS)):
        return job, "renormalizable", {}
    r = least_depth(job)
    if r[1] != "good":
        return job, r[1], {}
    m = r[2]
    h, inner = orbit_data(job, m)
    out = Counter()
    if h[1:].max() >= DEPTH:
        return job, "cut-off reached", {}
    p0 = int(max(h[1:m], default=0))
    weight = [2.0 ** -sum(1 for j in range(1, q) if h[j] > q - j) for q in range(DEPTH)]
    parent = {}
    total = sum(weight[q] for q in range(max(p0, 1), DEPTH) if inner[q])
    for p in range(max(p0, 1), DEPTH):
        returns = [j for j in range(1, TIMES) if h[j] > p + m]
        excellent = not any(p < x <= p + m for x in h[1:])
        # no j with h[j] + j > p + N before N
        reach, kids, at = 0, [], 1
        for n in returns:
            while at < n:
                reach = max(reach, h[at] + at)
                at += 1
            if reach <= p + n:
                kids.append(n)
        if not returns:
            out["no return"] += 1
            continue
        first = returns[0]
        out["A ok" if kids and kids[0] == first else "A FAILS"] += 1
        for n in kids:
            q = p + n
            if q >= DEPTH:
                continue
            out["B ok" if weight[q] >= weight[p] / 2 else "B FAILS"] += 1
            out["B parent" if q not in parent else "B FAILS (parent)"] += 1
            parent[q] = p
            ex = not any(q < x <= q + m for x in h[1:])
            if excellent:
                out["C ok" if ex else "C FAILS"] += 1
            if inner[p]:
                out["G ok" if inner[q] else "G FAILS"] += 1
        q = p + first
        j = next((j for j in range(1, TIMES) if q < h[j] <= q + m), None)
        if j is not None:
            t = next((n for n in returns if n > j), None)
            if t is not None:
                out["D ok" if len(kids) > 1 and kids[1] <= t else "D FAILS"] += 1
        if excellent:
            k = h[first] // first + 2
            if len(returns) >= k:
                out["E ok" if len(kids) > 1 and kids[1] <= returns[k - 1] else "E FAILS"] += 1
    return job, "tested", out, m, total


def main():
    num, jobs = (list(map(int, sys.argv[1:3])) + [2, 20][len(sys.argv[:3]) - 1:])
    tunes = sys.argv[3].split(",") if len(sys.argv) > 3 else list(TUNE)
    todo = [(f, l, t, s, 60) for t in tunes for l in LIMBS for f in ("free", "random", "sturmian", "thue-morse") for s in range(num)]
    kinds, total, depths, sums, bad = Counter(), Counter(), Counter(), [], []
    with Pool(jobs) as pool:
        for r in pool.imap_unordered(run, todo):
            kinds[r[1]] += 1
            total.update(r[2])
            if r[1] == "tested":
                depths[r[3]] += 1
                sums.append(r[4])
                if any("FAILS" in k for k in r[2]):
                    bad.append((r[0], dict(r[2])))
    print(dict(kinds), "m:", sorted(depths.items()))
    print(sorted(total.items()))
    print("sum of the weights over N_m below the cut-off: least, median", min(sums, default=0), sorted(sums)[len(sums) // 2] if sums else 0)
    for b in bad[:12]:
        print(*b)


if __name__ == "__main__":
    main()
