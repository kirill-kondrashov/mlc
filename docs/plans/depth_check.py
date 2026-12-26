#!/usr/bin/env python3
"""Test of Lemma (H), section 8.12 of preperiodic_rays.md: Gamma = cycle(alpha) + cycle(beta) and the depth m.

For each c (external angles, as in complex_rays_check.py) the least m is found such that at least 3 of the times
n = p t in the second half of the orbit are in N_m: the piece of depth m with z_n has no edge in Gamma.
Only the pieces that touch Gamma are built, as sets of intervals of angles, by pulling back from the depth 0; the
two preimages of a piece without the critical value are told apart by the diameter theta/2, theta/2 + 1/2.  Reported apart: c for which a late part of the kneading sequence of the inner
parameter repeats its first 11 letters (perhaps recurrent) and the others; only for a c that is not recurrent the lemma gives 3'.

usage: taskset -c 1-20 depth_check.py [samples per family] [jobs] [largest depth] [tunings, e.g. 2,3s]
"""
import random
import sys
from bisect import bisect_right
from collections import Counter, defaultdict
from multiprocessing import Pool

from complex_rays_check import LEAST, LIMBS, STEPS, TUNE, deeper, sample, tuned

B = 700
HALF, MASK = 1 << (B - 1), (1 << B) - 1


def angle(word, i=0):
    w = word[i:] + word[:i]
    return int((w * (B // len(w) + 1))[:B], 2)


def merge(sets):
    out = []
    for new in sets:
        new = set(new)
        for s in [s for s in out if s & new]:
            out.remove(s)
            new |= s
        out.append(new)
    return [tuple(sorted(s)) for s in out]


def graph(limb, tune):
    size = len(TUNE[tune][0])
    a = LIMBS[limb]
    alpha = [{angle(tuned(a[j:] + a[:j], tune), i) for j in range(len(a))} for i in range(size)]
    beta = [{angle(x, i) for x in TUNE[tune]} for i in range(size)] if tune != "-" else []
    return merge(alpha), merge(beta)


def near(x, y):
    return min((x - y) & MASK, (y - x) & MASK) < 1 << (B // 2)


def lift(piece, key, theta):
    """The intervals of the component of f^(-1)(piece) that has an interval with the left end key."""
    lo, hi = theta >> 1, (theta >> 1) | HALF
    crit = any((a < theta < b) if a < b else (theta > a or theta < b) for a, b in piece)
    out = []
    for a, b in piece:
        for add in (0, HALF):
            x = (a >> 1) | add
            out.append((x, (x + (((b - a) & MASK) >> 1)) & MASK))
    if not crit:                                         # two components, on the two sides of the diameter
        out = [i for i in out if (lo < i[0] < hi) == (lo < key < hi)]
    k = min(range(len(out)), key=lambda i: min((out[i][0] - key) & MASK, (key - out[i][0]) & MASK))
    assert near(out[k][0], key)
    out[k] = (key, out[k][1])                            # the exact ray in place of the rounded one
    return out


def gaps(stars):
    """The ends in order, and for every interval (between an end and the next one) the number of its gap."""
    ends = sorted((a, k, i) for k, s in enumerate(stars) for i, a in enumerate(s))
    place = {(k, i): n for n, (_, k, i) in enumerate(ends)}
    num, count = [None] * len(ends), 0
    for n in range(len(ends)):
        if num[n] is None:
            while num[n] is None:
                num[n] = count
                _, k, i = ends[(n + 1) % len(ends)]
                n = place[k, (i - 1) % len(stars[k])]
            count += 1
    assert count == 1 + sum(len(s) - 1 for s in stars), "linked stars"
    return [e[0] for e in ends], num


def run(job):
    family, limb, tune, seed, deepest = job
    word = sample(family, limb, random.Random(repr(job[:4])), STEPS)
    if deeper(word):                                     # renormalizable again: 2 fails, and the pieces grow like 2^m
        return job, "deeper", 0, 0
    w, size = tuned(word, tune), len(TUNE[tune][0])
    theta = int(w[:B], 2)
    # w[n:] is the angle of z_(n+1), so x_t = z_(pt), the points in K_0, are w[pt-1:]
    orbit = [int(w[n:n + B], 2) for n in range(STEPS // 2 * size - 1, STEPS * size - 1, size)]
    alpha, beta = graph(limb, tune)
    pos, num = gaps(sorted(alpha + beta))
    zero_level = defaultdict(list)
    for n, a in enumerate(pos):
        zero_level[num[n]].append((a, pos[(n + 1) % len(pos)]))
    # touch[r] is the piece of the depth m that touches Gamma next to the ray r, on the side of the larger angles
    touch = {a: zero_level[num[n]] for n, a in enumerate(pos)}
    image = {a: next(b for b in pos if near((2 * a) & MASK, b)) for a in pos}
    for m in range(1, deepest + 1):
        touch = {a: lift(touch[image[a]], a, theta) for a in pos}
        if max(map(len, touch.values())) > 5000:
            return job, "too large", m, 0
        cover = sorted({i for piece in touch.values() for i in piece})
        left = [i[0] for i in cover]
        good = 0
        for z in orbit:
            a, b = cover[bisect_right(left, z) - 1]      # the intervals are disjoint; the last one may go over 1
            good += not ((z - a) & MASK) < ((b - a) & MASK)
        if good >= LEAST:
            zero = int(word[:B], 2) >> 1
            v = "".join("1" if zero < int(word[n:n + B], 2) < zero | HALF else "0" for n in range(STEPS))
            # recurrent: a late part of the itinerary of the inner parameter begins as its kneading sequence
            long = max(next((k for k in range(60) if v[n + k] != v[k]), 60) for n in range(STEPS // 2, STEPS - 60))
            return job, "good", m, long
    return job, "FAIL", deepest, 0


def main():
    num, jobs, deepest = (list(map(int, sys.argv[1:4])) + [50, 20, 60][len(sys.argv[:4]) - 1:])
    tunes = sys.argv[4].split(",") if len(sys.argv) > 4 else list(TUNE)
    todo = [(f, l, t, s, deepest) for t in tunes for l in LIMBS
            for f in ("free", "random", "sturmian", "thue-morse") for s in range(num)]
    table, rows = defaultdict(Counter), []
    with Pool(jobs) as pool:
        for job, kind, m, long in pool.imap_unordered(run, todo):
            if kind == "good":
                table[job[2], "recurrent?" if long >= 11 else "not recurrent"][m] += 1
            else:
                table[job[2], kind][m] += 1
                rows.append((kind, job))
    for key in sorted(table):
        print("%-5s %-14s" % key, sorted(table[key].items()), sum(table[key].values()))
    for r in sorted(r for r in rows if r[0] != "deeper")[:30]:
        print(*r)


if __name__ == "__main__":
    main()
