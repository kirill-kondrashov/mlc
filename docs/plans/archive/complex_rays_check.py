#!/usr/bin/env python3
"""First test for complex c (section 8.8 of preperiodic_rays.md): do periodic rays suffice?

Everything is done with external angles; no Julia set is drawn and no c is computed.
c is given by an external angle theta of the critical value (a long word of bits).  Two periodic rays land
together iff they have the same itinerary for the partition of the circle by theta/2, theta/2 + 1/2.
Gamma = cycle(alpha) + a few cycles O with at least two rays at each point (alpha: of the last renormalization).
n is good if the piece of depth 1 with z_n (a gap of the stars of Gamma and -Gamma) has no edge in Gamma.
For each c the script looks for one Gamma with at least 3 good n in the second half of the orbit:
first all cycles with rays of the period <= maxper; if they fail, the cycles whose itineraries are parts of the
kneading sequence (period <= 130), and an orbit ten times as long.  A failure at a c whose kneading sequence is
(word *) repeated is counted as "deeper": there the last renormalization is not the one of the sample.

usage: taskset -c 1-20 complex_rays_check.py [samples per family] [jobs] [largest period]
"""
import random
import sys
from bisect import bisect_right
from collections import Counter, defaultdict
from multiprocessing import Pool

import numpy as np

STEPS, BITS, INNER, LEAST = 4000, 960, 192, 3      # so many bits tell apart all the angles that occur, also after tuning
HALF, MASK = 1 << (BITS - 1), (1 << BITS) - 1
LIMBS = {"1/3": "001", "1/4": "0001", "2/5": "01001", "1/2": "01"}   # the lower angle at alpha of the wake
UPPER = {"1/3": "010", "1/4": "0010", "2/5": "01010", "1/2": "10"}
# (lower, upper) words of the root of a copy: basilica, rabbit, airplane, 3/15-4/15, 1/15-2/15
TUNE = {"-": ("0", "1"), "2": ("01", "10"), "3s": ("001", "010"), "3p": ("011", "100"),
        "4": ("0011", "0100"), "2*3s": ("010110", "011001")}


def per(word, shift=0):
    """The first BITS bits of the periodic angle .(word)^infinity, shifted."""
    w = word[shift:] + word[:shift]
    return int((w * (BITS // len(w) + 1))[:BITS], 2)


def driver(kind, rng, k):
    """A word of length k in two letters; a longer k gives a continuation of the same word."""
    rng = random.Random(rng.random())
    if kind == "random":
        return "".join(rng.choice("01") for _ in range(k))
    if kind == "sturmian":
        a, x = rng.random(), rng.random()
        return "".join(str(int((n + 1) * a + x) - int(n * a + x)) for n in range(k))
    s = "0"                                             # Thue-Morse
    while len(s) < k:
        s += s.translate(str.maketrans("01", "10"))
    return s[:k]


def sample(family, limb, rng, steps):
    """theta in the limb, as a word: a random prefix, then a driver in the letters u, v; then tuned."""
    size = steps + 2000
    while True:
        if family == "free":
            w = driver("random", rng, size)
        else:
            u, v = ("".join(rng.choice("01") for _ in range(rng.randint(1, 6))) for _ in "uv")
            if u + v == v + u:
                continue
            pre = "".join(rng.choice("01") for _ in range(rng.randint(0, 10)))
            w = pre + "".join(u if d == "0" else v for d in driver(family, rng, size))
        if per(LIMBS[limb]) < int(w[:BITS], 2) < per(UPPER[limb]):
            return w[:size]


def tuned(w, tune):
    return "".join(TUNE[tune][int(b)] for b in w)


def root(w):
    i = (w + w).find(w, 1)
    return w[:i]


def cycles(theta, maxper, tune="-"):
    """theta: the angle in the family of the last renormalization; the rays are tuned at the end.
    The cycles with at least two rays at each point: a list of lists of stars (sorted tuples of angles)."""
    lo, hi = theta >> 1, (theta >> 1) | HALF
    points = defaultdict(set)
    for n in range(1, maxper + 1):
        for k in range(1, 2 ** n - 1):
            w = format(k, "0%db" % n)
            if root(w) != w or w != min(w[i:] + w[:i] for i in range(n)):
                continue
            ang = [per(w, i) for i in range(n)]
            words = [w[i:] + w[:i] for i in range(n)]
            it = "".join("1" if lo < a < hi else "0" for a in ang)
            r = len(root(it))
            for i in range(n):
                points[(it[i:] + it[:i])[:r]].add(words[i])
    out, seen = [], set()
    for key, rays in points.items():
        if key in seen or len(rays) < 2:
            continue
        orbit = [key[i:] + key[:i] for i in range(len(key))]
        seen.update(orbit)
        copies = [[tuned(w, tune) for w in points[o]] for o in orbit]
        out.append(sorted({tuple(sorted(per(w, i) for w in star))
                           for star in copies for i in range(len(TUNE[tune][0]))}))
    return out


def neg(star):
    return tuple(sorted((a + HALF) & MASK for a in star))


def ranks(cyc, orbit):
    """Replace the angles by their places in the circular order: even for the rays, odd for the orbit."""
    every = sorted({a for c in cyc for s in c for t in (s, neg(s)) for a in t})
    num = {a: 2 * i for i, a in enumerate(every)}
    new = [[(tuple(num[a] for a in s), tuple(num[a] for a in neg(s))) for s in c] for c in cyc]
    return new, np.array([2 * bisect_right(every, a) - 1 for a in orbit])


def deeper(w):
    """The least n > 1 such that the kneading sequence is n-periodic off the multiples of n."""
    theta = int(w[:BITS], 2)
    lo, hi = theta >> 1, (theta >> 1) | HALF
    v = [lo < int(w[n:n + BITS], 2) < hi for n in range(STEPS)]
    for n in range(2, STEPS // 8):
        if all(v[i] == v[i + n] for i in range(STEPS - n) if (i + 1) % n):
            return n
    return None


def pulled_cycles(w, tune, longest=130, starts=130):
    """Cycles with at least two rays whose itinerary is a part of the kneading sequence, by pulling back rays."""
    bits = 3 * INNER
    theta, half = int(w[:bits], 2), 1 << (bits - 1)
    lo, hi = theta >> 1, (theta >> 1) | half
    v = "".join("1" if lo < int(w[n:n + bits], 2) < hi else "0" for n in range(starts + longest))
    seen = set()

    def back(t, side):
        t >>= 1
        return t if (lo < t < hi) == (side == "1") else t | half

    for r in range(1, longest + 1):
        for n in range(starts):
            it = v[n:n + r]
            key = min(it[i:] + it[:i] for i in range(r))
            if root(it) != it or key in seen:
                continue
            seen.add(key)
            rays = set()
            for t in (theta + 1, theta - 1, 0, half, half >> 1, half | half >> 1):
                for _ in range(bits // r + 2):
                    for side in reversed(it):
                        t = back(t, side)
                path = []
                while (first := t >> (bits - 2 * INNER)) not in path:
                    path.append(first)
                    for side in reversed(it):
                        t = back(t, side)
                loop = path[path.index(first):]       # the rays before it are only near a periodic ray
                shift = r * len(loop)
                if shift < INNER and all(a >> shift == a & ((1 << 2 * INNER - shift) - 1) for a in loop):
                    rays.update(format(a, "0%db" % (2 * INNER))[:shift] for a in loop)
            if len(rays - {"0", "1"}) < 2:                 # the fixed point beta has one ray, 0 = 1
                continue
            size, orbit = len(TUNE[tune][0]), set()
            for j in range(r):
                for i in range(size):
                    orbit.add(tuple(sorted(per(tuned(a[j:] + a[:j], tune), i) for a in rays)))
            yield sorted(orbit)


def good_count(gamma, orbit):
    """The number of the places in orbit whose gap has no edge in Gamma."""
    stars = [(s, True) for s, _ in gamma] + [(t, False) for _, t in gamma]
    ends = np.array(sorted((a, g) for s, g in stars for a in s))
    pos, isg = ends[:, 0], ends[:, 1]
    m = len(pos)
    assert len(set(pos.tolist())) == m
    sig = np.stack([np.searchsorted(np.array(s), pos, side="right") % len(s)
                    for s, _ in stars], axis=1)           # interval i is (pos[i], pos[i+1])
    touch = defaultdict(bool)
    keys = [row.tobytes() for row in sig]
    for i, k in enumerate(keys):
        touch[k] |= bool(isg[i] or isg[(i + 1) % m])
    # unlinked stars: (number of gaps) = 1 + sum (rays - 1)
    assert len(touch) == 1 + sum(len(s) - 1 for s, _ in stars), "linked stars"
    ok = np.array([not touch[k] for k in keys])
    return int(ok[(np.searchsorted(pos, orbit, side="right") - 1) % m].sum())


def search(alpha, cyc, orbit):
    """The best number of good n for alpha alone, and with one more cycle."""
    (alpha, *rest), orbit = ranks([alpha] + cyc, orbit)
    return good_count(alpha, orbit), max((good_count(alpha + c, orbit) for c in rest), default=0)


def run(job):
    family, limb, tune, seed, maxper = job
    word = sample(family, limb, random.Random(repr(job[:4])), STEPS)
    w = tuned(word, tune)
    orbit = [int(w[n:n + BITS], 2) for n in range(STEPS // 2, STEPS)]
    a = per(tuned(LIMBS[limb], tune))
    cyc = cycles(int(word[:BITS], 2), maxper, tune)
    alpha = next(c for c in cyc if any(a in s for s in c))
    cyc.remove(alpha)
    base, best = search(alpha, cyc, orbit)
    if max(base, best) >= LEAST:
        return job, word[:60], "alpha" if base >= LEAST else "one more", max(base, best)
    if deeper(word):
        return job, word[:60], "deeper", deeper(word)
    word = sample(family, limb, random.Random(repr(job[:4])), 10 * STEPS)
    w = tuned(word, tune)
    orbit = [int(w[n:n + BITS], 2) for n in range(5 * STEPS, 10 * STEPS)]
    known = {a for s in alpha for a in s} | {c[0][0] for c in cyc}
    best = max(search(alpha, cyc, orbit))
    for c in pulled_cycles(word, tune):
        if best >= LEAST:
            break
        if c[0][0] not in known and not known & set(c[0]):
            best = max(best, *search(alpha, [c], orbit))
    return job, word[:60], "long search" if best >= LEAST else "FAIL", best


def main():
    num, jobs, maxper = (list(map(int, sys.argv[1:])) + [20, 20, 11][len(sys.argv) - 1:])
    todo = [(f, l, t, s, maxper) for f in ("free", "random", "sturmian", "thue-morse")
            for l in LIMBS for t in TUNE for s in range(num)]
    table, rows = defaultdict(Counter), []
    with Pool(jobs) as pool:
        for job, w, kind, count in pool.imap_unordered(run, todo):
            table[job[:2]][kind] += 1
            if kind in ("long search", "FAIL"):
                rows.append((kind, job, count, w))
    for key in sorted(table):
        print("%-11s limb %s" % key, dict(table[key]))
    print("total", dict(sum(table.values(), Counter())))
    for r in sorted(rows):
        print(*r)


if __name__ == "__main__":
    main()
