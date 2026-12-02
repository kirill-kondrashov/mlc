"""R123 analogue: hull of the q external rays landing at the alpha fixed point of f_c, c in the
p/q-limb (the simplest satellite hull, M = q sides).  Exact rational angles.  Shortest side
l_min versus 1/M, and covering time n = least n with 2^n * l >= 2 for every side (the doubling
map on a side of length l covers the circle twice)."""
from fractions import Fraction as F
from math import gcd, ceil, log2
import json
def alpha_angles(p, q):
    # the unique q-cycle of angles with rotation number p/q under doubling
    for num in range(1, 2 ** q - 1):
        th = F(num, 2 ** q - 1)
        orb = [th * 2 ** j % 1 for j in range(q)]
        s = sorted(orb)
        if len(set(orb)) == q and all(s[(s.index(o) + p) % q] == o * 2 % 1 for o in orb):
            return s
out = []
for p, q in [(1, 2), (1, 3), (2, 5), (1, 5), (3, 8), (1, 8), (5, 13), (1, 13), (8, 21), (1, 21)]:
    s = alpha_angles(p, q)
    sides = [(s[(i + 1) % q] - s[i]) % 1 for i in range(q)]
    lmin = min(sides)
    n = max(ceil(log2(2 / float(l))) for l in sides)
    out.append({"pq": [p, q], "M": q, "l_min": float(lmin), "l_min_times_M": float(lmin * q), "covering_time": n})
    print(out[-1])
json.dump(out, open("r123_results.json", "w"), indent=1)
