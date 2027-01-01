"""Many bushes separate two bushes, unless they are in one flower: a test on real parameters.

For point 6 of "A shorter way through stage 7" in docs/plans/literature_gaps.md. The bushes are the
points of a superattracting cycle of period p, C_j ~ f^j(0), and the vertical arc at C_j is the
external ray of the angle 2^(j-1) theta_1. D_T(a, b) is one more than the number of islands of the
time T that separate C_a from C_b. It satisfies

    D_0(a, b) = 1,   D_{T+1}(0, b) = D_T(1, b + 1),
    D_{T+1}(a, b) = D_T(a + 1, b + 1)                  if C_a, C_b are on one side of the rays
                                                       theta_1 / 2, (theta_1 + 1) / 2,
    D_{T+1}(a, b) = D_T(a + 1, 1) + D_T(1, b + 1)      otherwise.

Tested for every angle theta_1 of exact period p <= P and T0 = 0, 1, p, 2 p:
* the differences d with D_{T0}(a, a + d) = 1 for all a form a subgroup G of Z / p;
* D_{h (T0 + p)}(a, b) >= h + 1 if b - a is not in G;
* D_T(a, b) does not decrease with T.

The same is tested for every function side, since Lean proves it for all of them (Itineraries.lean,
visits_growth). It is false if the function depends on the time (locked()).

    python3 scripts/tiles.py [P]
"""
import itertools
import sys
from fractions import Fraction


def sides(p, k):
    """The side of C_j, j = 1, ..., p - 1, for theta_1 = k / (2^p - 1); C_0 is on both sides."""
    q = 2 ** p - 1
    theta, x = [0] * p, k
    for j in range(1, p + 1):
        theta[j % p] = x
        x = 2 * x % q
    low = Fraction(k, 2 * q)
    return [low < Fraction(t, q) < low + Fraction(1, 2) for t in theta]


def levels(p, side, steps):
    """The matrices D_0, ..., D_steps for a function side(T, a), which may depend on the time."""
    d = [[0 if a == b else 1 for b in range(p)] for a in range(p)]
    out = [d]
    for t in range(steps):
        new = [[0] * p for _ in range(p)]
        for a in range(p):
            for b in range(p):
                if a == b:
                    continue
                a1, b1 = (a + 1) % p, (b + 1) % p
                split = a != 0 and b != 0 and side(t, a) != side(t, b)
                new[a][b] = d[a1][1 % p] + d[1 % p][b1] if split else d[a1][b1]
        d = new
        out.append(d)
    return out


def next_to(p, d):
    """The differences of bushes that always touch a common tile."""
    return {0} | {s for s in range(1, p) if all(d[a][(a + s) % p] == 1 for a in range(p))}


def check(p, side, hmax=3):
    """The failures for one list of sides, and the order of G at T0 = 2 p."""
    starts = (0, 1, p, 2 * p)
    ds = levels(p, lambda t, a: side[a], hmax * 3 * p)
    bad, order = [], 0
    for t0 in starts:
        group = next_to(p, ds[t0])
        order = len(group)
        if not all((x - y) % p in group for x in group for y in group):
            bad.append((p, side, t0, "not a subgroup"))
        for h in range(hmax + 1):
            d = ds[h * (t0 + p)]
            if any(d[a][b] < h + 1 for a in range(p) for b in range(p) if (b - a) % p not in group):
                bad.append((p, side, t0, "too few islands"))
    if any(ds[t + 1][a][b] < ds[t][a][b] for t in range(len(ds) - 1) for a in range(p) for b in range(p)):
        bad.append((p, side, None, "not monotone"))
    return bad, order


def angles(p):
    """The numerators of the angles of exact period p."""
    q = 2 ** p - 1
    return [k for k in range(1, q) if not any(k * (2 ** d - 1) % q == 0 for d in range(1, p))]


def locked(p=3, steps=60):
    """Sides that depend on the time: C_1 and C_2 are on one side at the times divisible by p, and else not.

    The number of islands between C_a and C_b then grows for some a and stays bounded for others,
    although the difference b - a is the same: the sides have to be the same at all times.
    """
    return levels(p, lambda t, a: t % p != 0 and a == 2, steps)[steps]


def main(top=8):
    count, bad = 0, []
    for p in range(2, top + 1):
        orders = {}
        for k in angles(p):
            failures, order = check(p, sides(p, k))
            count += 1
            bad += failures
            orders[order] = orders.get(order, 0) + 1
        print(f"period {p}: number of angles by the order of G: {dict(sorted(orders.items()))}")
    print(f"{count} angles, {len(bad)} failures")
    lists = [(p, (False,) + x) for p in range(2, top + 1) for x in itertools.product((False, True), repeat=p - 1)]
    wrong = [f for p, side in lists for f in check(p, side)[0]]
    print(f"{len(lists)} functions side, {len(wrong)} failures")
    bad += wrong
    return bad


if __name__ == "__main__":
    sys.exit(1 if main(int(sys.argv[1]) if len(sys.argv) > 1 else 8) else 0)
