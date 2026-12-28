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

    python3 scripts/tiles.py [P]
"""
import sys
from fractions import Fraction


def levels(p, k, steps):
    """The matrices D_0, ..., D_steps for theta_1 = k / (2^p - 1)."""
    q = 2 ** p - 1
    theta, x = [0] * p, k
    for j in range(1, p + 1):
        theta[j % p] = x
        x = 2 * x % q
    low = Fraction(k, 2 * q)
    side = [low < Fraction(t, q) < low + Fraction(1, 2) for t in theta]
    d = [[0 if a == b else 1 for b in range(p)] for a in range(p)]
    out = [d]
    for _ in range(steps):
        new = [[0] * p for _ in range(p)]
        for a in range(p):
            for b in range(p):
                if a == b:
                    continue
                a1, b1 = (a + 1) % p, (b + 1) % p
                split = a != 0 and b != 0 and side[a] != side[b]
                new[a][b] = d[a1][1 % p] + d[1 % p][b1] if split else d[a1][b1]
        d = new
        out.append(d)
    return out


def next_to(p, d):
    """The differences of bushes that always touch a common tile."""
    return {0} | {s for s in range(1, p) if all(d[a][(a + s) % p] == 1 for a in range(p))}


def check(p, k, hmax=3):
    """The failures for one angle, and the order of G at T0 = 2 p."""
    starts = (0, 1, p, 2 * p)
    ds = levels(p, k, hmax * 3 * p)
    bad, order = [], 0
    for t0 in starts:
        group = next_to(p, ds[t0])
        order = len(group)
        if not all((x - y) % p in group for x in group for y in group):
            bad.append((p, k, t0, "not a subgroup"))
        for h in range(hmax + 1):
            d = ds[h * (t0 + p)]
            if any(d[a][b] < h + 1 for a in range(p) for b in range(p) if (b - a) % p not in group):
                bad.append((p, k, t0, "too few islands"))
    if any(ds[t + 1][a][b] < ds[t][a][b] for t in range(len(ds) - 1) for a in range(p) for b in range(p)):
        bad.append((p, k, None, "not monotone"))
    return bad, order


def angles(p):
    """The numerators of the angles of exact period p."""
    q = 2 ** p - 1
    return [k for k in range(1, q) if not any(k * (2 ** d - 1) % q == 0 for d in range(1, p))]


def main(top=8):
    count, bad = 0, []
    for p in range(2, top + 1):
        orders = {}
        for k in angles(p):
            failures, order = check(p, k)
            count += 1
            bad += failures
            orders[order] = orders.get(order, 0) + 1
        print(f"period {p}: number of angles by the order of G: {dict(sorted(orders.items()))}")
    print(f"{count} angles, {len(bad)} failures")
    return bad


if __name__ == "__main__":
    sys.exit(1 if main(int(sys.argv[1]) if len(sys.argv) > 1 else 8) else 0)
