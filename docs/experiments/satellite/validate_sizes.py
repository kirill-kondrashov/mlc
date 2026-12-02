"""Validation: sizes of p/q bulbs (period-q satellite components of the main cardioid) and of the
satellite copies M_{p/q} (root-to-tip distance |tau(-2) - tau(1/4)|) against q.
Known: the p/q bulb has diameter ~ sin(pi p/q)/q^2 up to a constant (so ~ q^-3 for 1/q and ~ q^-2
for p/q near an irrational in (0,1)); Yoccoz: the limb diameter is O(1/q).
Exact check: main cardioid root e^{2 pi i t}/2 - e^{4 pi i t}/4."""
import json, math, cmath
import numpy as np
from mand import *
from tips import tip_of
import mpmath as mp

def bulb_diam(N, comp_center, k, nth=48, root=None):
    pts = [complex(root)]
    for j in range(1, nth):
        for ns in (48, 192, 768):
            try:
                path = internal_ray(N, comp_center, k, j / nth, nsteps=ns, tmax=1.0)
                break
            except RuntimeError:
                path = None
        if path is None:
            raise RuntimeError("bulb boundary failed")
        pts.append(complex(path[-1][0]))
    pts = np.array(pts)
    return float(np.max(np.abs(pts[:, None] - pts[None, :])))

if __name__ == "__main__":
    N = Num('d')
    fib = [(1, 2), (1, 3), (2, 5), (3, 8), (5, 13), (8, 21), (13, 34), (21, 55), (34, 89)]
    ones = [(1, q) for q in [2, 3, 4, 5, 7, 10, 14, 20, 30, 50, 70, 100]]
    out = {"root_check": [], "bulbs": [], "copies": []}
    for p, q in fib + ones:
        main = Comp(1, complex(0))
        ch, path = satellite(N, main, p, q)
        t = p / q
        exact = cmath.exp(2j * math.pi * t) / 2 - cmath.exp(4j * math.pi * t) / 4
        out["root_check"].append({"pq": [p, q], "err": abs(path[-1][0] - exact)})
        d = bulb_diam(N, ch.center, q, root=ch.root)
        out["bulbs"].append({"pq": [p, q], "diam": d, "diam_q2_over_sin": d * q * q / math.sin(math.pi * p / q)})
        if q <= 55:
            try:
                r = tip_of(Num('d') if q < 40 else Num('mp', 34), [(p, q)])
            except RuntimeError:
                out["copies"].append({"pq": [p, q], "error": "tip Newton failed"})
                continue
            out["copies"].append({"pq": [p, q], "root_tip": abs(complex(*r["tip"]) - exact),
                                  "root_tip_q2_over_sin": abs(complex(*r["tip"]) - exact) * q * q / math.sin(math.pi * p / q)})
        print(out["bulbs"][-1], out["copies"][-1] if out["copies"] else None, flush=True)
    json.dump(out, open("validation_sizes.json", "w"), indent=1)
    print("max root error", max(x["err"] for x in out["root_check"]))
