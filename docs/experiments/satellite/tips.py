"""Tips of satellite copies: c_tip = tau_i(-2), the Misiurewicz parameter at which the critical
value of the level-i renormalization lands on its beta fixed point, i.e. on the level-i dividing
cycle (period k_i):  f^{K+1}(0) = z, f^k(z) = z  with k = k_i, K = k_{i+1}.
Heuristically the worst point for the PLY-type bound inside the copy (cf. c=-2, where PLY is sharp).
Validation: (1/2): -1.5436890126920764 ; (1/2,1/2): -1.4303576399...
"""
import json, math, sys, itertools, time
from multiprocessing import Pool
import mpmath as mp
from mand import *


def newton_tip(N, z, c, k, K, maxit=80):
    for _ in range(maxit):
        w, wz, wc, _, _ = orbit(z, c, k)
        v, vc = crit_orbit(c, K + 1)
        G1, G2 = w - z, v - z
        a, b, cc, d = wz - 1, wc, -1, vc
        det = a * d - b * cc
        dz = (d * G1 - b * G2) / det
        dc = (-cc * G1 + a * G2) / det
        z, c = z - dz, c - dc
        if N.abs(dz) + N.abs(dc) < N.eps * 10:
            return z, c
        if N.abs(c) > 3 or N.abs(z) > 3:
            return None, None
    return None, None


def tip_of(N, steps):
    comps, rays = build_tower(N, steps)
    i = len(steps)
    k, K = comps[i - 1].k, comps[i].k
    # images of straightened points 0, -1, c2=-1.3107026413368328 under the copy map
    ext1, r1 = build_tower(N, steps + [(1, 2)])
    ext2, r2 = build_tower(N, steps + [(1, 2), (1, 2)])
    P = [(0.0, comps[i].center), (-1.0, ext1[i + 1].center), (-1.3107026413368328, ext2[i + 2].center)]
    # quadratic Lagrange extrapolation to -2
    x = -2.0
    g = 0
    for a, (xa, ca) in enumerate(P):
        L = 1
        for b, (xb, _) in enumerate(P):
            if b != a:
                L *= (x - xb) / (xa - xb)
        g = g + ca * L
    # dividing cycle of level i at center of comps[i], continued to g
    dm = dividing_multipliers(N, comps, rays)
    z, rho = dm[-1]
    zc = z
    for cc in segment(comps[i].center, g, 64):
        zc, _ = newton_cycle(N, zc, cc, k)
        if zc is None:
            raise RuntimeError("continuation to guess failed")
    cyc = [zc]
    for _ in range(k - 1):
        cyc.append(cyc[-1] ** 2 + g)
    v, _ = crit_orbit(g, K + 1)
    z0 = min(cyc, key=lambda u: N.abs(u - v))
    zt, ct = newton_tip(N, z0, g, k, K)
    if zt is None:
        raise RuntimeError("tip Newton failed")
    _, wz, _, _, _ = orbit(zt, ct, k)
    p, q = steps[-1]
    a = complex_rotation(N, wz, p, q)
    T = q * abs(a - p / q)
    Q = q * (-a.imag) / abs(q * a - p) ** 2
    size = N.abs(comps[i].center - comps[i].root)
    return {"steps": steps, "k": k, "tip": [float(mp.re(ct)), float(mp.im(ct))],
            "guess_offset_over_copy": N.abs(ct - g) / N.abs(ct - comps[i].root),
            "tip_minus_root_over_center_minus_root": N.abs(ct - comps[i].root) / size,
            "alpha": [a.real, a.imag], "T": T, "Q": Q, "PLY_bound": math.pi / (k * math.log(2))}


def job(steps):
    t = time.time()
    for kind in ('d', 'mp'):
        N = Num('d') if kind == 'd' else Num('mp', 34)
        try:
            r = tip_of(N, steps)
            r["backend"] = kind
            r["seconds"] = time.time() - t
            if kind == 'd' and math.prod(q for _, q in steps) > 60:
                # cross-check in multiple precision for deeper towers
                r2 = tip_of(Num('mp', 34), steps)
                r["mp_T_diff"] = abs(r2["T"] - r["T"])
                r["mp_Q_diff"] = abs(r2["Q"] - r["Q"])
            return r
        except Exception as e:
            err = str(e)
    return {"steps": steps, "error": err}


if __name__ == "__main__":
    TT = [[(1, 2)] * n for n in range(1, 7)]
    TT += [[(1, 3)] * n for n in range(1, 4)]
    Qs = [2, 3, 5, 8, 13, 21, 34]
    TT += [[(1, q)] for q in Qs + [55]]
    TT += [[(2, 5)], [(3, 8)], [(5, 13)], [(8, 21)]]
    TT += [[(1, a), (1, b)] for a in Qs for b in Qs]
    TT += [[(1, a), (2, 5)] for a in Qs] + [[(2, 5), (1, b)] for b in Qs]
    TT += [[(1, a), (1, b), (1, c)] for a, b, c in itertools.product([2, 5, 13], repeat=3)]
    TT.sort(key=lambda t: -math.prod(q for _, q in t))
    out = []
    with Pool(6) as pool:
        for r in pool.imap_unordered(job, TT):
            out.append(r)
            print({k: (round(v, 5) if isinstance(v, float) else v) for k, v in r.items()
                   if k in ("steps", "k", "T", "Q", "tip", "error", "guess_offset_over_copy", "mp_Q_diff", "seconds")}, flush=True)
            json.dump(out, open("tips.json", "w"))
