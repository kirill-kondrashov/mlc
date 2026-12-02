"""R82 / R154 / g1-g3 uniformity: complex rotations of the dividing cycles of satellite towers.

For a tower s = (p_1/q_1, ..., p_n/q_n) we compute the center c of the hyperbolic component of
period k_{n+1} = q_1...q_n obtained by successive satellite bifurcations, and, at c, the multiplier
rho_i of the dividing cycle of level i (period k_i = q_1...q_{i-1}: the cycle attracting on the
level-(i-1) component).  alpha_i = log(rho_i)/(2 pi i), branch nearest p_i/q_i.

Quantities:  T_i = q_i |alpha_i - p_i/q_i|     (R82: bounded by absolute c_1 + c_2)
             Q_i = q_i (-Im alpha_i) / |q_i alpha_i - p_i|^2
                 = q_i * (modulus of the maximal annulus of class (q_i, p_i) in the
                   quotient torus of the dividing cycle);  PLY gives Q_i >= pi/(k_i log 2);
                   the tangent-disc form of R82 asks Q_i >= const > 0.
"""
import json, math, sys, time, itertools
from multiprocessing import Pool
import mpmath as mp
from mand import *


def run_tower(steps):
    t0 = time.time()
    res = None
    for kind, dps in (('d', 0), ('mp', 34)):
        N = Num(kind, dps) if kind == 'mp' else Num('d')
        try:
            comps, rays = build_tower(N, [(p, q) for p, q in steps])
            dm = dividing_multipliers(N, comps, rays)
        except Exception as e:
            res = {"steps": steps, "error": str(e), "backend": kind}
            continue
        # absolute size of the deepest bulb (scale in c)
        scale = min(cp.scale for cp in comps[1:])
        if kind == 'd' and scale < 3e-8:
            continue  # redo in multiple precision
        levels = []
        for i, ((z, rho), (p, q)) in enumerate(zip(dm, steps), start=1):
            a = complex_rotation(N, rho, p, q)
            T = q * abs(a - p / q)
            Q = q * (-a.imag) / abs(q * a - p) ** 2
            levels.append({"i": i, "k": comps[i - 1].k, "p": p, "q": q, "alpha": [a.real, a.imag],
                           "rho": [float(mp.re(rho)) if kind == 'mp' else rho.real,
                                   float(mp.im(rho)) if kind == 'mp' else rho.imag],
                           "T": T, "Q": Q, "PLY_bound": math.pi / (comps[i - 1].k * math.log(2))})
        c = comps[-1].center
        r1 = comps[1].root
        res = {"steps": steps, "backend": kind, "period": comps[-1].k, "min_scale": scale,
               "center": [float(mp.re(c)), float(mp.im(c))],
               "gap_root1": float(abs(c - r1)), "bulb1_scale": comps[1].scale,
               "levels": levels, "seconds": time.time() - t0}
        break
    return res


def towers():
    T = []
    for n in range(1, 11):
        T.append([(1, 2)] * n)
    for n in range(1, 6):
        T.append([(1, 3)] * n)
    for n in range(1, 4):
        T.append([(2, 5)] * n)
        T.append([(1, 5)] * n)
    for n in range(1, 3):
        T.append([(5, 13)] * n)
        T.append([(1, 10)] * n)
    Qs = [2, 3, 5, 8, 13, 21, 34, 55]
    for q1 in Qs:
        for q2 in Qs:
            T.append([(1, q1), (1, q2)])
    fib = {5: 2, 8: 3, 13: 5, 21: 8, 34: 13, 55: 21}
    for q1 in [2, 3, 5, 8, 13, 21, 34]:
        for q2 in [5, 13, 34]:
            T.append([(fib.get(q1, 1), q1), (fib[q2], q2)])
    for q1, q2, q3 in itertools.product([2, 5, 13], repeat=3):
        T.append([(1, q1), (1, q2), (1, q3)])
    for q in [2, 3, 5, 8, 13, 21, 34, 55, 89]:
        T.append([(1, q)])
        if q in fib:
            T.append([(fib[q], q)])
    # level-2 measurement under deeper extension
    for q1 in [5, 21]:
        for m in range(1, 4):
            T.append([(1, q1), (1, 3)] + [(1, 2)] * m)
    # dedupe
    seen, out = set(), []
    for t in T:
        key = tuple(t)
        if key not in seen:
            seen.add(key)
            out.append(t)
    return out


if __name__ == "__main__":
    TT = towers()
    TT.sort(key=lambda t: -math.prod(q for _, q in t))
    print(len(TT), "towers", flush=True)
    out = []
    with Pool(6) as pool:
        for r in pool.imap_unordered(run_tower, TT):
            out.append(r)
            if "levels" in r:
                print(r["steps"], r["backend"], f"{r['seconds']:.1f}s",
                      [(L["k"], round(L["T"], 4), round(L["Q"], 3)) for L in r["levels"]], flush=True)
            else:
                print("ERR", r, flush=True)
            json.dump(out, open("r82_towers.json", "w"))
