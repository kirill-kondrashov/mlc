"""Compare double and multiple precision for a few towers (error estimate of T_i, Q_i)."""
import json, time
from mand import *
def run(N, st):
    comps, rays = build_tower(N, st)
    dm = dividing_multipliers(N, comps, rays)
    return [complex_rotation(N, rho, p, q) for (z, rho), (p, q) in zip(dm, st)], min(c.scale for c in comps[1:])
out = []
for st in [[(1,3)]*3, [(1,2)]*6, [(1,8),(1,8)], [(2,5),(1,13)], [(1,21),(1,5)]]:
    t=time.time(); ad, sc = run(Num('d'), st); t1=time.time()-t
    t=time.time(); am, _ = run(Num('mp', 34), st); t2=time.time()-t
    err = max(abs(x-y) for x, y in zip(ad, am))
    out.append({"steps": st, "min_scale": sc, "max_abs_alpha_diff_double_vs_mp": err})
    print(st, f"scale={sc:.2e} err={err:.2e} t_d={t1:.1f}s t_mp={t2:.1f}s", flush=True)
json.dump(out, open("precision_check.json", "w"), indent=1)
