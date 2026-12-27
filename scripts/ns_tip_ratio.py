#!/usr/bin/env python3
"""How large the constant C in |x - a| <= C r has to be for primitive copies: the distance from the center to the tip (the parameter that corresponds to c = -2) in units of the conformal radius, for the copies of docs/necklace/gap_ratios.json.

    python3 scripts/ns_tip_ratio.py docs/necklace/gap_ratios.json

The tip solves z_p + z_{2p} = 0, by Newton's method from many points around the copy; the nearest solution is taken. Double precision; evidence only, and a lower bound for C."""
import json
import sys
import warnings

from multiprocessing import Pool

import numpy as np

warnings.filterwarnings("ignore")


def orb(c,n,marks):
    z=np.zeros_like(c); d=np.zeros_like(c); out={}
    for k in range(1,n+1):
        d=2*z*d+1; z=z*z+c
        if k in marks: out[k]=(z.copy(),d.copy())
    return out
def one(row):
    a=complex(row['x'],row['y']); p=row['p']; r=row['r']
    # tip: z_{2p}=z_{3p}, z_p=-z_{2p}; equation z_p + z_{2p} = 0
    s=np.linspace(2.0,7.0,41)[:,None]; w=np.exp(1j*np.linspace(0,2*np.pi,72,endpoint=False))[None,:]
    c=(a+r*s*w).ravel()
    for _ in range(40):
        o=orb(c,2*p,(p,2*p)); f=o[p][0]+o[2*p][0]; g=o[p][1]+o[2*p][1]
        c=c-f/g
    o=orb(c,3*p,(p,2*p,3*p)); z1,z2,z3=(o[k][0] for k in (p,2*p,3*p))
    scale=abs(z2)
    ok=np.isfinite(abs(z3))&(abs(z1+z2)<1e-6*scale)&(abs(z3-z2)<1e-4*scale)&(scale>1e-9)&(abs(c-a)<9*r)&(abs(c-a)>1.5*r)
    if not ok.any(): return None
    v=np.round(abs(c[ok]-a)/r,4)
    return p,a,sorted(set(v))[:4]
if __name__=="__main__":
    rows=json.load(open(sys.argv[1]))['rows']
    with Pool(9) as P: res=P.map(one,rows,chunksize=4)
    miss=sum(x is None for x in res); res=[x for x in res if x]
    first=np.array([x[2][0] for x in res])
    print("copies",len(res),"missed",miss,"nearest tip: min",first.min(),"max",first.max(),"count > 4:",(first>4).sum())
    for x in sorted(res,key=lambda x:-x[2][0])[:8]: print(x)
    print("several candidates:",sum(len(x[2])>1 for x in res))
