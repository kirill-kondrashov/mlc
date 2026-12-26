#!/usr/bin/env python3
"""Numerical test of Case 2 of section 8.5 (ii) of preperiodic_rays.md, for p = 1 (R = f_c, real c).

For random real c and points y in [e, -e] that land on -a through a: the cycles x near -y on both sides are built with the inverse branch h, and it is
checked that the gap of Gamma around -y, reflected, has no point of Gamma. "undefined": h does not exist yet, m is too small.
Usage: preperiodic_case2_check.py m
"""
import random
import sys
from mpmath import mp, mpf, sqrt
mp.dps=80
def run(c,rng,M):
    Q=lambda t:t*t+c
    a=-(1-sqrt(1-4*c))/2; x1=c; x2=Q(c)
    if x2<=a: return None
    psi=lambda t:-sqrt(-sqrt(t-c)-c)
    e=psi(a)
    # w = Q^2(y) in [a,x2], a chain of positive preimages of a
    ws=[a]
    while sqrt(ws[-1]-c)<=x2 and len(ws)<30: ws.append(sqrt(ws[-1]-c))
    out=[]
    for l,w in enumerate(ws):
        s=-sqrt(w-c)             # Q(y)=s, s<=-a
        if s<c: continue
        for y in (sqrt(s-c),-sqrt(s-c)):
            if y==0: continue
            assert e-mpf(10)**-60<=y<=-e+mpf(10)**-60
            j=2+l
            xs=[]
            for side in (1,-1):
                # inverse branch of Q^k along the orbit of -y
                for k in (j+1,j+2):
                    orb=[-y]
                    for _ in range(k): orb.append(Q(orb[-1]))
                    d=Q
                    t=-y+side*mpf(10)**-30
                    for _ in range(k): t=Q(t)
                    if t>-a: break
                else: raise Exception
                sg=[1 if o>0 else -1 for o in orb[:-1]]
                def h(x):
                    t=x
                    for _ in range(M): t=psi(t)
                    for q in reversed(sg): t=q*sqrt(t-c)
                    return t
                x=-y
                bad=False
                for it in range(20000):
                    xo=x; x=h(x)
                    if not isinstance(x,mpf): bad=True; break
                    if abs(x-xo)<mpf(10)**-70: break
                else: raise Exception('no convergence')
                if bad or (x+y)*side<=0: xs=None; break
                cyc=[x]
                # cycle written through psi, to avoid the growth of errors
                t=x
                for _ in range(k-1): t=Q(t); cyc.append(t)
                t=x
                for _ in range(M): t=psi(t); cyc+= [t,Q(t)]
                assert abs(Q(cyc[k-1])-cyc[-2])<mpf(10)**-40
                xs.append((x,cyc))
            if xs is None: out.append(None); continue
            G=sorted([-a]+xs[0][1]+xs[1][1])
            u=max(g for g in G if g<-y); v=min(g for g in G if g>-y)
            out.append(not any(-v<=g<=-u for g in G))
    return out
rng=random.Random(1)
for M in (int(sys.argv[1]),):
    ok=n=un=0
    for _ in range(150):
        r=run(mpf(rng.uniform(-1.9999,-1.5438)),rng,M)
        if r: n+=len(r); ok+=sum(z is True for z in r); un+=sum(z is None for z in r)
    print("m",M,"good",ok,"undefined",un,"of",n)
