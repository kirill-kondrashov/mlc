#!/usr/bin/env python3
"""The diameter of the primitive copies of M against the conformal radius r of their main components (periods 3 to 9), for scripts/ns_gap_figure.py.

    python3 scripts/ns_gap_measure.py docs/necklace/gap_ratios.json

Double precision. The diameter is the largest distance between the images of 75 outer dyadic tips of M in the copy (Newton's method). This is evidence and proves nothing."""
import json
import sys
import time

import numpy as np

# centres of period p: Newton on f_c^p(0)=0 from a grid; r = conformal radius of the component at its centre = 1/|d(multiplier)/dc|
def F(c,p):
    z=np.zeros_like(c); d=np.zeros_like(c)
    for _ in range(p): d=2*z*d+1; z=z*z+c
    return z,d
def centers(p):
    x,y=np.meshgrid(np.linspace(-2.05,.6,900),np.linspace(0,1.25,420)); c=(x+1j*y).ravel()
    with np.errstate(all='ignore'):
        for _ in range(60):
            z,d=F(c,p); c=c-z/d
        z,d=F(c,p); ok=np.isfinite(c)&(abs(z)<1e-10)&(c.imag>-1e-9)
    c=c[ok]; out=[]
    for a in c[np.argsort(c.real)]:
        if all(abs(a-b)>1e-7 for b in out[-60:]): out.append(a)
    res=[]
    for a in out:
        z=0;per=True
        for k in range(1,p):
            z=z*z+a
            if p%k==0 and abs(z)<1e-6: per=False
        if per: res.append(a)
    return res
def radius(a,p):
    z=0;d=0;L=1
    for k in range(p):
        d=2*z*d+1; z=z*z+a
        if k<p-1: L*=2*z
    return 1/abs(2*d*L)
def lam(a,p):
    z=0;d=0;L=1
    for k in range(p):
        d=2*z*d+1; z=z*z+a
        if k<p-1: L*=2*z
    return L,d
def cycle(c,z,p,rho):           # Newton for (point of the cycle, parameter) with multiplier rho
    for _ in range(60):
        w=z;dz=1;dc=0;m=1;mz=0;mc=0
        for _j in range(p):
            mz=2*(dz*m+w*mz); mc=2*(dc*m+w*mc); m=2*w*m
            dc=2*w*dc+1; dz=2*w*dz; w=w*w+c
        st=np.linalg.solve(np.array([[dz-1,dc],[mz,mc]]),np.array([w-z,m-rho])); z-=st[0];c-=st[1]
        if abs(st[0])+abs(st[1])<1e-15: break
    return c,z
def kind(a,p):                   # c(rho) is a cardioid (c''/c' = -1) or nearly a disc (c''/c' = 0)
    h=.02; c1,_=cycle(a,0j,p,h); c2,_=cycle(a,0j,p,-h)
    return abs((c1+c2-2*a)/h**2/((c1-c2)/(2*h)))
def mis(k,c,p):                  # f^{p(k+1)}(0)=f^{pk}(0)
    for _ in range(80):
        z=0;d=0
        for j in range(p*(k+1)):
            if j==p*k: z0,d0=z,d
            d=2*z*d+1; z=z*z+c
        s=(z-z0)/(d-d0); c-=s
        if abs(s)<1e-15*max(1,abs(c)): return c,abs(z-z0)
    return c,abs(z-z0)
# dyadic tips of M: the critical orbit reaches the beta fixed point after k steps
tips=[]
for k in range(2,8):
    x,y=np.meshgrid(np.linspace(-2.05,.6,60),np.linspace(-1.2,1.2,60))
    for c in (x+1j*y).ravel():
        with np.errstate(all='ignore'): t,e=mis(k,c,1)
        if not(np.isfinite(t) and e<1e-9 and abs(t)<=2.001): continue
        z=0
        for _ in range(k): z=z*z+t
        if abs(2*z)>1.001 and abs(t)>.1 and all(abs(t-u[1])>1e-7 for u in tips): tips.append((k,complex(t)))
T=np.array([t for _,t in tips]); D=abs(T[:,None]-T[None,:]); print(len(tips),'tips; diam M >=',D.max(),'ratio for M',D.max()/.5)
near=[i for i in range(len(T)) if D[i].max()>2.2]      # the outer tips
ext=[tips[i] for i in near]; print(len(ext),'outer tips',flush=True)
rows=[];t0=time.time()
for p in range(3,10):
    for a in centers(p):
        if kind(a,p)<.5: continue
        L,d=lam(a,p); r=1/abs(2*L*d); P=[a]
        for k,t in ext:
            c,e=mis(k,a+t/(L*d),p)
            if np.isfinite(c) and e<1e-7 and abs(c-(a+t/(L*d)))<1.2*r: P.append(c)
        # the root: multiplier 1
        P=np.array(P); q=abs(P[:,None]-P[None,:]).max()/r
        rows.append(dict(p=p,x=float(a.real),y=float(a.imag),r=float(r),q=float(q),n=len(P)))
    s=[x['q'] for x in rows if x['p']==p]; print(p,len(s),round(min(s),3),round(max(s),3),min(x['n'] for x in rows if x['p']==p),round(time.time()-t0,1),flush=True)
    if time.time()-t0>60: break
json.dump(dict(M=float(D.max()/.5),rows=rows),open(sys.argv[1],'w'))
