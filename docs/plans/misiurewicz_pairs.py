# Combinatorial test for preperiodic th0: (G) pair graph on P has exponential growth from every pair;
# (S) every two points of P are separated by a class (>=2 angles, one itinerary) of angles falling on a periodic class not meeting P.
from fractions import Fraction as F
from itertools import combinations
import time
def orbit(t):
    o=[]
    while t not in o:o.append(t);t=2*t%1
    return o,o.index(t)
def itin(t,h,L):
    r=[]
    for _ in range(L):
        if t==h or t==h+F(1,2): return None
        r.append(1 if h<t<h+F(1,2) else 0);t=2*t%1
    return tuple(r)
T0=time.time();res={};bad=[]
import sys
cases=[(q,p) for q in range(1,4) for p in range(1,4)]
seen=set()
for q,p in cases:
    D=2**q*(2**p-1)
    for k in range(1,D):
        th=F(k,D)
        if th in seen: continue
        o,i=orbit(th)
        if i==0 or th==0: continue
        if th>F(1,2): continue   # complex conjugation
        seen.add(th);h=th/2;L=40
        # points of P: 0, then classes of f^j(c)
        key={};pts=[]
        for t in o:
            w=itin(t,h,L)
            if w not in key: key[w]=len(pts);pts.append((t,w))
        # c's orbit must not be periodic as a point
        nx=[key[itin(2*t%1,h,L)] for t,_ in pts]
        side=[w[0] for _,w in pts]
        n=len(pts); Z=n  # Z = critical point 0, f(0)=pts[0]
        def f(a): return 0 if a==Z else nx[a]
        def succ(e):
            a,b=e
            if a!=Z and b!=Z and side[a]!=side[b]: l=[(f(a),0),(f(b),0)]
            else: l=[(f(a),f(b))]
            return [tuple(sorted(x)) for x in l if x[0]!=x[1]]
        E=list(combinations(range(n+1),2)); cnt={e:1 for e in E}
        for _ in range(200): cnt={e:sum(cnt[x] for x in succ(e)) for e in E}
        G=min(cnt.values())>10**6
        # classes
        A={}
        for per in range(1,8):
            M=2**per-1
            for m in range(0,7):
                for j in range(M*2**m):
                    t=F(j,M*2**m)
                    if t.denominator%2==1 or m>0:
                        A[t]=1
        cl={}
        for t in A:
            w=itin(t,h,L)
            if w and w not in key: cl.setdefault(w,[]).append(t)
        def allowed(w):
            for s in range(8):
                if any(w[s:L-8]==kw[:L-8-s] for kw in key): return False
            return True
        cl=[sorted(v) for w,v in cl.items() if len(v)>1 and allowed(w)]
        ang=[t for t,_ in pts]
        S=True
        import bisect
        def sep(v,x,y): return bisect.bisect(v,x)%len(v)!=bisect.bisect(v,y)%len(v)
        for a,b in combinations(range(n+1),2):
            xa=ang[a] if a!=Z else h; xb=ang[b] if b!=Z else h
            if not any(sep(v,xa,xb) for v in cl): S=False;bad.append((str(th),a,b))
        res[th]=(G,S)
        if time.time()-T0>55: break
    if time.time()-T0>55: print('time limit at',q,p);break
print(len(res),'angles; growth ok',sum(g for g,_ in res.values()),'separation ok',sum(s for _,s in res.values()))
print('no growth:',[str(t) for t,(g,s) in res.items() if not g][:10]);print('not separated:',bad[:12])
