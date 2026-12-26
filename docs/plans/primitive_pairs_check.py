"""Exact check of the statements on angles in primitive_roots_proof.md, for all pairs of periodic parameter angles of the periods 2, ..., 9.

The pairs come from Lavaurs' algorithm. For a pair (t, u) of period n, with s_i the length of the shorter arc between 2^i t and 2^i u:
  off     no image of t, u is in (t, u);
  inside  2 s_{n-1} > 1/2 (so c is inside the pair whenever the two rays land together);
  c3      (t, u) is the shortest of all the arcs;
  same    2^i t, 2^i u are in one closed half, for every diameter with the ends phi/2, phi/2 + 1/2, t < phi < u.
The last lines count the primitive pairs of each period by the winding (2^n - 1)(u - t).
"""
from fractions import Fraction as F
N=9
def period(t):
    x=(2*t)%1;k=1
    while x!=t: x=(2*x)%1;k+=1
    return k
pairs=[]
def linked(p,q): return (p[0]<q[0]<p[1])!=(p[0]<q[1]<p[1])
for n in range(2,N+1):
    A=sorted({F(k,2**n-1) for k in range(1,2**n-1)}); A=[t for t in A if period(t)==n]
    used=set()
    for t in A:
        if t in used: continue
        for u in A:
            if u>t and u not in used and not any(linked((t,u),p) for p in pairs):
                used|={t,u}; pairs.append((t,u)); break
        else: raise SystemExit("no partner")
from collections import Counter
C=Counter(); bad=0
def short(x,y):
    d=(y-x)%1; return min(d,1-d)
for (t,u) in pairs:
    n=period(t); o=[(t*2**j)%1 for j in range(n)]; prim=u not in o
    w=(2**n-1)*(u-t)
    if prim: C[(n,int(w))]+=1
    o2=[(u*2**j)%1 for j in range(n)]
    off=not any(t<x<u for x in o+o2)
    s=[short(x,y) for x,y in zip(o,o2)]
    inside=2*s[n-1]>F(1,2)          # c is inside the pair, read from the angles
    c3=u-t<F(1,2) and s[0]==min(s)
    def arc(x): 
        if u/2<=x<=(t+1)/2: return {0}
        if x>=(u+1)/2 or x<=t/2: return {1}
        return set()
    same=all(arc(x)&arc(y) for x,y in zip(o,o2))
    if not(off and inside and c3 and same): bad+=1; print("bad",t,u,prim,off,inside,c3,same)
print(len(pairs),"pairs; failures",bad)
for n in range(3,N+1): print(n,sorted((w,k) for (m,w),k in C.items() if m==n))
