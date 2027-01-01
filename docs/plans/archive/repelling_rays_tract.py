# usage: seq 0 7 | xargs -P 8 -I{} python3 docs/plans/archive/repelling_rays_tract.py {}   (about one minute)
# test of R2 (summed form used in R3) at repelling points: for the components W of B(z,2r)\K that meet B(z,r):
#   M_W(r) <= a_W(r) * M_W(2r),  a_W = area(W & B(z,2r))/(pi r^2),  sum a_W <= 4
import numpy as np, cmath
from scipy import ndimage as nd
def green(c,Z,n=150):
    w=Z.copy(); G=np.zeros(Z.shape); live=np.ones(Z.shape,bool)
    for k in range(n):
        w[live]=w[live]**2+c
        out=live&(abs(w)>1e8); G[out]=np.log(abs(w[out]))/2.0**(k+1); live&=~out
        if not live.any(): break
    return G
def alpha(c): return (1-cmath.sqrt(1-4*c))/2
def beta(c): return (1+cmath.sqrt(1-4*c))/2
i=1j; cr=-0.12256116687665+0.74486176661974j; cx=-0.1010963638456+0.9562865108091j
T=[('-2 beta',-2,2),('i alpha',i,alpha(i)),('i cycle',i,-1+i),('rabbit alpha',cr,alpha(cr)),('basilica alpha',-1,alpha(-1)),('basilica beta',-1,beta(-1)),('x1 alpha',cx,alpha(cx)),('c=1/4-ish beta',0.2+0j,beta(0.2))]
N=601
import sys
for name,c,z in [T[int(sys.argv[1])]]:
    worst=0;S=0;cnt=[]
    for r in [0.2/2**(1.0*k) for k in range(0,8)]:
        x=np.linspace(-2*r,2*r,N); X,Y=np.meshgrid(x,x); D=X**2+Y**2<=4*r*r
        G=green(complex(c),z+X+1j*Y); h=(x[1]-x[0])**2
        L,m=nd.label((G>0)&D); inn=X**2+Y**2<=r*r
        ids=np.unique(L[inn&(L>0)])
        ar=nd.sum(np.ones_like(G),L,ids)*h/(np.pi*r*r); S=max(S,ar.sum())
        Mi=nd.maximum(np.where(inn,G,0),L,ids); Mo=nd.maximum(G,L,ids)
        big=ar>1e-3
        worst=max(worst,(Mi[big]/(ar[big]*Mo[big])).max()); cnt.append(int(big.sum()))
    print(f'{name:16s} max M(r)/(a M(2r)) = {worst:.3f}  sum a <= {S:.3f}  components (area>.001) {cnt}')
