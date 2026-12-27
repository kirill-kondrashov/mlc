"""Test of the inequality of cardioid_limbs.md, |log lam - 2 pi i p/Q|^2 <= (2 log 2 / Q) Re log lam, at 20000 random points of M off the main cardioid.
Run: python3 docs/plans/archive/cardioid_limbs_check.py (a few seconds). It finds some p/Q that satisfies it; it does not check that Q is the period of the rays."""
import cmath, math, random
L2=math.log(2); random.seed(1); tot=viol=out=0; worst=0; multi=0
while tot<20000:
    c=complex(random.uniform(-2,.5),random.uniform(-1.2,1.2))
    lam=1-cmath.sqrt(1-4*c)
    if abs(lam)<=1.0005: continue
    z=0
    for _ in range(600):
        z=z*z+c
        if abs(z)>2: break
    else:
        tot+=1; l=cmath.log(lam); f=(l.imag/(2*math.pi))%1
        def m(N):
            b=9e9
            for Q in range(1,N):
                p=round(f*Q)
                if math.gcd(p,Q)==1: b=min(b,((2*math.pi*(f-p/Q))**2+l.real**2)/(2*L2/Q*l.real))
            return b
        r=m(40)
        if r>1: r=m(3000)
        if r>1:
            for _ in range(200000):
                z=z*z+c
                if abs(z)>2: out+=1; break
            else: viol+=1; worst=max(worst,r); print("VIOL",c,abs(lam),r)
print("points",tot,"escape later",out,"violations",viol,worst)
