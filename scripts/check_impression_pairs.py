"""Independent 256-bit midpoint check of selected finite equipotentials."""
import tempfile
from flint import acb, arb, ctx
from impression_pairs import build, centres, compute, phases, np, R


def point(word,q,k,x):
    theta = arb(int(word,2))/2**len(word)
    y = 2*arb.pi()*theta+arb(x)/2**(q+1)
    c = acb(16,y).exp().mid()
    for n in range(1,q+k+5):
        phase = acb(0,2**n*y).exp()
        for i in range(1,33):
            target = phase*(arb(32)-arb(i)/2).exp()
            for _ in range(16):
                z,d = c,acb(1)
                for _ in range(n):
                    d,z = (2*z*d+1).mid(),(z*z+c).mid()
                if abs(z-target)<arb('1e-16'):
                    break
                c = (c-(z-target)/d).mid()
            else:
                raise ArithmeticError((q,k,n,i))
    return complex(c)


def verify(case):
    word,q,k,x = case
    ctx.prec = 256
    return point(word,q,k,x)


if __name__ == '__main__':
    from concurrent.futures import ProcessPoolExecutor
    cases = [(w,q,k,x) for _,w in centres() for q,k in [(24,24),(64,16)]
             for x in (-1,0,1)]
    with ProcessPoolExecutor(12) as pool:
        refs = list(pool.map(verify,cases))
    with tempfile.TemporaryDirectory() as tmp:
        f = build(tmp)
        errors = [abs(compute(f,q,np.array([R(x)/2]),k,phases(w),16)[0]-z)
                  for (w,q,k,x),z in zip(cases,refs)]
    print(len(errors),max(errors))
    assert max(errors)<1e-10
