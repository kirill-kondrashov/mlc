"""Finite two-point hyperbolic costs, Section 16. Run after impression_pairs.py."""
import csv
import tempfile
import numpy as np
from scipy.spatial.distance import cdist, pdist
from impression_pairs import build, compute, centres, phases, R, OUT


def coordinates(z):
    return np.column_stack((z.real,z.imag)).astype(float)


def search(z, costs, thresholds):
    """Minimum over all feasible pairs. Blocks avoid quadratic storage."""
    pts = coordinates(z)
    result = np.full(len(thresholds),np.inf)
    for start in range(0,len(z),128):
        stop = min(start+128,len(z))
        distances = cdist(pts[start:stop],pts[:stop])
        sums = costs[start:stop,None]+costs[None,:stop]
        for j,threshold in enumerate(thresholds):
            result[j] = min(result[j],np.min(sums,where=distances>=threshold,initial=np.inf))
    return result


def trials(f,phase,q,deep=False):
    # Nested angular lattices with extra points near the central ray.
    levels = (24,) if deep else (4,8,12,16)
    end = max(levels)
    u = np.unique(np.r_[np.arange(128)/128,
                        np.ldexp(np.arange(8,16)[None,:]/16,-np.arange(1,end+1)[:,None]).ravel()])
    x = np.r_[-u[:0:-1],u].astype(R)
    coarse = np.isin(abs(x),np.unique(np.r_[np.arange(64)/64,
                      np.ldexp(np.arange(4,8)[None,:]/8,-np.arange(1,end+1)[:,None]).ravel()]))
    points,prices = [],[]
    error = 0.
    for j in range(1,end+1):
        t = 2.**(-j)
        z = compute(f,q,x,j,phase,16)
        error = max(error,max(abs(z[::43]-compute(f,q,x[::43],j,phase,32))))
        points.append(z)
        prices.append(np.arccosh((1+t*t+x.astype(float)**2)/(2*t)))
        if j in levels:
            for tag,mask in [('coarse',coarse),('fine',np.ones_like(coarse))]:
                diameter = pdist(coordinates(z[mask])).max()
                inner = mask & (abs(x)<0.5)
                pool = np.array(points)[:,inner].ravel()
                cost = np.array(prices)[:,inner].ravel()
                best = search(pool,cost,diameter*np.array([0.25,0.5,0.75]))
                yield (q,j,tag,len(pool),diameter,*best,error)


def main(deep=False):
    with OUT.open() as stream:
        areas = {(r['centre'],int(r['q'])):float(r['area']) for r in csv.DictReader(stream)
                 if r['N']=='1024'}
    with tempfile.TemporaryDirectory() as tmp, OUT.with_name('impression_cost_deep.csv' if deep else 'impression_cost.csv').open('w') as stream:
        f = build(tmp)
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow('centre q k mesh count diameter cost25 cost50 cost75 check area8 product50'.split())
        for name,word in centres():
            for q in ((8,16,24,32) if deep else (8,16,24,32,48,64)):
                for row in trials(f,phases(word),q,deep):
                    a = areas[name,q]
                    writer.writerow([name,*[v if isinstance(v,str) else format(v,'.12g')
                                            for v in (*row,a,a*row[6])]])
                stream.flush()
                print(name,q,flush=True)


if __name__ == '__main__':
    main()
    main(True)
