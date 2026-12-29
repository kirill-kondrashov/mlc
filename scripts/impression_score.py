"""Optimize the distance threshold in the empirical tail score, Section 16."""
import csv
import tempfile
import numpy as np
from scipy.spatial.distance import pdist
from impression_pairs import build, centres, compute, phases, R, OUT


def scores(z,weight):
    d = pdist(np.column_stack((z.real,z.imag)).astype(float))
    i,j = np.triu_indices(len(z),1)
    masses = 2*weight[i]*weight[j]
    order = np.argsort(d)[::-1]
    x = d[order]/d.max()
    prob = np.cumsum(masses[order])
    values = x/(1-np.log(prob))
    index = np.argmax(values)
    fixed = [a/(1-np.log(masses[d>a*d.max()].sum())) for a in (.25,.5,.75)]
    return (d.max(),x[index],prob[index],values[index],*fixed)


def main():
    with tempfile.TemporaryDirectory() as tmp, OUT.with_name('impression_score.csv').open('w') as stream:
        f=build(tmp)
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow('centre q k n diameter fraction mass score fixed25 fixed50 fixed75'.split())
        for name,word in centres():
            for q in (8,16,24,32,48,64):
                for k in (8,16,24) if q<=32 else (8,16):
                    for n in (16,32):
                        edges=np.r_[R(0),np.exp2(np.arange(-k,1,dtype=R))]
                        width=np.diff(edges)[:,None]/n
                        x=(edges[:-1,None]+width*(np.arange(n)+0.5)).ravel()
                        weights=np.tile(np.repeat(width,n)/2,2).astype(float)
                        z=compute(f,q,np.r_[-x,x],k,phases(word),16)
                        writer.writerow([name,q,k,n,*[format(v,'.12g') for v in scores(z,weights)]])
                stream.flush()
                print(name,q,flush=True)


if __name__=='__main__':
    main()
