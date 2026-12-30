"""Limb-root quadrature for rare tails at angle zero. This is a proxy only."""
import csv
from pathlib import Path
import numpy as np
from scipy.spatial.distance import pdist

OUT = Path(__file__).resolve().parents[1]/'docs/experiments/cusp_mass.csv'


def trial(q):
    m = np.arange(q+3,2*q+9)
    start = 2*np.pi*np.exp2(q-m.astype(float))/(1-np.exp2(-m.astype(float)))
    p = np.tile(np.minimum(1-start,start)/2,2)
    root = np.sin(np.pi/m)**2*np.exp(2j*np.pi/m)
    z = np.r_[root,root.conj()]
    d = pdist(np.c_[z.real,z.imag])*(q/np.pi)**2
    i,j = np.triu_indices(len(z),1)
    weights = 2*p[i]*p[j]
    assert p.min()>0 and p.sum()<=1+1e-14
    order = np.argsort(d)[::-1]
    mass = np.cumsum(weights[order])
    score = np.max(d[order]/(1-np.log(mass)))
    return [q,*[(-np.log2(weights[d>s].sum())/q if np.any(d>s) else np.inf) for s in (.25,.5,.7)],q*score]


if __name__=='__main__':
    with OUT.open('w') as stream:
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['q','rate25','rate50','rate70','scaled_score'])
        for q in (16,32,64,128,256,512):
            values=[format(a,'.12g') for a in trial(q)]
            print(values)
            writer.writerow(values)
