"""Boundary controls for the optimized tests. All displayed distances are rescaled."""
import csv
from pathlib import Path
import numpy as np
from scipy.spatial.distance import pdist

OUT = Path(__file__).resolve().parents[1]/'docs/experiments/score_control.csv'


def trace(q,alpha,x):
    # Return (Z-Z_tip) up to a nonzero common scale. Never subtract nearby images.
    L = 2+q*np.log(2)
    s = 2-np.log(-np.expm1(-np.asarray(x,dtype=complex)*2.**(-q)))
    r = np.exp(L**alpha-s**alpha)
    return r/(1-r*np.exp(2**alpha-L**alpha))


def boundary(q,alpha,n):
    u = (np.arange(32*n)+.5)/n
    weights = np.exp(-u)/np.exp(-u).sum()/2
    z = trace(q,alpha,1j*np.exp(-u))
    z = np.r_[z,z.conj()]
    end = trace(q,alpha,1j)
    weights = np.tile(weights,2)
    def distances(v):
        return pdist(np.c_[v.real,v.imag])
    D = distances(np.r_[z,end,end.conjugate(),0]).max()
    d = distances(z)/D
    i,j = np.triu_indices(len(z),1)
    order = np.argsort(d)[::-1]
    mass = np.cumsum((2*weights[i]*weights[j])[order])
    score = np.max(d[order]/(1-np.log(mass)))
    return D,score


if __name__=='__main__':
    with OUT.open('w') as stream:
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['alpha','n','q','diameter_scaled','score'])
        for alpha in (.25,.5,.75,1.):
            for n in (4,8):
                values=[]
                for q in (8,16,32,64,128,256,512):
                    D,S=boundary(q,alpha,n)
                    values.append(S)
                    writer.writerow([alpha,n,q,format(D,'.12g'),format(S,'.12g')])
                print(alpha,n,values[-1],np.log2(values[-1]/values[-2]))
