"""Logarithmic weights and exact root positions including the limiting tip."""
import csv
from pathlib import Path
import numpy as np
from scipy.special import logsumexp

OUT=Path(__file__).resolve().parents[1]/'docs/experiments/cusp_rates.csv'


def trial(q):
    m=np.arange(q+3,6*q+1,dtype=float)
    a=np.log(2*np.pi)+(q-m)*np.log(2)-np.log1p(-np.exp2(-m))
    a[0]=np.log1p(-np.exp(a[0]))
    weight=np.tile(a-np.log(2),2)
    root=np.exp(2j*np.pi/m)*np.sin(np.pi/m)**2
    z=np.r_[root,root.conj()]
    # All arguments lie within an arc of length < pi/3, hence diameter to the tip.
    D=abs(root[0])
    thresholds=np.array([.5,.8,.9,.95])
    total=np.full(4,-np.inf)
    for i in range(0,len(z),128):
        d=abs(z[i:i+128,None]-z)
        w=weight[i:i+128,None]+weight
        for j,t in enumerate(thresholds):
            total[j]=np.logaddexp(total[j],logsumexp(w[d>t*D]))
    return -total/(q*np.log(2))


if __name__=='__main__':
    with OUT.open('w') as stream:
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['q','rate50','rate80','rate90','rate95'])
        for q in (64,128,256,512):
            row=[q,*[format(a,'.10g') for a in trial(q)]]
            print(row,flush=True)
            writer.writerow(row)
