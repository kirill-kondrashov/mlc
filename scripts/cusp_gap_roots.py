"""Finite samples of rational attachments between consecutive 1/m limbs."""
import csv
from pathlib import Path
import numpy as np

OUT=Path(__file__).resolve().parents[1]/'docs/experiments/cusp_gap_roots.csv'
with OUT.open('w') as stream:
    writer=csv.writer(stream,lineterminator='\n')
    writer.writerow(['m','p_min','p_max','count','root_error','PLY_envelope'])
    for m in (16,32,64,128,256,512):
        for lo,hi in ((2,8),(9,64),(65,256)):
            p,j=np.tril_indices(hi,-1)
            p,j=p+1,j+1
            keep=(p>=lo)&(np.gcd(p,j)==1)
            p,j=p[keep],j[keep]
            r=m*p+j
            a=p/r
            root=np.exp(2j*np.pi*a)*np.sin(np.pi*a)**2
            # Bound on the error in c from the logarithmic multiplier PLY disc.
            eps=np.expm1(2*np.log(2)/r)
            err=np.abs(root*(m/np.pi)**2-1)
            bound=err+(m/np.pi)**2*eps*(4*np.sin(np.pi*a)+eps)/4
            row=[m,lo,hi,len(p),format(err.max(),'.9g'),format(bound.max(),'.9g')]
            print(row)
            writer.writerow(row)
