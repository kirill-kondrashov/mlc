"""Parameterized cusp checks independent of a sampled support diameter."""
import csv
import tempfile
import numpy as np
from impression_pairs import build, compute, R, PI, OUT


def sample(f,phase,q):
    # Anchor inside the 1/(q+4) sector and at the cusp.
    m = q+4
    anchor = np.sin(PI/m)**2
    y = 3*PI/(2**R(m)-1)
    top = compute(f,q,np.array([0,y*2**q]),0,phase,32)
    radial = compute(f,q,np.zeros(q+1),np.arange(q+1),phase,32).real
    hits = np.where(abs(radial-radial[1])>=anchor/2)[0]
    # Adjacent dyadic scales in the external potential.
    drops = radial[:-1]-radial[1:]
    return (q,anchor*q**2,abs(top[1]-top[0])*q**3,hits[0]/q if hits.size else np.nan,
            drops[0]*q**3,q**5*(drops**2).sum(),q**2*(radial[0]-radial[-1]))


if __name__=='__main__':
    phase = np.zeros(540,dtype=R)
    with tempfile.TemporaryDirectory() as tmp, OUT.with_name('cusp_tests.csv').open('w') as stream:
        f=build(tmp)
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['q','root_q2','angular_q3','half_depth_ratio','drop_q3','squares_q5','travel_q2'])
        for q in (8,16,24,32,48,64,96,128,192,256):
            row=[format(v,'.12g') for v in sample(f,phase,q)]
            print(row,flush=True)
            writer.writerow(row)
