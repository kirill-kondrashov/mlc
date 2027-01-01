"""Finite equipotential experiment for Section 16. Run from repository root."""
import csv
import ctypes as ct
import subprocess
import tempfile
from pathlib import Path
import numpy as np
from scipy.spatial.distance import pdist

R = np.longdouble
PI = np.arccos(R(-1))
ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'docs/experiments/impression_pairs.csv'


def prefix(chain):
    a, b = '0', '1'
    for d in chain:
        if d == 'A':
            a, b = a+b+b, b+a+a
        else:
            a, b = a*(d-1)+b, a*(d-2)+b+a
    return a


def centres():
    yield 'cusp', '0'*512
    yield 'root', '01'*256
    yield 'doubling', prefix([2]*9)
    yield 'linear', prefix([2,3,4,5,6])
    yield 'square', prefix([2,4,16,256])
    yield 'mixed', prefix(['A',2,'A',3,'A',4])


def phases(word):
    # Round only after doubling in binary, avoiding loss of low bits.
    assert len(word) >= 200
    return np.array([2*PI*R(int(word[n:n+80],2))/R(2)**80
                     for n in range(120)], dtype=R)


def build(tmp):
    lib = Path(tmp)/'trace.so'
    subprocess.run(['g++','-O3','-shared','-fPIC','-fopenmp',
                    str(Path(__file__).with_name('impression_trace.cpp')),
                    '-o',str(lib)],check=True)
    f = ct.CDLL(str(lib)).batch
    ptr = np.ctypeslib.ndpointer(R,flags='C_CONTIGUOUS')
    f.argtypes = [ct.c_int,ct.c_int,ptr,ptr,ptr,ct.c_int,ptr]
    return f


def compute(f,q,x,k,phase,steps):
    d = np.ascontiguousarray(q+np.broadcast_to(k,x.shape),R)
    assert np.ceil(d.max()+np.log2(12)) < len(phase)
    a = np.empty((len(x),2),R)
    n = f(q,len(x),d,np.ascontiguousarray(x,R),phase,steps,a)
    if n:
        raise ArithmeticError((q,k,n,a[np.isnan(a[:,0]),1][:5]))
    return a[:,0]+1j*a[:,1]


def area(z):
    w = z-z[0]
    return (w.conj()*np.roll(w,-1)).imag.sum()/(2*PI)


def run(f,phase,q,k):
    # Uniform chord, plus the outer circular arc in the w plane.
    cut = R(2)**(-k)
    limit = np.sqrt(4-cut**2)
    n = 4*2**k
    x = np.arange(-2*n+1,2*n,dtype=R)/n
    x = x[abs(x)<limit]
    alpha = np.linspace(-np.arccos(cut/2),np.arccos(cut/2),257,dtype=R)
    arc = compute(f,q,2*np.sin(alpha),-np.log2(2*np.cos(alpha)),phase,16)
    z = compute(f,q,x,k,phase,16)
    # Chord runs downwards. Arc includes both endpoints.
    sample = z[abs(x)<1]
    check = slice(0,None,max(1,len(z)//32))
    err = max(abs(compute(f,q,x[check],k,phase,32)-z[check]))
    for stride in (2,1):
        a = area(np.r_[arc[::stride],z[::-stride]])
        # Odd lattice points inside (-1,1) are midpoint samples.
        points = sample[stride-1::2*stride]
        assert len(points)==n//stride and a>0
        dist = pdist(np.column_stack((points.real,points.imag)).astype(float))
        diameter = dist.max()
        probs = [2*np.count_nonzero(dist>p*diameter)/len(points)**2
                 for p in (0.25,0.5,0.75)]
        yield (q,k,len(points),diameter,a,a/diameter**2,*probs,
               4*a/diameter**2*np.log(1/probs[1]),err)


def main():
    with tempfile.TemporaryDirectory() as tmp, OUT.open('w') as stream:
        f = build(tmp)
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow('centre q k N diameter area ratio p25 p50 p75 R50 check'.split())
        for name,word in centres():
            for q in (8,16,24,32,48,64):
                for k in (4,6,8):
                    for row in run(f,phases(word),q,k):
                        writer.writerow([name,*[format(v,'.12g') for v in row]])
                print(name,q,flush=True)
                stream.flush()




def shells(f,phase,q,k,n):
    """Stratify by distance to the centre, with exact angular weights."""
    edges = np.r_[R(0),np.exp2(np.arange(-k,1,dtype=R))]
    width = np.diff(edges)[:,None]/n
    x = (edges[:-1,None]+width*(np.arange(n)+0.5)).ravel()
    weight = np.repeat(width,n)/2
    w = np.tile(weight,2).astype(float)
    x = np.r_[-x,x]
    z = compute(f,q,x,k,phase,16)
    check = slice(0,None,max(1,len(x)//32))
    err = max(abs(compute(f,q,x[check],k,phase,32)-z[check]))
    d = pdist(np.column_stack((z.real,z.imag)).astype(float))
    D = d.max()
    i,j = np.triu_indices(len(z),1)
    masses = 2*w[i]*w[j]
    assert abs(w.sum()-1)<1e-12
    return (q,k,n,D,*[masses[d>p*D].sum() for p in (0.25,0.5,0.75)],err)


def deep():
    with tempfile.TemporaryDirectory() as tmp, OUT.with_name('impression_shells.csv').open('w') as stream:
        f = build(tmp)
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow('centre q k n diameter p25 p50 p75 check'.split())
        for name,word in centres():
            for q in (24,64):
                for k in ((8,16,24) if q==24 else (8,12,16)):
                    for n in (16,32):
                        row = shells(f,phases(word),q,k,n)
                        writer.writerow([name,*[format(v,'.12g') for v in row]])
                print(name,q,flush=True)
                stream.flush()


if __name__ == '__main__':
    main()
    deep()
