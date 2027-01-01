"""Finite two-cluster test. Coordinates are normalized by the observed diameter."""
import csv
import tempfile
import numpy as np
from scipy.spatial.distance import pdist
from impression_pairs import build,centres,compute,phases,OUT,R


def trial(f,phase,q,k,n):
    edges=np.r_[R(0),np.exp2(np.arange(-k,1,dtype=R))]
    width=np.diff(edges)[:,None]/n
    x=(edges[:-1,None]+width*(np.arange(n)+0.5)).ravel()
    weight=np.tile(np.repeat(width,n)/2,2).astype(float)
    x=np.r_[-x,x]
    z=compute(f,q,x,k,phase,16)
    pts=np.c_[z.real,z.imag].astype(float)
    D=pdist(pts).max()
    pts=(pts-pts.min(axis=0))/D
    _,labels=np.unique(np.floor(pts*24).astype(int),axis=0,return_inverse=True)
    mass=np.bincount(labels,weights=weight)
    i,j=np.triu_indices(len(z),1)
    events=pdist(pts)>.5
    p=2*(weight[i[events]]*weight[j[events]]).sum()
    a,b=labels[i[events]],labels[j[events]]
    best=np.argmax(mass[a]*mass[b])
    bins=[a[best],b[best]]
    samples=[]
    for group in bins:
        choose=labels==group
        u=mass[group]
        y=x[choose]
        image=compute(f,q,y,-np.log2(u),phase,16)
        l=np.argmin(abs(image-z[choose]))
        samples.append((image[l],np.arccosh((4+u*u+y[l]**2)/(4*u))))
    return (q,k,n,D,p,mass[bins].prod(),abs(samples[0][0]-samples[1][0])/D,
            samples[0][1]+samples[1][1],-np.log(p))


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp,OUT.with_name('pair_transfer.csv').open('w') as stream:
        f=build(tmp)
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['centre','q','k','n','D','probability','bin_product','separation','cost','log_inverse'])
        for name,word in centres():
            for q in (16,24,32,64):
                for k in (8,16):
                    for n in (16,32):
                        row=trial(f,phases(word),q,k,n)
                        writer.writerow([name,*[format(a,'.12g') for a in row]])
                print(name,q,flush=True)
                stream.flush()
