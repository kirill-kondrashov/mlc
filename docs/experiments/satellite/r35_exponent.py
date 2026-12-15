import sys, numpy as np
sys.path.insert(0,'.')
import r36_hubbard as h

def exponent(A):
    n=A.shape[0]
    M=(A>0).astype(np.int64); P=M.copy(); N=1
    while P.min()==0:
        P=((P@M)>0).astype(np.int64); N+=1
        if N>n*n: return None
    return N

for p in range(3,17):
    best=None; cnt=0
    for w in h.admissible_words(p):
        A=h.markov_matrix(h.orbit_order(w))
        st=h.graph_stats(A)
        if st is None or st[1]<=1+1e-9 or not h.is_primitive(A): continue
        e=exponent(A); D=st[0]; n=A.shape[0]
        cnt+=1
        if best is None or e>best[0]: best=(e,D,n,"".join("LRC"[x] for x in w))
    print(p,cnt,"max exponent",best[0],"D",best[1],"states",best[2],"exp/p=%.2f"%(best[0]/p),best[3],flush=True)
