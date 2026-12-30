"""Probe the narrow angular gaps between adjacent first satellite wakes."""
import csv
from impression_pairs import build,compute,OUT,PI,R,np,tempfile


def gap_phase(m,count):
    a,b=2**m-1,2**(m+1)-1
    # Midpoint of 2/(2^(m+1)-1) and 1/(2^m-1) in turns.
    p,r=b+2*a,2*a*b
    return np.array([2*PI*R((p<<n)%r)/R(r) for n in range(count)],R)


def main():
    with tempfile.TemporaryDirectory() as tmp, OUT.with_name('cusp_profile.csv').open('w') as stream:
        f=build(tmp)
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['q','m','k','real','imag','scaled_error','step_difference'])
        for q in (16,32,64,128):
            errors=[]
            for m in (q+4,5*q//4+4,3*q//2+4):
                phase=gap_phase(m,2*q+10)
                k=np.arange(0,q+1,q//8)
                x=np.zeros_like(k,dtype=R)
                z=compute(f,q,x,k,phase,16)
                zz=compute(f,q,x,k,phase,32)
                depth=-np.log2(np.maximum(np.exp2(-q-k.astype(R)),phase[0]))
                for j,v,l,diff in zip(k,z,depth,abs(z-zz)):
                    error=q**3*abs(v-R('.25')-(PI/l)**2)
                    errors.append(error)
                    writer.writerow([q,m,j,*[format(a,'.14g') for a in (v.real,v.imag,error,diff)]])
            print(q,max(errors),flush=True)


if __name__=='__main__':
    main()
