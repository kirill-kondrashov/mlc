"""Interval search over full finite angle grids, using the Section 14 certificate."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import csv
from flint import arb
from side_window import trace_angle
from side_moments import outward

OUT = Path(__file__).resolve().parents[1]/'docs/experiments/side_scan.csv'


def cases():
    for q in range(2,9):
        for depth in ([0,q] if q<=5 else [0]):
            den=(2**q-1)*2**depth
            for num in range(den//2+1):
                if depth and num%2==0:
                    continue
                yield q,depth,num,den


def scan(task):
    q,depth,num,den=task
    for bits in (128,256,512,1024,2048):
        try:
            values=list(trace_angle(num,den,q,8*q-1,bits))
            break
        except ArithmeticError:
            if bits==2048:
                raise
    blocks=[arb(0) for _ in range(3)]
    for k,v in values:
        blocks[(k//q).bit_length()-1]+=v/(k*k)
    bounds=[outward(b*f,i) for b in blocks
            for i,f in enumerate((arb('0.99999'),arb('1.00001')))]
    return (*task,*bounds)


if __name__=='__main__':
    with ProcessPoolExecutor(18) as pool, OUT.open('w') as stream:
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['q','depth','num','den','L0','U0','L1','U1','L2','U2'])
        for row in pool.map(scan,cases(),chunksize=2):
            writer.writerow(row)
            stream.flush()
