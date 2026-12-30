"""Dyadic angular cover for a rigorous adjacent block ratio test."""
import csv
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from flint import arb
from side_window import trace_angle
from side_moments import outward

DATA=Path(__file__).resolve().parents[1]/'docs/experiments'


def subdivide(task):
    q,level,j=task
    centre=2*j+1
    den=2**(level+1)
    for bits in (128,256,512):
        try:
            values=list(trace_angle(centre,den,2,4*q-1,bits))
            break
        except ArithmeticError:
            if bits==512:
                raise
    low,high=arb(0),arb(0)
    for k,v in values:
        if k<q:
            continue
        r=arb.pi()*2**k/(2**level)
        factor=(r*arb('2.1')).exp()*arb('1.000012')
        if k<2*q:
            low+=v/(k*k)/factor
        else:
            high+=v/(k*k)*factor
    if high < arb('0.59999')*low:
        return [(q,level,j,outward(low,0),outward(high,1))]
    if level>=4*q+12:
        raise ArithmeticError(task)
    return subdivide((q,level+1,2*j))+subdivide((q,level+1,2*j+1))


def cover(q):
    level=4*q
    with ProcessPoolExecutor(18) as pool, (DATA/f'side_cover_{q}.csv').open('w') as stream:
        writer=csv.writer(stream,lineterminator='\n')
        writer.writerow(['q','level','cell','first_lower','second_upper'])
        for rows in pool.map(subdivide,((q,level,j) for j in range(2**(level-1))),chunksize=2):
            writer.writerows(rows)
            stream.flush()


if __name__=='__main__':
    cover(2)
    cover(3)
    cover(4)
