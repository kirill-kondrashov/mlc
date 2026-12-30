"""Cancellation and multiplicity of orbit derivative products at moving parameters."""
import csv
from concurrent.futures import ProcessPoolExecutor
from flint import acb, arb
from side_blocks import CHAINS
from side_moments import DATA, outward
from side_window import words, trace_angle


def statistics(c,n):
    z = c
    factors = []
    for _ in range(1,n):
        factors.append(2*z)
        z = z*z+c
    product = total = acb(1)
    mass = peak = arb(1)
    for factor in reversed(factors):
        product *= factor
        total += product
        size = abs(product)
        assert size > arb(-1000).exp()
        mass += size
        peak = peak.max(size)
    return mass/abs(total), mass/peak, peak


def run(task):
    chain,side = task
    word = words(chain)[side]
    q = len(word)
    for bits in (256,512,1024,2048):
        try:
            rows = []
            for k,_,c in trace_angle(int(word,2),2**q-1,q,4*q,bits,parameters=True):
                assert k <= 128
                vals = statistics(c,k+5)
                bounds = [outward(x*arb(f),i) for x in vals
                          for i,f in enumerate(('0.998','1.002'))]
                rows.append(('-'.join(map(str,chain)),side,q,k,*bounds))
            return rows
        except ArithmeticError:
            if bits == 2048:
                raise


if __name__ == '__main__':
    with ProcessPoolExecutor(16) as pool, (DATA/'side_transit.csv').open('w') as stream:
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow(['chain','side','q','k','Hlo','Hhi','Mlo','Mhi','Plo','Phi'])
        for rows in pool.map(run,[(ds,s) for ds in CHAINS for s in (0,1)]):
            writer.writerows(rows)
