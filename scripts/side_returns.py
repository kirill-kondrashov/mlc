"""Interval comparison before and after grouping consecutive return times."""
import csv
from concurrent.futures import ProcessPoolExecutor
from flint import acb, arb
from side_blocks import CHAINS
from side_moments import DATA, outward
from side_window import words, trace_angle


def statistics(c,n,q):
    z = c
    factors = []
    for _ in range(1,n):
        factors.append(2*z)
        z = z*z+c
    products = [acb(1)]
    for factor in reversed(factors):
        products.append(products[-1]*factor)
        assert abs(products[-1]) > arb(-1000).exp()
    products.reverse()
    total = abs(sum(products))
    mass = sum(map(abs, products))
    err = arb('0.00081')*mass
    result = []
    for period in (2,q):
        grouped = sum(abs(sum(products[i:i+period])) for i in range(0,n,period))
        assert grouped > err
        result.extend((outward((grouped-err)*arb('0.99999')/total,0),
                       outward((grouped+err)*arb('1.00001')/total,1),
                       outward((grouped-err)/(n-4)**2,0)))
    return result


def run(task):
    chain,side = task
    word = words(chain)[side]
    q = len(word)
    for bits in (256,512,1024,2048):
        try:
            rows = []
            for k,_,c in trace_angle(int(word,2),2**q-1,q,4*q,bits,parameters=True):
                assert k <= 128
                rows.append(('-'.join(map(str,chain)),side,q,k,*statistics(c,k+5,q)))
            return rows
        except ArithmeticError:
            if bits == 2048:
                raise


if __name__ == '__main__':
    with ProcessPoolExecutor(16) as pool, (DATA/'side_returns.csv').open('w') as stream:
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow(['chain','side','q','k','H2lo','H2hi','V2lo','Hqlo','Hqhi','Vqlo'])
        for rows in pool.map(run,[(ds,s) for ds in CHAINS for s in (0,1)]):
            writer.writerows(rows)
