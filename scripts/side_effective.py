"""Look for exceptions on exact-period rays before any earlier-side exclusions."""
import csv
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

from flint import arb
from side_moments import DATA, outward
from side_returns import statistics
from side_window import trace_angle


def cases():
    for q in range(4,9):
        den = 2**q-1
        for num in range(1,den//2+1):
            if all(num*(2**p-1) % den for p in range(1,q)):
                yield q,num


def scan(task, limit=None):
    q,num = task
    for bits in (256,512,1024,2048):
        try:
            rows = []
            for k,v,c in trace_angle(num,2**q-1,q,limit or 8*q,bits,parameters=True):
                lo,hi,bound = statistics(c,k+5,q)[3:]
                assert Fraction(bound) > 100
                status = ('yes' if Fraction(lo)>Fraction(13,10) else
                          'no' if Fraction(hi)<=Fraction(13,10) else 'uncertain')
                rows.append((q,num,k,status,lo,hi,bound,
                             outward(v*arb('0.99999')/(k*k),0),
                             outward(v*arb('1.00001')/(k*k),1)))
            return rows
        except ArithmeticError:
            if bits == 2048:
                raise


def deep_cases():
    for q in (9,10,12,14,16,20,24,28,32):
        for r in range(q-1):
            yield q,2**r


def deep_scan(task):
    return scan(task,128)


def generate(name,run,tasks):
    with ProcessPoolExecutor(16) as pool, (DATA/name).open('w') as stream:
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow(['q','num','k','marked','Hlo','Hhi','Vscaled','alo','ahi'])
        for rows in pool.map(run,tasks):
            writer.writerows(rows)


if __name__ == '__main__':
    generate('side_effective.csv',scan,cases())
    generate('side_effective_deep.csv',deep_scan,deep_cases())


def enclosure(rows):
    """Include every possible subset of undecided comparisons."""
    marked = [r for r in rows if r['marked']=='yes']
    unknown = [r for r in rows if r['marked']=='uncertain']
    limits = []
    for mask in range(1 << len(unknown)):
        group = marked+[r for i,r in enumerate(unknown) if mask & (1 << i)]
        if not group:
            limits.append((0,0))
            continue
        lo = [Fraction(r['alo']) for r in group]
        hi = [Fraction(r['ahi']) for r in group]
        limits.append((sum(lo)**2/sum(x*x for x in hi),sum(hi)**2/sum(x*x for x in lo)))
    return len(marked),len(unknown),min(l for l,h in limits),max(h for l,h in limits)
