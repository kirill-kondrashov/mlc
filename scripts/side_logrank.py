"""Finite logarithmic rank and counting constants on the long ray windows."""
import csv
from fractions import Fraction
from itertools import groupby

from flint import arb, ctx
from side_moments import DATA


def constants(rows, end, power):
    seq = sorted((Fraction(row['k2a_'+end])/int(row['k'])**2
                  for row in rows), reverse=True)
    rank = count = arb(0)
    for r, value in enumerate(seq, 1):
        v = arb(value.numerator)/value.denominator
        x = -(v.log())
        # exp(-x) x log(x)^p decreases for x >= 4 and p = 1, 2.
        assert x > 4
        count = count.max(r*v*x*x.log()**power)
        if r >= 3:
            u = arb(r).log()
            rank = rank.max(r*v*u*u.log()**power)
    return rank, count


def maxima():
    ctx.prec = 128
    with (DATA/'side_blocks.csv').open() as stream:
        groups = [list(g) for _,g in groupby(csv.DictReader(stream),
                  lambda row: (row['chain'],row['side'],row['q']))]
    assert len(groups) == 28
    for p in (1,2):
        for end in ('lower','upper'):
            rank = count = arb(0)
            for rows in groups:
                a,b = constants(rows,end,p)
                rank, count = rank.max(a), count.max(b)
            yield p,end,rank,count


if __name__ == '__main__':
    for row in maxima():
        print(*row)
