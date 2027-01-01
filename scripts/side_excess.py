"""Translated dyadic blocks beginning with one term on each ray."""
import csv
from fractions import Fraction
from itertools import groupby
from side_moments import DATA


def excess(rows):
    q = int(rows[0]['q'])
    blocks = []
    for m in range((len(rows)+1).bit_length()-1):
        block = rows[2**m-1:2**(m+1)-1]
        blocks.append([sum(Fraction(r['k2a_'+s])/int(r['k'])**2 for r in block)
                       for s in ('lower','upper')])
    assert [int(r['k']) for r in rows] == list(range(q,16*q+1))
    for m,(a,b) in enumerate(zip(blocks,blocks[1:])):
        yield m, max(0,b[0]-3*a[1]/5), max(0,b[1]-3*a[0]/5)


def samples():
    with (DATA/'side_blocks.csv').open() as stream:
        for key,rows in groupby(csv.DictReader(stream),
                                lambda r:(r['chain'],int(r['side']),int(r['q']))):
            yield key,list(excess(list(rows)))


if __name__ == '__main__':
    for key,values in samples():
        print(*key, len(values), sum(lo>0 for _,lo,_ in values),
              sum(hi>0 for _,_,hi in values), float(sum(hi for _,_,hi in values)*key[2]))


def rank_bound(rows, endpoint):
    values = sorted((Fraction(row['k2a_'+endpoint])/int(row['k'])**2
                     for row in rows), reverse=True)
    return max(r*r*v for r,v in enumerate(values,1))
