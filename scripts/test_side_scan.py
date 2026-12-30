"""Regression checks for the rational and full-angular interval tests."""
import csv
from decimal import Decimal
from pathlib import Path
import pytest

DATA = Path(__file__).resolve().parents[1]/'docs/experiments'


def test_scan():
    with (DATA/'side_scan.csv').open() as stream:
        rows=list(csv.DictReader(stream))
    assert len(rows)==579
    for q in range(2,9):
        for d in ([0,q] if q<=5 else [0]):
            den=(2**q-1)*2**d
            block=[r for r in rows if (int(r['q']),int(r['depth']))==(q,d)]
            assert all(int(r['den'])==den for r in block)
            assert [int(r['num']) for r in block]==list(range(int(d!=0),den//2+1,2 if d else 1))
            for r in block:
                for i in range(3):
                    assert 0<Decimal(r[f'L{i}'])<Decimal(r[f'U{i}'])
                bounds=('0.477','0.453') if d else ('0.593','0.548')
                for i,b in enumerate(bounds):
                    assert Decimal(r[f'U{i+1}'])<Decimal(b)*Decimal(r[f'L{i}'])


def test_scan_replay():
    pytest.importorskip('flint')
    from side_scan import scan
    with (DATA/'side_scan.csv').open() as stream:
        rows=list(csv.reader(stream))[1:]
    for row in rows[::67]:
        assert list(map(str,scan(tuple(map(int,row[:4])))))==row


@pytest.mark.parametrize('q,count', [(2,460), (3,2443), (4,33162)])
def test_cover(q,count):
    from fractions import Fraction
    with (DATA/f'side_cover_{q}.csv').open() as stream:
        rows=list(csv.reader(stream))[1:]
    assert len(rows)==count
    end=0
    for start,level,j,lo,hi in rows:
        assert int(start)==q and int(level)>=4*q
        width=Fraction(1,2**int(level))
        assert int(j)*width==end
        end+=width
        assert 0<Decimal(hi)<Decimal('0.6')*Decimal(lo)
    assert end==Fraction(1,2)


def test_cover_replay():
    pytest.importorskip('flint')
    from side_cover import subdivide
    for q in (2,3,4):
        with (DATA/f'side_cover_{q}.csv').open() as stream:
            rows=list(csv.reader(stream))[1:]
        for row in (rows[0],rows[len(rows)//2],rows[-1],max(rows,key=lambda x:int(x[1]))):
            result=subdivide(tuple(map(int,row[:3])))
            assert [list(map(str,r)) for r in result]==[row]


def test_shifted_excess():
    pytest.importorskip('flint')
    from fractions import Fraction
    from side_excess import samples
    rows=list(samples())
    assert len(rows)==28
    assert sum(len(values) for _,values in rows)==168
    for i in [1,2]:
        assert sum(row[i]>0 for _,values in rows for row in values)==144
        peak=max(q*2**r*v for (_,_,q),values in rows
                 for r,v in enumerate(sorted((row[i] for row in values),reverse=True)))
        assert Fraction('2.312e-9')<peak<Fraction('2.313e-9')


def test_rank_bound():
    pytest.importorskip('flint')
    from itertools import groupby
    from fractions import Fraction
    from side_excess import rank_bound
    with (DATA/'side_blocks.csv').open() as stream:
        groups=[(key,list(rows)) for key,rows in groupby(csv.DictReader(stream),
                lambda r:(r['chain'],int(r['side']),int(r['q'])))]
    assert len(groups)==28
    for end in ('lower','upper'):
        peak=max(q*rank_bound(rows,end) for (_,_,q),rows in groups)
        assert Fraction('5.757e-8')<peak<Fraction('5.758e-8')


def test_logrank():
    pytest.importorskip('flint')
    from flint import arb
    from side_logrank import maxima
    limits = {1: ('1.771e-9','1.772e-9','7.888e-8','7.889e-8'),
              2: ('2.021e-9','2.022e-9','2.436e-7','2.437e-7')}
    rows = list(maxima())
    assert len(rows) == 4
    for p,end,rank,count in rows:
        a,b,c,d = map(arb,limits[p])
        assert a < rank < b and c < count < d
