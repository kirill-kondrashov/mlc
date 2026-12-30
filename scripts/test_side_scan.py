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
