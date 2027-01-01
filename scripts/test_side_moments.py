"""Finite enclosures used in Section 18."""
import csv
from decimal import Decimal
from pathlib import Path

DATA = Path(__file__).resolve().parents[1]/'docs/experiments'


def test_moment_bounds():
    with (DATA/'side_moments.csv').open() as stream:
        rows=list(csv.DictReader(stream))
    assert len(rows)==2*(66+28)
    for lower,upper in zip(rows[::2],rows[1::2]):
        assert lower['bound']=='lower' and upper['bound']=='upper'
        for key in ('chain','side','q','blocks'):
            assert lower[key]==upper[key]
        for key in list(lower)[5:]:
            if lower[key]:
                assert 0<Decimal(lower[key])<=Decimal(upper[key])
        count=int(lower['blocks'])
        for i in range(1,count):
            assert Decimal(upper[f'M{i}']) < Decimal('0.6')*Decimal(lower[f'M{i-1}'])
        for a,b in [('block_loglog','block_log'),('block_log','term_log'),
                    ('p75','p50'),('p50','term_p50')]:
            assert Decimal(upper[a])<Decimal(lower[b])


def test_extended_ranges():
    with (DATA/'side_blocks.csv').open() as stream:
        rows=list(csv.DictReader(stream))
    ranges={}
    for row in rows:
        key=row['chain'],row['side'],int(row['q'])
        ranges.setdefault(key,[]).append(int(row['k']))
    assert len(ranges)==28
    for (_,_,q),ks in ranges.items():
        assert ks==list(range(q,16*q+1))
