"""Check the derivative-product experiment and replay representative rays."""
import csv
from decimal import Decimal as D
from itertools import groupby
from pathlib import Path
import pytest

DATA = Path(__file__).resolve().parents[1]/'docs/experiments'


def test_transit():
    with (DATA/'side_transit.csv').open() as stream:
        rows = list(csv.DictReader(stream))
    assert len(rows) == 1630
    groups = [(key,list(g)) for key,g in groupby(rows,lambda r:(r['chain'],r['side']))]
    assert len(groups) == 28
    for (chain,side),group in groups:
        q = int(group[0]['q'])
        assert [int(r['k']) for r in group] == list(range(q,4*q+1))
        for r in group:
            for field in ('H','M','P'):
                assert 0 < D(r[field+'lo']) < D(r[field+'hi'])
            assert D(r['Hhi']) < 30
            assert D(r['Mlo']) > D(r['Hhi'])/4
            assert D(r['k'])**2 < D('3.38e-8')*D(r['Plo'])
        if chain == '32':
            assert max(D(r['Hhi']) for r in group) < D('1.2')
    assert max(D(r['Hlo']) for r in rows if r['chain']=='2-2-2-2-2') > 29


def test_replay_transit():
    pytest.importorskip('flint')
    from side_transit import run
    with (DATA/'side_transit.csv').open() as stream:
        rows = list(csv.reader(stream))[1:]
    for chain,side in [('4',0),('2-2-2',1)]:
        expected = [r for r in rows if r[:2]==[chain,str(side)]]
        assert [list(map(str,r)) for r in run((tuple(map(int,chain.split('-'))),side))]==expected
