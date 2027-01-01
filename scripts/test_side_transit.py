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


def test_returns():
    with (DATA/'side_returns.csv').open() as stream:
        rows = list(csv.DictReader(stream))
    with (DATA/'side_transit.csv').open() as stream:
        previous = list(csv.DictReader(stream))
    for a,b in zip(rows,previous,strict=True):
        assert all(a[k]==b[k] for k in ('chain','side','q','k'))
        assert 0 < D(a['Hqlo']) < D(a['Hqhi']) < D('1.17')
        assert D(a['Vqlo']) > D('4.63e7')
        if a['chain']=='2-2-2-2-2':
            assert D(a['Hqhi']) < D('1.06')
    assert max(D(r['H2lo']) for r in rows if r['chain']=='2-2-2-2-2') > 13


def test_replay_returns():
    pytest.importorskip('flint')
    from side_returns import run
    with (DATA/'side_returns.csv').open() as stream:
        rows = list(csv.reader(stream))[1:]
    for chain,side in [('4',0),('2-2-2',1)]:
        expected = [r for r in rows if r[:2]==[chain,str(side)]]
        assert [list(map(str,r)) for r in run((tuple(map(int,chain.split('-'))),side))]==expected


def test_longreturn():
    pytest.importorskip('flint')
    from side_longreturn import samples
    with (DATA/'side_longreturn.csv').open() as stream:
        rows = list(csv.reader(stream))[1:]
    assert rows == [list(map(str,r)) for r in samples()]
    assert rows[-1][0]=='128'
    assert D('1.188') < D(rows[-1][1]) < D(rows[-1][2]) < D('1.205')
