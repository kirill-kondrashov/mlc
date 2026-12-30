"""Audit the finite count experiment, including inconclusive interval tests."""
import csv
from fractions import Fraction as F
from itertools import groupby

import pytest

pytest.importorskip('flint')
from side_effective import DATA, cases, deep_cases, enclosure, scan, deep_scan


def test_effective_windows():
    expected = {
        8:(4,0,'3.62','3.63','3.77e-11'),
        9:(6,1,'5.14','5.70','4.07e-11'),
        10:(9,0,'7.10','7.11','3.62e-11'),
        12:(12,1,'8.81','9.28','2.43e-11'),
        14:(16,1,'10.70','11.63','1.73e-11'),
        16:(20,1,'12.72','13.31','1.22e-11'),
        20:(28,0,'15.53','15.54','6.46e-12'),
        24:(34,2,'16.39','17.69','3.90e-12'),
        28:(42,2,'18.12','19.39','2.54e-12'),
        32:(50,2,'19.58','20.70','1.74e-12'),
    }
    for suffix,tasks,count,size in [('',cases,231,11865),('_deep',deep_cases,156,16728)]:
        with (DATA/f'side_effective{suffix}.csv').open() as stream:
            rows = list(csv.DictReader(stream))
        groups = [(key,list(g)) for key,g in groupby(rows,lambda r:(int(r['q']),int(r['num'])))]
        assert len(rows)==size and len(groups)==count
        assert [key for key,g in groups]==list(tasks())
        for (q,num),group in groups:
            assert [int(r['k']) for r in group]==list(range(q,(128 if suffix else 8*q)+1))
            for r in group:
                lo,hi = F(r['Hlo']),F(r['Hhi'])
                assert 0<lo<hi and F(r['Vscaled'])>100 and 0<F(r['alo'])<F(r['ahi'])
                assert r['marked']==('yes' if lo>F(13,10) else 'no' if hi<=F(13,10) else 'uncertain')
            a,b,l,h = enclosure(group)
            if num==4 and q>=8:
                m,u,x,y,t = expected.pop(q)
                assert (a,b)==(m,u) and F(x)<l<=h<F(y)
                assert sum(F(r['ahi']) for r in group if r['marked']!='no')<F(t)
            else:
                assert a==b==0
    assert not expected


def test_effective_replay():
    for suffix,task,run in [('',(8,4),scan),('_deep',(12,4),deep_scan)]:
        with (DATA/f'side_effective{suffix}.csv').open() as stream:
            rows = [r for r in csv.reader(stream) if r[:2]==list(map(str,task))]
        assert rows==[list(map(str,r)) for r in run(task)]
