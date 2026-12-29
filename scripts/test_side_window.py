"""Regression checks for the finite experiment in Section 14."""
import csv
from collections import defaultdict
from decimal import Decimal
from math import prod
from pathlib import Path

import pytest

DATA = Path(__file__).resolve().parents[1] / "docs/experiments/side_window.csv"


def load():
    groups = defaultdict(dict)
    with DATA.open() as f:
        for record in csv.DictReader(f):
            chain = tuple(map(int, record['chain'].split('-')))
            q, k = int(record['q']), int(record['k'])
            assert prod(chain) == q
            assert int(record['window']) == (2**(k-q) < q**6)
            key = chain, int(record['side'])
            assert k not in groups[key]
            lo, hi = Decimal(record['k2a_lower']), Decimal(record['k2a_upper'])
            assert 0 < lo < hi < lo * Decimal('1.00005')
            groups[key][k] = (lo, hi)
    return groups


def test_coverage_and_conjugation():
    groups = load()
    assert len(groups) == 66
    for (chain, side), rows in groups.items():
        q = prod(chain)
        assert set(rows) == set(range(q, max(4*q, q+(q**6-1).bit_length()-1)+1))
        assert (chain, 1-side) in groups
        if set(chain) == {2}:
            for k, (lo, hi) in rows.items():
                lo2, hi2 = groups[chain, 1-side][k]
                assert max(lo, lo2) <= min(hi, hi2)


def test_late_peak():
    groups = load()
    rows = [groups[(128,), side] for side in range(2)]
    early = max(r[k][1] for r in rows for k in range(128, 170))
    assert max(r[253][0] for r in rows) > Decimal('1.53') * early


def test_repeat_at_higher_precision():
    pytest.importorskip('flint')
    from side_window import words, run, cases
    assert words((2, 2)) == ('0110', '1001')
    groups = load()
    assert set(groups) == {(ds, side) for ds in cases() for side in range(2)}
    for chain in [(2,), (2, 3), (3, 3)]:
        for side in range(2):
            for _, _, _, k, _, low, high in run((chain, side, 4, 256)):
                lo, hi = groups[chain, side][k]
                assert max(lo, Decimal(low)) <= min(hi, Decimal(high))


def test_single_denominator_peak_locations():
    groups = load()
    for q in (24, 32, 48, 64, 96, 128):
        rows = [groups[(q,), side] for side in range(2)]
        peak = 2*q-3
        lo = max(r[peak][0] for r in rows)
        hi = max(r[peak][1] for r in rows)
        assert lo > max(v[1] for r in rows for k, v in r.items() if k != peak)
        assert 49 < 10**9*q*lo < 10**9*q*hi < 53
