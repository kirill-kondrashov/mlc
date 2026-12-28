"""Tests of scripts/tiles.py."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import tiles  # noqa: E402


def test_no_failures_up_to_period_six():
    assert all(tiles.check(p, k)[0] == [] for p in range(2, 7) for k in tiles.angles(p))


def test_orders():
    # the rabbit 1/7 is a flower of three petals, the airplane 3/7 is primitive,
    # 6/15 is the basilica tuned by the basilica: two petals
    assert tiles.check(3, 1)[1] == 3
    assert tiles.check(3, 3)[1] == 1
    assert tiles.check(4, 6)[1] == 2
