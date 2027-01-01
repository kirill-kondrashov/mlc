# Adjacent blocks on closed angular intervals

Full regeneration from the repository root with python-flint 0.9.0 uses
18 worker processes. Keep Python assertions enabled.

```sh
python3 scripts/side_cover.py
python3 -m pytest -q scripts/test_side_scan.py
git diff --exit-code -- docs/experiments/side_cover_*.csv
```

For N = q the row (q, level, cell, first_lower, second_upper) covers
[cell, cell + 1] / 2^level in turns. The last two fields bound B_N
from below and B_(2N) from above throughout the closed cell.
See Section 18 of the paper for the angular distortion bound and
[the continuation argument](side_window.md) for the centre error.
The script starts at level 4N and bisects inconclusive cells, aborting
at level 4N + 12. It uses 0.59999 internally to leave rounding slack.
The tests check the partition and ratio for every row and replay
selected rows with Arb. Only regeneration rechecks all centre values.
