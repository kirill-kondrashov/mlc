# Angular distributions on finite equipotentials

From the repository root on Linux with GNU C++, OpenMP, NumPy and SciPy, run

```sh
OMP_NUM_THREADS=18 OPENBLAS_NUM_THREADS=1 taskset -c 1-21 python3 scripts/impression_pairs.py
# The separate spot check also uses python-flint 0.9.0.
OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 taskset -c 1-21 python3 scripts/check_impression_pairs.py
```

[Uniform grid](impression_pairs.csv) and [central refinement](impression_shells.csv)
contain 216 and 72 rows. Section 16.5 gives the six centres. For 1/3 we use
512 alternating bits. For each orbit step the program extracts the next 80 bits
of the centre before conversion to radians. Offsets x in (-1,1) are in units
of h = 2^(-q) radians. A point stands for Z(h 2^(-k) + i(b+hx)).
The first experiment also traces the boundary of the truncated integration region.

## Numerical continuation

Starting near infinity at potential 12, solve for c by Newton iteration on
f_c^n(c) = exp(2^n w). Increase n by one each octave, stepping down in
log modulus from 24 to 12 in 16 steps, stopping at the desired potential.
The target at escape is an approximation to the dynamical exterior coordinate.
The relative residual threshold is 1e-9. A failed long double trace is retried
with binary128 orbit arithmetic. The check column gives the maximum absolute
change on a subsample of roughly 32 chord points after doubling the step count.
It does not bound branch or truncation errors. The independent 256-bit midpoint
calculation uses log moduli 32 to 16, increments of 1/2, and all six centres
at (q,k) = (24,24), (64,16) with x = -1/2, 0, 1/2. Across 36 points the maximum
absolute difference after conversion was 2.53e-14. Neither calculation is certified.

## Distributions

For weights summing to one, p25, p50, p75 sum w_i w_j over ordered pairs
whose distance strictly exceeds 25%, 50%, 75% of the sample diameter.
The diameter and threshold are recomputed for each row.

* Uniform grid. N equal cells on (-1,1) with midpoint sampling. The area
  column estimates the area divided by pi using the signed polygon area
  of the mapped circular arc and chord at potential h 2^(-k) in the
  half-disc of radius 2h. The fine grid uses 256 arc segments and chord
  spacing h/N, the coarse grid every other vertex. The ratio is area
  divided by squared diameter. R50 is 4 times ratio times log(1/p50).
  At k=8 the largest relative changes in diameter and area from coarse
  to fine, relative to fine values, are below 0.72% and 0.20%.
  Across all uniform rows sqrt(area) log(1/p50) is below 0.0524.
  This finite maximum cannot serve as a bound for boundary values.
* Central refinement. Partition each half by distances 0, 2^(-k),
  2^(1-k), ..., 1. Use n equal cells per interval and give each midpoint
  half its cell length as weight. Going from n=16 to 32 changes p50 by
  at most 0.024 and diameter by up to 7.7% relative to the finer grid.
  No area is estimated here. This mesh targets the centre and can miss
  narrow features elsewhere.

Varying k changes the potential and the grid. A fixed finite sample may
miss extreme points of the support. No confidence interval, monotonicity,
or exchange of the boundary and angular limits is inferred. In particular
the positive finite values neither verify nor falsify (16.3).
