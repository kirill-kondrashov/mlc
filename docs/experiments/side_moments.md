# Dyadic masses on periodic parameter rays

With python-flint 0.9.0, from the repository root run

~~~sh
taskset -c 1-21 python3 scripts/side_blocks.py
taskset -c 1-3 python3 scripts/side_moments.py
~~~

[Extended samples](side_blocks.csv) and [aggregates](side_moments.csv)
use the convention and branch certificate from [the original table](side_window.md).
The longer experiment uses 16 worker processes, starts at 256 bits and increases
precision as in the original code. The original 66 sides yield two complete blocks
each. A further run on 14 pairs yields four complete blocks each, including two new
chains (4,8) and (2,4,4). The endpoint at 16q is excluded from all four blocks.

For each side separately divide the two enclosures for k²a by k² and sum over
2^m q <= k < 2^(m+1) q. The peak and mass columns are the maximum and sum
of those block masses. Block_log sums x log(1+1/x) on block masses while
term_log sums it on the underlying individual terms. All functions are increasing
so lower and upper inputs can be processed separately. Arb performs the aggregation
at 160 bits, and the script verifies outward decimal rounding. The resulting bounds
refer to the finite windows only. No tail certificate or identification of all
sides of a puzzle domain is claimed.

The columns p50 and p75 sum block masses raised to powers 1/2 and 3/4.
The column term_p50 sums the square roots before grouping. They all
use the same outward interval convention.

Block_loglog sums x log(1+log(1+1/x)) on block masses, using monotonicity
as proved in Section 18. The sample group with five twos means the prefix
(2,2,2,2,2), while (32) means a single denominator.
