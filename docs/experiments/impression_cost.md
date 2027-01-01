# Minimum hyperbolic distances for separated pairs

Use the environment and centre definitions of [the landing experiment](impression_pairs.md).
Run from the root after generating impression_pairs.csv.

~~~sh
OMP_NUM_THREADS=18 OPENBLAS_NUM_THREADS=1 taskset -c 1-21 python3 scripts/impression_cost.py
OPENBLAS_NUM_THREADS=1 taskset -c 1-3 python3 scripts/fit_impression_cost.py
~~~

[Main grid](impression_cost.csv) and [deeper grid](impression_cost_deep.csv).
The deeper grid includes only the four fitting scales. All costs use the curvature
minus one metric in the right half-plane. With h = 2^(-q), x is angular offset
in units of h and u is potential in units of h.

The fine angular grid takes both signs of l/128 for 0 <= l < 128, augmented by
both signs of 2^(-s) l/16 for 1 <= s <= maximum depth and 8 <= l < 16.
The coarse grid keeps the even numerators in both groups. Duplicates are removed.
Maximum depth is 16 in the main file and 24 in the deeper file. The grid
remains fixed as k varies within each file. The check column compares 16 and
32 continuation steps on every 43rd angle at each level through k.

The threshold is a fraction of the full sampled diameter at the last level.
The pair search is inside the half window at all levels through k, including
the last. Count gives the number of eligible points. For each of the fractions
0.25, 0.5, 0.75 the code searches all pairs exhaustively in blocks, returning
infinity if none works. For a fixed numerical threshold the search can only
overestimate the exact infimum up to numerical errors. Since the diameter is
also estimated, no such one-sided conclusion holds for the reported costs.

The area8 column copies the finer polygonal estimate at depth 8 from the
previous study, held fixed across k. Product50 multiplies it by cost50.
It is a diagnostic only. At fixed k the cost, when finite, is bounded by
twice the maximum grid distance independently of q. A decreasing product
can therefore result from the area factor alone. No fit includes infinite
values. All half-diameter searches found pairs.
