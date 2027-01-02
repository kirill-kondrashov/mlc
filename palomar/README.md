# Two-point criterion for Mandelbrot parameter nests (Lean 4)

A Lean 4 formalization of the analytic core of the working paper
*Local connectivity of the Mandelbrot set by comparing two parameters, and prospective routes*
(K. Kondrashov, version 183; [PDF](https://github.com/kirill-kondrashov/mlc/blob/main/docs/independent/main.pdf)).

## Statements

`Challenge.lean` states, with Mathlib alone (namespace `TwoPointCriterion`):

| Lean | Paper |
|---|---|
| `harnack` | Harnack's inequality on the unit disc |
| `one_pair` | Lemma 2.3 (one pair), on the unit disc |
| `two_point` | criterion (3.5), for any set $M$ |
| `mset_subset_testDomain` | Section 3.2: $M \subseteq \lbrace\lvert B_p\rvert < 4^p\rbrace$ for $p \ge 1$ |
| `testDomain_subset_ball` | Section 3.2: $\lbrace\lvert B_p\rvert < 4^p\rbrace \subseteq B(0,8)$ |
| `eventually_not_mem_testDomain` | Section 3.2: each $b \notin M$ is omitted for large $p$ |
| `two_point_mandelbrot` | criterion (3.5) for the Mandelbrot set with these domains |

`Solution.lean` repeats the definitions and statements and proves them with the library
`MlcTwoPoint/` (`Harnack`, `OnePair`, `Mandelbrot`, `Criterion`).

## Scope

The local connectivity of the Mandelbrot set is **not** formalized in this project. The paper
deduces it from criterion (3.5) with inputs outside this project: the theorem of Yoccoz, the
theorem of Dudko and Lyubich, the comparisons of Section 3.1 and the construction of the two
points. The project [`theorem41/`](../theorem41/README.md) formalizes the construction and
proves Theorem 4.1. The paper states Lemma 2.3 on hyperbolic domains; here it is stated on the
unit disc. See `formalization.yaml` (`fidelity.divergences`) and the module documentation of
`Challenge.lean`.

## Checking

```sh
lake exe cache get
lake build
python3 scripts/check_sources.py      # module headers, line limits, Challenge imports
./scripts/verify_comparator.sh         # lake comparator with the Lean, NanoDa and con-ron kernels
```

Axioms: `propext`, `Quot.sound`, `Classical.choice`. Toolchain `leanprover/lean4:v4.36.0`,
Mathlib `v4.36.0`. The workflow `Palomar mechanical preflight` runs the full Palomar pipeline.

## Licence

MIT, see `LICENSE`.
