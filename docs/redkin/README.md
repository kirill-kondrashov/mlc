# Integration of the preprints of issue #101 (Redkin)

Status of the source: **claimed**, AI-assisted by the author's disclosure, not independently verified
(first check: [`../issues/101-satellite-copies-preprint.md`](../issues/101-satellite-copies-preprint.md)). Nothing here
enters the Lean tree of `Mlc/` as a hypothesis. What is integrated is the *structure* of the argument, its
quantitative predictions, which are tested numerically, and a Lean prototype of its combinatorial part.

## 1. Structure of the two preprints

Part I, doi:10.5281/zenodo.25247529 (21 pages); Part II, doi:10.5281/zenodo.25251537 (13 pages).

| Item | Content | Kind |
|---|---|---|
| Part I, Prop. 2.1 | reading a small mark: scales `s_j` with `log s_j = −2 log P_j − log q_1 + O(1+Σ 1/q_{l−1})`, `s_{j+1} ≲ s_j/q_{j+1}²`; for `R_{i,j;n} ≤ c*` the small logarithm `L` satisfies `0 ≤ Re L ≤ C|L|²`, `|c − r_j| ≤ C s_j |L|`; the parent has `|M − 2πiθ_j| ≤ C|L|/q_j²`; start `R_{i,i+d;n} ≤ B_0/q_{i+d+1}` | analytic (§3, from Kapiamba's finite-height estimate, arXiv:2103.03211, Thms 1.3–1.4) |
| Part I, Prop. 2.2 | comparison across a straightening: `|Λ − M|² ≤ C N p² Re Λ Re M`, uniform in the period of the marked orbit | analytic (§§4–7: a disk free of the deep cycle, a straightening with prescribed boundary values, a boundary integral over paired cells on two linearization tori) |
| Part I, Lemma 2.3, Thm 2.4, Cor. 2.5, Thm A | the backward induction `R_{i+1,i+1+d} ≤ 2B/q_{i+d+2}` and `√(q_{i+1}q_{i+2}) ≤ δ q_{i+d+1}q_{i+d+2}` ⟹ `R_{i,i+d} ≤ B/q_{i+d+1}`, from plane `b` to plane `0`; then `X_n ⊂ B(r_d, C s_d/q_{d+1})` and `diam X_n → 0` | **combinatorial** (the algebra (2.6)–(2.7) and a downward induction) |
| Part I, Cor. 2.6 | shrinking ⟹ MLC at the limit point, through Schleicher's theorem on trivial fibers | uses [Sc1, Sc2] |
| Part II, (A), (B) | two analytic hypotheses: a single-straightening loss `U_{b−1,j} ≥ U_{b,j} − C_A S_b^{3/4}` and a bound `Σ_{j=m}^h (y_{b,j} − y_{b−1,j}) ≤ K ℓ_b` on an interval of distant levels | open hypotheses (the author says they are not established; (A) is stronger than what Part I proves, a loss of order `q^{3/2}`) |
| Part II, Thm A, B | `diam X_n ≤ C exp(−c √(log P_n))` under (A), (B); `log diam X_n = −2 L_n + O(log²(n+1))` for `q_s = Q + s` | combinatorial counting under (A), (B) |
| Part II, App. A | a large final jump from the preceding repelling cycles, independent of (A), (B) | analytic, from Part I |

## 2. Dictionary to the necklace and to the open problems

* The chains `X_n` are the necklace chains of windows `±1/q_j`; Theorem A is claim N1 for them.
* **Estimate (2.3), `s_{j+1}/s_j = q_{j+1}^{-2}(1 + O(1/q_{j+1}))`, is the law L1** of `docs/necklace/structure.md`
  (`|ρ_{1/q}| = κ q^{-2}`, with `κ → 1`): the measured `κ_{1/q} = 0.857 … 0.918` for `q = 2 … 10` extrapolates to
  `0.99 ± 0.02`. The preprint gives a candidate proof of the leading constant and of the `O(1/q)` form.
* `diam X_j ≳ s_j ≍ P_j^{-2}` is the lower bound that the center spacings show (`|z^{n+1} − z^n| ∏ q_k² ∈ [0.8, 1.15]`).
* The tower of the report with `q_k = k + 2` is the tower of `exists_fast_tower_outside_published`; Theorem A would add
  to the Lean tree a checked case of N1 for it, but it gives neither Lemma G nor Lemma D (the preprint says so).
* The method (multiplier comparison under straightening, with Kapiamba's finite-height estimate as the start) is a
  third approach to unbounded satellite combinatorics, beside Cheraghi–Shishikura (`q_{j+1} ≥ q_j²`) and the pseudo-Siegel
  route of the survey.

## 3. Numerical checks of Proposition 2.1 (`scripts/redkin_checks.py`, `checks.json`)

Chains `q = (2,3,4,5,6)`, `(3,3,3,3)`, `(5,5,5)`, windows `1/q`, double precision, periods up to 720. `L` is the logarithm
of the multiplier of the period-`P_j` cycle that divides at the next attachment, followed from the center `z^j` to the center
`z^n` (`n ≥ j+2`) along the segment; `s_j = P_j^{-2}/q_1`; `r_j` is the root of the `j`-th component.

| quantity | prediction | measured |
|---|---|---|
| `|L| q_{j+1}/2π` | `≈ 1` (`L ≈ 2πiθ_{j+1}`) | `0.95 … 0.97` |
| `Re L / |L|²` | `∈ [0, C]` | `0.012 … 0.038` |
| `|z^n − r_j| / (s_j |L|)` | `≤ C` | `1.65 … 2.7` (stable in `j` and `n` along a chain) |
| `(|z^{j+1}−z^j|/|z^j−z^{j−1}|) q_{j+1}²` | `1 + O(1/q)` | `0.89 … 0.90` |

These are consistent with (2.2)–(2.3) on five levels. They do not test Proposition 2.2, nor uniformity in the period, nor
the upper bound for `diam X_n`.

## 4. Lean prototype (`RedkinScheme.lean`)

`lake env lean docs/redkin/RedkinScheme.lean` compiles (Lean 4.36.0, Mathlib; no `sorry`). The file is outside `Mlc/`, so
that it is not part of the build, the progress ledger or the spine graph, and it needs no hypothesis of the tree.

* `Hypotheses` has one field for each analytic input: `step` (Lemma 2.3), `start` (2.4), `loc` (2.2), `radius` (2.1),
  `gap` (2.12), plus nestedness and `q_j → ∞`.
* `backward` is Theorem 2.4 (downward induction from plane `b` to plane `0`).
* `tendsto_diam` is Corollary 2.5 with the proof of Theorem A: `diam X_n → 0`.

To move it into the tree: put it under `Mlc/Research/`, add a progress milestone and a ledger entry, register the theorem
as a side result of the spine, and run `make graphs` on a machine with the full Lean build.

## 5. What to do next (the programme questions Q19–Q22)

1. Q19: the claim itself; refereeing is outside this repository. Ask the author for the two hypotheses (A), (B), the
   complete lemmas, and the Lean files (reply prepared in `ISSUE_101_REPLY.md`, untracked).
2. Q20: extend the checks to a test of Proposition 2.2 by computing `|Λ − M|²/(N p² Re Λ Re M)` at the centers of deeper
   components (needs the straightening at centers, computable by Newton on the tuned center).
3. Q21: move the prototype into the tree when the analytic hypotheses have a Lean statement (the multiplier of a marked
   cycle and the root charts are not in Mathlib; the repository has the quadratic family in `Yoccoz/`).
4. Q22: test (A) and (B) of Part II numerically on small chains with a large drop in the denominators.
