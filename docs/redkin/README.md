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
| Part I, Lemma 2.3, Thm 2.4, Cor. 2.5, Thm A | the backward induction `R_{i+1,i+1+d} ≤ 2B/q_{i+d+2}` and `√q_{i+1} q_{i+2} ≤ δ q_{i+d+1}q_{i+d+2}` ⟹ `R_{i,i+d} ≤ B/q_{i+d+1}`, from plane `b` to plane `0`; then `X_n ⊂ B(r_d, C s_d/q_{d+1})` and `diam X_n → 0` | **combinatorial** (the algebra (2.6)–(2.7) and a downward induction) |
| Part I, Cor. 2.6 | shrinking ⟹ MLC at the limit point, through Schleicher's theorem on trivial fibers | uses [Sc1, Sc2] |
| Part II, (A), (B) | two analytic hypotheses: a single-straightening loss `U_{b−1,j} ≥ U_{b,j} − C_A S_b^{3/4}` and a bound `Σ_{j=m}^h (y_{b,j} − y_{b−1,j}) ≤ K ℓ_b` on an interval of distant levels | open hypotheses (the author says they are not established; (A) is stronger than what Part I proves, a loss of order `q^{3/2}`) |
| Part II, Thm A, B | `diam X_n ≤ C exp(−c √(log P_n))` under (A), (B); `log diam X_n = −2 L_n + O(log²(n+1))` for `q_s = Q + s` | combinatorial counting under (A), (B) |
| Part II, App. A | a large final jump from the preceding repelling cycles, independent of (A), (B) | analytic, from Part I |

## 2. Dictionary to the necklace and to the open problems

* The chains `X_n` are the necklace chains of windows `±1/q_j`; Theorem A is claim N1 for them.
* **Estimate (3.2) of Part I ((2.3) of Part II), `s_{j+1}/s_j = q_{j+1}^{-2}(1 + O(1/q_{j+1}))`, is the law L1** of `docs/necklace/structure.md`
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

These are consistent with (2.2), (2.3) and (3.2) of Part I on five levels. They do not test Proposition 2.2, nor uniformity in the period, nor
the upper bound for `diam X_n`.

## 4. Lean modules (`RedkinLogs.lean`, `RedkinScheme.lean`, `RedkinCounting.lean`, `NecklaceNest.lean`)

All three are part of the tree: they are imported by `Mlc.lean`, they carry progress milestones and side roots of the
spine. They were **built against the real imports** in this checkout (`lake build Mlc.Research.RedkinScheme`,
`lake build Mlc.Research.NecklaceNest`; the import closures contain no grid tile), and every theorem depends on the three
standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). No `sorry`, no hypothesis of the root.

**`Mlc/Research/RedkinLogs.lean`: proved outright, over the complex numbers, with no hypothesis about the Mandelbrot set.**

* `ratio_bounds`, `sub_bound`, `K_add_inv`, `K_sub_one_le`: the algebra (2.6)–(2.7) of the comparison of logarithms
  (`(A − a)² ≤ D A a` gives `K⁻¹ ≤ A/a ≤ K` and `|Λ − M| ≤ (K − 1) Re M`, `|Λ − M| ≤ √D √(Re Λ Re M)`,
  `K + K⁻¹ − 2 = D`);
* `norm_le_cs_core`: the first stage of Lemma 2.3, `|Λ| ≤ c*` without the quadratic estimate (2.2);
* `one_level_transfer`: Lemma 2.3 in its pointwise form with the order of the constants of the proof: for the constants
  `C, C₀, c*` and every `B ≥ 4π + 2 C c*` there are `η₀ > 0` and thresholds so that `R ≤ 2B/T` and `w ≤ η₀ Z T` give
  `|Λ| ≤ B/Z`; the bound `4π + 2 C c*` does not depend on `B`, which is the point of the order that "prevents a multiplicative
  loss at each step".

**`Mlc/Research/RedkinScheme.lean`: the scheme, with the analytic estimates as hypotheses of its theorems only.**

* `Base D`: nestedness, the start (2.4), the location (2.2), the radii (2.1); `Pointwise D ρ C C₀ c* Q₀`: the reading of one
  marked cycle at one parameter (Propositions 2.1 and 2.2: the parent logarithm `M` (2.3), the logarithm `Λ` of the comparison
  (2.5) with the weight `E ≤ C₀ N p² = C₀ q_{i+1} q_{i+2}²` of one step, and `Re Λ ≤ C|Λ|²` (2.2), which is read only under
  `R_{i,i+d;n} ≤ c*` on the whole copy); `Analytic D Q δ`: `Base` with the one-step transfer; both in the index range
  `d ≥ 3`, `i + d + 2 ≤ n` of Theorem 2.4;
* `step_of_pointwise`: the one-step transfer **derived** from `Pointwise` by `one_level_transfer`, in the two stages of the
  proof of Lemma 2.3: first `|Λ| ≤ c*` (2.9) at every parameter, hence `R_{i,i+d;n} ≤ c*` on the whole copy, and only then (2.2);
* `backward`: Theorem 2.4, the downward induction from plane `b` (with `b + d + 1 ≤ n`) to plane `0` at a fixed depth `d ≥ 3`;
* `gap_of_monotone`, `gap_of_growth`: the gap condition (2.12) from nondecreasing denominators (proof of Theorem A) and from
  the growth hypothesis (2.13) (Corollary 2.5, written without a fractional power); `exampleQ_growth`: the example
  `q(2k−1) = k⁵ + 2`, `q(2k) = k³ + 2` (unbounded ratios) satisfies (2.13);
* `redkin_shrinking_of_analytic_inputs`, `redkin_shrinking_of_pointwise`: `diam X_n → 0`;
* `redkin_exists_unique_limit`: joined to `Nest.exists_unique_limit` of `CopyChains.lean`, the nested compact copies have a
  unique common point (necklace claim N1 for the chain);
* `shrinking_after_tuning`: a fixed preliminary tuning (uniformly continuous on a set containing the copies) preserves
  shrinking;
* `polyTowerFrom_redkin_shrinks`: for the constants and every `m ≥ Q₁`, the copies of the tower `rel k = k + m + 2` (the tower
  `k + 2` of `exists_fast_tower_outside_published` after an initial word) shrink; no published criterion reaches it.

**`Mlc/Research/RedkinCounting.lean`: the arithmetic lemmas of Part II, proved outright over real sequences.**

* `row_shape`, `row_shape_unique_partial`: Lemma 2.1 (shape of a row: if a positive entry is preceded by a full entry, a row
  consists of full entries, at most one partial entry, then zeros);
* `exists_threshold`, `predecessor`, `predecessor_of_threshold`: Lemma 3.2 (predecessors): from `q_s ≤ f_s + C Σ S_b^{3/4}`
  with the bounds (3.4) (each `b` has an index `k_b < s` with `s − k_b ≤ C₀ log q_{k_b}`, `S_b ≤ 2 q_{k_b}`, each index chosen at most
  twice), `q_s > 2 f_s` and denominators above a threshold, there is `k < s` with `s − k ≤ C₀ log q_k` and `q_s ≤ q_k^{7/8}`.
  The analytic hypotheses (A), (B) are not used; they are the origin of (3.2) and stay unproved (question Q22).

**`Mlc/Research/NecklaceNest.lean`: Lemma T for the chains of the necklace, from round pieces and the scale law.**

* `isCollar_of_round`: a round collar (identity chart) has dilatation 1;
* `ConnectedNest.divergentModuli_of_round`, `divergentModuli_of_scale_law`, `shrinks_of_scale_law`: pieces that contain the
  disk of radius `α s_j` and lie in the disk of radius `β s_{j+1}`, with `s_{j+1} q_{j+1}² ≤ C s_j` (the estimate (2.1), the
  necklace law L1) and `4βC ≤ α q_{j+1}²`, have divergent moduli, so they shrink. The one analytic input is the **roundness of
  the parameter pieces** (RP); it is the q-uniform quasi-circle estimate that Lemma T needs at these parameters (question Q28).

None of this gives Lemma G or Lemma D; the preprint says so too.

## 5. What to do next (the programme questions Q19–Q22)

1. Q19: the claim itself; refereeing is outside this repository. Ask the author for the two hypotheses (A), (B), the
   complete lemmas, and the Lean files (reply prepared in `ISSUE_101_REPLY.md`, untracked).
2. Q20: extend the checks to a test of Proposition 2.2 by computing `|Λ − M|²/(N p² Re Λ Re M)` at the centers of deeper
   components (needs the straightening at centers, computable by Newton on the tuned center).
3. Q21 is done for the combinatorial part; the analytic estimates have no Lean statement yet (the multiplier of a marked cycle and
   the root charts are not in Mathlib; the repository has the quadratic family in `Yoccoz/`).
4. Q22: test (A) and (B) of Part II numerically on chains with a large drop in the denominators. The ranges matter: (A) is
   stated for `b ≥ 1` and `b + d ≤ j ≤ n − 2` with `d ≥ 4`, so it needs `n ≥ 7` (the chain `(6,3,6,3)` illustrates a drop
   but is too short), and (B) needs in addition the logarithmic separation `m − b ≥ K ℓ_b`. Sampling at centers explores the
   mechanism only: `R_{i,j;n}` is a maximum over the full copy.
