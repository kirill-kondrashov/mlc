# The necklace statement and Problems 4.3 and 4.4: the analytic form of the series of centers

Status of everything below: numerical evidence in double precision, with the exact scope and the
error bars stated next to each claim. Both Dudko problems (§4.3 and §4.4 of arXiv:2512.24171)
remain open, and nothing here proves a step of either.

## 1. Objects

* **Main Molecule.** The closed main cardioid together with all copies `M_{p/q}` of the Mandelbrot
  set attached at its roots (definition in `scripts/subsets.py`). Its components that carry a
  period `q` cycle are the *windows* `p/q`.
* **Tower of a window `p/q`.** `z¹` is the center of the `p/q` satellite of the main cardioid
  (period `q`), and `z^{j+1}` is the center of the `p/q` satellite of the component of center `z^j`
  (period `q^{j+1}`). In terms of tuning, `z^j = τ_{p/q}^j(0)`, where `τ_{p/q}` is the tuning map.
* **Necklace statement** (`Mlc/Research/CopyChains.lean`, claims N0–N6 in the report): the nested
  copies shrink to one point `Z_{p/q}`, the fixed point of `τ_{p/q}`. Every center `z^j` is also an
  algebraic integer (a root of a Gleason polynomial), so `Z_{p/q}` is a limit of algebraic integers
  of degrees growing like `q^j`.
* **Problem 4.3** (ROADMAP): pseudo-Siegel a priori bounds and realization for satellite
  quadratic-like cases of **unbounded** period `q`.
* **Problem 4.4** (ROADMAP): virtual Molecule completion; one branch is the **long virtual
  bounded-period satellite chains** (`n ≫ 1` levels, periods `q_k ≤ Q`), the other the virtual
  near-neutral chains.

The tower `z^j(q)` is a function on the plane of the pairs `(q, j)`. The `q → ∞` axis at a bounded
number of levels is the regime of Problem 4.3, and the `j → ∞` axis at bounded `q` is the regime of
the first branch of Problem 4.4. The necklace statement describes the second axis exactly for a
constant window, and the experiments below measure both axes.

## 2. Measured form of the series

`scripts/necklace_analytic.py` computes the towers of all windows `p/q`, `q ≤ 10` (31 windows, the
cap `q^levels ≤ 1000` keeps Newton's method in double precision reliable; with `q = 11, 12, 13` at
three levels the cycle period exceeds 1000 and the output is an artefact, so those rows are
excluded). Output: `tower_data.json`. For each window the last three centers give

* the limit `Z` by Aitken extrapolation,
* the ratio `ρ = (z^{j+1} − z^j) / (z^j − z^{j−1})` of the successive differences,
* the amplitude `A` in `z^j = Z + A ρ^j (1 + o(1))`.

### 2.1 The series is a geometric series

For `q = 2` (six levels) the moduli of the successive ratios are
`0.3107, 0.2280, 0.2174, 0.2148, 0.2143`, converging to `1/δ = 0.2142` (the inverse of the
Feigenbaum constant, `δ = 4.669…`). For `q = 3` (five levels) they are
`0.1350, 0.1002, 0.0991, 0.0991`. The tail is geometric to four digits within the available levels.
So `z^j = Z_{p/q} + A_{p/q} ρ_{p/q}^j`, with `ρ_{p/q}` the derivative of the tuning map `τ_{p/q}` at
its fixed point `Z_{p/q}` (the eigenvalue of the tuning renormalization). The conjugation symmetry
`ρ_{1−θ} = conj(ρ_θ)` holds to `3·10⁻¹³` in the modulus over all windows, which checks the numerics.

### 2.2 The ratio has a polynomial size and a rotation fixed by the rotation number

Table (`p ≤ q/2`; the rest follows by the conjugation symmetry). `r = μ/2 − μ²/4`, `μ = e^{2πi p/q}`,
is the root of the `p/q` bulb on the main cardioid.

| window | levels | abs ρ | q²·abs ρ | arg ρ (°) | arg ρ − model (°) | q³·abs(z¹ − r) | q⁴·abs(Z − r) |
|---|---|---|---|---|---|---|---|
| 1/2 | 6 | 0.21431 | 0.857 | 0.0 | +0.0 | 2.00 | 10.4 |
| 1/3 | 5 | 0.09909 | 0.892 | -62.9 | -2.9 | 2.58 | 13.6 |
| 1/4 | 4 | 0.05508 | 0.881 | -92.7 | -2.7 | 2.82 | 15.4 |
| 1/5 | 3 | 0.03561 | 0.890 | -111.3 | -3.3 | 2.95 | 16.5 |
| 2/5 | 3 | 0.04173 | 1.043 | -37.1 | -1.1 | 4.80 | 47.6 |
| 1/6 | 3 | 0.02486 | 0.895 | -122.6 | -2.6 | 3.03 | 17.2 |
| 1/7 | 3 | 0.01839 | 0.901 | -130.7 | -2.1 | 3.08 | 17.7 |
| 2/7 | 3 | 0.02110 | 1.034 | -82.0 | -4.9 | 5.61 | 61.5 |
| 3/7 | 3 | 0.02284 | 1.119 | -23.3 | +2.4 | 6.98 | 99.9 |
| 1/8 | 3 | 0.01417 | 0.907 | -136.7 | -1.7 | 3.11 | 18.0 |
| 3/8 | 3 | 0.01700 | 1.088 | -50.5 | -5.5 | 7.62 | 115.2 |
| 1/9 | 3 | 0.01127 | 0.913 | -141.3 | -1.3 | 3.13 | 18.3 |
| 2/9 | 3 | 0.01245 | 1.008 | -105.5 | -5.5 | 5.98 | 67.7 |
| 4/9 | 3 | 0.01418 | 1.149 | -14.7 | +5.3 | 9.12 | 169.7 |
| 1/10 | 3 | 0.00918 | 0.918 | -145.0 | -1.0 | 3.15 | 18.4 |
| 3/10 | 3 | 0.01122 | 1.122 | -75.6 | -3.6 | 8.38 | 139.0 |

Reading of the table (windows with three levels carry a relative error of the order of the
deviations between the last ratios, a few percent in the modulus and a few degrees in the argument):

* **L1 (modulus).** `|ρ_{p/q}| = κ_{p/q} q⁻²` with `κ_{p/q} ∈ [0.857, 1.149]` for all 31 windows.
  For `p = 1` the values `κ_{1/q}` increase slowly (`0.857, 0.892, 0.881, 0.890, 0.895, 0.901,
  0.907, 0.913, 0.918` for `q = 2…10`); a quadratic Richardson fit in `1/q` over `q = 5…10` (residual
  `10⁻⁴`) extrapolates to `κ_{1/q} → 0.99 ± 0.02`, so `|ρ_{1/q}| ~ q⁻²`. The values for `p > 1`
  depend on the arithmetic of `p/q` and not smoothly on `p/q`: `κ_{2/5} = 1.04`, `κ_{3/7} = 1.12`,
  `κ_{4/9} = 1.15`.
* **L2 (argument).** `arg ρ_{p/q} = π(2p/q − 1)` up to `±5.5°`, i.e.
  `ρ_{p/q} ≈ −κ q⁻² e^{2πi p/q}`: the rotation of the ratio is the rotation number of the bulb root
  multiplier `μ`, shifted by `π`. The deviation for `p = 1` shrinks with `q` (`−2.9°` at `q = 3`,
  `−1.0°` at `q = 10`).
* **L3 (position of the first center).** `|z¹ − r| · q³ → 3.2` for `p = 1` (quadratic Richardson
  fit, residual `5·10⁻⁴`); for `p > 1` the constant grows with `p`.
* **L4 (position of the limit).** `|Z − r| · q⁴ → ≈ 20` for `p = 1`: the limit point of the tower is
  within `q⁻⁴` of the root of the bulb, although the first center is at distance `q⁻³`. The two
  leading terms cancel: `|z¹ − Z| = |Aρ| ≈ 3.2 q⁻³` and `|A| ≈ 3.3/q`, so
  `z^j − Z ≈ 3.3 q⁻¹ (−κ q⁻² μ)^j`. The tower is a geometric series with exponents
  `q^{−(2j+1)}`, hinged on the near-parabolic root `r` (the parameter at which the bulb collapses
  to a parabolic point of multiplier `μ`).

L3 and L4 show that the tuning map is far from a similarity: the copy `M_{p/q}` has a modulus of
order `q⁻²`, its main cardioid has diameter of order `q⁻³`, and the fixed point sits at `q⁻⁴`. The
distortion of the tuning grows polynomially in `q`.

## 3. Chains with varying windows

`python3 necklace_analytic.py mixed` builds chains `z^{j+1} = w_{j+1}`-satellite of `z^j`, with
different windows `w_j` (`tower_data.json` supplies the `ρ(w)`); output `mixed_chains.json`. Six
chains of four to seven levels (windows `1/2, 1/3, 1/4, 1/5, 2/5, 1/2, …`, periods up to 720) give,
for every step with `j ≥ 2`,

* **M1.** `|z^{j+1} − z^j| / |z^j − z^{j−1}| = |ρ(w_j)| · (1 + ε)` with `0.956 ≤ 1 + ε ≤ 1.165`, i.e. the
  contraction at a step is governed by the **previous** window `w_j` (the one that created the copy
  in which the next center sits);
* **M2.** `arg` of the same ratio equals `arg ρ(w_{j+1}) ` within `8.2°`, i.e. the rotation is governed
  by the **next** window.

For constant windows both statements reduce to the series of §2. The product form
`|z^{j+1} − z^j| ≍ ∏_{k ≤ j} |ρ(w_k)|` (up to a distortion factor of about `1.2` per step) is what the
nests of a bounded-period chain look like; for `q_k ≤ Q` it decays at least like
`(c · max_{q ≤ Q} |ρ|)^j` with `c ≈ 1.2`; among the windows with `q ≤ 10` the maximum
`|ρ| = 0.2143` is attained at `q = 2`.

## 4. What this says about Problems 4.3 and 4.4

Heuristic reading, each item stated in the form that a proof would have to establish.

| | Necklace statement | Problem 4.3 | Problem 4.4 (virtual chains) |
|---|---|---|---|
| window | constant `p/q` | `q` unbounded, few levels | periods `q_k ≤ Q`, `n ≫ 1` levels |
| shrinking | `Z + Aρ^j` | pseudo-Siegel a priori bounds, uniform in `q` | width amplification, uniform in `n` |
| scale law | `ρ ≈ −κ q⁻² μ` | polynomial in `q` | product of `|ρ(w_k)|` (M1, M2) |
| object | fixed point of tuning | near-parabolic return, root `r` | virtual Julia sets, parameter nests |

* **For 4.3.** The `q`-dependence of every scale of the tower is polynomial (`q⁻²`, `q⁻³`, `q⁻⁴`),
  and `Z_q` collapses onto the parabolic parameter `r_{p/q}`. A *q-uniform* statement of the type
  asked for in the register (R82, the q-uniform scale; the near-parabolic univalence entries) has a
  parameter-plane counterpart that the data support: `κ_{p/q} ∈ [0.85, 1.15]`. The known bounds
  of the form `p^{8p}` (register entry D.2.3.A2.1) are exponentially worse than the polynomial
  scale seen here, which suggests that the true loss in the q-uniform return domains is polynomial,
  and that a loss of the exponential type belongs to the method and not to the objects.
* **For 4.4.** M1–M2 are the parameter-plane form of "width amplification along a bounded-period
  chain": the nest diameters multiply the factors `|ρ(w_k)|`, with `|ρ| ≤ 0.2143`, so the nests
  shrink geometrically with a rate of at most `0.26` for `Q ≤ 10`. This reproduces, for the model chains,
  the output that Lemma VT (the parameter nest of a virtual chain) is to supply. The remaining gap
  is the passage from the model chains (windows centered at the real-analytic tower) to the
  virtual chains of the survey, whose levels are not exact tuning images.
* **Where the necklace stops.** Both problems concern parameters that are not tuned by a
  bounded-period sequence all the way (pseudo-Siegel, near-neutral, unbounded satellite periods).
  The towers with a fixed window are the cleanest parameters with a nest of full copies for every
  `j`, so they give calibration only: they fix the polynomial size that a uniform statement must
  reproduce, and the form `Z + Aρ^j` that a chain-wise statement must contain.

## 5. Statements to test next (numerical conjectures, no proof)

The labels Q1–Q4 (quantitative) avoid a clash with the claims N0–N6 of the necklace statement.

* **Q1.** `κ_{p/q} := q² |ρ_{p/q}| ∈ [0.85, 1.15]` for all coprime `p < q`, and `κ_{1/q} → 1`.
* **Q2.** `arg ρ_{p/q} = π(2p/q − 1) + O(1/q)`.
* **Q3.** `|Z_{1/q} − r_{1/q}| ≍ q⁻⁴` and `|z¹_{1/q} − r_{1/q}| ≍ q⁻³`.
* **Q4.** (mixed chains) `|d_{j+1}/d_j| = |ρ(w_j)| (1 + O(0.2))` and `arg(d_{j+1}/d_j) = arg ρ(w_{j+1}) + O(8°)`.

Checks that would raise the confidence: higher precision (`mpmath`) to reach `q ≤ 30` and four
levels (the double-precision cap `q^levels ≤ 1000` is the current limit); windows `p/q` with large
partial quotients; chains with `q_k` up to 12 at six levels.

## 6. Reproduction

```
(cd scripts && python3 necklace_analytic.py 10)    > docs/necklace/tower_data.json
(cd scripts && python3 necklace_analytic.py mixed) > docs/necklace/mixed_chains.json
```

About two minutes on ten cores (`taskset -c 0-9 nice -n 10`).
