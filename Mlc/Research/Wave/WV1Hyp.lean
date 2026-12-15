import Mathlib
import Yoccoz.Quadratic.Complex.Green

/-!
# Two estimates behind the dilatation of the virtual straightening

For a quadratic-like family with an escaping critical value (the virtual levels of Problem 4.4: the
parameter `c` is outside the little copy `M(s)`, and the straightened parameter `χ_s(c)` is outside
`M`), the Cantor Julia sets move holomorphically over the universal cover of the parameter
complement, and the dilatation of the induced quasiconformal conjugacy between two parameters is
at most `exp` of their hyperbolic distance (Mañé–Sad–Sullivan, Slodkowski; classical, not
formalized). The complement `ℂ̂ ∖ M` is the exterior of the unit disk in the coordinate `Φ_M` of the
Riemann map, with the metric `2 |dw| / (|w|² - 1)`. This module proves the two elementary estimates
that turn this into a bound in terms of the number of returns of the critical orbit:

* **`hyperbolic_exterior_length`**: the length of the radial segment `[r₁, r₂]`, `1 < r₁ ≤ r₂`, in the
  metric `2 dr / (r² - 1)` is `log ((r₂ - 1)/(r₂ + 1)) - log ((r₁ - 1)/(r₁ + 1))`, and
  **`exp_exterior_distance_le`**: for `r₁ = 1 + ε`, `r₂ = 2`, `0 < ε ≤ 1` the exponential of the length
  is `(2 + ε) / (3 ε) ≤ 1 / ε`. So the dilatation bound `exp d` is at most the reciprocal of the
  escape rate `ε = log |Φ_M|`-scale of the parameter, up to the base point.
* **`green_lower_bound_of_exit`**: if the orbit of `z` under `f_c` has Green function at least
  `η` after `n` steps, then `G_c(z) ≥ η / 2^n` (`G_c ∘ f_c = 2 G_c`, from the Yoccoz package): the
  escape rate of the critical value is at least `η 2^{-n}`, `n` the time it needs to leave the
  domain of the quadratic-like map.

Not proved: the holomorphic motion bound itself, and the relation between `|Φ_M(χ_s(c))|` and the
Green function of the critical value of the quadratic-like family.
-/

namespace MLC.Research.WV1

open MeasureTheory intervalIntegral

noncomputable section

/-- **The hyperbolic length of a radial segment in the exterior of the unit disk.** -/
theorem hyperbolic_exterior_length {r₁ r₂ : ℝ} (h1 : 1 < r₁) (h : r₁ ≤ r₂) :
    ∫ r in r₁..r₂, 2 / (r ^ 2 - 1) =
      Real.log ((r₂ - 1) / (r₂ + 1)) - Real.log ((r₁ - 1) / (r₁ + 1)) := by
  have hpos : ∀ x ∈ Set.uIcc r₁ r₂, 1 < x := by
    intro x hx
    rw [Set.uIcc_of_le h] at hx
    linarith [hx.1]
  have hderiv : ∀ x ∈ Set.uIcc r₁ r₂,
      HasDerivAt (fun r : ℝ => Real.log (r - 1) - Real.log (r + 1)) (2 / (x ^ 2 - 1)) x := by
    intro x hx
    have hx1 : 1 < x := hpos x hx
    have h1x : x - 1 ≠ 0 := by linarith
    have h2x : x + 1 ≠ 0 := by linarith
    have d1 : HasDerivAt (fun r : ℝ => r - 1) 1 x := (hasDerivAt_id x).sub_const 1
    have d2 : HasDerivAt (fun r : ℝ => r + 1) 1 x := (hasDerivAt_id x).add_const 1
    have e1 := d1.log h1x
    have e2 := d2.log h2x
    have e := e1.sub e2
    convert e using 1
    have e3 : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
    rw [e3]
    field_simp
    ring
  have hint : IntervalIntegrable (fun r : ℝ => 2 / (r ^ 2 - 1)) volume r₁ r₂ := by
    have hcont : ContinuousOn (fun r : ℝ => 2 / (r ^ 2 - 1)) (Set.uIcc r₁ r₂) := by
      have hc2 : ContinuousOn (fun r : ℝ => r ^ 2 - 1) (Set.uIcc r₁ r₂) :=
        ((continuous_pow 2).sub continuous_const).continuousOn
      refine ContinuousOn.div continuousOn_const hc2 ?_
      intro x hx
      have hx1 : 1 < x := hpos x hx
      have hx2 : 0 < x ^ 2 - 1 := by nlinarith
      exact hx2.ne'
    exact hcont.intervalIntegrable
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : Real.log ((r₂ - 1) / (r₂ + 1)) = Real.log (r₂ - 1) - Real.log (r₂ + 1) :=
    Real.log_div (by linarith) (by linarith)
  have e2 : Real.log ((r₁ - 1) / (r₁ + 1)) = Real.log (r₁ - 1) - Real.log (r₁ + 1) :=
    Real.log_div (by linarith) (by linarith)
  rw [e1, e2]

/-- **The dilatation bound `exp d` is at most `1 / ε`.** The exponential of the hyperbolic length of the
radial segment from `1 + ε` to `2` is `(2 + ε) / (3 ε)`, which is at most `1 / ε` for `0 < ε ≤ 1`. -/
theorem exp_exterior_distance_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    Real.exp (Real.log ((2 - 1) / (2 + 1)) - Real.log ((1 + ε - 1) / (1 + ε + 1))) =
        (2 + ε) / (3 * ε) ∧ (2 + ε) / (3 * ε) ≤ 1 / ε := by
  have hε0 : ε ≠ 0 := hε.ne'
  have h2e : (2 + ε) ≠ 0 := by positivity
  have e1 : ((2 : ℝ) - 1) / (2 + 1) = 1 / 3 := by norm_num
  have e2 : (1 + ε - 1) / (1 + ε + 1) = ε / (2 + ε) := by
    rw [show (1 + ε - 1) = ε by ring, show (1 + ε + 1) = 2 + ε by ring]
  rw [e1, e2]
  have h1 : (0 : ℝ) < 1 / 3 := by norm_num
  have h2 : (0 : ℝ) < ε / (2 + ε) := by positivity
  refine ⟨?_, ?_⟩
  · rw [Real.exp_sub, Real.exp_log h1, Real.exp_log h2]
    field_simp
  · rw [div_le_div_iff₀ (by positivity) hε]
    nlinarith

/-- **A lower bound for the escape rate from the time of exit.** If `G_c (f_c^n z) ≥ η`, then
`G_c z ≥ η / 2^n`. -/
theorem green_lower_bound_of_exit (c z : ℂ) (n : ℕ) {η : ℝ}
    (h : η ≤ MLC.Quadratic.green_function c (MLC.Quadratic.orbit c z n)) :
    η / 2 ^ n ≤ MLC.Quadratic.green_function c z := by
  rw [MLC.Quadratic.green_function_iterate] at h
  rw [div_le_iff₀ (by positivity)]
  linarith

end

end MLC.Research.WV1
