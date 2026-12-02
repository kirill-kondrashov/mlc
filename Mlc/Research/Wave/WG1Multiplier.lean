import Mathlib

/-!
# The multiplier chart of the quadratic family near a root of unity

For `P_c(z) = z² + c` the fixed point `α = (1 - √(1 - 4c)) / 2` has multiplier `λ = 2 α`, and
conversely `c = λ / 2 - λ² / 4`. In the exterior of the main cardioid the limb attached at the root
`c₀ = c(e^{2π i p/q})` is parametrized by `λ` with `|λ| > 1`. This module records the exact identity

`c(λ) - c(μ) = (λ - μ) (2 - λ - μ) / 4`

and the two-sided bound it gives: away from the cusp `λ = 1` the chart is bi-Lipschitz with
constants proportional to `a = |1 - λ|`, and the constant degenerates like `a ≈ 2π p / q` as the root
approaches the cusp. This is the translation between the size of a limb in the parameter plane
(Petersen–Lei–Yoccoz `O(1/q)`, Milnor's `O(1/q²)`) and the distance `|λ - e^{2π i p/q}|` of the
multiplier from the root that enters the strip model of the satellite gaps.

Not proved here: that the limb lies in the region `‖λ - λ₀‖ ≤ a / 2`, and the bounds on the size of
the limb.
-/

namespace MLC.Research.WG1

noncomputable section

/-- The parameter `c` of the quadratic family whose fixed point `α = λ / 2` has multiplier `λ`. -/
def paramOfMultiplier (l : ℂ) : ℂ := l / 2 - l ^ 2 / 4

/-- **The exact difference formula of the multiplier chart.** -/
theorem paramOfMultiplier_sub (l m : ℂ) :
    paramOfMultiplier l - paramOfMultiplier m = (l - m) * (2 - l - m) / 4 := by
  unfold paramOfMultiplier
  ring

/-- **Upper bound of the chart**: `|c(λ) - c(μ)| ≤ |λ - μ| (2 |1 - λ| + |λ - μ|) / 4`. -/
theorem norm_param_sub_le (l m : ℂ) :
    ‖paramOfMultiplier l - paramOfMultiplier m‖ ≤ ‖l - m‖ * (2 * ‖1 - l‖ + ‖l - m‖) / 4 := by
  rw [paramOfMultiplier_sub, norm_div, norm_mul]
  have h : ‖(2 : ℂ) - l - m‖ ≤ 2 * ‖1 - l‖ + ‖l - m‖ := by
    have e : (2 : ℂ) - l - m = 2 * (1 - l) + (l - m) := by ring
    rw [e]
    calc ‖2 * (1 - l) + (l - m)‖ ≤ ‖2 * (1 - l)‖ + ‖l - m‖ := norm_add_le _ _
      _ = 2 * ‖1 - l‖ + ‖l - m‖ := by rw [norm_mul]; simp
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4]
  have := mul_le_mul_of_nonneg_left h (norm_nonneg (l - m))
  linarith

/-- **Lower bound of the chart away from the cusp**: if `|1 - λ| ≥ a` and `|λ - μ| ≤ a / 2` then
`|c(λ) - c(μ)| ≥ (3 a / 8) |λ - μ|`. -/
theorem norm_param_sub_ge {a : ℝ} (l m : ℂ) (ha : a ≤ ‖1 - l‖) (hlm : ‖l - m‖ ≤ a / 2) :
    3 * a / 8 * ‖l - m‖ ≤ ‖paramOfMultiplier l - paramOfMultiplier m‖ := by
  rw [paramOfMultiplier_sub, norm_div, norm_mul]
  have h : 3 * a / 2 ≤ ‖(2 : ℂ) - l - m‖ := by
    have e : (2 : ℂ) - l - m = 2 * (1 - l) + (l - m) := by ring
    have h1 : ‖2 * (1 - l)‖ - ‖l - m‖ ≤ ‖2 * (1 - l) + (l - m)‖ := by
      have := norm_sub_le (2 * (1 - l) + (l - m)) (l - m)
      have e2 : 2 * (1 - l) + (l - m) - (l - m) = 2 * (1 - l) := by ring
      rw [e2] at this
      linarith
    have h2 : ‖2 * (1 - l)‖ = 2 * ‖1 - l‖ := by rw [norm_mul]; simp
    rw [e]
    linarith
  have h4 : ‖(4 : ℂ)‖ = 4 := by simp
  rw [h4]
  have := mul_le_mul_of_nonneg_left h (norm_nonneg (l - m))
  nlinarith [norm_nonneg (l - m)]

/-- **Transfer from the parameter plane to the multiplier.** If `|1 - λ| ≥ a > 0` and
`|λ - μ| ≤ a / 2`, then `|λ - μ| ≤ (8 / (3 a)) |c(λ) - c(μ)|`: a bound `|c - c₀| ≤ ρ` on the size of
the limb gives `|λ - λ₀| ≤ 8 ρ / (3 a)`, with `a = |1 - e^{2π i p/q}|` of order `p / q` near the cusp. -/
theorem norm_multiplier_sub_le {a : ℝ} (ha0 : 0 < a) (l m : ℂ) (ha : a ≤ ‖1 - l‖)
    (hlm : ‖l - m‖ ≤ a / 2) :
    ‖l - m‖ ≤ 8 / (3 * a) * ‖paramOfMultiplier l - paramOfMultiplier m‖ := by
  have h := norm_param_sub_ge l m ha hlm
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [norm_nonneg (l - m)]

end

end MLC.Research.WG1
