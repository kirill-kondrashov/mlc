import Mlc.Foundations.FHypDomain
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The vector field `-y ∂_y` of the upper half plane (register entry R204 (a))

In the upper half plane with the hyperbolic metric `|dz| / y` (the density of
`DiscChart.upperHalfPlane`, `DiscChart.upperHalfPlane_density`) and the hyperbolic area
`dx dy / y²`, the vector field `X = -y ∂_y`

* has hyperbolic length `1` at every point (`hypLength_neg_y_dy`);
* has divergence `1` with respect to the hyperbolic area (`hypDivergence_neg_y_dy`), where the
  divergence of `X = P ∂_x + Q ∂_y` for the area density `w` is the Riemannian divergence
  `div X = w⁻¹ (∂_x (w P) + ∂_y (w Q))` (for the conformal metric `ρ |dz|`, `w = ρ² = √det g`).

These are the two facts of Drach's proof of the isoperimetric inequality `Area_ℍ(D) ≤ length_ℍ(∂D)`
(arXiv:2611.17326, Lemma 3); the divergence theorem and the smoothing of rectifiable boundaries
(R204 (b)) are **not** formalized.
-/

namespace MLC.Foundations.Hyp

open Complex Real

noncomputable section

/-- The Riemannian divergence of the vector field `P ∂_x + Q ∂_y` of `ℝ²` with respect to the area
density `w`: `w⁻¹ (∂_x (w P) + ∂_y (w Q))`. -/
def divergence (w P Q : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  (deriv (fun s => w s y * P s y) x + deriv (fun t => w x t * Q x t) y) / w x y

/-- The hyperbolic area density `1 / y²` of the upper half plane. -/
def uhpAreaDensity (_x y : ℝ) : ℝ := 1 / y ^ 2

/-- The hyperbolic area density is the square of the hyperbolic density. -/
theorem uhpAreaDensity_eq {z : ℂ} (hz : 0 < z.im) :
    uhpAreaDensity z.re z.im = DiscChart.upperHalfPlane.density z ^ 2 := by
  rw [DiscChart.upperHalfPlane_density hz, uhpAreaDensity, one_div_pow]

/-- **`-y ∂_y` has hyperbolic length `1`.** -/
theorem hypLength_neg_y_dy {z : ℂ} (hz : 0 < z.im) :
    DiscChart.upperHalfPlane.density z * ‖(-(z.im : ℂ)) * I‖ = 1 := by
  rw [DiscChart.upperHalfPlane_density hz, norm_mul, Complex.norm_I, mul_one, norm_neg,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
  field_simp

/-- **`-y ∂_y` has divergence `1` for the hyperbolic area.** -/
theorem hypDivergence_neg_y_dy (x : ℝ) {y : ℝ} (hy : 0 < y) :
    divergence uhpAreaDensity (fun _ _ => 0) (fun _ t => -t) x y = 1 := by
  have h1 : deriv (fun s : ℝ => uhpAreaDensity s y * 0) x = 0 := by simp
  have h2 : HasDerivAt (fun t : ℝ => uhpAreaDensity x t * -t) (1 / y ^ 2) y := by
    have e : (fun t : ℝ => uhpAreaDensity x t * -t) =ᶠ[nhds y] fun t => -t⁻¹ := by
      filter_upwards [lt_mem_nhds hy] with t ht
      simp only [uhpAreaDensity]
      field_simp
    refine HasDerivAt.congr_of_eventuallyEq ?_ e
    have := (hasDerivAt_inv hy.ne').neg
    convert this using 1
    field_simp
  rw [divergence, h1, h2.deriv, zero_add, uhpAreaDensity, div_div_div_cancel_right₀]
  · exact div_self one_ne_zero
  · positivity

end

end MLC.Foundations.Hyp
