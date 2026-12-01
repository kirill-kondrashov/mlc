import Mathlib

/-!
# The hyperbolic disc: the Steiner formula and the isoperimetric inequality (V.3.1)

The first estimate of the hyperbolic-area proof of the Covering Lemma (Drach, arXiv:2611.17326,
Lemma 3) uses, in the hyperbolic plane of curvature `-1`: the isoperimetric inequality
`Area(Ω) ≤ ℓ(∂Ω)` for a domain `Ω` (2.7), its sharper form `ℓ² ≥ 4π A + A²` (Remark 6), and the
Steiner formula for the length of the parallel curve of a convex set (2.9),
`ℓ(∂Γ_s) = ℓ(∂Γ) cosh s + (2π + A(Γ)) sinh s`. For a general domain these need the divergence theorem
and the geometry of convex sets, which are not in Mathlib. This module proves all three for the model
case of a hyperbolic disc of radius `r`, with `A(r) = 2π (cosh r - 1)` and `ℓ(r) = 2π sinh r`:

* `steiner_disc`: the Steiner formula, which for discs is the addition formula of `sinh`;
* `hypDisc_isoperimetric`: `ℓ² = 4π A + A²`, equality in Remark 6: discs are extremal;
* `hypDisc_area_le_length`: `A ≤ ℓ`, the inequality (2.7), with the slack `ℓ - A = 2π (1 - e^{-r})`.

What is not proved: the general statements (for a convex hull of a smooth curve), which are the
inputs `V.3.1.1.1` and `V.3.1.1.2` of the decomposition; the discs are the equality cases and show
that the constants `2π/3` and `1/3` of Lemma 3 come from the right formula.
-/

namespace MLC.Research.WV2

open Real

noncomputable section

/-- The hyperbolic area of a disc of hyperbolic radius `r` in the plane of curvature `-1`. -/
def hypDiscArea (r : ℝ) : ℝ := 2 * π * (Real.cosh r - 1)

/-- The hyperbolic length of the boundary of a disc of hyperbolic radius `r`. -/
def hypDiscLength (r : ℝ) : ℝ := 2 * π * Real.sinh r

/-- **The Steiner formula for hyperbolic discs**: the parallel disc at distance `s` has boundary
length `ℓ(r) cosh s + (2π + A(r)) sinh s`. -/
theorem steiner_disc (r s : ℝ) :
    hypDiscLength (r + s) = hypDiscLength r * Real.cosh s + (2 * π + hypDiscArea r) * Real.sinh s := by
  unfold hypDiscLength hypDiscArea
  rw [Real.sinh_add]
  ring

/-- **Discs are extremal for the isoperimetric inequality of the hyperbolic plane**:
`ℓ² = 4π A + A²`. -/
theorem hypDisc_isoperimetric (r : ℝ) :
    hypDiscLength r ^ 2 = 4 * π * hypDiscArea r + hypDiscArea r ^ 2 := by
  unfold hypDiscLength hypDiscArea
  have hs : Real.sinh r ^ 2 = Real.cosh r ^ 2 - 1 := by linarith [Real.cosh_sq r]
  calc (2 * π * Real.sinh r) ^ 2 = 4 * π ^ 2 * Real.sinh r ^ 2 := by ring
    _ = 4 * π ^ 2 * (Real.cosh r ^ 2 - 1) := by rw [hs]
    _ = 4 * π * (2 * π * (Real.cosh r - 1)) + (2 * π * (Real.cosh r - 1)) ^ 2 := by ring

/-- **The isoperimetric inequality (2.7) for discs**: `A ≤ ℓ`, with slack `2π (1 - e^{-r})`. -/
theorem hypDisc_area_le_length {r : ℝ} (hr : 0 ≤ r) : hypDiscArea r ≤ hypDiscLength r := by
  unfold hypDiscLength hypDiscArea
  have h1 : Real.cosh r - Real.sinh r = Real.exp (-r) := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    ring
  have h2 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h3 : Real.cosh r - 1 ≤ Real.sinh r := by linarith
  nlinarith [Real.pi_pos]

/-- The slack in the inequality (2.7) for the disc of radius `r` is `2π (1 - e^{-r})`. -/
theorem hypDisc_length_sub_area (r : ℝ) :
    hypDiscLength r - hypDiscArea r = 2 * π * (1 - Real.exp (-r)) := by
  unfold hypDiscLength hypDiscArea
  have h1 : Real.cosh r - Real.sinh r = Real.exp (-r) := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    ring
  have h2 : Real.sinh r - Real.cosh r + 1 = 1 - Real.exp (-r) := by linarith
  calc 2 * π * Real.sinh r - 2 * π * (Real.cosh r - 1)
      = 2 * π * (Real.sinh r - Real.cosh r + 1) := by ring
    _ = 2 * π * (1 - Real.exp (-r)) := by rw [h2]

/-- **The radial integral of the area of the annulus under the metric `1/|z|`.** In polar
coordinates the area `∫_{r<|z|<R} |z|⁻² dA = 2π ∫_r^R t · t⁻² dt` and the radial integral is
`log (R/r)`; with the length bound `log (R/r)` of the joining arcs this gives the extremal length
`log (R/r)/(2π)` of the joining family in the round annulus. -/
theorem radial_integral_inv {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫ t in r..R, t * (t ^ 2)⁻¹ = Real.log (R / r) := by
  rw [← integral_inv_of_pos hr (hr.trans_le hrR)]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hrR] at ht
  have h : 0 < t := hr.trans_le ht.1
  field_simp

end

end MLC.Research.WV2
