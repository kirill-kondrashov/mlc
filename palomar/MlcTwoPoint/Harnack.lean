module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Harnack's inequality in the unit disc

For a holomorphic function `F` on the unit disc with positive real part, composing with the
Cayley map `w ↦ (w - F 0) / (w + conj (F 0))` and applying the Schwarz lemma gives
`Re F v ≥ Re F 0 * (1 - ‖v‖) / (1 + ‖v‖)`. Applied to `F = -log ((g - b) / R)` this is the
estimate used in the one-pair lemma of the preprint.
-/

public section

open Set Metric Complex Filter Topology ComplexConjugate

namespace MlcTwoPoint

/-- Harnack's inequality for holomorphic functions with positive real part on the unit disc,
proved from the Schwarz lemma. -/
theorem re_mul_le_re_of_re_pos {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (F z).re) {v : ℂ} (hv : ‖v‖ < 1) :
    (F 0).re * ((1 - ‖v‖) / (1 + ‖v‖)) ≤ (F v).re := by
  set a := F 0 with ha
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hα : 0 < a.re := hpos 0 h0
  have hden : ∀ z ∈ ball (0 : ℂ) 1, F z + conj a ≠ 0 := by
    intro z hz h
    have := congrArg Complex.re h
    simp only [add_re, conj_re, zero_re] at this
    linarith [hpos z hz]
  -- the key inequality `‖w - a‖ ≤ ‖w + conj a‖` for `Re w > 0`
  have hkey : ∀ w : ℂ, 0 < w.re → ‖w - a‖ ≤ ‖w + conj a‖ := by
    intro w hw
    have h1 : ‖w - a‖ ^ 2 ≤ ‖w + conj a‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp only [sub_re, sub_im, add_re, add_im, conj_re, conj_im]
      nlinarith [mul_pos hw hα]
    exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.1 h1
  set φ : ℂ → ℂ := fun z => (F z - a) / (F z + conj a) with hφ
  have hφd : DifferentiableOn ℂ φ (ball 0 1) :=
    (hF.sub_const a).div (hF.add_const _) hden
  have hφmaps : MapsTo φ (ball 0 1) (closedBall 0 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff, hφ]
    simp only
    rw [norm_div]
    exact div_le_one_of_le₀ (hkey _ (hpos z hz)) (norm_nonneg _)
  have hφ0 : φ 0 = 0 := by simp [hφ, ha]
  have hsch : ‖φ v‖ ≤ ‖v‖ := Complex.norm_le_norm_of_mapsTo_ball hφd hφmaps hφ0 hv
  set w := F v
  have hw : 0 < w.re := hpos v (mem_ball_zero_iff.2 hv)
  have hwden : 0 < ‖w + conj a‖ := norm_pos_iff.2 (hden v (mem_ball_zero_iff.2 hv))
  have hle : ‖w - a‖ ≤ ‖v‖ * ‖w + conj a‖ := by
    have : ‖w - a‖ / ‖w + conj a‖ ≤ ‖v‖ := by
      simpa [hφ, norm_div] using hsch
    rwa [div_le_iff₀ hwden] at this
  -- pass to squares and real and imaginary parts
  set r := ‖v‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hsq : ‖w - a‖ ^ 2 ≤ r ^ 2 * ‖w + conj a‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hle 2
    simpa [mul_pow] using this
  have e1 : ‖w - a‖ ^ 2 = (w.re - a.re) ^ 2 + (w.im - a.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, sub_im]
    ring
  have e2 : ‖w + conj a‖ ^ 2 = (w.re + a.re) ^ 2 + (w.im - a.im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, add_im, conj_re, conj_im]
    ring
  rw [e1, e2] at hsq
  -- `(x - α)^2 ≤ r^2 (x + α)^2`, hence `α - x ≤ r (x + α)`
  have hxa : 0 < w.re + a.re := by linarith
  have habs : a.re - w.re ≤ r * (w.re + a.re) := by
    by_contra hcon
    rw [not_le] at hcon
    have hr1 : r < 1 := hv
    have hy : 0 ≤ (w.im - a.im) ^ 2 := sq_nonneg _
    have h1 : (r * (w.re + a.re)) ^ 2 < (a.re - w.re) ^ 2 := by
      have : 0 ≤ r * (w.re + a.re) := mul_nonneg hr0 hxa.le
      nlinarith
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    have hY : r ^ 2 * (w.im - a.im) ^ 2 ≤ (w.im - a.im) ^ 2 := mul_le_of_le_one_left hy hr2
    have h2 : (a.re - w.re) ^ 2 = (w.re - a.re) ^ 2 := by ring
    have h3 : (r * (w.re + a.re)) ^ 2 = r ^ 2 * (w.re + a.re) ^ 2 := by ring
    linarith
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-- A holomorphic function without zeros on the unit disc has a holomorphic logarithm there. -/
theorem exists_log_of_ne_zero {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1))
    (hne : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ (ball 0 1) ∧ ∀ z ∈ ball (0 : ℂ) 1, exp (ℓ z) = G z := by
  have hderiv : DifferentiableOn ℂ (fun z => deriv G z / G z) (ball 0 1) :=
    (hG.deriv isOpen_ball).div hG hne
  obtain ⟨P, hP⟩ := hderiv.isExactOn_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set ℓ : ℂ → ℂ := fun z => P z - P 0 + log (G 0) with hℓ
  have hℓd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt ℓ (deriv G z / G z) z := by
    intro z hz
    simpa [hℓ] using ((hP z hz).sub_const (P 0)).add_const (log (G 0))
  have hGd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt G (deriv G z) z := fun z hz =>
    (hG.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  refine ⟨ℓ, fun z hz => (hℓd z hz).differentiableAt.differentiableWithinAt, ?_⟩
  set H : ℂ → ℂ := fun z => exp (ℓ z) / G z with hH
  have hHd : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt H 0 z := by
    intro z hz
    have h1 := ((hℓd z hz).cexp).div (hGd z hz) (hne z hz)
    convert h1 using 1
    field_simp [hne z hz]
    ring
  have hHdiff : DifferentiableOn ℂ H (ball 0 1) := fun z hz =>
    (hHd z hz).differentiableAt.differentiableWithinAt
  have hconst : ∀ z ∈ ball (0 : ℂ) 1, H z = H 0 := fun z hz =>
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected hHdiff
      (fun y hy => (hHd y hy).deriv) hz h0
  have hH0 : H 0 = 1 := by
    simp [hH, hℓ, exp_log (hne 0 h0), div_self (hne 0 h0)]
  intro z hz
  have := hconst z hz
  rw [hH0] at this
  simp only [hH] at this
  exact (div_eq_one_iff_eq (hne z hz)).1 this

/-- The pointwise Harnack estimate. Let `g` be holomorphic on the unit disc with values at distance
less than `R` from a point `b` that it omits. Then
`log (R / ‖g v - b‖) ≥ (1 - ‖v‖) / (1 + ‖v‖) * log (R / ‖g 0 - b‖)`. -/
theorem harnack_log {g : ℂ → ℂ} {b : ℂ} {R : ℝ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (homit : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ b) (hR : ∀ z ∈ ball (0 : ℂ) 1, ‖g z - b‖ < R)
    {v : ℂ} (hv : ‖v‖ < 1) :
    (1 - ‖v‖) / (1 + ‖v‖) * Real.log (R / ‖g 0 - b‖) ≤ Real.log (R / ‖g v - b‖) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg _) (hR 0 h0)
  set G : ℂ → ℂ := fun z => (g z - b) / R with hGdef
  have hGd : DifferentiableOn ℂ G (ball 0 1) := (hg.sub_const b).div_const _
  have hGne : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 := by
    intro z hz
    simp only [hGdef]
    exact div_ne_zero (sub_ne_zero.2 (homit z hz)) (by exact_mod_cast hRpos.ne')
  obtain ⟨ℓ, hℓd, hℓ⟩ := exists_log_of_ne_zero hGd hGne
  have hnormG : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ = ‖g z - b‖ / R := by
    intro z _
    simp [hGdef, abs_of_pos hRpos]
  have hre : ∀ z ∈ ball (0 : ℂ) 1, (-ℓ z).re = Real.log (R / ‖g z - b‖) := by
    intro z hz
    have h1 : Real.exp (ℓ z).re = ‖g z - b‖ / R := by
      rw [← Complex.norm_exp, hℓ z hz, hnormG z hz]
    have hpos : 0 < ‖g z - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (homit z hz))
    rw [neg_re, Real.log_div hRpos.ne' hpos.ne', ← Real.exp_eq_exp, Real.exp_neg,
      Real.exp_sub, Real.exp_log hRpos, Real.exp_log hpos, h1]
    field_simp
  have hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (-ℓ z).re := by
    intro z hz
    rw [hre z hz]
    have hp : 0 < ‖g z - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (homit z hz))
    exact Real.log_pos ((one_lt_div hp).2 (hR z hz))
  have := re_mul_le_re_of_re_pos (F := fun z => -ℓ z) hℓd.neg hpos hv
  rw [hre 0 h0, hre v (mem_ball_zero_iff.2 hv)] at this
  linarith

end MlcTwoPoint
