import Mathlib

/-!
# Hardy's inequality in the upper half plane

The first step to the Covering Lemma of Kahn and Lyubich, after the proof of K. Drach (arXiv:2611.17326) by hyperbolic area and Dirichlet energy. This file imports only Mathlib.

* **`hardy`**: `∫ v² / y² ≤ 4 ∫ |∇v|²` for a `C¹` function `v` with compact support in the upper half plane. The measure `dx dy / y²` is the hyperbolic area.
* **`area_le_energy`**: so the set `{v ≥ t}` has hyperbolic area at most `(4 / t²) ∫ |∇v|²`. This has the role of Lemma 4 of the paper, which uses the harmonic function of the pair and the isoperimetric inequality; here any test function will do, with another constant.
-/

open Set MeasureTheory Complex Filter Topology
open scoped ENNReal

namespace MLC.Covering

/-- The integral of the derivative of a `C¹` function with compact support in a direction is `0`. -/
lemma integral_fderiv_eq_zero {g : ℂ → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (w : ℂ) : ∫ z, fderiv ℝ g z w = 0 := by
  have hd : Continuous fun z => fderiv ℝ g z w := (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcd : HasCompactSupport fun z => fderiv ℝ g z w := (hc.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L w) rfl
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume) (f := fun _ : ℂ => (1 : ℝ)) (f' := fun _ => 0) (g := g) (g' := fun z => fderiv ℝ g z w) (v := w)
    (B := ContinuousLinearMap.mul ℝ ℝ) (by simp) (by simpa using hd.integrable_of_hasCompactSupport hcd) (by simpa using hg.continuous.integrable_of_hasCompactSupport hc)
    (fun z _ => by simpa [HasLineDerivAt] using hasDerivAt_const (0 : ℝ) (1 : ℝ)) fun z _ => ((hg.differentiable one_ne_zero z).hasFDerivAt).hasLineDerivAt w
  simpa using h

variable {v : ℂ → ℝ}

/-- The derivative along a vertical line. -/
lemma hasDerivAt_vert {g : ℂ → ℝ} {z : ℂ} (hg : DifferentiableAt ℝ g z) : HasDerivAt (fun t : ℝ => g (z + t * I)) (fderiv ℝ g z I) 0 := by
  have h0 : HasDerivAt (fun t : ℝ => z + t * I) I 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add z
  have h1 : HasFDerivAt g (fderiv ℝ g z) (z + ((0 : ℝ) : ℂ) * I) := by simpa using hg.hasFDerivAt
  exact h1.comp_hasDerivAt (0 : ℝ) h0

/-- The derivative of `v² / (2 y)` in the vertical direction. -/
lemma fderiv_sq_div {z : ℂ} (hv : DifferentiableAt ℝ v z) (hz : z.im ≠ 0) (hg : DifferentiableAt ℝ (fun z : ℂ => v z ^ 2 / (2 * z.im)) z) :
    fderiv ℝ (fun z : ℂ => v z ^ 2 / (2 * z.im)) z I = v z * fderiv ℝ v z I / z.im - v z ^ 2 / z.im ^ 2 / 2 := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * (z + t * I).im) 2 0 := by
    have : (fun t : ℝ => 2 * (z + t * I).im) = fun t => 2 * (z.im + t) := by funext t; simp
    rw [this]; simpa using ((hasDerivAt_id (0 : ℝ)).const_add z.im).const_mul 2
  have h4 := ((hasDerivAt_vert hv).fun_pow 2).fun_div h2 (by simpa using hz)
  rw [(hasDerivAt_vert hg).unique h4]
  simp only [ofReal_zero, zero_mul, add_zero]
  push_cast
  field_simp

/-- Hardy's inequality at a point: the difference is the derivative of `v² / (2 y)`. -/
lemma hardy_point {z : ℂ} (hv : DifferentiableAt ℝ v z) (hz : 0 < z.im) (hg : DifferentiableAt ℝ (fun z : ℂ => v z ^ 2 / (2 * z.im)) z) :
    v z ^ 2 / z.im ^ 2 ≤ 4 * ‖fderiv ℝ v z‖ ^ 2 - 4 * fderiv ℝ (fun z : ℂ => v z ^ 2 / (2 * z.im)) z I := by
  rw [fderiv_sq_div hv hz.ne' hg]
  have h5 : |fderiv ℝ v z I| ≤ ‖fderiv ℝ v z‖ := by simpa using (fderiv ℝ v z).le_opNorm I
  have h6 : fderiv ℝ v z I ^ 2 ≤ ‖fderiv ℝ v z‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  have h7 : 0 ≤ (2 * fderiv ℝ v z I - v z / z.im) ^ 2 := sq_nonneg _
  have h8 : (2 * fderiv ℝ v z I - v z / z.im) ^ 2 = 4 * fderiv ℝ v z I ^ 2 - 4 * (v z * fderiv ℝ v z I / z.im) + v z ^ 2 / z.im ^ 2 := by field_simp; ring
  linarith

/-- A quotient of a function with compact support in the upper half plane by a function of `y` is `C¹`. -/
lemma contDiff_sq_div (hv : ContDiff ℝ 1 v) (hs : tsupport v ⊆ {z | 0 < z.im}) : ContDiff ℝ 1 fun z : ℂ => v z ^ 2 / (2 * z.im) := contDiff_iff_contDiffAt.2 fun z => by
  by_cases hz : z ∈ tsupport v
  · have h0 : 2 * z.im ≠ 0 := mul_ne_zero two_ne_zero (ne_of_gt (hs hz))
    exact (hv.contDiffAt.pow 2).div (contDiffAt_const.mul Complex.imCLM.contDiff.contDiffAt) h0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw
    show v w ^ 2 / (2 * w.im) = 0
    rw [hw]; simp

lemma hasCompactSupport_sq_div (hc : HasCompactSupport v) (h : ℂ → ℝ) : HasCompactSupport fun z => v z ^ 2 / h z :=
  hc.mono fun z hz h0 => hz (by show v z ^ 2 / h z = 0; rw [h0]; simp)

lemma integrable_energy (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) : Integrable fun z => ‖fderiv ℝ v z‖ ^ 2 := by
  have h1 : HasCompactSupport fun z => ‖fderiv ℝ v z‖ ^ 2 := (hc.fderiv ℝ).mono fun z hz h => hz (by show ‖fderiv ℝ v z‖ ^ 2 = 0; rw [h, norm_zero, sq, mul_zero])
  have h2 : Continuous fun z => ‖fderiv ℝ v z‖ ^ 2 := (hv.continuous_fderiv one_ne_zero).norm.pow 2
  exact h2.integrable_of_hasCompactSupport h1

/-- **Hardy's inequality in the upper half plane.** -/
theorem hardy (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ {z | 0 < z.im}) : ∫ z, v z ^ 2 / z.im ^ 2 ≤ 4 * ∫ z, ‖fderiv ℝ v z‖ ^ 2 := by
  have hgd := contDiff_sq_div hv hs
  have hgc := hasCompactSupport_sq_div hc fun z => 2 * z.im
  generalize hg : (fun z : ℂ => v z ^ 2 / (2 * z.im)) = g at hgd hgc
  have key : ∀ z, v z ^ 2 / z.im ^ 2 ≤ 4 * ‖fderiv ℝ v z‖ ^ 2 - 4 * fderiv ℝ g z I := fun z => by
    by_cases hz : z ∈ tsupport v
    · rw [← hg] at hgd ⊢
      exact hardy_point (hv.differentiable one_ne_zero z) (hs hz) (hgd.differentiable one_ne_zero z)
    · have h1 := notMem_tsupport_iff_eventuallyEq.1 hz
      have h2 : g =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [h1] with w hw
        rw [← hg]; show v w ^ 2 / (2 * w.im) = 0; rw [hw]; simp
      have h3 : fderiv ℝ g z = 0 := by rw [h2.fderiv_eq]; simp
      have h4 : v z = 0 := h1.eq_of_nhds
      rw [h3, h4]; simp
  have i1 := integrable_energy hv hc
  have i2 : Integrable fun z => fderiv ℝ g z I := by
    have h1 : HasCompactSupport fun z => fderiv ℝ g z I := (hgc.fderiv ℝ).mono fun z hz h => hz (by show fderiv ℝ g z I = 0; rw [h]; rfl)
    have h2 : Continuous fun z => fderiv ℝ g z I := (hgd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact h2.integrable_of_hasCompactSupport h1
  have h5 : ∫ z, v z ^ 2 / z.im ^ 2 ≤ ∫ z, (4 * ‖fderiv ℝ v z‖ ^ 2 - 4 * fderiv ℝ g z I) :=
    integral_mono_of_nonneg (Eventually.of_forall fun z => by positivity) ((i1.const_mul 4).sub (i2.const_mul 4)) (Eventually.of_forall key)
  rw [integral_sub (i1.const_mul 4) (i2.const_mul 4), integral_const_mul, integral_const_mul, integral_fderiv_eq_zero hgd hgc] at h5
  linarith

/-- **The hyperbolic area of a superlevel set** is at most `(4 / t²) ∫ |∇v|²`. -/
theorem area_le_energy (hv : ContDiff ℝ 1 v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ {z | 0 < z.im}) {t : ℝ} (ht : 0 < t) :
    ∫⁻ z in {z | t ≤ v z}, ENNReal.ofReal (1 / z.im ^ 2) ≤ ENNReal.ofReal (4 / t ^ 2 * ∫ z, ‖fderiv ℝ v z‖ ^ 2) := by
  have hm : MeasurableSet {z | t ≤ v z} := measurableSet_le measurable_const hv.continuous.measurable
  have hint : Integrable fun z : ℂ => v z ^ 2 / z.im ^ 2 := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_) (hc.mono fun z hz h => hz (by simp [h]))
    by_cases hz : z ∈ tsupport v
    · exact (hv.continuous.continuousAt.pow 2).div (Complex.continuous_im.continuousAt.pow 2) (pow_ne_zero 2 (hs hz).ne')
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with w hw; simp [hw]
  calc ∫⁻ z in {z | t ≤ v z}, ENNReal.ofReal (1 / z.im ^ 2) ≤ ∫⁻ z in {z | t ≤ v z}, ENNReal.ofReal (1 / t ^ 2 * (v z ^ 2 / z.im ^ 2)) := by
        refine setLIntegral_mono' hm fun z hz => ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ v z ^ 2 / t ^ 2 := by rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ ht.le hz 2
        calc 1 / z.im ^ 2 = 1 * (1 / z.im ^ 2) := (one_mul _).symm
          _ ≤ v z ^ 2 / t ^ 2 * (1 / z.im ^ 2) := by gcongr
          _ = _ := by ring
    _ ≤ ∫⁻ z, ENNReal.ofReal (1 / t ^ 2 * (v z ^ 2 / z.im ^ 2)) := setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (1 / t ^ 2 * ∫ z, v z ^ 2 / z.im ^ 2) := by
        rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hint.const_mul _) (Eventually.of_forall fun z => by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hardy hv hc hs) (by positivity)).trans (le_of_eq ?_)); ring

end MLC.Covering
