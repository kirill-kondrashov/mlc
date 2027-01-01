import Mathlib

/-!
# Values of a function on concentric circles

For the second step to the Covering Lemma of Kahn and Lyubich (`docs/plans/covering_lemma.md`). This file imports only Mathlib.

* `volume_values_circle_le`: the values in a measurable set `V` that a `C¹` function `u` takes on a circle have a measure of at most `∫ |∇u|` over the part of the circle where `u ∈ V`.
* **`volume_values_le`**: if a set `T ⊆ V` is taken on every circle of radius `r ∈ (r₁, r₂)` about `x`, then `(r₂ - r₁) |T| ≤ ∫ |∇u|` over the part of the disc of radius `r₂` where `u ∈ V`.

This has the role of the co-area formula in the paper of K. Drach (arXiv:2611.17326).
-/

open Set MeasureTheory Complex Metric Filter Topology
open scoped ENNReal Real

namespace MLC.Covering

variable {u : ℂ → ℝ}

/-- The values on one circle. -/
lemma volume_values_circle_le (hu : ContDiff ℝ 1 u) {V : Set ℝ} (hV : MeasurableSet V) (x : ℂ) {r : ℝ} (hr : 0 < r) :
    volume (V ∩ u '' sphere x r) ≤ ∫⁻ θ in Ioo (-π) π ∩ {θ | u (x + Complex.polarCoord.symm (r, θ)) ∈ V}, ENNReal.ofReal (r * ‖fderiv ℝ u (x + Complex.polarCoord.symm (r, θ))‖) := by
  let γ : ℝ → ℂ := fun θ => x + r * exp (θ * I)
  have hγ : ∀ θ, x + Complex.polarCoord.symm (r, θ) = γ θ := fun θ => by simp [γ, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  have hγd : ∀ θ : ℝ, HasDerivAt γ (r * (exp (θ * I) * I)) θ := fun θ => by
    have h : HasDerivAt (fun θ : ℝ => (r : ℂ) * exp (θ * I)) (r * (exp (θ * I) * I)) θ := by simpa using (((hasDerivAt_id θ).ofReal_comp.mul_const I).cexp).const_mul (r : ℂ)
    exact h.const_add x
  have hγc : Continuous γ := by fun_prop
  have hd : ∀ θ, HasDerivAt (fun θ => u (γ θ)) (fderiv ℝ u (γ θ) (r * (exp (θ * I) * I))) θ := fun θ =>
    ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ (hγd θ)
  have hbd : ∀ θ, |fderiv ℝ u (γ θ) (r * (exp (θ * I) * I))| ≤ r * ‖fderiv ℝ u (γ θ)‖ := fun θ => by
    refine ((fderiv ℝ u (γ θ)).le_opNorm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Real.norm_of_nonneg hr.le]; ring
  simp only [hγ]
  set s := Ioo (-π) π ∩ {θ | u (γ θ) ∈ V} with hs
  have hsm : MeasurableSet s := measurableSet_Ioo.inter ((hu.continuous.comp hγc).measurable hV)
  -- the angle `π` is one value
  have hsub : V ∩ u '' sphere x r ⊆ (fun θ => u (γ θ)) '' s ∪ {u (γ π)} := by
    rintro _ ⟨hv, z, hz, rfl⟩
    have hz' : ‖z - x‖ = r := by rw [← dist_eq_norm]; exact hz
    have e : γ (z - x).arg = z := by simp only [γ]; rw [← hz', Complex.norm_mul_exp_arg_mul_I]; ring
    rcases (Complex.arg_le_pi (z - x)).eq_or_lt with h | h
    · right; rw [← h, e]; rfl
    · left; exact ⟨(z - x).arg, ⟨⟨Complex.neg_pi_lt_arg _, h⟩, by show u (γ _) ∈ V; rw [e]; exact hv⟩, by show u (γ _) = _; rw [e]⟩
  calc volume (V ∩ u '' sphere x r) ≤ volume ((fun θ => u (γ θ)) '' s ∪ {u (γ π)}) := measure_mono hsub
    _ ≤ volume ((fun θ => u (γ θ)) '' s) + volume {u (γ π)} := measure_union_le _ _
    _ = volume ((fun θ => u (γ θ)) '' s) := by simp
    _ ≤ ∫⁻ θ in s, ENNReal.ofReal |(ContinuousLinearMap.toSpanSingleton ℝ (fderiv ℝ u (γ θ) (r * (exp (θ * I) * I)))).det| :=
        addHaar_image_le_lintegral_abs_det_fderiv _ hsm fun θ _ => (hd θ).hasFDerivAt.hasFDerivWithinAt
    _ ≤ ∫⁻ θ in s, ENNReal.ofReal (r * ‖fderiv ℝ u (γ θ)‖) := lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (by simpa using hbd θ)

/-- **The values on all circles.** -/
theorem volume_values_le (hu : ContDiff ℝ 1 u) {V : Set ℝ} (hV : MeasurableSet V) (x : ℂ) {r₁ r₂ : ℝ} (hr : 0 ≤ r₁) {T : Set ℝ} (hTV : T ⊆ V) (hT : ∀ r ∈ Ioo r₁ r₂, T ⊆ u '' sphere x r) :
    ENNReal.ofReal (r₂ - r₁) * volume T ≤ ∫⁻ z in ball x r₂ ∩ {z | u z ∈ V}, ENNReal.ofReal ‖fderiv ℝ u z‖ := by
  set A := ball x r₂ ∩ {z | u z ∈ V} with hA
  have hAm : MeasurableSet A := measurableSet_ball.inter (hu.continuous.measurable hV)
  have hf : Measurable fun z => A.indicator (fun z => ENNReal.ofReal ‖fderiv ℝ u z‖) z := ((hu.continuous_fderiv one_ne_zero).norm.measurable.ennreal_ofReal).indicator hAm
  rw [← lintegral_indicator hAm, ← lintegral_add_left_eq_self _ x, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hsym : Measurable fun p : ℝ × ℝ => x + Complex.polarCoord.symm p := by
    have : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by simp only [Complex.polarCoord_symm_apply]; fun_prop
    exact (continuous_const.add this).measurable
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 • A.indicator (fun z => ENNReal.ofReal ‖fderiv ℝ u z‖) (x + Complex.polarCoord.symm p) := measurable_fst.ennreal_ofReal.smul (hf.comp hsym)
  rw [lintegral_prod _ hF.aemeasurable]
  have hsubr : Ioo r₁ r₂ ⊆ Ioi (0 : ℝ) := fun r h => lt_of_le_of_lt hr h.1
  calc ENNReal.ofReal (r₂ - r₁) * volume T = ∫⁻ _r in Ioo r₁ r₂, volume T := by rw [setLIntegral_const, Real.volume_Ioo, mul_comm]
    _ ≤ ∫⁻ r in Ioo r₁ r₂, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal r • A.indicator (fun z => ENNReal.ofReal ‖fderiv ℝ u z‖) (x + Complex.polarCoord.symm (r, θ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hrr => ?_
        have h0 : 0 < r := hsubr hrr
        refine (measure_mono (subset_inter hTV (hT r hrr))).trans ((volume_values_circle_le hu hV x h0).trans ?_)
        have hm : MeasurableSet {θ : ℝ | u (x + Complex.polarCoord.symm (r, θ)) ∈ V} := (hu.continuous.measurable.comp (hsym.comp measurable_prodMk_left)) hV
        rw [inter_comm, ← Measure.restrict_restrict hm, ← lintegral_indicator hm]
        refine lintegral_mono fun θ => ?_
        by_cases hθ : u (x + Complex.polarCoord.symm (r, θ)) ∈ V
        · have h1 : x + Complex.polarCoord.symm (r, θ) ∈ A := ⟨by rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_polarCoord_symm, abs_of_pos h0]; exact hrr.2, hθ⟩
          rw [indicator_of_mem (show θ ∈ {θ : ℝ | u (x + Complex.polarCoord.symm (r, θ)) ∈ V} from hθ), indicator_of_mem h1, smul_eq_mul, ← ENNReal.ofReal_mul h0.le]
        · rw [indicator_of_notMem (show θ ∉ {θ : ℝ | u (x + Complex.polarCoord.symm (r, θ)) ∈ V} from hθ)]; exact zero_le
    _ ≤ _ := lintegral_mono_set hsubr

end MLC.Covering
