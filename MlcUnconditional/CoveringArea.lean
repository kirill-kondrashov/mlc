import MlcUnconditional.CoveringGain
import Mlc.Foundations.FFormArea

/-!
# Hyperbolic area and maps of finite degree

* **`area_le_of_multiplicity`**: let `f z = a z + b - ∑ c_j / (z - ξ_j)` be not constant, with `n` poles, and let `f` take every value at most `d` times on an open subset `U` of the upper half plane. Then for every measurable `E ⊆ U` with `f(E) ⊆ F`

  `area(E) ≤ d · area(F) + 2 π (n + 1)²`

  for the hyperbolic area `dx dy / y²`. This is step 3 of `docs/plans/covering_lemma.md`, in the place of Lemma 5 of K. Drach (arXiv:2611.17326). The local degree `d` is the factor, and the number of the poles is only in the additive constant: this is the point of the Covering Lemma.

The area formula with multiplicity is the one of `Mlc/Foundations/FFormArea.lean`. Nothing of the external project is imported.
-/

open Set MeasureTheory Complex
open scoped ENNReal Real

namespace MLC.Covering

variable {ι : Type*} [Fintype ι] {a b : ℝ} {c ξ : ι → ℝ}

lemma differentiableOn_ratMap (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) : DifferentiableOn ℂ (ratMap a b c ξ) {z | 0 < z.im} := fun _ hz =>
  (hasDerivAt_ratMap ha hc hz).differentiableAt.differentiableWithinAt

/-- **Hyperbolic area under a map of finite degree.** -/
theorem area_le_of_multiplicity (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) (hne : 0 < a + ∑ j, c j) {U E F : Set ℂ} (hU : IsOpen U) (hUh : U ⊆ {z | 0 < z.im}) {d : ℕ}
    (hd : ∀ w : ℂ, {z : ℂ | z ∈ U ∧ ratMap a b c ξ z = w}.encard ≤ d) (hE : MeasurableSet E) (hEU : E ⊆ U) (hF : MeasurableSet F) (hEF : MapsTo (ratMap a b c ξ) E F) :
    ∫⁻ z in E, ENNReal.ofReal (1 / z.im ^ 2) ≤ d * (∫⁻ w in F, ENNReal.ofReal (1 / w.im ^ 2)) + (Fintype.card ι + 1) ^ 2 * ENNReal.ofReal (2 * π) := by
  refine (area_gain (b := b) (c := c) (ξ := ξ) ha hc hne hE (hEU.trans hUh)).trans (add_le_add ?_ le_rfl)
  set f := ratMap a b c ξ
  have hf : DifferentiableOn ℂ f U := (differentiableOn_ratMap ha hc).mono hUh
  have h := MLC.Foundations.Form.areaMultiplicity_of_fibre_bound hU hf hd
  set J : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖deriv f z‖ ^ 2 with hJ
  have hJm : Measurable J := (measurable_deriv f).norm.ennreal_ofReal.pow_const 2
  let G : ℂ → ℝ≥0∞ := F.indicator fun w => ENNReal.ofReal (1 / w.im ^ 2)
  have hG : Measurable G := ((measurable_const.div (Complex.measurable_im.pow_const 2)).ennreal_ofReal).indicator hF
  have hae : AEMeasurable f (volume.restrict U) := hf.continuousOn.aemeasurable hU.measurableSet
  have hae' : AEMeasurable f ((volume.restrict U).withDensity J) := hae.mono_ac (withDensity_absolutelyContinuous _ _)
  calc ∫⁻ z in E, ENNReal.ofReal (‖deriv f z‖ ^ 2 / (f z).im ^ 2) = ∫⁻ z in E, J z * G (f z) := by
        refine setLIntegral_congr_fun hE fun z hz => ?_
        show _ = J z * F.indicator _ (f z)
        rw [indicator_of_mem (hEF hz)]
        show _ = ENNReal.ofReal ‖deriv f z‖ ^ 2 * ENNReal.ofReal (1 / (f z).im ^ 2)
        rw [← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity), mul_one_div]
    _ ≤ ∫⁻ z in U, J z * G (f z) := lintegral_mono_set hEU
    _ = ∫⁻ z, G (f z) ∂((volume.restrict U).withDensity J) := by
        exact (lintegral_withDensity_eq_lintegral_mul₀ hJm.aemeasurable (hG.comp_aemeasurable hae)).symm
    _ = ∫⁻ w, G w ∂(((volume.restrict U).withDensity J).map f) := (lintegral_map' hG.aemeasurable hae').symm
    _ ≤ ∫⁻ w, G w ∂((d : ℝ≥0∞) • volume) := lintegral_mono' h le_rfl
    _ = d * ∫⁻ w in F, ENNReal.ofReal (1 / w.im ^ 2) := by rw [lintegral_smul_measure, lintegral_indicator hF, smul_eq_mul]

end MLC.Covering
