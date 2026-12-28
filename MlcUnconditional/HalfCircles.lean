import MlcUnconditional.GeodesicCores

/-!
# The width of the half circles of a core

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* **`le_width_halfCircles`**: the half circles around a real point `u` with radii in `(r, R]` have width at least `log (R / r) / π`.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real ComplexConjugate

namespace MLC.Waves

open MLC.Research MLC.Foundations

noncomputable section

/-- The upper half of the circle around `u` with radius `s`. -/
def halfCircle (u s : ℝ) : Set ℂ := sphere (u : ℂ) s ∩ {z | 0 < z.im}

lemma pol_im {s θ : ℝ} : (pol (s, θ)).im = s * Real.sin θ := by
  simp only [pol, Complex.im_ofReal_mul]; simp [-Complex.ofReal_sin, -Complex.ofReal_cos]

lemma halfCircle_eq {s : ℝ} (hs : 0 < s) : halfCircle 0 s = (fun θ : ℝ => pol (s, θ)) '' Ioo 0 π := by
  ext w; constructor
  · rintro ⟨hw, hw'⟩
    rw [Complex.ofReal_zero, mem_sphere_zero_iff_norm] at hw
    have e : pol (s, Complex.arg w) = w := by
      simp only [pol]; rw [← hw]; exact_mod_cast Complex.norm_mul_cos_add_sin_mul_I w
    refine ⟨Complex.arg w, ⟨?_, ?_⟩, e⟩
    · refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (le_of_lt hw')) fun h => ?_
      have := (Complex.arg_eq_zero_iff.1 h.symm).2
      exact (ne_of_gt hw') this
    · refine lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_
      have := (Complex.arg_eq_pi_iff.1 h).2
      exact (ne_of_gt hw') this
  · rintro ⟨θ, hθ, rfl⟩
    refine ⟨by rw [Complex.ofReal_zero, mem_sphere_zero_iff_norm]; exact norm_pol hs.le θ, ?_⟩
    change 0 < (pol (s, θ)).im
    rw [pol_im]; exact mul_pos hs (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

lemma isArc_halfCircle {s : ℝ} (hs : 0 < s) : IsArc (halfCircle 0 s) := by
  rw [halfCircle_eq hs]; exact isArc_circle hs 0 π

/-- The area of a metric that is reflected in the real line. -/
lemma rhoArea_reflect {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) : rhoArea volume (fun z => if 0 < z.im then ρ z else ρ (conj z)) ≤ 2 * rhoArea volume ρ := by
  have h1 : rhoArea volume (fun z => ρ (conj z)) = rhoArea volume ρ := by
    have := (Complex.conjLIE.measurePreserving).lintegral_comp (hρ.pow_const 2)
    simpa [rhoArea] using this
  calc rhoArea volume (fun z => if 0 < z.im then ρ z else ρ (conj z)) ≤ ∫⁻ z, (ρ z ^ 2 + ρ (conj z) ^ 2) := lintegral_mono fun z => by
        dsimp only
        split_ifs
        · exact le_self_add
        · exact le_add_self
    _ = rhoArea volume ρ + rhoArea volume (fun z => ρ (conj z)) := lintegral_add_left (hρ.pow_const 2) _
    _ = _ := by rw [h1, two_mul]

/-- **The width of half circles**, around `0`. -/
theorem le_width_halfCircles_zero {r R : ℝ} (hr : 0 < r) (hrR : r < R) : ENNReal.ofReal (Real.log (R / r) / π) ≤ width (halfCircle 0 '' Ioc r R) := by
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  by_cases hw : width (halfCircle 0 '' Ioc r R) = ⊤
  · rw [hw]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ρ, hρ, hρ1, hρ2⟩ := exists_metric hw (ENNReal.coe_ne_zero.2 hε.ne')
  refine le_trans ?_ hρ2
  set σ : ℂ → ℝ≥0∞ := fun z => if 0 < z.im then ρ z else ρ (conj z) with hσ
  have hU : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const Complex.measurable_im
  have hσm : Measurable σ := Measurable.ite hU hρ (hρ.comp Complex.continuous_conj.measurable)
  -- every circle has length at least `2`
  have hmin : 2 ≤ minLength σ (circleFamily r R) := le_minLength fun μ hμ => by
    obtain ⟨s, hs, rfl⟩ := hμ
    have hs0 : 0 < s := hr.trans hs.1
    set T := halfCircle 0 s with hT
    set T' := (conj : ℂ → ℂ) '' T with hT'
    have hTa := isArc_halfCircle hs0
    have hTs : T ⊆ sphere (0 : ℂ) s := fun z hz => by have := hz.1; rwa [Complex.ofReal_zero] at this
    have hT's : T' ⊆ sphere (0 : ℂ) s := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_sphere_zero_iff_norm, Complex.norm_conj]; exact mem_sphere_zero_iff_norm.1 (hTs hz)
    have hiso : Isometry (conj : ℂ → ℂ) := Complex.isometry_conj
    have hemb : MeasurableEmbedding (conj : ℂ → ℂ) := Complex.conjLIE.toHomeomorph.measurableEmbedding
    have hT'm : MeasurableSet T' := hemb.measurableSet_image.2 hTa.measurable
    have hdis : Disjoint T T' := disjoint_left.2 fun z hz hz' => by
      obtain ⟨w, hw, rfl⟩ := hz'
      have h1 : 0 < (conj w).im := hz.2
      have h2 : 0 < w.im := hw.2
      rw [Complex.conj_im] at h1; linarith
    have hle : (μH[1] : Measure ℂ).restrict (T ∪ T') ≤ circleCurve s := by
      refine le_trans ?_ (Foundations.Qc.curveMeasure_circleLoop'_le hs0)
      rw [Foundations.Qc.curveMeasure, Foundations.Qc.trace_circleLoop' hs0]
      exact Measure.restrict_mono (union_subset hTs hT's) le_rfl
    refine le_trans ?_ (lintegral_mono' hle le_rfl)
    rw [lintegral_union hT'm hdis]
    have e1 : ∫⁻ z in T, σ z ∂μH[1] = ∫⁻ z in T, ρ z ∂μH[1] := setLIntegral_congr_fun hTa.measurable fun z hz => by
      exact ite_eq_left (show 0 < z.im from hz.2)
    have e2 : ∫⁻ z in T', σ z ∂μH[1] = ∫⁻ z in T, ρ z ∂μH[1] := by
      have h1 : MeasurePreserving (conj : ℂ → ℂ) (μH[1] : Measure ℂ) μH[1] := Complex.conjLIE.toIsometryEquiv.measurePreserving_hausdorffMeasure 1
      rw [hT', ← h1.setLIntegral_comp_emb hemb]
      refine setLIntegral_congr_fun hTa.measurable fun z hz => ?_
      have h2 : ¬ 0 < (conj z).im := by have : 0 < z.im := hz.2; rw [Complex.conj_im]; linarith
      simp only [hσ]; rw [ite_eq_right h2, Complex.conj_conj]
    have h1 := hρ1 T ⟨s, hs, rfl⟩ hTa
    rw [e1, e2, ← one_add_one_eq_two]
    exact add_le_add h1 h1
  have h3 := ratio_circleFamily_le hr hrR hσm
  have h4 : 2 ^ 2 / (2 * rhoArea volume ρ) ≤ ENNReal.ofReal (2 * π / Real.log (R / r)) := by
    refine le_trans ?_ h3
    gcongr
    exact rhoArea_reflect hρ
  set A := rhoArea volume ρ with hA
  rcases eq_or_ne A ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hc : ENNReal.ofReal (2 * π / Real.log (R / r)) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hA0 : A ≠ 0 := fun h => by
    rw [h, mul_zero, ENNReal.div_zero (by norm_num)] at h4
    exact hc (top_le_iff.1 h4)
  rw [ENNReal.div_le_iff (mul_ne_zero two_ne_zero hA0) (ENNReal.mul_ne_top ENNReal.ofNat_ne_top htop)] at h4
  -- multiply by `log / (4 π)`
  have h5 := mul_le_mul_right h4 (ENNReal.ofReal (Real.log (R / r) / (4 * π)))
  have e1 : ENNReal.ofReal (Real.log (R / r) / (4 * π)) * 2 ^ 2 = ENNReal.ofReal (Real.log (R / r) / π) := by
    rw [show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have e2 : ENNReal.ofReal (Real.log (R / r) / (4 * π)) * (ENNReal.ofReal (2 * π / Real.log (R / r)) * (2 * A)) = A := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    rw [show Real.log (R / r) / (4 * π) * (2 * π / Real.log (R / r)) * 2 = 1 by field_simp; norm_num]
    simp
  rwa [e1, e2] at h5

/-- **The width of half circles**, around a real point. -/
theorem le_width_halfCircles (u : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) : ENNReal.ofReal (Real.log (R / r) / π) ≤ width (halfCircle u '' Ioc r R) := by
  refine (le_width_halfCircles_zero hr hrR).trans (le_of_eq ?_)
  rw [← width_eq_of_conformal isOpen_univ (f := fun z => z + u) (by fun_prop) (add_left_injective (u : ℂ)).injOn fun T _ => subset_univ T, image_image]
  congr 1
  refine image_congr fun s _ => ?_
  ext z; constructor
  · rintro ⟨w, ⟨hw, hw'⟩, rfl⟩
    refine ⟨?_, by simpa using hw'⟩
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_right]
    simpa using hw
  · rintro ⟨hz, hz'⟩
    refine ⟨z - u, ⟨?_, by simpa using hz'⟩, sub_add_cancel z _⟩
    rw [mem_sphere, dist_eq_norm] at hz ⊢
    simpa using hz

end

end MLC.Waves
