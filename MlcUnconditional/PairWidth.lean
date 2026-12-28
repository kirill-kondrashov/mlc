import MlcUnconditional.HalfCircles
import MlcUnconditional.WaveStrip

/-!
# The width of all arcs between two intervals from above

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* **`width_pair_le_zero`**: let `0 < r ≤ R`. The arcs in the upper half plane that come to a point of the line on the left of `0`, and to one on the right, both at a distance at least `r` from `0` and one of them at a distance at most `R`, have width at most `log (4 R / r) / π + 8 π`.

For two intervals take `0` at the midpoint of the gap `g`; with `m` the shorter length, `r = g / 2` and `R = g / 2 + m`. Together with `le_width_halfCircles` this gives the width between two intervals up to an additive constant.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real ComplexConjugate

namespace MLC.Waves

open MLC.Research MLC.Foundations

noncomputable section

/-- The metric `1 / |z|` on the upper half of a ring has half the area. -/
lemma area_half_ring {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) : ∫⁻ z in {z : ℂ | 0 < z.im}, annulusMetric r R z ^ 2 ≤ ENNReal.ofReal (π * Real.log (R / r)) := by
  set F : ℂ → ℝ≥0∞ := fun z => annulusMetric r R z ^ 2 with hF
  have hU : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const Complex.measurable_im
  have hemb : MeasurableEmbedding (conj : ℂ → ℂ) := Complex.conjLIE.toHomeomorph.measurableEmbedding
  have h1 : ∫⁻ z in (conj : ℂ → ℂ) '' {z : ℂ | 0 < z.im}, F z = ∫⁻ z in {z : ℂ | 0 < z.im}, F z := by
    have hmp : MeasurePreserving (conj : ℂ → ℂ) volume volume := Complex.conjLIE.measurePreserving
    rw [← hmp.setLIntegral_comp_emb hemb]
    refine setLIntegral_congr_fun hU fun z _ => ?_
    simp [hF, annulusMetric]
  have hdis : Disjoint {z : ℂ | 0 < z.im} ((conj : ℂ → ℂ) '' {z : ℂ | 0 < z.im}) := disjoint_left.2 fun z hz hz' => by
    obtain ⟨w, hw, rfl⟩ := hz'
    have h2 : 0 < (conj w).im := hz
    have h3 : 0 < w.im := hw
    rw [Complex.conj_im] at h2; linarith
  have h2 : 2 * ∫⁻ z in {z : ℂ | 0 < z.im}, F z ≤ ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (R / r)) := by
    rw [← rhoArea_annulusMetric hr hrR, two_mul]
    calc _ = (∫⁻ z in {z : ℂ | 0 < z.im}, F z) + ∫⁻ z in (conj : ℂ → ℂ) '' {z : ℂ | 0 < z.im}, F z := by rw [h1]
      _ = ∫⁻ z in {z : ℂ | 0 < z.im} ∪ (conj : ℂ → ℂ) '' {z : ℂ | 0 < z.im}, F z := (lintegral_union (hemb.measurableSet_image.2 hU) hdis).symm
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hlog : 0 ≤ Real.log (R / r) := Real.log_nonneg ((one_le_div hr).2 hrR)
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc, ← ENNReal.ofReal_mul Real.pi_pos.le] at h2
  exact (ENNReal.mul_le_mul_iff_right (by simp) ENNReal.ofReal_ne_top).1 h2

/-- An arc in the half plane that joins the negative to the positive half line has length at least `π` for `1 / |z|`. -/
lemma pi_le_length {T : Set ℂ} (hT : IsArc T) (hTU : T ⊆ upper) {x y : ℝ} (hx : (x : ℂ) ∈ closure T) (hy : (y : ℂ) ∈ closure T) (hx0 : x < 0) (hy0 : 0 < y) : ENNReal.ofReal π ≤ ∫⁻ z in T, ENNReal.ofReal ‖z‖⁻¹ ∂μH[1] := by
  have hslit : upper ⊆ Complex.slitPlane := fun z hz => .inr (ne_of_gt hz)
  have hd : DifferentiableOn ℂ Complex.log upper := fun z hz => (Complex.differentiableAt_log (hslit hz)).differentiableWithinAt
  have h1 := lintegral_image_le_of_holomorphic isOpen_upper hd hT.measurable hTU hT.sigmaFinite (ρ := fun _ => 1) measurable_const
  have h2 : ∫⁻ z in T, ENNReal.ofReal ‖deriv Complex.log z‖ * 1 ∂μH[1] = ∫⁻ z in T, ENNReal.ofReal ‖z‖⁻¹ ∂μH[1] := setLIntegral_congr_fun hT.measurable fun z hz => by
    simp only [mul_one]; rw [(Complex.hasDerivAt_log (hslit (hTU hz))).deriv, norm_inv]
  rw [h2, setLIntegral_const, one_mul] at h1
  refine le_trans ?_ h1
  have hc : IsPreconnected (Complex.log '' T) := hT.connected.image _ (hd.continuousOn.mono hTU)
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := hε
  -- points of the arc with arguments near `π` and near `0`
  have hax : ∃ a ∈ T, π - ε / 2 < Complex.arg a := by
    have h3 : ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im} x := Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using hx0) (by simp)
    have h4 : Complex.arg (x : ℂ) = π := Complex.arg_ofReal_of_neg hx0
    have h5 := h3.eventually (lt_mem_nhds (show π - ε / 2 < Complex.arg (x : ℂ) by rw [h4]; linarith))
    have h6 : ∀ᶠ z in 𝓝[T] (x : ℂ), π - ε / 2 < Complex.arg z := h5.filter_mono (nhdsWithin_mono _ fun z hz => show (0 : ℝ) ≤ z.im from le_of_lt (hTU hz))
    have : (𝓝[T] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    obtain ⟨a, ha, haT⟩ := (h6.and self_mem_nhdsWithin).exists
    exact ⟨a, haT, ha⟩
  have hay : ∃ a ∈ T, Complex.arg a < ε / 2 := by
    have h3 : ContinuousAt Complex.arg y := Complex.continuousAt_arg (Complex.ofReal_mem_slitPlane.2 hy0)
    have h4 : Complex.arg (y : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hy0.le
    have h5 := h3.eventually (gt_mem_nhds (show Complex.arg (y : ℂ) < ε / 2 by rw [h4]; linarith))
    obtain ⟨a, haT, ha⟩ := mem_closure_iff_frequently.1 hy |>.and_eventually h5 |>.exists
    exact ⟨a, haT, ha⟩
  obtain ⟨a, haT, ha⟩ := hax
  obtain ⟨b, hbT, hb⟩ := hay
  have h7 := Qc.dist_le_hausdorffMeasure_of_preconnected hc (mem_image_of_mem _ haT) (mem_image_of_mem _ hbT)
  have h8 : π - ε ≤ dist (Complex.log a) (Complex.log b) := by
    have h9 : |(Complex.log a - Complex.log b).im| ≤ ‖Complex.log a - Complex.log b‖ := Complex.abs_im_le_norm _
    rw [Complex.sub_im, Complex.log_im, Complex.log_im] at h9
    rw [dist_eq_norm]
    linarith [le_abs_self (Complex.arg a - Complex.arg b)]
  calc ENNReal.ofReal π ≤ ENNReal.ofReal (π - ε) + ENNReal.ofReal ε := by
        conv_lhs => rw [← sub_add_cancel π (ε : ℝ)]
        exact ENNReal.ofReal_add_le
    _ ≤ _ := by
        gcongr
        · exact (ENNReal.ofReal_le_ofReal h8).trans h7
        · simp

/-- **The width of all arcs between two intervals from above.** -/
theorem width_pair_le_zero {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    width {T | T ⊆ upper ∧ ∃ x y : ℝ, (x : ℂ) ∈ closure T ∧ (y : ℂ) ∈ closure T ∧ x ≤ -r ∧ r ≤ y ∧ (-R ≤ x ∨ y ≤ R)} ≤ ENNReal.ofReal (Real.log (4 * R / r) / π + 8 * π) := by
  have hR : 0 < R := hr.trans_le hrR
  set 𝒜 : Set (Set ℂ) := {T | T ⊆ upper ∧ (∃ x y : ℝ, (x : ℂ) ∈ closure T ∧ (y : ℂ) ∈ closure T ∧ x < 0 ∧ 0 < y) ∧ ∀ z ∈ T, r / 2 < ‖z‖ ∧ ‖z‖ ≤ 2 * R}
  set ℬ : Set (Set ℂ) := {T | ∃ x ∈ closure T, ∃ y ∈ closure T, y ∈ closedBall (0 : ℂ) (r / 2) ∧ r / 2 ≤ dist x y}
  set 𝒞 : Set (Set ℂ) := {T | ∃ x ∈ closure T, ∃ y ∈ closure T, y ∈ closedBall (0 : ℂ) R ∧ R ≤ dist x y}
  have hsub : {T | T ⊆ upper ∧ ∃ x y : ℝ, (x : ℂ) ∈ closure T ∧ (y : ℂ) ∈ closure T ∧ x ≤ -r ∧ r ≤ y ∧ (-R ≤ x ∨ y ≤ R)} ⊆ 𝒜 ∪ (ℬ ∪ 𝒞) := by
    rintro T ⟨hT, x, y, hx, hy, hxr, hry, hor⟩
    by_cases h1 : ∃ z ∈ T, ‖z‖ ≤ r / 2
    · obtain ⟨z, hz, hz'⟩ := h1
      refine .inr (.inl ⟨y, hy, z, subset_closure hz, mem_closedBall_zero_iff.2 hz', ?_⟩)
      have h2 : ‖(y : ℂ)‖ = y := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      have h3 := norm_sub_norm_le (y : ℂ) z
      rw [dist_eq_norm]; linarith
    by_cases h2 : ∃ z ∈ T, 2 * R < ‖z‖
    · obtain ⟨z, hz, hz'⟩ := h2
      obtain ⟨p, hp, hpR⟩ : ∃ p : ℂ, p ∈ closure T ∧ ‖p‖ ≤ R := by
        rcases hor with h | h
        · exact ⟨x, hx, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith⟩
        · exact ⟨y, hy, by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact h⟩
      refine .inr (.inr ⟨z, subset_closure hz, p, hp, mem_closedBall_zero_iff.2 hpR, ?_⟩)
      have h3 := norm_sub_norm_le z p
      rw [dist_eq_norm]; linarith
    push Not at h1 h2
    exact .inl ⟨hT, ⟨x, y, hx, hy, by linarith, by linarith⟩, fun z hz => ⟨h1 z hz, h2 z hz⟩⟩
  have hB : width ℬ ≤ ENNReal.ofReal (4 * π) := by
    refine (width_local_le (half_pos hr) fun T hT _ => hT).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp; ring
  have hC : width 𝒞 ≤ ENNReal.ofReal (4 * π) := by
    refine (width_local_le hR fun T hT _ => hT).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    field_simp; ring
  have hrR' : r / 2 ≤ 2 * R := by linarith
  have hlog : 0 ≤ Real.log (4 * R / r) := Real.log_nonneg ((one_le_div hr).2 (by linarith))
  have hA : width 𝒜 ≤ ENNReal.ofReal (Real.log (4 * R / r) / π) := by
    have hU : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const Complex.measurable_im
    set ρ : ℂ → ℝ≥0∞ := {z : ℂ | 0 < z.im}.indicator (annulusMetric (r / 2) (2 * R)) with hρ
    have hρm : Measurable ρ := (measurable_annulusMetric _ _).indicator hU
    refine (width_le_of_metric hρm (s := ENNReal.ofReal (1 / π)) fun T hT hTa => ?_).trans ?_
    · obtain ⟨hTU, ⟨x, y, hx, hy, hx0, hy0⟩, hT2⟩ := hT
      have h1 := pi_le_length hTa hTU hx hy hx0 hy0
      have h2 : ∫⁻ z in T, ENNReal.ofReal ‖z‖⁻¹ ∂μH[1] = ∫⁻ z in T, ρ z ∂μH[1] := setLIntegral_congr_fun hTa.measurable fun z hz => by
        rw [hρ, indicator_of_mem (show z ∈ {z : ℂ | 0 < z.im} from hTU hz)]
        have h3 := hT2 z hz
        simp only [annulusMetric, h3, and_self, ite_true]
      rw [h2] at h1
      calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 / π) * ENNReal.ofReal π := by rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel Real.pi_pos.ne', ENNReal.ofReal_one]
        _ ≤ _ := by gcongr
    · have h1 : rhoArea volume ρ ≤ ENNReal.ofReal (π * Real.log (2 * R / (r / 2))) := by
        refine le_trans (le_of_eq ?_) (area_half_ring (half_pos hr) hrR')
        rw [rhoArea, ← lintegral_indicator hU]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ {z : ℂ | 0 < z.im}
        · rw [hρ, indicator_of_mem hz, indicator_of_mem hz]
        · rw [hρ, indicator_of_notMem hz, indicator_of_notMem hz]; simp
      calc _ ≤ ENNReal.ofReal (1 / π) ^ 2 * ENNReal.ofReal (π * Real.log (2 * R / (r / 2))) := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), show 2 * R / (r / 2) = 4 * R / r by field_simp; ring]
          congr 1; field_simp
  refine (width_mono hsub).trans ((width_union_le _ _).trans ((add_le_add hA ((width_union_le _ _).trans (add_le_add hB hC))).trans (le_of_eq ?_)))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end

end MLC.Waves
