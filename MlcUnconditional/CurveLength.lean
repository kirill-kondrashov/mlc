import MlcUnconditional.BushRegion
import MlcUnconditional.ArcWidth

/-!
# The length of the image of a curve

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

* `hausdorff_image_le`: if `dist (γ a) (γ b) ≤ ∫ v` between `a` and `b`, the image of a measurable set `A` of times has length at most `∫ v` over `A`.
* **`lintegral_curve_le`**: so the integral of a Borel metric along the image of a curve is at most its integral over the time with the weight `v`.
-/

open Set Filter Topology Metric MeasureTheory intervalIntegral
open scoped ENNReal

namespace MLC.Waves

noncomputable section

variable {T : ℝ} {γ : ℝ → ℂ} {v : ℝ → ℝ}

/-- The images of sets of times under the primitive of a positive function. -/
lemma volume_image_primitive {g : ℝ → ℝ} (hg : ∀ a b, IntervalIntegrable g volume a b) (hpos : ∀ t, 0 < g t) {A : Set ℝ} (hA : MeasurableSet A) : volume ((fun t => ∫ r in (0 : ℝ)..t, g r) '' A) = ∫⁻ t in A, ENNReal.ofReal (g t) := by
  set s : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, g r with hs
  have hsub : ∀ a b, s b - s a = ∫ r in a..b, g r := fun a b => integral_interval_sub_left (hg 0 b) (hg 0 a)
  have hmono : StrictMono s := fun a b hab => by
    have := hsub a b
    have h1 : 0 < ∫ r in a..b, g r := intervalIntegral_pos_of_pos (hg a b) hpos hab
    linarith
  have hcont : Continuous s := continuous_primitive hg 0
  have hemb : MeasurableEmbedding s := hcont.measurableEmbedding hmono.injective
  have hIoc : ∀ a b, a ≤ b → ∫⁻ t in Ioc a b, ENNReal.ofReal (g t) = ENNReal.ofReal (s b - s a) := fun a b hab => by
    rw [hsub, integral_of_le hab, ofReal_integral_eq_lintegral_ofReal (hg a b).1 (.of_forall fun t => (hpos t).le)]
  have hloc : IsLocallyFiniteMeasure (volume.withDensity fun t => ENNReal.ofReal (g t)) := ⟨fun x => ⟨Ioc (x - 1) (x + 1), Ioc_mem_nhds (by linarith) (by linarith), by
    rw [withDensity_apply _ measurableSet_Ioc, hIoc _ _ (by linarith)]; exact ENNReal.ofReal_lt_top⟩⟩
  have h : (volume.withDensity fun t => ENNReal.ofReal (g t)) = volume.comap s := by
    refine Measure.ext_of_Ioc _ _ fun a b hab => ?_
    have h1 : s '' Ioc a b = Ioc (s a) (s b) := by
      refine Subset.antisymm ?_ (intermediate_value_Ioc hab.le hcont.continuousOn)
      rintro _ ⟨t, ht, rfl⟩; exact ⟨hmono ht.1, hmono.monotone ht.2⟩
    rw [withDensity_apply _ measurableSet_Ioc, hIoc _ _ hab.le, hemb.comap_apply, h1, Real.volume_Ioc]
  rw [← hemb.comap_apply, ← h, withDensity_apply _ hA]

/-- **The length of the image of a set of times.** -/
theorem hausdorff_image_le (hT : 0 ≤ T) (hv : IntervalIntegrable v volume 0 T) (hv0 : ∀ t, 0 ≤ v t) (hγ : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (γ a) (γ b) ≤ ∫ t in a..b, v t) {A : Set ℝ} (hA : MeasurableSet A) (hAT : A ⊆ Ioc 0 T) :
    μH[1] (γ '' A) ≤ ∫⁻ t in A, ENNReal.ofReal (v t) := by
  classical
  have hAI : A ⊆ Icc 0 T := hAT.trans Ioc_subset_Icc_self
  have hvol : volume A ≤ ENNReal.ofReal T := (measure_mono hAT).trans (by rw [Real.volume_Ioc, sub_zero])
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  -- a positive speed on the line
  obtain ⟨ε, hε, hεT⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε * ENNReal.ofReal T ≤ δ := by
    refine ⟨δ / (T + 1), by positivity, ?_⟩
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [δ.2]
  set w : ℝ → ℝ := (Ioc 0 T).indicator v with hw
  have hwi : Integrable w volume := (integrable_indicator_iff measurableSet_Ioc).2 hv.1
  have hw0 : ∀ t, 0 ≤ w t := fun t => indicator_nonneg (fun t _ => hv0 t) t
  set g : ℝ → ℝ := fun t => w t + ε with hg
  have hgi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hwi.intervalIntegrable.add intervalIntegrable_const
  have hgp : ∀ t, 0 < g t := fun t => add_pos_of_nonneg_of_pos (hw0 t) hε
  set s : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, g r with hs
  have hdist : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (γ a) (γ b) ≤ s b - s a := fun a ha b hb hab => by
    refine (hγ a ha b hb hab).trans ?_
    rw [show s b - s a = ∫ r in a..b, g r from integral_interval_sub_left (hgi 0 b) (hgi 0 a), integral_of_le hab, integral_of_le hab]
    have h1 : IntegrableOn v (Ioc a b) := hv.1.mono_set (Ioc_subset_Ioc ha.1 hb.2)
    refine setIntegral_mono_on h1 (hgi a b).1 measurableSet_Ioc fun t ht => ?_
    have : w t = v t := indicator_of_mem (show t ∈ Ioc 0 T from ⟨ha.1.trans_lt ht.1, ht.2.trans hb.2⟩) _
    simp only [hg, this]; linarith
  have hsinj : InjOn s A := by
    refine (StrictMono.injective fun a b hab => ?_).injOn
    have h1 : 0 < ∫ r in a..b, g r := intervalIntegral_pos_of_pos (hgi a b) hgp hab
    have h2 : s b - s a = ∫ r in a..b, g r := integral_interval_sub_left (hgi 0 b) (hgi 0 a)
    linarith
  -- the curve as a function of the primitive
  have hL : LipschitzOnWith 1 (fun y => γ (Function.invFunOn s A y)) (s '' A) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [hsinj.leftInvOn_invFunOn ha, hsinj.leftInvOn_invFunOn hb, NNReal.coe_one, one_mul]
    rcases le_total a b with hab | hab
    · exact (hdist a (hAI ha) b (hAI hb) hab).trans (by rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _)
    · rw [dist_comm]; exact (hdist b (hAI hb) a (hAI ha) hab).trans (by rw [Real.dist_eq]; exact le_abs_self _)
  have himg : (fun y => γ (Function.invFunOn s A y)) '' (s '' A) = γ '' A := by
    rw [image_image]
    exact image_congr fun a ha => by rw [hsinj.leftInvOn_invFunOn ha]
  have h1 := hL.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [himg, ENNReal.coe_one, ENNReal.one_rpow, one_mul, hausdorffMeasure_real, volume_image_primitive hgi hgp hA] at h1
  refine h1.trans ?_
  have h2 : ∀ t, ENNReal.ofReal (g t) = ENNReal.ofReal (w t) + ENNReal.ofReal ε := fun t => ENNReal.ofReal_add (hw0 t) hε.le
  simp only [h2]
  rw [lintegral_add_right _ measurable_const, setLIntegral_const]
  refine add_le_add (le_of_eq (setLIntegral_congr_fun hA fun t ht => ?_)) ((by gcongr : _ ≤ ENNReal.ofReal ε * ENNReal.ofReal T).trans hεT)
  simp only [hw, indicator_of_mem (hAT ht)]

/-- **The integral of a metric along the image of a curve.** -/
theorem lintegral_curve_le (hT : 0 ≤ T) (hγc : ContinuousOn γ (Icc 0 T)) (hv : IntervalIntegrable v volume 0 T) (hv0 : ∀ t, 0 ≤ v t) (hγ : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (γ a) (γ b) ≤ ∫ t in a..b, v t) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z in γ '' Icc 0 T, ρ z ∂μH[1] ≤ ∫⁻ t in Ioc 0 T, ρ (γ t) * ENNReal.ofReal (v t) := by
  classical
  -- a continuous extension
  set γ' : ℝ → ℂ := IccExtend hT ((Icc 0 T).domRestrict γ) with hγ'
  have hc : Continuous γ' := (continuousOn_iff_continuous_domRestrict.1 hγc).Icc_extend'
  have he : ∀ t ∈ Icc 0 T, γ' t = γ t := fun t ht => IccExtend_of_mem hT _ ht
  have hvm : AEMeasurable (fun t => ENNReal.ofReal (v t)) (volume.restrict (Ioc 0 T)) := hv.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hle : (μH[1] : Measure ℂ).restrict (γ '' Icc 0 T) ≤ ((volume.restrict (Ioc 0 T)).withDensity fun t => ENNReal.ofReal (v t)).map γ' := by
    refine Measure.le_iff.2 fun S hS => ?_
    have hA : MeasurableSet (Ioc 0 T ∩ γ' ⁻¹' S) := measurableSet_Ioc.inter (hc.measurable hS)
    rw [Measure.restrict_apply hS, Measure.map_apply hc.measurable hS, withDensity_apply _ (hc.measurable hS), Measure.restrict_restrict (hc.measurable hS), inter_comm (γ' ⁻¹' S)]
    have h1 := hausdorff_image_le (γ := γ) hT hv hv0 hγ hA inter_subset_left
    have h2 : S ∩ γ '' Icc 0 T ⊆ γ '' (Ioc 0 T ∩ γ' ⁻¹' S) ∪ {γ 0} := by
      rintro _ ⟨hS', t, ht, rfl⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · right; rw [← h]; rfl
      · exact .inl ⟨t, ⟨⟨h, ht.2⟩, by show γ' t ∈ S; rw [he t ht]; exact hS'⟩, rfl⟩
    have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
    refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
    rw [measure_singleton, add_zero]; exact h1
  calc ∫⁻ z in γ '' Icc 0 T, ρ z ∂μH[1] ≤ ∫⁻ z, ρ z ∂((volume.restrict (Ioc 0 T)).withDensity fun t => ENNReal.ofReal (v t)).map γ' := lintegral_mono' hle le_rfl
    _ = ∫⁻ t, ρ (γ' t) ∂(volume.restrict (Ioc 0 T)).withDensity fun t => ENNReal.ofReal (v t) := lintegral_map hρ hc.measurable
    _ = ∫⁻ t in Ioc 0 T, ENNReal.ofReal (v t) * ρ (γ' t) := lintegral_withDensity_eq_lintegral_mul₀ hvm (hρ.comp hc.measurable).aemeasurable
    _ = _ := setLIntegral_congr_fun measurableSet_Ioc fun t ht => by
      show ENNReal.ofReal (v t) * ρ (γ' t) = ρ (γ t) * ENNReal.ofReal (v t)
      rw [he t (Ioc_subset_Icc_self ht), mul_comm]

end

end MLC.Waves
