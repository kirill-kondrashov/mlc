import MlcUnconditional.PrimitiveDiscs

/-!
# Vertical arcs under lifts

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, the first part of the proof of the proposition on primitive levels. No code of Kurik, no result of Jaswal.

* **`PrimCycle.width_vertical_lift`**: the width of the vertical arcs at the bush `K (next i)` in `{G < 2 ^ (-t)}` is at most that at `K i` in `{G < 2 ^ (-t - 1)}`.
* **`width_vertical_le_cap`**: the width of the vertical arcs is at most the capacity.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering

noncomputable section

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

/-- **A square root along a path** that meets the critical value at most at its beginning. -/
lemma exists_root_path {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hne : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ≠ c) : ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, fc c (σ t) = γ t := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  by_cases h0 : γ 0 = c
  · -- lift the reversed path
    have hr : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨z₀, hz₀⟩ := exists_fc_eq c (γ 1)
    obtain ⟨Z, z1, -, -, z4⟩ := exists_sqrt_lift (R := fun t => γ (1 - t)) (c := c) (z₀ := z₀) one_pos (hγ.comp (by fun_prop) hr) (fun t ht => hne _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by simpa using h0) (by rw [← fc_eq, hz₀]; simp)
    refine ⟨fun t => Z (1 - t), z1.comp (by fun_prop) hr, fun t ht => ?_⟩
    have := z4 (1 - t) (hr ht)
    rw [sub_sub_cancel] at this; exact this
  · have hne' : ∀ t ∈ Icc (0 : ℝ) 1, γ t - c ≠ 0 := fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h]; exact sub_ne_zero.2 h0
      · exact sub_ne_zero.2 (hne t ⟨h, ht.2⟩)
    have hcL : Continuous fun t : unitInterval => γ t - c := (continuousOn_iff_continuous_domRestrict.1 hγ).sub continuous_const
    obtain ⟨g, g1, g2⟩ : ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t ∈ Icc (0 : ℝ) 1, exp (g t) = γ t - c := by
      obtain ⟨L, hL⟩ := MLC.Foundations.Wind.exists_continuous_log ⟨_, hcL⟩ fun t => hne' t t.2
      refine ⟨fun t => L (projIcc 0 1 zero_le_one t), L.continuous.comp continuous_projIcc, fun t ht => ?_⟩
      have h1 := hL ⟨t, ht⟩
      show exp (L (projIcc 0 1 zero_le_one t)) = _
      rw [projIcc_of_mem zero_le_one ht]; exact h1
    refine ⟨fun t => exp (g t / 2), (continuous_exp.comp (g1.div_const 2)).continuousOn, fun t ht => ?_⟩
    have h2 : exp (g t / 2) ^ 2 = exp (g t) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [fc_eq, h2, g2 t ht]; ring

lemma hasDerivAt_fc' (z : ℂ) : HasDerivAt (fc c) (2 * z) z := by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by simpa using (hasDerivAt_pow 2 z).add_const c
  exact h

/-- **Vertical arcs lift to vertical arcs.** -/
theorem PrimCycle.width_vertical_lift (H : PrimCycle (Homeomorph.refl ℂ) c K next) (t : ℕ) (i : Fin k) : width (vertical (surface c K 1) (surf c K t) (K (next i))) ≤ width (vertical (surface c K 1) (surf c K (t + 1)) (K i)) := by
  set 𝒮 : Set (Set ℂ) := {S | ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 1) ∧ σ 0 ∈ K i ∧ MapsTo σ (Ioo 0 1) (surf c K (t + 1)) ∧ σ 1 ∈ surface c K 1 \ surf c K (t + 1) ∧ InjOn σ (Ioo 0 1) ∧ S = σ '' Ioo 0 1} with h𝒮
  have hpow : ((1 : ℝ) / 2) ^ (t + 1) = (1 / 2) ^ t / 2 := by rw [pow_succ]; ring
  have hg : ∀ z, green_function c (fc c z) = 2 * green_function c z := fun z => green_function_functional_eq c z
  refine le_trans (width_le_of_push (U := {0}ᶜ) isOpen_compl_singleton (Q := fc c) (𝒮 := 𝒮) (fun z _ => (hasDerivAt_fc' z).differentiableAt.differentiableWithinAt) (fun z hz => by rw [(hasDerivAt_fc' z).deriv]; exact mul_ne_zero two_ne_zero hz) ?_) (width_le_of_null ?_)
  · rintro _ ⟨γ, g1, g2, g3, g4, g5, rfl⟩ hTa
    have hoff : ∀ z ∈ surface c K 1, z ≠ c := fun z hz h => hz.2 (h ▸ H.crit)
    have hp1 : ((1 : ℝ) / 2) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hs1 : surf c K t ⊆ surface c K 1 := fun z hz => ⟨lt_of_lt_of_le hz.1 hp1, hz.2⟩
    obtain ⟨σ₀, s1, s2⟩ := exists_root_path (c := c) g1 fun x hx => by
      rcases eq_or_lt_of_le hx.2 with h | h
      · rw [h]; exact hoff _ g4.1
      · exact hoff _ (hs1 (g3 ⟨hx.1, h⟩))
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    -- the lift from the bush `K i`
    obtain ⟨σ, s1, s2, s3⟩ : ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, fc c (σ x) = γ x) ∧ σ 0 ∈ K i := by
      have h1 : σ₀ 0 ∈ fc c ⁻¹' K (next i) := by show fc c (σ₀ 0) ∈ K (next i); rw [s2 0 m0]; exact g2
      rw [H.preimage_fc i] at h1
      rcases h1 with h1 | ⟨y, hy, e⟩
      · exact ⟨σ₀, s1, s2, h1⟩
      · refine ⟨fun x => -σ₀ x, s1.neg, fun x hx => by rw [fc_neg]; exact s2 x hx, ?_⟩
        show -σ₀ 0 ∈ K i
        rw [← e, neg_neg]; exact hy
    have hI : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
    have himg : fc c '' (σ '' Ioo 0 1) = γ '' Ioo 0 1 := by rw [image_image]; exact image_congr fun x hx => s2 x (hI hx)
    have hU : σ '' Ioo 0 1 ⊆ {0}ᶜ := by
      rintro _ ⟨x, hx, rfl⟩ h
      have h1 := s2 x (hI hx)
      rw [show σ x = 0 from h, fc_eq] at h1
      exact hoff _ (hs1 (g3 hx)) (by rw [← h1]; ring)
    have hinj : InjOn σ (Ioo 0 1) := fun x hx y hy e => g5 hx hy (by rw [← s2 x (hI hx), ← s2 y (hI hy), e])
    have hpiece := isArc_piece g1 hTa le_rfl le_rfl
    refine ⟨σ '' Ioo 0 1, ⟨σ, s1, s3, fun x hx => ?_, ⟨H.mem_surface (by rw [s2 1 m1]; exact g4.1), fun h => g4.2 ⟨?_, g4.1.2⟩⟩, hinj, rfl⟩, ?_, hU, ?_, by rw [himg]; exact image_mono hI⟩
    · have h1 := g3 hx
      refine ⟨?_, (H.mem_surface (by rw [s2 x (hI hx)]; exact hs1 h1)).2⟩
      have h2 : green_function c (γ x) < (1 / 2) ^ t := h1.1
      rw [← s2 x (hI hx), hg] at h2
      show green_function c (σ x) < (1 / 2) ^ (t + 1)
      rw [hpow]; linarith
    · have h2 : green_function c (σ 1) < (1 / 2) ^ (t + 1) := h.1
      show green_function c (γ 1) < (1 / 2) ^ t
      rw [← s2 1 m1, hg]; rw [hpow] at h2; linarith
    · refine isArc_of_image isOpen_compl_singleton (Q := fc c) (fun z _ => (hasDerivAt_fc' z).differentiableAt.differentiableWithinAt) (fun z hz => by rw [(hasDerivAt_fc' z).deriv]; exact mul_ne_zero two_ne_zero hz) ?_ (isPreconnected_Ioo.image _ (s1.mono hI)) hU (by rw [himg]; exact hpiece.sigmaFinite)
      have : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace
      have h2 : IsSigmaCompact (Ioo (0 : ℝ) 1) := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
      exact h2.image_of_continuousOn (s1.mono hI)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      rw [s2 x (hI hx), s2 y (hI hy)] at e
      rw [g5 hx hy e]
  · rintro _ ⟨σ, s1, s2, s3, s4, s5, rfl⟩ hSa
    have hsub : σ '' Icc 0 1 \ σ '' Ioo 0 1 ⊆ {σ 0, σ 1} := by
      rintro _ ⟨⟨x, hx, rfl⟩, h⟩
      rcases eq_or_lt_of_le hx.1 with h1 | h1
      · exact .inl (by rw [← h1])
      rcases eq_or_lt_of_le hx.2 with h2 | h2
      · exact .inr (by rw [h2]; rfl)
      · exact absurd ⟨x, ⟨h1, h2⟩, rfl⟩ h
    have := Measure.nullSingletonClass_hausdorff (X := ℂ) (d := 1) zero_lt_one
    have hnull : μH[1] (σ '' Icc 0 1 \ σ '' Ioo 0 1) = 0 := measure_mono_null hsub (((finite_singleton (σ 1)).insert (σ 0)).measure_zero _)
    refine ⟨σ '' Icc 0 1, ⟨σ, s1, s2, s3, s4, s5, rfl⟩, ⟨(isCompact_Icc.image_of_continuousOn s1).isSigmaCompact, isPreconnected_Icc.image _ s1, ?_⟩, hnull⟩
    have e : (μH[1] : Measure ℂ).restrict (σ '' Icc 0 1) = (μH[1] : Measure ℂ).restrict (σ '' Ioo 0 1) := by
      refine Measure.restrict_congr_set (ae_eq_set.2 ⟨hnull, ?_⟩)
      rw [sdiff_eq_empty.2 (image_mono Ioo_subset_Icc_self)]; exact measure_empty
    rw [e]; exact hSa.sigmaFinite

/-- **The width of the vertical arcs is at most the capacity.** -/
theorem width_vertical_le_cap {s : ℝ} {A : Set ℂ} : width (vertical (surface c K 1) (surface c K s) A) ≤ cap A {z | green_function c z < s} := by
  refine le_iInf₂ fun h ⟨hT, h1⟩ => ?_
  have hd : Measurable fun z => ENNReal.ofReal ‖fderiv ℝ h z‖ := (measurable_fderiv ℝ h).norm.ennreal_ofReal
  refine (width_le_rhoArea hd ?_).trans (le_of_eq ?_)
  · rintro _ ⟨γ, g1, g2, g3, g4, g5, rfl⟩ hTa
    have h2 : h (γ 1) = 0 := by
      by_contra h3
      exact g4.2 ⟨hT.sub (subset_tsupport _ h3), g4.1.2⟩
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h3 : Icc (0 : ℝ) 1 ⊆ h '' (γ '' Icc 0 1) := by
      rw [image_image]
      have h4 : IsPreconnected ((fun x => h (γ x)) '' Icc 0 1) := isPreconnected_Icc.image _ (hT.smooth.continuous.comp_continuousOn g1)
      exact h4.Icc_subset ⟨1, m1, h2⟩ ⟨0, m0, h1 _ g2⟩
    have h4 := lintegral_image_le isOpen_univ (f := h) hT.smooth.contDiffOn hT.smooth.continuous.measurable hTa.measurable (subset_univ _) hTa.sigmaFinite (ρ := fun _ => 1) measurable_const
    simp only [mul_one, setLIntegral_const, one_mul] at h4
    refine le_trans ?_ h4
    rw [hausdorffMeasure_real]
    calc (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by rw [Real.volume_Icc]; simp
      _ ≤ _ := measure_mono h3
  · rw [MLC.Research.rhoArea, energy]
    exact lintegral_congr fun z => (ENNReal.ofReal_pow (norm_nonneg _) 2).symm

end

end MLC.Waves
