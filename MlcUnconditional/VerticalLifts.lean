import MlcUnconditional.PrimitiveDiscs

/-!
# Vertical arcs under lifts

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, the first part of the proof of the proposition on primitive levels. No code of Kurik, no result of Jaswal.

* **`Nest.width_vertical_lift`**: the width of the vertical arcs at the bush `K (next i)` in the disc `g⁻ᵗ Δ` is at most that at `K i` in the next disc.
* **`width_vertical_le_cap`**: the width of the vertical arcs is at most the capacity.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {Δ Γ : Set ℂ} {k : ℕ} {K : Fin k → Set ℂ} {next : Fin k → Fin k}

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

/-- The same for a fold. -/
lemma exists_root_path_fold {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) (hne : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ≠ c) : ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1, fold ω c (σ t) = γ t := by
  obtain ⟨σ, h1, h2⟩ := exists_root_path hγ hne
  exact ⟨fun t => ω.symm (σ t), ω.symm.continuous.comp_continuousOn h1, fun t ht => by rw [fold, ω.apply_symm_apply]; exact h2 t ht⟩

/-- **Vertical arcs lift to vertical arcs.** -/
theorem Nest.width_vertical_lift (N : Nest ω c Δ Γ K next) (t : ℕ) (i : Fin k) : width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K t) (K (next i))) ≤ width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K (t + 1)) (K i)) := by
  set 𝒮 : Set (Set ℂ) := {S | ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 1) ∧ σ 0 ∈ K i ∧ MapsTo σ (Ioo 0 1) (tsurf ω c Δ K (t + 1)) ∧ σ 1 ∈ tsurf ω c Δ K 0 \ tsurf ω c Δ K (t + 1) ∧ InjOn σ (Ioo 0 1) ∧ S = σ '' Ioo 0 1} with h𝒮
  have H := N.cyc
  -- the fold is a local isomorphism off the critical point, on its domain
  set W : Set ℂ := fold ω c ⁻¹' Δ ∩ {ω.symm 0}ᶜ with hW
  have hWo : IsOpen W := (N.tower.isOpen.preimage continuous_fold).inter isOpen_compl_singleton
  have hωW : DifferentiableOn ℂ ω W := N.tower.holo.mono inter_subset_left
  have hfW : DifferentiableOn ℂ (fold ω c) W := (differentiable_fc c).comp_differentiableOn hωW
  have hfn : ∀ z ∈ W, deriv (fold ω c) z ≠ 0 := fun z hz => by
    have h1 := (hωW.differentiableAt (hWo.mem_nhds hz)).hasDerivAt
    have h2 : HasDerivAt (fc c) (2 * ω z) (ω z) := by
      have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * ω z) (ω z) := by simpa using (hasDerivAt_pow 2 (ω z)).add_const c
      exact h
    have h3 : HasDerivAt (fold ω c) (2 * ω z * deriv ω z) z := h2.comp z h1
    rw [h3.deriv]
    exact mul_ne_zero (mul_ne_zero two_ne_zero fun h => hz.2 (by rw [mem_singleton_iff, ← h, ω.symm_apply_apply])) (hasDerivAt_symm hWo hωW hz).1
  have hsucc : ∀ z, fold ω c z ∈ foldDisc ω c Δ t ↔ z ∈ foldDisc ω c Δ (t + 1) := fun z => by rw [FoldTower.disc_succ]; rfl
  refine le_trans (width_le_of_push (U := W) hWo (Q := fold ω c) (𝒮 := 𝒮) hfW hfn ?_) (width_le_of_null ?_)
  · rintro _ ⟨γ, g1, g2, g3, g4, g5, rfl⟩ hTa
    have hoff : ∀ z ∈ tsurf ω c Δ K 0, z ≠ c := fun z hz h => hz.2 (h ▸ H.crit)
    have hs1 : tsurf ω c Δ K t ⊆ tsurf ω c Δ K 0 := N.surf_anti (Nat.zero_le t)
    obtain ⟨σ₀, s1, s2⟩ := exists_root_path_fold (ω := ω) (c := c) g1 fun x hx => by
      rcases eq_or_lt_of_le hx.2 with h | h
      · rw [h]; exact hoff _ g4.1
      · exact hoff _ (hs1 (g3 ⟨hx.1, h⟩))
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    -- the lift from the bush `K i`
    obtain ⟨σ, s1, s2, s3⟩ : ∃ σ : ℝ → ℂ, ContinuousOn σ (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, fold ω c (σ x) = γ x) ∧ σ 0 ∈ K i := by
      have h1 : σ₀ 0 ∈ fold ω c ⁻¹' K (next i) := by show fold ω c (σ₀ 0) ∈ K (next i); rw [s2 0 m0]; exact g2
      rw [H.preimage i] at h1
      rcases h1 with h1 | ⟨y, hy, e⟩
      · exact ⟨σ₀, s1, s2, h1⟩
      · refine ⟨fun x => foldNeg ω (σ₀ x), continuous_foldNeg.comp_continuousOn s1, fun x hx => by rw [fold_foldNeg]; exact s2 x hx, ?_⟩
        show foldNeg ω (σ₀ 0) ∈ K i
        rw [← e, foldNeg_foldNeg]; exact hy
    have hI : Ioo (0 : ℝ) 1 ⊆ Icc 0 1 := Ioo_subset_Icc_self
    have himg : fold ω c '' (σ '' Ioo 0 1) = γ '' Ioo 0 1 := by rw [image_image]; exact image_congr fun x hx => s2 x (hI hx)
    have hU : σ '' Ioo 0 1 ⊆ W := by
      rintro _ ⟨x, hx, rfl⟩
      have h1 := s2 x (hI hx)
      refine ⟨by show fold ω c (σ x) ∈ Δ; rw [h1]; exact (hs1 (g3 hx)).1, fun h => ?_⟩
      rw [show σ x = ω.symm 0 from h, fold_crit] at h1
      exact hoff _ (hs1 (g3 hx)) h1.symm
    have hmem : ∀ x ∈ Icc (0 : ℝ) 1, γ x ∈ tsurf ω c Δ K 0 → σ x ∈ tsurf ω c Δ K 0 := fun x hx h => by
      rw [← s2 x hx] at h
      exact ⟨N.tower.sub h.1, fun h' => h.2 (H.mapsTo h')⟩
    have hinj : InjOn σ (Ioo 0 1) := fun x hx y hy e => g5 hx hy (by rw [← s2 x (hI hx), ← s2 y (hI hy), e])
    have hpiece := isArc_piece g1 hTa le_rfl le_rfl
    refine ⟨σ '' Ioo 0 1, ⟨σ, s1, s3, fun x hx => ?_, ⟨hmem 1 m1 g4.1, fun h => g4.2 ⟨by rw [← s2 1 m1]; exact (hsucc _).2 h.1, g4.1.2⟩⟩, hinj, rfl⟩, ?_, hU, ?_, by rw [himg]; exact image_mono hI⟩
    · exact ⟨(hsucc _).1 (by rw [s2 x (hI hx)]; exact (g3 hx).1), (hmem x (hI hx) (hs1 (g3 hx))).2⟩
    · refine isArc_of_image hWo (Q := fold ω c) hfW hfn ?_ (isPreconnected_Ioo.image _ (s1.mono hI)) hU (by rw [himg]; exact hpiece.sigmaFinite)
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
theorem width_vertical_le_cap {s : ℕ} {A : Set ℂ} : width (vertical (tsurf ω c Δ K 0) (tsurf ω c Δ K s) A) ≤ cap A (foldDisc ω c Δ s) := by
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
