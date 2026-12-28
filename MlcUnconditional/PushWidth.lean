import MlcUnconditional.ClassWidth

/-!
# The width does not grow under the projection of a covering

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

* **`width_le_of_push`**: let `Q` be holomorphic on an open set `U` without critical points. If every arc of `𝒯` contains the image `Q '' S` of an arc `S` of `𝒮` in `U` on which `Q` is injective, then `W(𝒯) ≤ W(𝒮)`. No bound for the number of sheets is needed.

* `classArcs Q L L'`: the arcs in the surface that contain the image of an arc between `L` and `L'` on which `Q` is injective.
* **`MarkedCover.width_classArcs`**: `W(classArcs) ≤ W(pairArcs L L') ≤ W(classArcs) + classError`: the width of a class in the surface and in the cover differ by at most an absolute constant.

The metric below is the square root of the sum of the squares over the sheets. The condition that `Q` is injective on `S` cannot be dropped here, because the length of an arc is that of a set, without multiplicity.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Research MLC.Foundations

noncomputable section

/-- Countably many disjoint measurable pieces on which `Q` is injective, each in an open set with this property. -/
lemma exists_sheets {U : Set ℂ} (hU : IsOpen U) {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q U) (hd : ∀ z ∈ U, deriv Q z ≠ 0) :
    ∃ O A : ℕ → Set ℂ, (∀ n, IsOpen (O n) ∧ O n ⊆ U ∧ InjOn Q (O n)) ∧ (∀ n, MeasurableSet (A n) ∧ A n ⊆ O n) ∧ Pairwise (Function.onFun Disjoint A) ∧ ⋃ n, A n = U := by
  have h1 : ∀ z ∈ U, ∃ O, IsOpen O ∧ z ∈ O ∧ O ⊆ U ∧ InjOn Q O := by
    intro z hz
    have h2 := ((hQ.analyticOnNhd hU) z hz).hasStrictDerivAt.eventually_left_inverse (hd z hz)
    obtain ⟨O, hO, hOo, hzO⟩ := _root_.eventually_nhds_iff.1 (h2.and (hU.mem_nhds hz))
    exact ⟨O, hOo, hzO, fun x hx => (hO x hx).2, fun x hx y hy e => by rw [← (hO x hx).1, ← (hO y hy).1, e]⟩
  choose! O o1 o2 o3 o4 using h1
  rcases U.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨fun _ => ∅, fun _ => ∅, by simp, by simp, fun _ _ _ => disjoint_bot_left, by simp⟩
  obtain ⟨T, hTU, hTc, hTcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := U) (f := O) fun z hz => mem_nhdsWithin_of_mem_nhds ((o1 z hz).mem_nhds (o2 z hz))
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 (hTcov hz₀); exact ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hTc.exists_eq_range hTne
  have htU : ∀ n, t n ∈ U := fun n => hTU (ht ▸ mem_range_self n)
  refine ⟨fun n => O (t n), disjointed fun n => O (t n), fun n => ⟨o1 _ (htU n), o3 _ (htU n), o4 _ (htU n)⟩, fun n => ⟨MeasurableSet.disjointed (fun n => (o1 _ (htU n)).measurableSet) n, disjointed_subset _ n⟩, disjoint_disjointed _, ?_⟩
  rw [iUnion_disjointed]
  refine Subset.antisymm (iUnion_subset fun n => o3 _ (htU n)) fun z hz => ?_
  obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 (hTcov hz)
  rw [ht] at hs
  obtain ⟨n, rfl⟩ := hs
  exact mem_iUnion.2 ⟨n, hzs⟩

/-- A metric on one sheet, moved by `Q`. -/
lemma exists_sheet_metric {O A : Set ℂ} (hO : IsOpen O) {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q O) (hi : InjOn Q O) (hA : MeasurableSet A) (hAO : A ⊆ O) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∃ σ : ℂ → ℝ≥0∞, Measurable σ ∧ rhoArea volume σ ≤ ∫⁻ z in A, ρ z ^ 2 ∧ ∀ S, IsArc S → ∫⁻ z in S ∩ A, ρ z ∂μH[1] ≤ ∫⁻ y in Q '' (S ∩ A), σ y ∂μH[1] := by
  classical
  set V := Q '' O with hV
  have hVo : IsOpen V := TauCeti.isOpen_image_of_differentiableOn_of_injOn hO hQ hi
  set g := Function.invFunOn Q O with hg
  have hgd : DifferentiableOn ℂ g V := hQ.invFunOn hO hi
  have hgQ : ∀ z ∈ O, g (Q z) = z := fun z hz => hi.leftInvOn_invFunOn hz
  have hgi : InjOn g V := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hgQ x hx, hgQ y hy] at h; rw [h]
  -- the inverse as a measurable function
  set g' : ℂ → ℂ := V.piecewise g 0 with hg'
  have he : ∀ y ∈ V, g' y = g y := fun y hy => piecewise_eq_of_mem _ _ _ hy
  have hgm : Measurable g' := by
    refine measurable_of_restrict_of_restrict_compl hVo.measurableSet ?_ ?_
    · exact (continuousOn_iff_continuous_domRestrict.1 (hgd.congr he).continuousOn).measurable
    · have : Vᶜ.domRestrict g' = fun _ => 0 := funext fun z => piecewise_eq_of_notMem _ _ _ z.2
      rw [this]; exact measurable_const
  set τ : ℂ → ℝ≥0∞ := A.indicator ρ with hτ
  have hτm : Measurable τ := hρ.indicator hA
  set σ : ℂ → ℝ≥0∞ := V.indicator fun y => ENNReal.ofReal ‖deriv g y‖ * τ (g' y) with hσ
  refine ⟨σ, ((measurable_deriv g).norm.ennreal_ofReal.mul (hτm.comp hgm)).indicator hVo.measurableSet, ?_, fun S hS => ?_⟩
  · have hcard : ∀ w : ℂ, {y : ℂ | y ∈ V ∧ g y = w}.encard ≤ (1 : ℕ) := fun w => by
      rw [Nat.cast_one, encard_le_one_iff]
      exact fun a b ha hb => hgi ha.1 hb.1 (ha.2.trans hb.2.symm)
    have h1 := Covering.lintegral_deriv_sq_mul_le hVo hgd hcard (hτm.pow_const 2)
    rw [Nat.cast_one, one_mul] at h1
    calc rhoArea volume σ = ∫⁻ y in V, ENNReal.ofReal ‖deriv g y‖ ^ 2 * τ (g y) ^ 2 := by
          rw [rhoArea, ← lintegral_indicator hVo.measurableSet]
          refine lintegral_congr fun y => ?_
          by_cases hy : y ∈ V
          · simp only [hσ, indicator_of_mem hy, he y hy, mul_pow]
          · simp [hσ, hy]
      _ ≤ ∫⁻ z, τ z ^ 2 := h1
      _ = ∫⁻ z in A, ρ z ^ 2 := by
          rw [← lintegral_indicator hA]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ A <;> simp [hτ, hz]
  · set B := S ∩ A with hB
    have hBO : B ⊆ O := inter_subset_right.trans hAO
    have hBm : MeasurableSet B := hS.measurable.inter hA
    have hBV : Q '' B ⊆ V := image_mono hBO
    have hgB : g '' (Q '' B) = B := by
      rw [← image_comp]
      exact (image_congr fun z hz => hgQ z (hBO hz)).trans (image_id B)
    have hQBm : MeasurableSet (Q '' B) := hBm.image_of_continuousOn_injOn (hQ.continuousOn.mono hBO) (hi.mono hBO)
    have hsf : SigmaFinite ((μH[1] : Measure ℂ).restrict (Q '' B)) := by
      -- the part of the arc in the open set is a countable union of compact sets
      have hSO : IsSigmaCompact (S ∩ O) := by
        have h1 : IsSigmaCompact O := by
          have : LocallyCompactSpace O := hO.locallyCompactSpace
          exact isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
        obtain ⟨K₁, k1, e1⟩ := hS.sigmaCompact
        obtain ⟨K₂, k2, e2⟩ := h1
        have e3 : S ∩ O = ⋃ p : ℕ × ℕ, K₁ p.1 ∩ K₂ p.2 := by rw [← e1, ← e2, iUnion_inter_iUnion, iUnion_prod']
        rw [e3]
        exact isSigmaCompact_iUnion_of_isCompact (fun p : ℕ × ℕ => K₁ p.1 ∩ K₂ p.2) fun p => (k1 p.1).inter (k2 p.2)
      have h2 : SigmaFinite ((μH[1] : Measure ℂ).restrict (S ∩ O)) := by
        have := hS.sigmaFinite
        exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono inter_subset_left le_rfl)
      have := sigmaFinite_image hO hQ hSO h2 inter_subset_right
      exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono (image_mono (subset_inter inter_subset_left hBO)) le_rfl)
    calc ∫⁻ z in B, ρ z ∂μH[1] = ∫⁻ z in g '' (Q '' B), τ z ∂μH[1] := by
          rw [hgB]; exact setLIntegral_congr_fun hBm fun z hz => (indicator_of_mem hz.2 ρ).symm
      _ ≤ ∫⁻ y in Q '' B, ENNReal.ofReal ‖deriv g y‖ * τ (g y) ∂μH[1] := lintegral_image_le_of_holomorphic hVo hgd hQBm hBV hsf hτm
      _ = _ := setLIntegral_congr_fun hQBm fun y hy => by simp only [hσ, indicator_of_mem (hBV hy), he y (hBV hy)]

/-- **The width does not grow under a projection.** -/
theorem width_le_of_push {U : Set ℂ} (hU : IsOpen U) {Q : ℂ → ℂ} (hQ : DifferentiableOn ℂ Q U) (hd : ∀ z ∈ U, deriv Q z ≠ 0) {𝒯 𝒮 : Set (Set ℂ)}
    (h : ∀ T ∈ 𝒯, IsArc T → ∃ S ∈ 𝒮, IsArc S ∧ S ⊆ U ∧ InjOn Q S ∧ Q '' S ⊆ T) : width 𝒯 ≤ width 𝒮 := by
  by_cases hw : width 𝒮 = ⊤
  · rw [hw]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ρ, hρ, hl, ha⟩ := exists_metric hw (ENNReal.coe_ne_zero.2 hε.ne')
  refine le_trans ?_ ha
  obtain ⟨O, A, hO, hA, hdis, hcov⟩ := exists_sheets hU hQ hd
  choose σ s1 s2 s3 using fun n => exists_sheet_metric (hO n).1 (hQ.mono (hO n).2.1) (hO n).2.2 (hA n).1 (hA n).2 hρ
  -- the square root of the sum of the squares
  set F : ℂ → ℝ≥0∞ := fun y => ∑' n, σ n y ^ 2 with hF
  have hFm : Measurable F := Measurable.tsum fun n => (s1 n).pow_const 2
  set τ : ℂ → ℝ≥0∞ := fun y => F y ^ (1 / 2 : ℝ) with hτ
  have hτm : Measurable τ := hFm.pow_const _
  have hτ2 : ∀ y, τ y ^ 2 = F y := fun y => by
    rw [hτ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hστ : ∀ n y, σ n y ≤ τ y := fun n y => by
    have h1 : σ n y ^ 2 ≤ τ y ^ 2 := by rw [hτ2]; exact le_tsum (f := fun n => σ n y ^ 2) n
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h1
  refine (width_le_rhoArea hτm fun T hT hTa => ?_).trans ?_
  · obtain ⟨S, hS, hSa, hSU, hSi, hST⟩ := h T hT hTa
    have hSe : S = ⋃ n, S ∩ A n := by rw [← inter_iUnion, hcov, inter_eq_left.2 hSU]
    have hBm : ∀ n, MeasurableSet (S ∩ A n) := fun n => hSa.measurable.inter (hA n).1
    have hBd : Pairwise (Function.onFun Disjoint fun n => S ∩ A n) := fun i j hij => (hdis hij).mono inter_subset_right inter_subset_right
    have hQm : ∀ n, MeasurableSet (Q '' (S ∩ A n)) := fun n => (hBm n).image_of_continuousOn_injOn (hQ.continuousOn.mono (inter_subset_left.trans hSU)) (hSi.mono inter_subset_left)
    have hQd : Pairwise (Function.onFun Disjoint fun n => Q '' (S ∩ A n)) := fun i j hij => by
      change Disjoint (Q '' (S ∩ A i)) (Q '' (S ∩ A j))
      rw [disjoint_left]
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
      exact disjoint_left.1 (hdis hij) hx.2 (hSi hy.1 hx.1 e ▸ hy.2)
    have hpiece : ∀ n, ∫⁻ z in S ∩ A n, ρ z ∂μH[1] ≤ ∫⁻ y in Q '' (S ∩ A n), σ n y ∂μH[1] := fun n => s3 n S hSa
    calc (1 : ℝ≥0∞) ≤ ∫⁻ z in S, ρ z ∂μH[1] := hl S hS hSa
      _ = ∑' n, ∫⁻ z in S ∩ A n, ρ z ∂μH[1] := by conv_lhs => rw [hSe]
                                                  exact lintegral_iUnion hBm hBd _
      _ ≤ ∑' n, ∫⁻ y in Q '' (S ∩ A n), τ y ∂μH[1] := tsum_le_tsum fun n => (hpiece n).trans (lintegral_mono fun y => hστ n y)
      _ = ∫⁻ y in ⋃ n, Q '' (S ∩ A n), τ y ∂μH[1] := (lintegral_iUnion hQm hQd _).symm
      _ ≤ ∫⁻ y in T, τ y ∂μH[1] := lintegral_mono_set (iUnion_subset fun n => (image_mono inter_subset_left).trans hST)
  · calc rhoArea volume τ = ∫⁻ y, ∑' n, σ n y ^ 2 := lintegral_congr fun y => hτ2 y
      _ = ∑' n, rhoArea volume (σ n) := lintegral_tsum fun n => ((s1 n).pow_const 2).aemeasurable
      _ ≤ ∑' n, ∫⁻ z in A n, ρ z ^ 2 := tsum_le_tsum fun n => s2 n
      _ = ∫⁻ z in ⋃ n, A n, ρ z ^ 2 := (lintegral_iUnion (fun n => (hA n).1) hdis _).symm
      _ ≤ rhoArea volume ρ := setLIntegral_le_lintegral _ _

/-- The arcs of a class in the surface. -/
def classArcs (Q : ℂ → ℂ) (L L' : Seg) : Set (Set ℂ) := {T | ∃ S ∈ pairArcs L L', IsArc S ∧ InjOn Q S ∧ Q '' S ⊆ T}

/-- The images of the half circles of the core belong to the class. -/
theorem halfCircle_mem_classArcs {Q : ℂ → ℂ} {𝓛 : Set Seg} {L L' : Seg} (hQ : MarkedCover Q 𝓛) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hLL : L.Left L') {r : ℝ} (hr : r ∈ radii 1 L L') : Q '' halfCircle ((L.b + L'.a) / 2) r ∈ classArcs Q L L' := by
  have hg : 0 < L'.a - L.b := sub_pos.2 hLL
  have hr0 : 0 < r := lt_trans (by linarith) hr.1
  have hsub := halfCircle_subset le_rfl hLL hr
  set u := (L.b + L'.a) / 2 with hu
  -- the ends of the half circle
  have h1 : r ≤ min (L.b - L.a) (L'.b - L'.a) := by
    have h2 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16 * 1)).1 hr.2
    linarith
  have h2 := h1.trans (min_le_left _ _)
  have h3 := h1.trans (min_le_right _ _)
  have h4 : 4 * 1 * (L'.a - L.b) < r := hr.1
  have hx : u - r ∈ Icc L.a L.b := ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩
  have hy : u + r ∈ Icc L'.a L'.b := ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩
  have hc : Continuous fun θ : ℝ => (u : ℂ) + pol (r, θ) := continuous_const.add (continuous_pol.comp (by fun_prop))
  have himg : halfCircle u r = (fun θ : ℝ => (u : ℂ) + pol (r, θ)) '' Ioo 0 π := by
    have h5 : halfCircle u r = (fun z => (u : ℂ) + z) '' halfCircle 0 r := by
      ext z; constructor
      · rintro ⟨h6, h7⟩
        have h7' : 0 < z.im := h7
        refine ⟨z - u, ⟨?_, by change 0 < (z - u : ℂ).im; simpa using h7'⟩, by ring⟩
        rw [mem_sphere, dist_eq_norm] at h6 ⊢; simpa using h6
      · rintro ⟨w, ⟨h6, h7⟩, rfl⟩
        have h7' : 0 < w.im := h7
        refine ⟨?_, by change 0 < ((u : ℂ) + w).im; simpa using h7'⟩
        rw [mem_sphere, dist_eq_norm] at h6 ⊢; simpa using h6
    rw [h5, halfCircle_eq hr0, image_image]
  have hcl : ∀ θ ∈ Icc (0 : ℝ) π, (u : ℂ) + pol (r, θ) ∈ closure (halfCircle u r) := fun θ hθ => by
    rw [himg]
    have : θ ∈ closure (Ioo (0 : ℝ) π) := by rwa [closure_Ioo Real.pi_pos.ne]
    exact image_closure_subset_closure_image hc (mem_image_of_mem _ this)
  refine ⟨halfCircle u r, ⟨hsub.trans region_subset_upper, u - r, hx, u + r, hy, ?_, ?_⟩, ?_, (hQ.injOn_region le_rfl hL hL' hLL).mono hsub, Subset.rfl⟩
  · have := hcl π ⟨Real.pi_pos.le, le_rfl⟩
    have e : (u : ℂ) + pol (r, π) = ((u - r : ℝ) : ℂ) := by simp [pol]; ring
    rwa [e] at this
  · have := hcl 0 ⟨le_rfl, Real.pi_pos.le⟩
    have e : (u : ℂ) + pol (r, 0) = ((u + r : ℝ) : ℂ) := by simp [pol]
    rwa [e] at this
  · have h5 := (isArc_circle hr0 0 π).image isOpen_univ (f := fun z => (u : ℂ) + z) (by fun_prop) (subset_univ _)
    rw [image_image] at h5
    rw [himg]; exact h5

/-- **The width of a class in the surface and in the cover.** -/
theorem MarkedCover.width_classArcs {Q : ℂ → ℂ} {𝓛 : Set Seg} {L L' : Seg} (hQ : MarkedCover Q 𝓛) (hd : ∀ z ∈ upper, deriv Q z ≠ 0) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hLL : L.Left L') :
    width (classArcs Q L L') ≤ width (pairArcs L L') ∧ width (pairArcs L L') ≤ width (classArcs Q L L') + ENNReal.ofReal classError := by
  refine ⟨width_le_of_push isOpen_upper hQ.holo hd fun T ⟨S, h1, h2, h3, h4⟩ _ => ⟨S, h1, h2, h1.1, h3, h4⟩, (hQ.width_pairArcs_le_image hL hL' hLL).trans (add_le_add_left (width_mono ?_) _)⟩
  rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  exact halfCircle_mem_classArcs hQ hL hL' hLL hr

end

end MLC.Waves
