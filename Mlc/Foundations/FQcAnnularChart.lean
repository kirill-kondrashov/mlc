import Mlc.Foundations.FHypModulus

/-!
# Separating loops under annular charts

A crossing path contains a subpath between the two marked frontiers, with its interior
in the open ring. Pulling back just this subpath transports separation even when the
chart exchanges the frontiers or has a singularity inside the hole.
-/

open Set MeasureTheory

namespace MLC.Research

/-- Extract a crossing of the closed ring from an arbitrary continuous test path.
Only its endpoints can lie outside the open ring. -/
theorem exists_annular_subinterval {X : Type*} [TopologicalSpace X] {K O : Set X}
    (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O) {a b : ℝ} {p : ℝ → X}
    (hab : a ≤ b) (hp : ContinuousOn p (Icc a b)) (ha : p a ∈ K) (hb : p b ∉ O) :
    ∃ u v : ℝ, a ≤ u ∧ u < v ∧ v ≤ b ∧ p u ∈ frontier K ∧ p v ∈ frontier O ∧
      MapsTo p (Ioo u v) (O \ K) ∧ MapsTo p (Icc u v) (closure O \ interior K) := by
  let E := Icc a b ∩ p ⁻¹' Oᶜ
  have hE : IsClosed E := hp.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
  obtain ⟨v, hv, hfirst⟩ := (isCompact_Icc.of_isClosed_subset hE inter_subset_left).exists_isLeast
    ⟨b, ⟨⟨hab, le_rfl⟩, hb⟩⟩
  have hvab : v ∈ Icc a b := hv.1
  let H := Icc a v ∩ p ⁻¹' K
  have hH : IsClosed H := (hp.mono (Icc_subset_Icc_right hvab.2)).preimage_isClosed_of_isClosed
    isClosed_Icc hK
  obtain ⟨u, hu, hlast⟩ := (isCompact_Icc.of_isClosed_subset hH inter_subset_left).exists_isGreatest
    ⟨a, ⟨⟨le_rfl, hvab.1⟩, ha⟩⟩
  have huv : u < v := lt_of_le_of_ne hu.1.2 fun e => hv.2 (e ▸ hKO hu.2)
  have hsub := Icc_subset_Icc hu.1.1 hvab.2
  have hmid : MapsTo p (Ioo u v) (O \ K) := by
    intro t ht
    have ht' := hsub (Ioo_subset_Icc_self ht)
    exact ⟨by_contra fun h => (not_le.mpr ht.2) (hfirst (show t ∈ E from ⟨ht', h⟩)),
      fun h => (not_le.mpr ht.1) (hlast (show t ∈ H from ⟨⟨ht'.1, ht.2.le⟩, h⟩))⟩
  have hcl : MapsTo p (Icc u v) (closure (O \ K)) := by
    rw [← closure_Ioo huv.ne]
    apply hmid.closure_of_continuousOn
    rw [closure_Ioo huv.ne]
    exact hp.mono hsub
  have hclosed : MapsTo p (Icc u v) (closure O \ interior K) := fun t ht =>
    ⟨closure_mono sdiff_subset (hcl ht),
      by
        have := closure_mono (sdiff_subset_compl O K) (hcl ht)
        rw [closure_compl] at this
        exact this⟩
  exact ⟨u, v, hu.1.1, huv, hvab.2, ⟨subset_closure hu.2, (hclosed (left_mem_Icc.mpr huv.le)).2⟩,
    hO.frontier_eq ▸ ⟨(hclosed (right_mem_Icc.mpr huv.le)).1, hv.2⟩, hmid, hclosed⟩

private theorem hit_of_either_orientation {γ q : ℝ → ℂ} {K O : Set ℂ} {u v : ℝ}
    (h : Separates γ K O) (huv : u ≤ v) (hq : ContinuousOn q (Icc u v))
    (hends : (q u ∈ K ∧ q v ∉ O) ∨ (q v ∈ K ∧ q u ∉ O)) :
    ∃ t ∈ Icc u v, ∃ s, q t = γ s := by
  rcases hends with ⟨hu, hv⟩ | ⟨hv, hu⟩
  · exact h _ hu _ hv u v q huv hq rfl rfl
  · have hneg : MapsTo Neg.neg (Icc (-v) (-u)) (Icc u v) := fun t ht => by
      simpa using And.intro (neg_le_neg ht.2) (neg_le_neg ht.1)
    obtain ⟨t, ht, s, hs⟩ := h _ hv _ hu (-v) (-u) (q ∘ Neg.neg) (neg_le_neg huv)
      (hq.comp continuous_neg.continuousOn hneg) (by simp) (by simp)
    exact ⟨-t, hneg ht, s, hs⟩

/-- A continuous inverse on the closed target ring transports separation. The two
marked frontiers may be preserved or exchanged. Only a right inverse there is needed. -/
theorem Separates.image_annular {γ : ℝ → ℂ} {K O K' O' : Set ℂ} {f g : ℂ → ℂ}
    (h : Separates γ K O) (hK : IsClosed K) (hO : IsOpen O)
    (hK' : IsClosed K') (hO' : IsOpen O') (hKO' : K' ⊆ O')
    (hg : ContinuousOn g (closure O' \ interior K'))
    (hfg : RightInvOn g f (closure O' \ interior K'))
    (hends : (MapsTo g (frontier K') (frontier K) ∧ MapsTo g (frontier O') (frontier O)) ∨
      (MapsTo g (frontier K') (frontier O) ∧ MapsTo g (frontier O') (frontier K))) :
    Separates (f ∘ γ) K' O' := by
  rintro _ hz _ hw a b p hab hp rfl rfl
  obtain ⟨u, v, hau, huv, hvb, hu, hv, -, hring⟩ :=
    exists_annular_subinterval hK' hO' hKO' hab hp hz hw
  have hsub := Icc_subset_Icc hau hvb
  have hout {z : ℂ} (hz : z ∈ frontier O) : z ∉ O := (hO.frontier_eq ▸ hz).2
  obtain ⟨t, ht, s, hs⟩ := hit_of_either_orientation h huv.le (hg.comp (hp.mono hsub) hring)
    (hends.imp (fun e => ⟨hK.frontier_subset (e.1 hu), hout (e.2 hv)⟩)
      (fun e => ⟨hK.frontier_subset (e.2 hv), hout (e.1 hu)⟩))
  exact ⟨t, hsub ht, s, (hfg (hring ht)).symm.trans (congrArg f hs)⟩

private theorem openRing_eq_diff_frontiers {K O : Set ℂ} (hK : IsClosed K) (hO : IsOpen O) :
    O \ K = (closure O \ interior K) \ (frontier K ∪ frontier O) := by
  ext z
  simp only [hK.frontier_eq, hO.frontier_eq, mem_sdiff, mem_union]
  have hi : z ∈ interior K → z ∈ K := fun h => interior_subset h
  have hc : z ∈ O → z ∈ closure O := fun h => subset_closure h
  tauto

private theorem extWidth_annular_le {K O K' O' Ω : Set ℂ} {f g : ℂ → ℂ}
    (hf : QcEmbedding Ω f 1) (hm : Measurable f) (hΩ : O \ K ⊆ Ω)
    (hmap : MapsTo f (O \ K) (O' \ K')) (hK : IsClosed K) (hO : IsOpen O)
    (hK' : IsClosed K') (hO' : IsOpen O') (hKO' : K' ⊆ O')
    (hg : ContinuousOn g (closure O' \ interior K')) (hfg : RightInvOn g f (closure O' \ interior K'))
    (hends : (MapsTo g (frontier K') (frontier K) ∧ MapsTo g (frontier O') (frontier O)) ∨
      (MapsTo g (frontier K') (frontier O) ∧ MapsTo g (frontier O') (frontier K))) :
    extWidth volume (loopFamily (O \ K) K O) ≤ extWidth volume (loopFamily (O' \ K') K' O') := by
  refine (extWidth_le_of_qcEmbedding (ΓY := loopFamily (O' \ K') K' O') hf one_pos hm ?_ ?_).trans
    (by simp)
  · rintro _ ⟨γ, hγ, hA, -, rfl⟩
    exact loopMeasure_compl_eq_zero hγ hf.isOpen.measurableSet fun t => hΩ (hA t)
  · rintro _ ⟨γ, hγ, hA, hsep, rfl⟩
    have hγΩ := fun t => hΩ (hA t)
    exact ⟨loopMeasure (f ∘ γ), ⟨f ∘ γ, hγ.comp_contDiffOn hf.contDiffOn hγΩ,
      fun t => hmap (hA t), hsep.image_annular hK hO hK' hO' hKO' hg hfg hends, rfl⟩,
      loopMeasure_comp_le hf.isOpen hf.contDiffOn hm hγ hγΩ⟩

/-- Biholomorphic charts on neighbourhoods of the two closed rings preserve the width
of their separating C¹ loop families. The marked frontiers may be exchanged. -/
theorem extWidth_loopFamily_annular_eq {K O K' O' Ω Ω' : Set ℂ} {f g : ℂ → ℂ}
    (hK : IsClosed K) (hO : IsOpen O) (hKO : K ⊆ O)
    (hK' : IsClosed K') (hO' : IsOpen O') (hKO' : K' ⊆ O')
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hA : closure O \ interior K ⊆ Ω)
    (hA' : closure O' \ interior K' ⊆ Ω')
    (hf : DifferentiableOn ℂ f Ω) (hg : DifferentiableOn ℂ g Ω')
    (hfm : Measurable f) (hgm : Measurable g) (hfmap : MapsTo f Ω Ω') (hgmap : MapsTo g Ω' Ω)
    (hgf : LeftInvOn g f Ω) (hfg : RightInvOn g f Ω')
    (hring : f '' (closure O \ interior K) = closure O' \ interior K')
    (hends : (f '' frontier K = frontier K' ∧ f '' frontier O = frontier O') ∨
      (f '' frontier K = frontier O' ∧ f '' frontier O = frontier K')) :
    extWidth volume (loopFamily (O' \ K') K' O') = extWidth volume (loopFamily (O \ K) K O) := by
  have hinner : frontier K ⊆ closure O \ interior K := fun _ hz =>
    ⟨subset_closure (hKO (hK.frontier_subset hz)), hz.2⟩
  have houter : frontier O ⊆ closure O \ interior K := fun _ hz =>
    ⟨hz.1, fun h => (show _ ∉ O from (hO.frontier_eq ▸ hz).2) (hKO (interior_subset h))⟩
  have hunion : f '' (frontier K ∪ frontier O) = frontier K' ∪ frontier O' := by
    rw [image_union]
    rcases hends with ⟨hi, ho⟩ | ⟨hi, ho⟩ <;> simp only [hi, ho, union_comm]
  have hopen : f '' (O \ K) = O' \ K' := by
    rw [openRing_eq_diff_frontiers hK hO, openRing_eq_diff_frontiers hK' hO',
      (hgf.injOn.mono hA).image_sdiff_subset (union_subset hinner houter), hring, hunion]
  have hopenΩ : O \ K ⊆ Ω := fun _ hz => hA ⟨subset_closure hz.1, fun h => hz.2 (interior_subset h)⟩
  have hopenΩ' : O' \ K' ⊆ Ω' := fun _ hz => hA' ⟨subset_closure hz.1, fun h => hz.2 (interior_subset h)⟩
  have forward {S T : Set ℂ} (he : f '' S = T) : MapsTo f S T := mapsTo_iff_image_subset.mpr he.le
  have backward {S T : Set ℂ} (hs : S ⊆ Ω) (he : f '' S = T) : MapsTo g T S :=
    (hgf.mono hs).mapsTo he.ge
  obtain ⟨qf, qg⟩ := Foundations.Hyp.qcEmbedding_one_of_biholomorphic hΩ hΩ' hf hg
    hfmap hgmap hgf hfg
  apply le_antisymm
  · apply extWidth_annular_le qg hgm hopenΩ' (backward hopenΩ hopen) hK' hO' hK hO hKO
      (hf.continuousOn.mono hA) (hgf.mono hA)
    exact hends.imp (fun e => ⟨forward e.1, forward e.2⟩) (fun e => ⟨forward e.1, forward e.2⟩)
  · apply extWidth_annular_le qf hfm hopenΩ (forward hopen) hK hO hK' hO' hKO'
      (hg.continuousOn.mono hA') (hfg.mono hA')
    exact hends.imp (fun e => ⟨backward (hinner.trans hA) e.1, backward (houter.trans hA) e.2⟩)
      (fun e => ⟨backward (houter.trans hA) e.2, backward (hinner.trans hA) e.1⟩)

end MLC.Research
