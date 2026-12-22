import Mlc.Foundations.FQcCurve
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Simple subarcs in traces of finite length

We minimize the closed set of retained parameters under inclusion. The defining
intermediate value property survives nested intersections by compactness and
survives deletion of the interior of any loop. The resulting trace is parametrized
by the Hausdorff length already visited. For the general path-to-arc theorem see
J. Brazas, *Constructing arcs from paths using Zorn's Lemma*, arXiv:2207.07242v1,
Theorem 1.
-/

namespace MLC.Foundations.Qc

open Set Metric Filter Topology MeasureTheory ENNReal

noncomputable section

/-- Every intermediate value of a continuous real test is attained at a retained time. -/
private def RetainsIntervals (p : ℝ → ℂ) (C : Set ℝ) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a ≤ b → ∀ q : ℂ → ℝ, Continuous q →
    Icc (q (p a)) (q (p b)) ⊆ (q ∘ p) '' (C ∩ Icc a b)

private lemma RetainsIntervals.erase {p : ℝ → ℂ} {C : Set ℝ} (h : RetainsIntervals p C)
    {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) (he : p a = p b) :
    RetainsIntervals p (C \ Ioo a b) := by
  intro s hs t ht hst q hq v hv
  by_cases hleft : t ≤ a
  · obtain ⟨u, ⟨hu, hi⟩, hv⟩ := h s hs.1 t ht.1 hst q hq hv
    exact ⟨u, ⟨⟨hu, fun hu' => (hi.2.trans hleft).not_gt hu'.1⟩, hi⟩, hv⟩
  by_cases hright : b ≤ s
  · obtain ⟨u, ⟨hu, hi⟩, hv⟩ := h s hs.1 t ht.1 hst q hq hv
    exact ⟨u, ⟨⟨hu, fun hu' => (hright.trans hi.1).not_gt hu'.2⟩, hi⟩, hv⟩
  have hs' : s ≤ a := le_of_not_gt fun hsa => hs.2 ⟨hsa, lt_of_not_ge hright⟩
  have ht' : b ≤ t := le_of_not_gt fun htb => ht.2 ⟨lt_of_not_ge hleft, htb⟩
  by_cases hva : v ≤ q (p a)
  · obtain ⟨u, ⟨hu, hi⟩, huv⟩ := h s hs.1 a ha hs' q hq ⟨hv.1, hva⟩
    exact ⟨u, ⟨⟨hu, fun h' => hi.2.not_gt h'.1⟩, hi.1, hi.2.trans (le_of_not_ge hleft)⟩, huv⟩
  · obtain ⟨u, ⟨hu, hi⟩, huv⟩ := h b hb t ht.1 ht' q hq ⟨he ▸ le_of_not_ge hva, hv.2⟩
    exact ⟨u, ⟨⟨hu, fun h' => hi.1.not_gt h'.2⟩, (le_of_not_ge hright).trans hi.1, hi.2⟩, huv⟩

private lemma exists_minimal_times {p : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1)) :
    ∃ C ⊆ Icc (0 : ℝ) 1, IsClosed C ∧ 0 ∈ C ∧ 1 ∈ C ∧ RetainsIntervals p C ∧
      ∀ a ∈ C, ∀ b ∈ C, p a = p b → Disjoint C (Ioo a b) := by
  classical
  let S : Set (Set ℝ) := {C | C ⊆ Icc 0 1 ∧ IsClosed C ∧ 0 ∈ C ∧ 1 ∈ C ∧ RetainsIntervals p C}
  have hI : Icc 0 1 ∈ S := by
    refine ⟨Subset.rfl, isClosed_Icc, by simp, by simp, ?_⟩
    intro a ha b hb hab q hq
    have hs : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1 hb.2
    rw [inter_eq_right.mpr hs]
    exact intermediate_value_Icc hab (hq.comp_continuousOn (hp.mono hs))
  -- In a chain, the compact sets of witnesses for a fixed intermediate value are nested.
  have bounds : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ L ∈ S, ∀ A ∈ c, L ⊆ A := by
    intro c hc hchain hne
    let : Nonempty c := hne.to_subtype
    obtain ⟨C₀, hC₀⟩ := hne
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hC₀).trans (hc hC₀).1,
      isClosed_sInter fun C hC => (hc hC).2.1,
      mem_sInter.mpr fun C hC => (hc hC).2.2.1,
      mem_sInter.mpr fun C hC => (hc hC).2.2.2.1, ?_⟩, fun _ => sInter_subset_of_mem⟩
    intro a ha b hb hab q hq v hv
    let K := Icc a b ∩ (q ∘ p) ⁻¹' {v}
    have hsub : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc
      ((hc hC₀).1 (ha _ hC₀)).1 ((hc hC₀).1 (hb _ hC₀)).2
    have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
      ((hq.comp_continuousOn (hp.mono hsub)).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_singleton) inter_subset_left
    let T (i : c) := (i : Set ℝ) ∩ K
    have hdir : Directed (· ⊇ ·) T := by
      intro i j
      rcases hchain.total i.2 j.2 with hij | hji
      · exact ⟨i, Subset.rfl, inter_subset_inter_left _ hij⟩
      · exact ⟨j, inter_subset_inter_left _ hji, Subset.rfl⟩
    have hneT (i : c) : (T i).Nonempty := by
      obtain ⟨u, ⟨hu, hi⟩, huv⟩ := (hc i.2).2.2.2.2 a (ha _ i.2) b (hb _ i.2) hab q hq hv
      exact ⟨u, hu, hi, huv⟩
    have hcp (i : c) : IsCompact (T i) := hK.inter_left (hc i.2).2.1
    obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed T
      hdir hneT hcp (fun i => (hcp i).isClosed)
    have hu' := mem_iInter.mp hu
    exact ⟨u, ⟨fun C hC => (hu' ⟨C, hC⟩).1, (hu' ⟨C₀, hC₀⟩).2.1⟩, (hu' ⟨C₀, hC₀⟩).2.2⟩
  obtain ⟨C, hCI, hm⟩ := zorn_superset_nonempty S bounds _ hI
  obtain ⟨_, hc, h0, h1, hret⟩ := hm.prop
  refine ⟨C, hCI, hc, h0, h1, hret, fun a ha b hb he => ?_⟩
  have hcut : C \ Ioo a b ∈ S := ⟨sdiff_subset.trans hCI, hc.sdiff isOpen_Ioo,
    ⟨h0, fun h => (hCI ha).1.not_gt h.1⟩, ⟨h1, fun h => (hCI hb).2.not_gt h.2⟩,
    hret.erase ha hb he⟩
  exact disjoint_left.mpr fun _ ht => (hm.le_of_le hcut sdiff_subset ht).2

/-- The retained trace visited up to time `t`. -/
private def prefixTrace (p : ℝ → ℂ) (C : Set ℝ) (t : ℝ) := p '' (C ∩ Iic t)

private lemma continuous_prefix_length {p : ℝ → ℂ} {C : Set ℝ} (hC : IsCompact C)
    (hp : ContinuousOn p C) (hf : μH[1] (p '' C) ≠ ⊤) :
    Continuous fun t => (μH[1] (prefixTrace p C t)).toReal := by
  have := Measure.nullSingletonClass_hausdorff (X := ℂ) (d := 1) zero_lt_one
  have hsub (s : ℝ) : prefixTrace p C s ⊆ p '' C := image_mono inter_subset_left
  have hm (s : ℝ) : MeasurableSet (prefixTrace p C s) :=
    ((hC.inter_right isClosed_Iic).image_of_continuousOn (hp.mono inter_subset_left)).isClosed.measurableSet
  refine continuous_iff_continuousAt.mpr fun t => (ENNReal.tendsto_toReal
    (ne_top_of_le_ne_top hf (measure_mono (hsub t)))).comp ?_
  apply tendsto_measure_of_ae_tendsto_indicator (𝓝 t) (hm t) hm
    (hC.image_of_continuousOn hp).isClosed.measurableSet hf (Eventually.of_forall hsub)
  -- Away from the point at the cut, membership is locally constant in the cut time.
  filter_upwards [Measure.ae_ne μH[1] (p t)] with z hzt
  by_cases hz : z ∈ p '' C
  · obtain ⟨u, hu, huz⟩ := hz
    have hK := hC.of_isClosed_subset (hp.preimage_isClosed_of_isClosed hC.isClosed
      (isClosed_singleton (x := z))) inter_subset_left
    obtain ⟨a, ha, hmin⟩ := hK.exists_isLeast ⟨u, hu, huz⟩
    have he (s : ℝ) : z ∈ prefixTrace p C s ↔ a ≤ s := by
      constructor
      · rintro ⟨b, ⟨hb, hbs⟩, he⟩
        exact (hmin ⟨hb, he⟩).trans hbs
      · intro has
        exact ⟨a, ⟨ha.1, has⟩, ha.2⟩
    have hat : a ≠ t := fun e => hzt (e ▸ (show p a = z from ha.2).symm)
    rcases lt_or_gt_of_ne hat with h | h
    · filter_upwards [lt_mem_nhds h] with s hs
      simp [he, h.le, hs.le]
    · filter_upwards [gt_mem_nhds h] with s hs
      simp [he, h.not_ge, hs.not_ge]
  · exact Eventually.of_forall fun s => iff_of_false (fun hs => hz (hsub s hs))
      (fun ht => hz (hsub t ht))

private lemma dist_le_prefix_length_sub {p : ℝ → ℂ} {C : Set ℝ} (hC : IsCompact C)
    (hp : ContinuousOn p C) (hf : μH[1] (p '' C) ≠ ⊤) (hret : RetainsIntervals p C)
    (hgap : ∀ a ∈ C, ∀ b ∈ C, p a = p b → Disjoint C (Ioo a b))
    {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≤ b) :
    dist (p a) (p b) ≤ (μH[1] (prefixTrace p C b)).toReal - (μH[1] (prefixTrace p C a)).toReal := by
  have := Measure.nullSingletonClass_hausdorff (X := ℂ) (d := 1) zero_lt_one
  let T := p '' (C ∩ Icc a b)
  let q := dist (p a)
  have hLip : LipschitzWith 1 q := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [q, Real.dist_eq, dist_comm (p a)] using abs_dist_sub_le x y (p a)
  have hproj : Icc 0 (dist (p a) (p b)) ⊆ q '' T := by
    change Icc 0 (dist (p a) (p b)) ⊆ q '' (p '' (C ∩ Icc a b))
    rw [← image_comp]
    simpa only [q, dist_self] using hret a ha b hb hab q hLip.continuous
  have hlen : ENNReal.ofReal (dist (p a) (p b)) ≤ μH[1] T := by
    calc _ = μH[1] (Icc 0 (dist (p a) (p b))) := by simp [hausdorffMeasure_real, Real.volume_Icc]
         _ ≤ μH[1] (q '' T) := measure_mono hproj
         _ ≤ _ := by simpa using hLip.hausdorffMeasure_image_le (d := 1) zero_le_one T
  have hm : MeasurableSet T :=
    ((hC.inter_right isClosed_Icc).image_of_continuousOn (hp.mono inter_subset_left)).isClosed.measurableSet
  -- A point visited on both sides of the cut must be the point at the cut itself.
  have hinter : prefixTrace p C a ∩ T ⊆ {p a} := by
    rintro _ ⟨⟨s, ⟨hs, hsa⟩, rfl⟩, u, ⟨hu, hau, -⟩, he⟩
    change s ≤ a at hsa
    rcases hsa.eq_or_lt with rfl | hsa
    · rfl
    rcases hau.eq_or_lt with rfl | hau
    · exact he.symm
    exact (disjoint_left.mp (hgap s hs u hu he.symm) ha ⟨hsa, hau⟩).elim
  have hsum : μH[1] (prefixTrace p C a) + ENNReal.ofReal (dist (p a) (p b)) ≤
      μH[1] (prefixTrace p C b) := by
    refine (add_le_add_right hlen _).trans ?_
    rw [← measure_union_add_inter _ hm, measure_mono_null hinter (measure_singleton _), add_zero]
    exact measure_mono (union_subset (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hab)))
      (image_mono (inter_subset_inter_right _ Icc_subset_Iic_self)))
  have hfin (s : ℝ) : μH[1] (prefixTrace p C s) ≠ ⊤ :=
    ne_top_of_le_ne_top hf (measure_mono (image_mono inter_subset_left))
  have := ENNReal.toReal_mono (hfin b) hsum
  rwa [ENNReal.toReal_add (hfin a) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal dist_nonneg,
    add_comm, ← le_sub_iff_add_le] at this

private lemma exists_subarc_endpoints {p : ℝ → ℂ} (hp : ContinuousOn p (Icc 0 1))
    (hf : μH[1] (trace p) ≠ ⊤) (hne : p 0 ≠ p 1) :
    ∃ δ : ℝ → ℂ, IsRectifiable δ ∧ InjOn δ (Icc 0 1) ∧
      δ 0 = p 0 ∧ δ 1 = p 1 ∧ trace δ ⊆ trace p := by
  classical
  obtain ⟨C, hCI, hclosed, h0, h1, hret, hgap⟩ := exists_minimal_times hp
  have hc := isCompact_Icc.of_isClosed_subset hclosed hCI
  have hfc := ne_top_of_le_ne_top hf (measure_mono (image_mono hCI))
  let L := fun t => (μH[1] (prefixTrace p C t)).toReal
  have hL : Continuous L := continuous_prefix_length hc (hp.mono hCI) hfc
  have hstep {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≤ b) :
      dist (p a) (p b) ≤ L b - L a :=
    dist_le_prefix_length_sub hc (hp.mono hCI) hfc hret hgap ha hb hab
  have hdist {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) : dist (p a) (p b) ≤ dist (L a) (L b) := by
    rcases le_total a b with hab | hba
    · rw [dist_comm (L a), Real.dist_eq]
      exact (hstep ha hb hab).trans (le_abs_self _)
    · rw [dist_comm (p a), Real.dist_eq]
      exact (hstep hb ha hba).trans (le_abs_self _)
  have same {a b : ℝ} (ha : a ∈ C) (hb : b ∈ C) (hab : a ≤ b) (he : p a = p b) :
      L a = L b := by
    suffices prefixTrace p C a = prefixTrace p C b by simp only [L, this]
    refine Subset.antisymm (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.mpr hab))) ?_
    rintro _ ⟨u, ⟨hu, hub⟩, rfl⟩
    by_cases hua : u ≤ a
    · exact ⟨u, ⟨hu, hua⟩, rfl⟩
    have hue : u = b := (show u ≤ b from hub).eq_of_not_lt fun hl =>
      disjoint_left.mp (hgap a ha b hb he) hu ⟨lt_of_not_ge hua, hl⟩
    exact ⟨a, ⟨ha, mem_Iic.mpr le_rfl⟩, hue ▸ he⟩
  have hpos : 0 < L 1 - L 0 := (dist_pos.mpr hne).trans_le (hstep h0 h1 zero_le_one)
  let v := fun t : ℝ => L 0 + t * (L 1 - L 0)
  have v0 : v 0 = L 0 := by simp [v]
  have v1 : v 1 = L 1 := by simp [v]
  -- A cut in a gap has the same prefix as the greatest retained time before it.
  have chooseTime (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ∃ s ∈ C, L s = v t := by
    have hv : v t ∈ Icc (L 0) (L 1) := by
      constructor <;> dsimp [v] <;> nlinarith [ht.1, ht.2, hpos]
    obtain ⟨s, hs, hsv⟩ := intermediate_value_Icc zero_le_one hL.continuousOn hv
    obtain ⟨a, ⟨ha, has⟩, hmax⟩ := (hc.inter_right isClosed_Iic).exists_isGreatest
      (show (C ∩ Iic s).Nonempty from ⟨0, h0, hs.1⟩)
    have he : C ∩ Iic s = C ∩ Iic a :=
      Subset.antisymm (fun u hu => ⟨hu.1, hmax hu⟩)
        (inter_subset_inter_right _ (Iic_subset_Iic.mpr has))
    exact ⟨a, ha, (show L a = L s by simp only [L, prefixTrace, he]).trans hsv⟩
  choose! σ hσ htime using chooseTime
  let δ := p ∘ σ
  have hmet {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) : dist (δ s) (δ t) ≤ dist (v s) (v t) := by
    simpa only [δ, Function.comp_apply, htime _ hs, htime _ ht] using hdist (hσ _ hs) (hσ _ ht)
  have hcont : ContinuousOn δ (Icc 0 1) := by
    have hv : Continuous v := by dsimp [v]; fun_prop
    intro t ht
    apply Metric.continuousWithinAt_iff.mpr
    intro ε hε
    obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp (hv.continuousAt (x := t)) ε hε
    exact ⟨r, hr, fun s hs hst => (hmet hs ht).trans_lt (h hst)⟩
  have hinj : InjOn δ (Icc 0 1) := by
    intro s hs t ht he
    have hl : L (σ s) = L (σ t) := (le_total (σ s) (σ t)).elim
      (fun h => same (hσ _ hs) (hσ _ ht) h he) (fun h => (same (hσ _ ht) (hσ _ hs) h he.symm).symm)
    rw [htime s hs, htime t ht] at hl
    exact mul_right_cancel₀ hpos.ne' (add_left_cancel hl)
  have hend {t : ℝ} (ht : t ∈ Icc 0 1) (hct : t ∈ C) (hvt : v t = L t) : δ t = p t := by
    apply dist_le_zero.mp
    simpa only [δ, Function.comp_apply, htime t ht, hvt, dist_self] using hdist (hσ t ht) hct
  have htrace : trace δ ⊆ trace p := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨σ t, hCI (hσ t ht), rfl⟩
  exact ⟨δ, ⟨⟨hcont, hinj.mono Ico_subset_Icc_self⟩, ne_top_of_le_ne_top hf (measure_mono htrace)⟩,
    hinj, hend (by simp) h0 v0, hend (by simp) h1 v1, htrace⟩

/-- Two distinct points on a continuous trace of finite Hausdorff length are joined
inside it by an arc, injective on the entire closed parameter interval. -/
theorem exists_rectifiable_simple_subarc {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1))
    (hfin : μH[1] (trace γ) ≠ ⊤) {x y : ℂ} (hx : x ∈ trace γ) (hy : y ∈ trace γ) (hne : x ≠ y) :
    ∃ δ : ℝ → ℂ, IsRectifiable δ ∧ InjOn δ (Icc 0 1) ∧
      δ 0 = x ∧ δ 1 = y ∧ trace δ ⊆ trace γ := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  let l := AffineMap.lineMap a b (k := ℝ)
  have hl : MapsTo l (Icc 0 1) (Icc 0 1) := fun _ ht => (convex_Icc _ _).lineMap_mem ha hb ht
  have hc : Continuous l := by simp only [l]; fun_prop
  have hsub : trace (γ ∘ l) ⊆ trace γ := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨l t, hl ht, rfl⟩
  obtain ⟨δ, hδ, hi, h₀, h₁, ht⟩ := exists_subarc_endpoints (hγ.comp hc.continuousOn hl)
    (ne_top_of_le_ne_top hfin (measure_mono hsub)) (by simpa [l] using hne)
  exact ⟨δ, hδ, hi, by simpa [l] using h₀, by simpa [l] using h₁, ht.trans hsub⟩

end

end MLC.Foundations.Qc
