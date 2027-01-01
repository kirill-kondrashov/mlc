import MlcUnconditional.MarkedLine

/-!
# Disjoint representatives of wide families

For stage 4 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal, no hyperbolic geometry, and no topology of the domain.

* `width_meeting_le`: the arcs that meet a set of diameter at most `2 d`, and have diameter at least `d` themselves, have width at most `81 π`.
* **`exists_disjoint`**: finitely many families of compact arcs, `N` of them, each of width more than `81 π N`, have pairwise disjoint representatives. Take an arc of almost the smallest diameter, drop the arcs that meet it, and go on.
* `Bridges G A B`: the paths from `A` to `B` whose inner part is in `G`; their width is at most that of `joining G A B`.

This replaces the non-intersection principle for geodesics in a hyperbolic surface: that arcs of two wide classes do not cross follows from the size of the arcs alone.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Research

noncomputable section

/-- **Arcs that meet a set of comparable size.** -/
theorem width_meeting_le {S : Set ℂ} {d : ℝ} (hd : 0 < d) (hS : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 2 * d) {𝒯 : Set (Set ℂ)} (h : ∀ T ∈ 𝒯, (T ∩ S).Nonempty ∧ ∃ x ∈ T, ∃ y ∈ T, d ≤ dist x y) : width 𝒯 ≤ ENNReal.ofReal (81 * π) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨m, hm⟩
  · refine (width_local_le (m := 0) (r := 2 * d) (g := d / 4) (by positivity) fun T hT _ => ?_).trans ?_
    · obtain ⟨⟨x, -, hx⟩, -⟩ := h T hT; exact hx.elim
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); field_simp; norm_num
  · refine (width_local_le (m := m) (r := 2 * d) (g := d / 4) (by positivity) fun T hT _ => ?_).trans ?_
    · obtain ⟨⟨w, hw, hwS⟩, x, hx, y, hy, hxy⟩ := h T hT
      have hwm : w ∈ closedBall m (2 * d) := mem_closedBall.2 (hS w hwS m hm)
      rcases le_total (d / 2) (dist x w) with h1 | h1
      · exact ⟨x, subset_closure hx, w, subset_closure hw, hwm, by linarith⟩
      · refine ⟨y, subset_closure hy, w, subset_closure hw, hwm, ?_⟩
        linarith [dist_triangle x w y, dist_comm w y]
    · refine ENNReal.ofReal_le_ofReal (le_of_eq ?_); field_simp; norm_num

/-- A family of positive width has an arc. -/
lemma exists_arc {𝒯 : Set (Set ℂ)} (h : 0 < width 𝒯) : ∃ T ∈ 𝒯, IsArc T := by
  by_contra hno
  push Not at hno
  refine h.ne' (le_antisymm ((width_le_rhoArea (ρ := 0) measurable_const fun T hT hTa => absurd hTa (hno T hT)).trans ?_) zero_le)
  simp [rhoArea]

/-- The diameter of a compact set is a distance. -/
lemma exists_dist_eq_diam {T : Set ℂ} (hT : IsCompact T) (hne : T.Nonempty) : ∃ x ∈ T, ∃ y ∈ T, dist x y = diam T := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (hT.prod hT).exists_isMaxOn (hne.prod hne) continuous_dist.continuousOn
  exact ⟨x, hx, y, hy, le_antisymm (dist_le_diam_of_mem hT.isBounded hx hy) (diam_le_of_forall_dist_le dist_nonneg fun u hu v hv => hmax (mk_mem_prod hu hv))⟩

/-- **Wide families have pairwise disjoint representatives.** -/
theorem exists_disjoint {ι : Type*} [DecidableEq ι] {ε : ℝ} (hε : 0 < ε) (s : Finset ι) (F : ι → Set (Set ℂ)) (hF : ∀ i ∈ s, ∀ T ∈ F i, IsCompact T ∧ ε ≤ diam T) (hw : ∀ i ∈ s, s.card * ENNReal.ofReal (81 * π) < width (F i)) :
    ∃ T : ι → Set ℂ, (∀ i ∈ s, T i ∈ F i ∧ IsArc (T i)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (T i) (T j) := by
  induction hn : s.card generalizing s F with
  | zero =>
    rw [Finset.card_eq_zero] at hn
    subst hn
    exact ⟨fun _ => ∅, by simp, by simp⟩
  | succ n ih =>
    -- an arc of almost the smallest diameter
    set D : Set ℝ := {t | ∃ i ∈ s, ∃ T ∈ F i, IsArc T ∧ diam T = t} with hD
    have hDb : ∀ t ∈ D, ε ≤ t := by rintro _ ⟨i, hi, T, hT, -, rfl⟩; exact (hF i hi T hT).2
    have hDne : D.Nonempty := by
      obtain ⟨i, hi⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨T, hT, hTa⟩ := exists_arc (zero_le.trans_lt (hw i hi))
      exact ⟨_, i, hi, T, hT, hTa, rfl⟩
    have hdε : ε ≤ sInf D := le_csInf hDne hDb
    have hd0 : 0 < sInf D := hε.trans_le hdε
    obtain ⟨_, ⟨i₀, hi₀, T₀, hT₀, hTa₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hDne (show sInf D < 2 * sInf D by linarith)
    have hT₀c := (hF i₀ hi₀ T₀ hT₀).1
    -- the arcs that meet it are few
    set F' : ι → Set (Set ℂ) := fun j => {T | T ∈ F j ∧ IsArc T ∧ Disjoint T T₀} with hF'
    have hcard : (s.erase i₀).card = n := by rw [Finset.card_erase_of_mem hi₀, hn]; rfl
    have hw' : ∀ j ∈ s.erase i₀, (s.erase i₀).card * ENNReal.ofReal (81 * π) < width (F' j) := by
      intro j hj
      have hjs := Finset.mem_of_mem_erase hj
      have h1 : width (F j) ≤ width (F' j) + ENNReal.ofReal (81 * π) := by
        refine (width_le_of_overflow (𝒮 := F' j ∪ {T | T ∈ F j ∧ IsArc T ∧ (T ∩ T₀).Nonempty}) fun T hT hTa => ⟨T, ?_, hTa, Subset.rfl⟩).trans ((width_union_le _ _).trans (add_le_add_right (width_meeting_le hd0 (fun x hx y hy => (dist_le_diam_of_mem hT₀c.isBounded hx hy).trans hlt.le) ?_) _))
        · by_cases h : Disjoint T T₀
          · exact .inl ⟨hT, hTa, h⟩
          · exact .inr ⟨hT, hTa, not_disjoint_iff_nonempty_inter.1 h⟩
        · rintro T ⟨hT, hTa, hne⟩
          have hTc := (hF j hjs T hT).1
          have h2 : sInf D ≤ diam T := csInf_le ⟨ε, hDb⟩ ⟨j, hjs, T, hT, hTa, rfl⟩
          obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_diam hTc hne.left
          exact ⟨hne, x, hx, y, hy, h2.trans_eq hxy.symm⟩
      have h2 := hw j hjs
      rw [hn, Nat.cast_succ, add_mul, one_mul] at h2
      rw [hcard]
      exact lt_of_add_lt_add_right (h2.trans_le h1)
    obtain ⟨T, t1, t2⟩ := ih (s.erase i₀) F' (fun j hj T hT => hF j (Finset.mem_of_mem_erase hj) T hT.1) hw' hcard
    refine ⟨fun j => if j = i₀ then T₀ else T j, fun j hj => ?_, fun i hi j hj hij => ?_⟩
    · by_cases h : j = i₀
      · simp only [h, ite_true]; exact ⟨hT₀, hTa₀⟩
      · simp only [h, ite_false]
        obtain ⟨⟨h1, -, -⟩, h2⟩ := t1 j (Finset.mem_erase.2 ⟨h, hj⟩)
        exact ⟨h1, h2⟩
    · by_cases h : i = i₀ <;> by_cases h' : j = i₀
      · exact absurd (h.trans h'.symm) hij
      · simp only [h, h', ite_true, ite_false]
        exact (t1 j (Finset.mem_erase.2 ⟨h', hj⟩)).1.2.2.symm
      · simp only [h, h', ite_true, ite_false]
        exact (t1 i (Finset.mem_erase.2 ⟨h, hi⟩)).1.2.2
      · simp only [h, h', ite_false]
        exact t2 i (Finset.mem_erase.2 ⟨h, hi⟩) j (Finset.mem_erase.2 ⟨h', hj⟩) hij

/-- **The paths from `A` to `B` through `G`.** -/
def Bridges (G A B : Set ℂ) : Set (Set ℂ) := {T | ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ T = γ '' Icc 0 1 ∧ γ 0 ∈ A ∧ γ 1 ∈ B ∧ γ '' Ioo 0 1 ⊆ G}

lemma Bridges.isCompact {G A B T : Set ℂ} (h : T ∈ Bridges G A B) : IsCompact T := by
  obtain ⟨γ, h1, rfl, -⟩ := h; exact isCompact_Icc.image_of_continuousOn h1

lemma Bridges.symm {G A B T : Set ℂ} (h : T ∈ Bridges G A B) : T ∈ Bridges G B A := by
  obtain ⟨γ, h1, rfl, h2, h3, h4⟩ := h
  have hm : MapsTo (fun t : ℝ => 1 - t) (Icc 0 1) (Icc 0 1) := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨fun t => γ (1 - t), h1.comp (by fun_prop) hm, ?_, by simpa using h3, by simpa using h2, ?_⟩
  · ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, hm ht, by simp⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, hm ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩; exact h4 ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

lemma bridges_comm (G A B : Set ℂ) : Bridges G A B = Bridges G B A := Subset.antisymm (fun _ => Bridges.symm) fun _ => Bridges.symm

lemma Bridges.ends {G A B T : Set ℂ} (h : T ∈ Bridges G A B) : (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty ∧ T ⊆ A ∪ B ∪ G := by
  obtain ⟨γ, h1, rfl, h2, h3, h4⟩ := h
  refine ⟨⟨_, ⟨0, by simp, rfl⟩, h2⟩, ⟨_, ⟨1, by simp, rfl⟩, h3⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.1 with rfl | h5
  · exact .inl (.inl h2)
  rcases eq_or_lt_of_le ht.2 with rfl | h6
  · exact .inl (.inr h3)
  · exact .inr (h4 ⟨t, ⟨h5, h6⟩, rfl⟩)

/-- The part of a path without its second end. -/
lemma Bridges.exists_half {G A B T : Set ℂ} (h : T ∈ Bridges G A B) (hAB : Disjoint A B) (hG : Disjoint G B) : IsPreconnected (T \ B) ∧ ((T \ B) ∩ A).Nonempty := by
  obtain ⟨γ, h1, rfl, h2, h3, h4⟩ := h
  have e : γ '' Icc 0 1 \ B = γ '' {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∉ B} := by
    ext z; constructor
    · rintro ⟨⟨t, ht, rfl⟩, hz⟩; exact ⟨t, ⟨ht, hz⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hz⟩, rfl⟩; exact ⟨⟨t, ht, rfl⟩, hz⟩
  have e' : {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∉ B} = Ico 0 1 := by
    ext t; constructor
    · rintro ⟨ht, hz⟩
      exact ⟨ht.1, lt_of_le_of_ne ht.2 fun e => hz (e ▸ h3)⟩
    · rintro ⟨ht0, ht1⟩
      refine ⟨⟨ht0, ht1.le⟩, ?_⟩
      rcases eq_or_lt_of_le ht0 with rfl | h5
      · exact disjoint_left.1 hAB h2
      · exact disjoint_left.1 hG (h4 ⟨t, ⟨h5, ht1⟩, rfl⟩)
  refine ⟨?_, ⟨γ 0, ⟨⟨0, by simp, rfl⟩, disjoint_left.1 hAB h2⟩, h2⟩⟩
  rw [e, e']
  exact isPreconnected_Ico.image _ (h1.mono Ico_subset_Icc_self)

/-- The paths are not wider than the connected sets. -/
theorem width_bridges_le (G A B : Set ℂ) : width (Bridges G A B) ≤ width (joining G A B) := by
  refine width_le_of_overflow fun T hT hTa => ?_
  obtain ⟨γ, h1, rfl, h2, h3, h4⟩ := hT
  have hs : γ '' Ioo 0 1 ⊆ γ '' Icc 0 1 := image_mono Ioo_subset_Icc_self
  have hcl : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure (γ '' Ioo 0 1) := fun t ht => by
    have h5 : ContinuousWithinAt γ (Ioo 0 1) t := (h1 t ht).mono Ioo_subset_Icc_self
    exact h5.mem_closure_image (by rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  refine ⟨_, ⟨h4, ⟨_, hcl 0 (by simp), h2⟩, _, hcl 1 (by simp), h3⟩, ⟨?_, isPreconnected_Ioo.image _ (h1.mono Ioo_subset_Icc_self), ?_⟩, hs⟩
  · have : LocallyCompactSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyCompactSpace
    have h6 : IsSigmaCompact (Ioo (0 : ℝ) 1) := isSigmaCompact_iff_sigmaCompactSpace.2 inferInstance
    exact h6.image_of_continuousOn (h1.mono Ioo_subset_Icc_self)
  · have := hTa.sigmaFinite
    exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono hs le_rfl)

end

end MLC.Waves
