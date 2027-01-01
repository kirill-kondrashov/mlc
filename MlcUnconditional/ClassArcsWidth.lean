import MlcUnconditional.ClassCounts

/-!
# The width of a class is carried by simple closed arcs

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

* `HoledDomain`: a bounded domain with at least three holes, no hole preferred. **`HoledDomain.width_narrow_le`**: all simple closed arcs between holes that are not trivial and belong to classes of width at most `M` have width at most `27 k (M + 81 π)`, for `k` holes.
* **`HoledDomain.pathWidth_le`**: the width of a class is at most the width of its simple closed arcs, plus `classError`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Research MLC.Foundations MLC.Foundations.Riem MLC.Covering

noncomputable section

variable {Y A B : Set ℂ} {γ γ' γ₀ : ℝ → ℂ} {P P₁ P₂ : ℂ → ℂ} {m n : Moebius}

/-! ### Reversed paths -/

lemma HasMarks.reverse (h : HasMarks P P₁ P₂ γ m n) : HasMarks P P₂ P₁ (rev γ) n m := by
  obtain ⟨σ, h1, h2, h3, h4, h5⟩ := h
  exact ⟨rev σ, h1.reverse, h3, h2, h5, by rwa [rev_rev]⟩

lemma crossWidth_comm (m n : Moebius) : crossWidth m n = crossWidth n m := by
  have key : ∀ m n : Moebius, crossing m n ⊆ crossing n m := by
    rintro m n _ ⟨σ, h1, h2, h3, h4, rfl⟩
    exact ⟨rev σ, h1.comp (by fun_prop) fun _ ht => mem_rev ht, fun _ ht => h2 (mem_rev ht), h4, by rwa [rev_rev], (image_rev σ).symm⟩
  rw [crossWidth, crossWidth, (key m n).antisymm (key n m)]

/-- **The width does not depend on the direction.** -/
theorem pathWidth_rev (Y A B : Set ℂ) (γ : ℝ → ℂ) : pathWidth Y B A (rev γ) = pathWidth Y A B γ := by
  have key : ∀ (A B : Set ℂ) (γ : ℝ → ℂ), pathWidth Y A B γ ≤ pathWidth Y B A (rev γ) := fun A B γ =>
    iSup_le fun P => iSup_le fun P₁ => iSup_le fun P₂ => iSup_le fun m => iSup_le fun n => iSup_le fun ⟨h1, h2, h3, h4⟩ => by
      rw [crossWidth_comm]
      exact le_iSup_of_le P (le_iSup_of_le P₂ (le_iSup_of_le P₁ (le_iSup_of_le n (le_iSup_of_le m (le_iSup_of_le ⟨h1, h3, h2, h4.reverse⟩ le_rfl)))))
  refine le_antisymm ?_ (key A B γ)
  have := key B A (rev γ)
  rwa [rev_rev] at this

lemma Bridge.image_rev (γ : ℝ → ℂ) : rev γ '' Icc 0 1 = γ '' Icc 0 1 := by
  have h : ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, h t ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨1 - t, h t ht, by simp [rev]⟩

/-! ### No hole preferred -/

/-- A bounded domain with at least three holes, and the annular coverings at the holes. -/
structure HoledDomain {k : ℕ} (Y E₀ : Set ℂ) (K : Fin k → Set ℂ) (z₀ : ℂ) (P : Fin k → ℂ → ℂ) : Prop where
  three : 3 ≤ k
  isOpen : IsOpen Y
  connY : IsPreconnected Y
  compact : ∀ i, IsCompact (K i)
  nonempty : ∀ i, (K i).Nonempty
  off : ∀ i, Disjoint (K i) Y
  disj : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  ringCov : ∀ i, RingCov Y (K i) (P i)
  pieces : Pieces Y E₀ K z₀

namespace HoledDomain

variable {k : ℕ} {E₀ : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ} (H : HoledDomain Y E₀ K z₀ Pa)
include H

/-- The marked covering with any hole over infinity. -/
theorem exists_system : ∃ l : Fin k → ℝ, ∀ i₀ : Fin k, ∃ P₀, HoleSystem Y K Pa l i₀ P₀ := by
  choose l hl using fun i => (H.ringCov i).ring
  refine ⟨l, fun i₀ => exists_holeSystem H.isOpen H.connY H.compact H.nonempty H.off H.disj (fun i => (H.ringCov i).cov) hl i₀ ?_⟩
  have h3 := H.three
  have h2 : 1 < (Finset.univ.erase i₀).card := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h2
  exact ⟨a, b, (Finset.mem_erase.1 ha).1, (Finset.mem_erase.1 hb).1, hab⟩

/-- One of the first three holes is not one of two given ones. -/
lemma exists_third (i j : Fin k) : ∃ q : Fin 3, i ≠ (⟨q, by have := H.three; omega⟩ : Fin k) ∧ j ≠ (⟨q, by have := H.three; omega⟩ : Fin k) := by
  classical
  have h3 := H.three
  set a : Fin 3 → Fin k := fun q => ⟨q, by omega⟩ with ha
  have hai : Function.Injective a := fun x y e => Fin.ext (Fin.mk.inj e)
  by_contra hno
  push Not at hno
  have h6 : (Finset.univ.image a) ⊆ {i, j} := fun x hx => by
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases h : i = a q
    · exact .inl h.symm
    · exact .inr (hno q h).symm
  have h7 := (Finset.card_le_card h6).trans Finset.card_le_two
  rw [Finset.card_image_of_injective _ hai, Finset.card_univ, Fintype.card_fin] at h7
  omega

/-- **The narrow classes** have together a width that is linear in the number of holes. -/
theorem width_narrow_le (M : ℝ≥0∞) : width {T | ∃ (i j : Fin k) (γ : ℝ → ℂ), Bridge Y (K i) (K j) γ ∧ (i = j → ¬ Trivial Y (K i) γ) ∧ pathWidth Y (K i) (K j) γ ≤ M ∧ T = γ '' Icc 0 1} ≤ (27 * k : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) := by
  classical
  obtain ⟨l, hl⟩ := H.exists_system
  choose P₀ S using hl
  have h3 := H.three
  set a : Fin 3 → Fin k := fun q => ⟨q, by omega⟩ with ha
  set 𝒜 : Fin k → Set (Set ℂ) := fun i₀ => {T | ∃ (p : HolePair k i₀) (γ : ℝ → ℂ), Bridge Y (K p.1.1) (K p.1.2) γ ∧ pathWidth Y (K p.1.1) (K p.1.2) γ ≤ M ∧ T = γ '' Icc 0 1} with h𝒜
  set ℬ : Fin k → Set (Set ℂ) := fun i₀ => {T | ∃ (i : Fin k) (γ : ℝ → ℂ), i ≠ i₀ ∧ Bridge Y (K i) (K i) γ ∧ ¬ Trivial Y (K i) γ ∧ pathWidth Y (K i) (K i) γ ≤ M ∧ T = γ '' Icc 0 1} with hℬ
  set c := M + ENNReal.ofReal (81 * Real.pi) with hc
  have hsub : {T | ∃ (i j : Fin k) (γ : ℝ → ℂ), Bridge Y (K i) (K j) γ ∧ (i = j → ¬ Trivial Y (K i) γ) ∧ pathWidth Y (K i) (K j) γ ≤ M ∧ T = γ '' Icc 0 1} ⊆ ⋃ q ∈ (Finset.univ : Finset (Fin 3)), (𝒜 (a q) ∪ ℬ (a q)) := by
    rintro T ⟨i, j, γ, h1, h2, h4, h5⟩
    obtain ⟨q, hq1, hq2⟩ := H.exists_third i j
    refine mem_iUnion₂.2 ⟨q, Finset.mem_univ _, ?_⟩
    rcases lt_trichotomy i j with h | h | h
    · exact .inl ⟨⟨(i, j), h, hq1, hq2⟩, γ, h1, h4, h5⟩
    · subst h; exact .inr ⟨i, γ, hq1, h1, h2 rfl, h4, h5⟩
    · exact .inl ⟨⟨(j, i), h, hq2, hq1⟩, rev γ, h1.reverse, by rw [pathWidth_rev]; exact h4, by rw [Bridge.image_rev]; exact h5⟩
  refine (width_mono hsub).trans ((width_biUnion_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ((9 * k : ℕ) * c) fun q _ => ?_).trans (le_of_eq ?_)))
  · refine (width_union_le _ _).trans ((add_le_add ((S (a q)).width_bridges_le H.pieces M) ((S (a q)).width_loops_le H.pieces M)).trans (le_of_eq ?_))
    push_cast; ring
  · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end HoledDomain

/-! ### Closing the arcs -/

/-- Points do not matter for the width. -/
theorem width_le_of_null {𝒯 𝒮 : Set (Set ℂ)} (h : ∀ T ∈ 𝒯, IsArc T → ∃ S ∈ 𝒮, IsArc S ∧ μH[1] (S \ T) = 0) : width 𝒯 ≤ width 𝒮 := by
  by_cases hw : width 𝒮 = ⊤
  · rw [hw]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  obtain ⟨ρ, hρ, hl, ha⟩ := exists_metric hw (ENNReal.coe_ne_zero.2 hε.ne')
  refine (width_le_rhoArea hρ fun T hT hTa => ?_).trans ha
  obtain ⟨S, h1, h2, h3⟩ := h T hT hTa
  refine (hl S h1 h2).trans (lintegral_mono' (Measure.restrict_mono_ae ?_) le_rfl)
  rw [ae_subset]; exact h3

lemma IsPath.congr (h : IsPath Y A B γ) (e : EqOn γ γ' (Ioo 0 1)) : IsPath Y A B γ' := by
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  exact ⟨h.cont.congr fun t ht => (e ht).symm, fun t ht => by rw [← e ht]; exact h.maps ht, h.first.congr' (by filter_upwards [hI] with t ht; rw [e ht]), h.last.congr' (by filter_upwards [hI] with t ht; rw [rev_eqOn e ht])⟩

lemma SameLifts.congr_left (h : SameLifts P P₁ P₂ γ γ₀) (e : EqOn γ γ' (Ioo 0 1)) : SameLifts P P₁ P₂ γ' γ₀ := by
  obtain ⟨σ₁, σ₂, m, n, h1, h2⟩ := h
  exact ⟨σ₁, σ₂, m, n, ⟨h1.cont, h1.maps, fun t ht => (h1.eq t ht).trans (e ht)⟩, h2⟩

/-- **A simple path of finite length between two closed holes can be closed.** -/
theorem IsPath.exists_bridge (h : IsPath Y A B γ) (hi : InjOn γ (Ioo 0 1)) (hA : IsClosed A) (hAn : A.Nonempty) (hB : IsClosed B) (hBn : B.Nonempty) (hl : μH[1] (γ '' Ioo 0 1) ≠ ⊤) : ∃ γ', Bridge Y A B γ' ∧ EqOn γ γ' (Ioo 0 1) ∧ IsArc (γ' '' Icc 0 1) ∧ μH[1] (γ' '' Icc 0 1 \ γ '' Ioo 0 1) = 0 := by
  obtain ⟨x, hx⟩ := exists_landing h.cont hi hl
  obtain ⟨y, hy⟩ := exists_landing (γ := rev γ) (h.cont.comp (by fun_prop) fun _ ht => mem_rev ht) (fun t ht s hs e => by have := hi (mem_rev ht) (mem_rev hs) e; linarith) (by rwa [image_rev])
  have hxA : x ∈ A := (hA.mem_iff_infDist_zero hAn).2 (tendsto_nhds_unique (((continuous_infDist_pt A).tendsto x).comp hx) h.first)
  have hyB : y ∈ B := (hB.mem_iff_infDist_zero hBn).2 (tendsto_nhds_unique (((continuous_infDist_pt B).tendsto y).comp hy) h.last)
  have hy' : Tendsto γ (𝓝[<] 1) (𝓝 y) := by
    have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => 1 - t := by fun_prop
        have h2 := this.tendsto 1
        rw [sub_self] at h2; exact h2.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : t < 1 := ht
        exact sub_pos.2 this
    exact (hy.comp h1).congr fun t => by simp [rev]
  set δ := extendFrom (Ioo (0 : ℝ) 1) γ with hδ
  have hc : ContinuousOn δ (Icc 0 1) := continuousOn_Icc_extendFrom_Ioo h.cont hx hy'
  have e : EqOn γ δ (Ioo 0 1) := fun t ht => (extendFrom_eq (subset_closure ht) (h.cont t ht)).symm
  have e0 : δ 0 = x := eq_lim_at_left_extendFrom_Ioo one_pos hx
  have e1 : δ 1 = y := eq_lim_at_right_extendFrom_Ioo one_pos hy'
  have hsub : δ '' Icc 0 1 \ γ '' Ioo 0 1 ⊆ {x, y} := by
    rintro _ ⟨⟨t, ht, rfl⟩, h2⟩
    rcases eq_or_lt_of_le ht.1 with h3 | h3
    · left; rw [← h3, e0]
    rcases eq_or_lt_of_le ht.2 with h4 | h4
    · right; rw [h4, e1]; rfl
    · exact absurd ⟨t, ⟨h3, h4⟩, e ⟨h3, h4⟩⟩ h2
  have hnull : μH[1] (δ '' Icc 0 1 \ γ '' Ioo 0 1) = 0 := by
    have : NullSingletonClass (μH[1] : Measure ℂ) := Measure.nullSingletonClass_hausdorff ℂ one_pos
    exact measure_mono_null hsub ((toFinite _).measure_zero _)
  refine ⟨δ, ⟨hc, by rw [e0]; exact hxA, by rw [e1]; exact hyB, fun t ht => by rw [← e ht]; exact h.maps ht, fun t ht s hs h' => hi ht hs (by rw [e ht, e hs]; exact h')⟩, e, ?_, hnull⟩
  refine .of_isCompact (isCompact_Icc.image_of_continuousOn hc) (isPreconnected_Icc.image _ hc) (ne_top_of_le_ne_top hl ?_)
  calc μH[1] (δ '' Icc 0 1) ≤ μH[1] (δ '' Icc 0 1 \ γ '' Ioo 0 1) + μH[1] (γ '' Ioo 0 1) := (measure_mono (by rw [sdiff_union_self]; exact subset_union_left)).trans (measure_union_le _ _)
    _ = μH[1] (γ '' Ioo 0 1) := by rw [hnull, zero_add]

/-! ### The class is carried by its simple closed arcs -/

variable {k : ℕ} {E₀ : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ}

/-- The images of the half circles in the core of a pair of marks. -/
def coreArcs (Q : ℂ → ℂ) (L M : Seg) : Set (Set ℂ) := (fun T => Q '' T) '' (halfCircle ((L.b + M.a) / 2) '' radii 1 L M)

lemma coreArcs_subset {l : Fin k → ℝ} {i₀ : Fin k} {P₀ : ℂ → ℂ} (S : HoleSystem Y K Pa l i₀ P₀) {L M : Seg} : ∀ T ∈ coreArcs (P₀ ∘ uncayley) L M, T ⊆ Y := by
  rintro _ ⟨_, ⟨r, -, rfl⟩, rfl⟩ _ ⟨z, hz, rfl⟩; exact S.cover.halfPlane.2.1 hz.2

/-- **The core carries the class**, up to an absolute constant. -/
theorem HoleSystem.pathWidth_le_core {l : Fin k → ℝ} {i₀ i j : Fin k} {P₀ : ℂ → ℂ} (S : HoleSystem Y K Pa l i₀ P₀) (hi : i ≠ i₀) (hj : j ≠ i₀) {L M : Seg} (hL : L ∈ over₁ (P₀ ∘ uncayley) K i) (hM : M ∈ over₁ (P₀ ∘ uncayley) K j) (hLM : L.Left M) (h : MarksOf P₀ (Pa i) (Pa j) γ₀ L M) :
    pathWidth Y (K i) (K j) γ₀ ≤ width (coreArcs (P₀ ∘ uncayley) L M) + ENNReal.ofReal classError := by
  obtain ⟨σ₀, m, n, l0, hm, hn, b, e, ⟨La, Lb⟩, ⟨Ma, Mb⟩⟩ := h
  have hrm := S.rs i hi m hm
  have hrn := S.rs j hj n hn
  rw [HasMarks.pathWidth_eq S.dom (S.ringCov i) (S.ringCov j) ⟨σ₀, l0, hm, hn, b, e⟩]
  -- the paths between the marks
  have h1 : crossing m n ⊆ pairArcs L M := by
    rintro _ ⟨σ, c1, c2, c3, c4, rfl⟩
    obtain ⟨u, hu, hu0⟩ := exists_seq_zero
    obtain ⟨x, hx, φ, -, hφ⟩ := c3.cluster hrm c2 u hu hu0
    obtain ⟨y, hy, φ', -, hφ'⟩ := c4.cluster hrn (fun t ht => c2 (mem_rev ht)) u hu hu0
    rw [← La, ← Lb] at hx
    rw [← Ma, ← Mb] at hy
    exact ⟨image_subset_iff.2 c2, x, hx, y, hy, mem_closure_of_tendsto hφ (.of_forall fun n => mem_image_of_mem σ (hu _)), mem_closure_of_tendsto hφ' (.of_forall fun n => mem_image_of_mem σ (mem_rev (hu _)))⟩
  exact (width_mono h1).trans (S.marked.width_pairArcs_le_image hL.1 hM.1 hLM)

/-- **The arcs of the core are simple arcs of the class.** Those of finite length can be closed. -/
theorem HoleSystem.core_bridge {l : Fin k → ℝ} {i₀ i j : Fin k} {P₀ : ℂ → ℂ} (S : HoleSystem Y K Pa l i₀ P₀) (hi : i ≠ i₀) (hj : j ≠ i₀) {L M : Seg} (hL : L ∈ over₁ (P₀ ∘ uncayley) K i) (hM : M ∈ over₁ (P₀ ∘ uncayley) K j) (hLM : L.Left M) (h : MarksOf P₀ (Pa i) (Pa j) γ₀ L M) {T : Set ℂ} (hT : T ∈ coreArcs (P₀ ∘ uncayley) L M) (hlen : μH[1] T ≠ ⊤) :
    ∃ γ, Bridge Y (K i) (K j) γ ∧ SameLifts P₀ (Pa i) (Pa j) γ γ₀ ∧ IsArc (γ '' Icc 0 1) ∧ γ '' Ioo 0 1 = T ∧ μH[1] (γ '' Icc 0 1 \ T) = 0 := by
  obtain ⟨σ₀, m, n, l0, hm, hn, b, e, ⟨La, Lb⟩, ⟨Ma, Mb⟩⟩ := h
  have hrm := S.rs i hi m hm
  have hrn := S.rs j hj n hn
  set u := (L.b + M.a) / 2 with hu
  have hg : 0 < M.a - L.b := sub_pos.2 hLM
  obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := hT
  have hr0 : 0 < r := lt_trans (by linarith) hr.1
  have hr1 : r < min (L.b - L.a) (M.b - M.a) := by
    have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16 * 1)).1 hr.2
    linarith
  have hr2 : 4 * 1 * (M.a - L.b) < r := hr.1
  have hrL := hr1.trans_le (min_le_left _ _)
  have hrM := hr1.trans_le (min_le_right _ _)
  have hx : u - r ∈ Ioo L.a L.b := ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩
  have hy : u + r ∈ Ioo M.a M.b := ⟨by rw [hu]; linarith, by rw [hu]; linarith⟩
  -- the half circle as a path
  set c : ℝ → ℂ := fun t => u + r * exp ((Real.pi * (1 - t) : ℝ) * I) with hc
  have hcc : Continuous c := by fun_prop
  have hpi := Real.pi_pos
  have him : ∀ t, (c t).im = r * Real.sin (Real.pi * (1 - t)) := fun t => by
    simp only [hc, add_im, ofReal_im, zero_add]; rw [im_ofReal_mul, exp_ofReal_mul_I_im]
  have hcu : MapsTo c (Ioo 0 1) upper := fun t ht => by
    show 0 < (c t).im
    rw [him]; exact mul_pos hr0 (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi (by linarith [ht.2])) (by nlinarith [ht.1]))
  have hcs : ∀ t, c t ∈ sphere (u : ℂ) r := fun t => by
    rw [mem_sphere, dist_eq_norm]; simp only [hc, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]; exact Real.norm_of_nonneg hr0.le
  have himg : c '' Ioo 0 1 = halfCircle u r := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨hcs t, hcu ht⟩
    · rintro ⟨h3, h4⟩
      have h4' : 0 < (z - u).im := by simpa using h4
      have h5 : ‖z - u‖ = r := by rwa [mem_sphere, dist_eq_norm] at h3
      have a0 : 0 < arg (z - u) := lt_of_le_of_ne (arg_nonneg_iff.2 h4'.le) fun e => by have := (arg_eq_zero_iff.1 e.symm).2; linarith
      have a1 : arg (z - u) < Real.pi := lt_of_le_of_ne (arg_le_pi _) fun e => by have := (arg_eq_pi_iff.1 e).2; linarith
      refine ⟨1 - arg (z - u) / Real.pi, ⟨by rw [sub_pos, div_lt_one hpi]; exact a1, by linarith [div_pos a0 hpi]⟩, ?_⟩
      have e1 : Real.pi * (1 - (1 - arg (z - u) / Real.pi)) = arg (z - u) := by field_simp; ring
      simp only [hc]
      rw [e1, ← h5, norm_mul_exp_arg_mul_I]; ring
  have hci : InjOn c (Ioo 0 1) := fun t ht s hs h3 => by
    have h4 : exp ((Real.pi * (1 - t) : ℝ) * I) = exp ((Real.pi * (1 - s) : ℝ) * I) := by
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
      exact mul_left_cancel₀ this (add_left_cancel h3)
    have h5 := congrArg re h4
    rw [exp_ofReal_mul_I_re, exp_ofReal_mul_I_re] at h5
    have h6 := Real.injOn_cos ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩ ⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩ h5
    have := mul_left_cancel₀ hpi.ne' h6; linarith
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  have c0 : Tendsto c (𝓝[>] 0) (𝓝 ((u - r : ℝ) : ℂ)) := by
    have := hcc.tendsto 0
    rw [show c 0 = ((u - r : ℝ) : ℂ) by simp only [hc]; rw [sub_zero, mul_one, exp_pi_mul_I]; push_cast; ring] at this
    exact this.mono_left nhdsWithin_le_nhds
  have c1 : Tendsto (rev c) (𝓝[>] 0) (𝓝 ((u + r : ℝ) : ℂ)) := by
    have h3 : Continuous (rev c) := hcc.comp (by fun_prop)
    have := h3.tendsto 0
    rw [show rev c 0 = ((u + r : ℝ) : ℂ) by simp [rev, hc]] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hcu' : ∀ᶠ t in 𝓝[>] (0 : ℝ), c t ∈ upper := by filter_upwards [hI] with t ht using hcu ht
  have hcu'' : ∀ᶠ t in 𝓝[>] (0 : ℝ), rev c t ∈ upper := by filter_upwards [hI] with t ht using hcu (mem_rev ht)
  -- its image
  set γ : ℝ → ℂ := (P₀ ∘ uncayley) ∘ c with hγ
  have hlift : IsLift P₀ γ c := ⟨hcc.continuousOn, hcu, fun _ _ => rfl⟩
  have himγ : γ '' Ioo 0 1 = (P₀ ∘ uncayley) '' halfCircle u r := by rw [hγ, image_comp, himg]
  have hγi : InjOn γ (Ioo 0 1) := by
    refine InjOn.comp ?_ hci (t := halfCircle u r) fun t ht => by rw [← himg]; exact ⟨t, ht, rfl⟩
    exact (S.marked.injOn_region le_rfl hL.1 hM.1 hLM).mono (halfCircle_subset le_rfl hLM hr)
  have hpath : IsPath Y (K i) (K j) γ := by
    refine ⟨S.cover.halfPlane.1.continuousOn.comp hcc.continuousOn hcu, fun t ht => S.cover.halfPlane.2.1 (hcu ht), ?_, ?_⟩
    · exact (show Tendsto _ _ _ from interior_subset (hL.2 hx)).comp (tendsto_nhdsWithin_iff.2 ⟨c0, hcu'⟩)
    · exact (show Tendsto _ _ _ from interior_subset (hM.2 hy)).comp (tendsto_nhdsWithin_iff.2 ⟨c1, hcu''⟩)
  have hsame : SameLifts P₀ (Pa i) (Pa j) γ γ₀ := ⟨c, σ₀, m, n, hlift, l0, hm, hn, begins_of_tendsto hrm hcu' (by rw [← La, ← Lb]; exact hx) c0, b, begins_of_tendsto hrn hcu'' (by rw [← Ma, ← Mb]; exact hy) c1, e⟩
  change μH[1] ((P₀ ∘ uncayley) '' halfCircle u r) ≠ ⊤ at hlen
  change ∃ γ, _ ∧ _ ∧ _ ∧ γ '' Ioo 0 1 = (P₀ ∘ uncayley) '' halfCircle u r ∧ μH[1] (γ '' Icc 0 1 \ (P₀ ∘ uncayley) '' halfCircle u r) = 0
  rw [← himγ] at hlen ⊢
  obtain ⟨γ', d1, d2, d3, d4⟩ := hpath.exists_bridge hγi (S.compact i).isClosed (S.nonempty i) (S.compact j).isClosed (S.nonempty j) hlen
  exact ⟨γ', d1, hsame.congr_left d2, d3, (image_congr d2).symm, d4⟩

/-- Families of arcs in the cores can be closed without loss of width. -/
theorem width_le_of_core {l : Fin k → ℝ} {i₀ : Fin k} {P₀ : ℂ → ℂ} (S : HoleSystem Y K Pa l i₀ P₀) (hYb : Bornology.IsBounded Y) {𝒯 𝒮 : Set (Set ℂ)} (hY : ∀ T ∈ 𝒯, T ⊆ Y) (h : ∀ T ∈ 𝒯, IsArc T → μH[1] T ≠ ⊤ → ∃ S ∈ 𝒮, IsArc S ∧ μH[1] (S \ T) = 0) : width 𝒯 ≤ width 𝒮 := by
  have h2 : 𝒯 ⊆ {T | T ∈ 𝒯 ∧ μH[1] T ≠ ⊤} ∪ {T | T ⊆ Y ∧ μH[1] T = ⊤} := fun T hT => by
    by_cases h : μH[1] T = ⊤
    · exact .inr ⟨hY T hT, h⟩
    · exact .inl ⟨hT, h⟩
  refine (width_mono h2).trans ((width_union_le _ _).trans ?_)
  rw [width_infinite_length hYb S.isOpen.measurableSet, add_zero]
  exact width_le_of_null fun T hT hTa => h T hT.1 hTa hT.2

/-- The case of two marks in their order on the line. -/
theorem HoleSystem.pathWidth_le_of_left {l : Fin k → ℝ} {i₀ i j : Fin k} {P₀ : ℂ → ℂ} (S : HoleSystem Y K Pa l i₀ P₀) (hYb : Bornology.IsBounded Y) (hi : i ≠ i₀) (hj : j ≠ i₀) {L M : Seg} (hL : L ∈ over₁ (P₀ ∘ uncayley) K i) (hM : M ∈ over₁ (P₀ ∘ uncayley) K j) (hLM : L.Left M) (h : MarksOf P₀ (Pa i) (Pa j) γ₀ L M) :
    pathWidth Y (K i) (K j) γ₀ ≤ width {T | ∃ γ, Bridge Y (K i) (K j) γ ∧ SameLifts P₀ (Pa i) (Pa j) γ γ₀ ∧ T = γ '' Icc 0 1} + ENNReal.ofReal classError := by
  refine (S.pathWidth_le_core hi hj hL hM hLM h).trans (add_le_add_left (width_le_of_core S hYb (coreArcs_subset S) fun T hT _ hlen => ?_) _)
  obtain ⟨γ, h1, h2, h3, -, h4⟩ := S.core_bridge hi hj hL hM hLM h hT hlen
  exact ⟨_, ⟨γ, h1, h2, rfl⟩, h3, h4⟩

/-- **The width of a class is carried by its simple closed arcs**, up to an absolute constant. -/
theorem HoledDomain.pathWidth_le (H : HoledDomain Y E₀ K z₀ Pa) (hP : Dom Y P) {i j : Fin k} (hγ : IsPath Y (K i) (K j) γ₀) (hnt : i = j → ¬ Trivial Y (K i) γ₀) :
    pathWidth Y (K i) (K j) γ₀ ≤ width {T | ∃ γ, Bridge Y (K i) (K j) γ ∧ SameLifts P (Pa i) (Pa j) γ γ₀ ∧ T = γ '' Icc 0 1} + ENNReal.ofReal classError := by
  obtain ⟨l, hl⟩ := H.exists_system
  obtain ⟨q, hi, hj⟩ := H.exists_third i j
  obtain ⟨P₀, S⟩ := hl ⟨q, by have := H.three; omega⟩
  -- the class does not depend on the covering
  have hch : ∀ {γ}, IsPath Y (K i) (K j) γ → (SameLifts P₀ (Pa i) (Pa j) γ γ₀ → SameLifts P (Pa i) (Pa j) γ γ₀) := fun {γ} h =>
    (sameLifts_iff hP.cov S.cover S.isOpen S.isOpen S.conn S.conn Subset.rfl escapes_self (S.cov i) (S.cov j) (S.cov i) (S.cov j) (S.ring i) (S.ring j) (S.ring i) (S.ring j) one_pos (fun y hy _ => hy) h.maps hγ.maps).1
  obtain ⟨m, n, σ, l1, hm, hn, b, e⟩ := exists_hasMarks S.dom (S.ringCov i) (S.ringCov j) hγ
  obtain ⟨L, hL, La, Lb⟩ := S.exists_seg hi hm
  obtain ⟨M, hM, Ma, Mb⟩ := S.exists_seg hj hn
  have hMk : MarksOf P₀ (Pa i) (Pa j) γ₀ L M := ⟨σ, m, n, l1, hm, hn, b, e, ⟨La, Lb⟩, ⟨Ma, Mb⟩⟩
  have hne : L ≠ M := fun h => by
    by_cases hij : i = j
    · subst hij
      exact hnt rfl ⟨P₀, Pa i, m, n, S.dom, S.ringCov i, ⟨σ, l1, hm, hn, b, e⟩, S.begins_iff_of_ends hi hm hn (by rw [← La, ← Ma, h]) (by rw [← Lb, ← Mb, h])⟩
    · have hx : (L.a + L.b) / 2 ∈ Ioo L.a L.b := ⟨by linarith [L.lt], by linarith [L.lt]⟩
      exact not_both (S.compact _) (S.nonempty _) (S.compact _) (S.nonempty _) (S.disj _ _ hij) (interior_subset (hL.2 hx)) (interior_subset (hM.2 (h ▸ hx)))
  rcases (S.sep L hL.1 M hM.1).resolve_left hne with h | h
  · refine (S.pathWidth_le_of_left H.pieces.bounded hi hj hL hM h hMk).trans (add_le_add_left (width_mono ?_) _)
    rintro _ ⟨γ, h1, h2, rfl⟩; exact ⟨γ, h1, hch h1.isPath h2, rfl⟩
  · rw [← pathWidth_rev]
    refine (S.pathWidth_le_of_left H.pieces.bounded hj hi hM hL h hMk.reverse).trans (add_le_add_left (width_mono ?_) _)
    rintro _ ⟨γ, h1, h2, rfl⟩
    refine ⟨rev γ, h1.reverse, hch h1.reverse.isPath ?_, by rw [Bridge.image_rev]⟩
    have := h2.reverse; rwa [rev_rev] at this

end

end MLC.Waves
