import MlcUnconditional.ClassArcsWidth

/-!
# Few wide classes, a time at which they are stable, and good arcs

For stage 7 of `docs/plans/bounded_satellites.md`; Theorem "stable system" of `docs/independent`, Section 11. No code of Kurik, no result of Jaswal; the idea of the stable system is Kahn's.

* **`HoledDomain.card_wide_le`**: at most `27 k` different classes of arcs between `k` holes are wide.
* **`exists_stable_time`**: in a decreasing sequence of domains, with increasing thresholds, there is a time `t ≤ 27 k` at which every wide class is wide at the time `t + 1` too.
* `width_bad_le`: the arcs with a piece whose image is in a narrow class have together a width that is linear in the number of islands.
* **`exists_good_arc`**: a class that is wide at the time `t + 1` contains a simple arc such that all pieces between the islands `f⁻¹ C` are trivial or have images in classes that are wide at the time `t`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Research MLC.Foundations MLC.Foundations.Riem MLC.Covering

noncomputable section

variable {Y : Set ℂ} {P : ℂ → ℂ} {k : ℕ} {E₀ : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ}

/-- **Few classes are wide.** The classes are given by paths `γ a` from `K (p a).1` to `K (p a).2`; loops are counted without direction. -/
theorem HoledDomain.card_wide_le (H : HoledDomain Y E₀ K z₀ Pa) (hP : Dom Y P) {α : Type*} [Fintype α] (p : α → Fin k × Fin k) (γ : α → ℝ → ℂ) (hle : ∀ a, (p a).1 ≤ (p a).2) (hγ : ∀ a, IsPath Y (K (p a).1) (K (p a).2) (γ a))
    (hnt : ∀ a, (p a).1 = (p a).2 → ¬ Trivial Y (K (p a).1) (γ a))
    (hne : ∀ a b, a ≠ b → p a = p b → ¬ SameLifts P (Pa (p b).1) (Pa (p b).2) (γ a) (γ b) ∧ ((p b).1 = (p b).2 → ¬ SameLifts P (Pa (p b).1) (Pa (p b).2) (γ a) (rev (γ b))))
    (hw : ∀ a, Fintype.card α * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError < pathWidth Y (K (p a).1) (K (p a).2) (γ a)) : Fintype.card α ≤ 27 * k := by
  classical
  have h3 := H.three
  obtain ⟨l, hl⟩ := H.exists_system
  choose P₀ S using hl
  set i₀ : Fin k := ⟨0, by omega⟩
  set F : α → Set (Set ℂ) := fun a => {T | ∃ γ', Bridge Y (K (p a).1) (K (p a).2) γ' ∧ SameLifts P (Pa (p a).1) (Pa (p a).2) γ' (γ a) ∧ T = γ' '' Icc 0 1} with hF
  have hFw : ∀ a ∈ (Finset.univ : Finset α), (Finset.univ : Finset α).card * ENNReal.ofReal (81 * Real.pi) < width (F a) := fun a _ => by
    by_contra h
    refine absurd (hw a) (not_lt.2 ((H.pathWidth_le hP (hγ a) (hnt a)).trans (add_le_add_left ?_ _)))
    rw [← Finset.card_univ]; exact not_lt.1 h
  -- the arcs are not small
  obtain ⟨ε₁, hε₁, hd₁⟩ := (S i₀).exists_dist
  choose δ hδ hδt using (S i₀).exists_trivial
  have : Nonempty (Fin k) := ⟨i₀⟩
  obtain ⟨o, ho⟩ := Finite.exists_min δ
  have hFd : ∀ a ∈ (Finset.univ : Finset α), ∀ T ∈ F a, IsCompact T ∧ min ε₁ (δ o) ≤ diam T := by
    rintro a - _ ⟨γ', h1, h2, rfl⟩
    have hc := isCompact_Icc.image_of_continuousOn h1.cont
    refine ⟨hc, ?_⟩
    by_cases hij : (p a).1 = (p a).2
    · refine (min_le_right _ _).trans ?_
      by_contra hlt
      have h4 := hnt a hij
      rw [← hij] at h1 h2
      refine h4 ((h2.trivial_iff hP (H.ringCov _)).1 (hδt _ _ h1.isPath fun t ht => ?_))
      exact ((infDist_le_dist_of_mem h1.first).trans (dist_le_diam_of_mem hc.isBounded ⟨t, Ioo_subset_Icc_self ht, rfl⟩ ⟨0, by simp, rfl⟩)).trans_lt ((not_le.1 hlt).trans_le (ho _))
    · exact (min_le_left _ _).trans ((hd₁ _ _ hij _ h1.first _ h1.last).trans (dist_le_diam_of_mem hc.isBounded ⟨0, by simp, rfl⟩ ⟨1, by simp, rfl⟩))
  obtain ⟨T, hT, hTd⟩ := exists_disjoint (lt_min hε₁ (hδ o)) Finset.univ F hFd hFw
  choose γ' hb hs hTe using fun a => (hT a (Finset.mem_univ a)).1
  have hdis : ∀ a b, a ≠ b → Disjoint (γ' a '' Icc 0 1) (γ' b '' Icc 0 1) := fun a b hab => by rw [← hTe, ← hTe]; exact hTd a (Finset.mem_univ _) b (Finset.mem_univ _) hab
  have hR := H.ringCov
  -- the classes do not depend on the covering
  have hch : ∀ (q : Fin k) {i j : Fin k} {δ₁ δ₂ : ℝ → ℂ}, IsPath Y (K i) (K j) δ₁ → IsPath Y (K i) (K j) δ₂ → SameLifts (P₀ q) (Pa i) (Pa j) δ₁ δ₂ → SameLifts P (Pa i) (Pa j) δ₁ δ₂ := fun q {i j δ₁ δ₂} g1 g2 =>
    (sameLifts_iff hP.cov (S q).cover hP.isOpen hP.isOpen hP.conn hP.conn Subset.rfl escapes_self (hR i).cov (hR j).cov (hR i).cov (hR j).cov ((S q).ring i) ((S q).ring j) ((S q).ring i) ((S q).ring j) one_pos (fun y hy _ => hy) g1.maps g2.maps).1
  set a₃ : Fin 3 → Fin k := fun q => ⟨q, by omega⟩ with ha₃
  set A : Fin 3 → Finset α := fun q => Finset.univ.filter fun a => (p a).1 < (p a).2 ∧ (p a).1 ≠ a₃ q ∧ (p a).2 ≠ a₃ q with hA
  set B : Fin 3 → Finset α := fun q => Finset.univ.filter fun a => (p a).1 = (p a).2 ∧ (p a).1 ≠ a₃ q with hB
  have hcA : ∀ q, (A q).card ≤ 7 * k := fun q => by
    rw [← Fintype.card_coe]
    refine (S (a₃ q)).card_bridge_classes_le H.pieces (fun a : A q => p a) (fun a : A q => γ' a) (fun a => (Finset.mem_filter.1 a.2).2) (fun a => hb a) (fun a b hab => hdis a b fun h => hab (Subtype.ext h)) fun a b hab ⟨e, h⟩ => ?_
    have h1 := hb a; have h2 := hs a
    have e' : p a = p b := e
    rw [e'] at h1 h2
    have h4 := hch _ h1.isPath (hb b).isPath h
    exact (hne a b (fun h => hab (Subtype.ext h)) e').1 ((h2.symm.trans hP.cov (hR _) (hR _) h4).trans hP.cov (hR _) (hR _) (hs b))
  have hcB : ∀ q, (B q).card ≤ 2 * k := fun q => by
    rw [← Fintype.card_coe]
    have hm : ∀ a : B q, (p a).1 = (p a).2 := fun a => (Finset.mem_filter.1 a.2).2.1
    have hb' : ∀ a : B q, Bridge Y (K (p a).1) (K (p a).1) (γ' a) := fun a => by have := hb a; rwa [← hm a] at this
    have hs' : ∀ a : B q, SameLifts P (Pa (p a).1) (Pa (p a).1) (γ' a) (γ a) := fun a => by have := hs a; rwa [← hm a] at this
    refine (S (a₃ q)).card_loop_classes_le H.pieces (fun a : B q => (p a).1) (fun a : B q => γ' a) (fun a => (Finset.mem_filter.1 a.2).2.2) hb' (fun a h => hnt a (hm a) (((hs' a).trivial_iff hP (hR _)).1 h)) (fun a b hab => hdis a b fun h => hab (Subtype.ext h)) fun a b hab ⟨e, h⟩ => ?_
    have e1 : (p a).1 = (p b).1 := e
    have e' : p a = p b := Prod.ext e1 (by rw [← hm a, ← hm b, e1])
    have h1 := hb' a; have h2 := hs' a
    rw [e1] at h1 h2
    obtain ⟨n1, n2⟩ := hne a b (fun h => hab (Subtype.ext h)) e'
    have n2 := n2 (hm b)
    rw [← hm b] at n1 n2
    rcases h with h | h
    · exact n1 ((h2.symm.trans hP.cov (hR _) (hR _) (hch _ h1.isPath (hb' b).isPath h)).trans hP.cov (hR _) (hR _) (hs' b))
    · exact n2 ((h2.symm.trans hP.cov (hR _) (hR _) (hch _ h1.isPath (hb' b).reverse.isPath h)).trans hP.cov (hR _) (hR _) (hs' b).reverse)
  have hcov : (Finset.univ : Finset α) ⊆ (Finset.univ : Finset (Fin 3)).biUnion fun q => A q ∪ B q := fun a _ => by
    obtain ⟨q, h1, h2⟩ := H.exists_third (p a).1 (p a).2
    refine Finset.mem_biUnion.2 ⟨q, Finset.mem_univ _, Finset.mem_union.2 ?_⟩
    rcases lt_or_eq_of_le (hle a) with h | h
    · exact .inl (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h1, h2⟩)
    · exact .inr (Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h1⟩)
  have h5 := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le_card_mul _ _ (9 * k) fun q _ => (Finset.card_union_le _ _).trans (by have := hcA q; have := hcB q; omega))
  rw [Finset.card_univ, Finset.card_univ, Fintype.card_fin] at h5
  omega

/-! ### Good arcs -/

/-- The part of a path between two times. -/
def piece (γ : ℝ → ℂ) (s u : ℝ) : ℝ → ℂ := fun t => γ (s + (u - s) * t)

lemma piece_image (γ : ℝ → ℂ) {s u : ℝ} (h : s < u) : piece γ s u '' Icc 0 1 = γ '' Icc s u := by
  have hu : 0 < u - s := sub_pos.2 h
  ext z; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨(t - s) / (u - s), ⟨div_nonneg (by linarith [ht.1]) hu.le, (div_le_one hu).2 (by linarith [ht.2])⟩, ?_⟩
    rw [piece, mul_div_cancel₀ _ hu.ne']; congr 1; ring

lemma Bridge.piece {Y Y' A B I J : Set ℂ} {γ : ℝ → ℂ} (h : Bridge Y A B γ) {s u : ℝ} (h0 : 0 ≤ s) (hsu : s < u) (h1 : u ≤ 1) (hs : γ s ∈ I) (hu : γ u ∈ J) (hm : MapsTo γ (Ioo s u) Y') : Bridge Y' I J (piece γ s u) := by
  have hd : 0 < u - s := sub_pos.2 hsu
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, s + (u - s) * t ∈ Icc s u := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hO : ∀ t ∈ Ioo (0 : ℝ) 1, s + (u - s) * t ∈ Ioo s u := fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  refine ⟨h.cont.comp (by fun_prop) fun t ht => ⟨h0.trans (hI t ht).1, (hI t ht).2.trans h1⟩, by simpa [MLC.Waves.piece] using hs, by simpa [MLC.Waves.piece] using hu, fun t ht => hm (hO t ht), fun t ht t' ht' e => ?_⟩
  have h2 := h.inj ⟨h0.trans_lt (hO t ht).1, (hO t ht).2.trans_le h1⟩ ⟨h0.trans_lt (hO t' ht').1, (hO t' ht').2.trans_le h1⟩ e
  exact mul_left_cancel₀ hd.ne' (add_left_cancel h2)

/-- **The arcs with a bad piece are few.** `Y'` lies over `Y` by `f`, with the holes `I c`, the islands, that `f` maps into the holes `K (b c)` of `Y`. The simple closed arcs that have a piece between the islands that is not trivial, and whose image belongs to a class of width at most `M`, have together a width that is linear in the number of islands. -/
theorem width_bad_le {Y₁ Y' A B E' : Set ℂ} {z' : ℂ} {P' f : ℂ → ℂ} {k' : ℕ} {I : Fin k' → Set ℂ} {Pa' : Fin k' → ℂ → ℂ} {b : Fin k' → Fin k}
    (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hP : Dom Y P) (hR : ∀ i, RingCov Y (K i) (Pa i)) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) (hfI : ∀ c, MapsTo f (I c) (K (b c))) (M : ℝ≥0∞) :
    width {T | ∃ γ, Bridge Y₁ A B γ ∧ T = γ '' Icc 0 1 ∧ ∃ (s u : ℝ) (c d : Fin k'), 0 ≤ s ∧ s < u ∧ u ≤ 1 ∧ γ s ∈ I c ∧ γ u ∈ I d ∧ MapsTo γ (Ioo s u) Y' ∧
      ¬ (c = d ∧ Trivial Y' (I c) (piece γ s u)) ∧ pathWidth Y (K (b c)) (K (b d)) (f ∘ piece γ s u) ≤ M} ≤ (27 * k' : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) := by
  refine (width_le_of_overflow ?_).trans (H'.width_narrow_le M)
  rintro _ ⟨γ, h1, rfl, s, u, c, d, h0, hsu, hu1, hs, hu, hm, h3, h4⟩ hTa
  have hb : Bridge Y' (I c) (I d) (piece γ s u) := h1.piece h0 hsu hu1 hs hu hm
  have hsub : γ '' Icc s u ⊆ γ '' Icc 0 1 := image_mono (Icc_subset_Icc h0 hu1)
  refine ⟨_, ⟨c, d, _, hb, fun e h => h3 ⟨e, h⟩, ?_, rfl⟩, ?_, by rw [piece_image γ hsu]; exact hsub⟩
  · exact (pathWidth_le_of_cover hP hP' hf he (H'.compact c) (H'.compact d) (H'.nonempty c) (H'.nonempty d) (hfI c) (hfI d) (hR _) (hR _) (H'.ringCov c) (H'.ringCov d) hb.isPath).trans h4
  · refine ⟨(isCompact_Icc.image_of_continuousOn hb.cont).isSigmaCompact, isPreconnected_Icc.image _ hb.cont, ?_⟩
    have := hTa.sigmaFinite
    have hsub' : piece γ s u '' Icc 0 1 ⊆ γ '' Icc 0 1 := by rw [piece_image γ hsu]; exact hsub
    exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono hsub' le_rfl)

/-- **A wide class contains an arc with good pieces.** `Y₁` is the next domain, with the holes `K`; `Y'` lies over `Y` by `f`, with the holes `I c`, the islands, that `f` maps into the holes `K (b c)` of `Y`. -/
theorem exists_good_arc {Y₁ Y' E₁ E' : Set ℂ} {z₁ z' : ℂ} {P₁ P' f : ℂ → ℂ} {k' : ℕ} {I : Fin k' → Set ℂ} {Pa₁ : Fin k → ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} {b : Fin k' → Fin k}
    (H₁ : HoledDomain Y₁ E₁ K z₁ Pa₁) (hP₁ : Dom Y₁ P₁) (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hP : Dom Y P) (hR : ∀ i, RingCov Y (K i) (Pa i)) (hf : Continuous f) (he : ∀ z ∈ ball (0 : ℂ) 1, f (P' z) = P z) (hfI : ∀ c, MapsTo f (I c) (K (b c)))
    {i j : Fin k} {γ₀ : ℝ → ℂ} (hγ : IsPath Y₁ (K i) (K j) γ₀) (hnt : i = j → ¬ Trivial Y₁ (K i) γ₀) {M : ℝ≥0∞} (hw : (27 * k' : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError < pathWidth Y₁ (K i) (K j) γ₀) :
    ∃ γ, Bridge Y₁ (K i) (K j) γ ∧ SameLifts P₁ (Pa₁ i) (Pa₁ j) γ γ₀ ∧ IsArc (γ '' Icc 0 1) ∧ ∀ (s u : ℝ) (c d : Fin k'), 0 ≤ s → s < u → u ≤ 1 → γ s ∈ I c → γ u ∈ I d → MapsTo γ (Ioo s u) Y' →
      (c = d ∧ Trivial Y' (I c) (piece γ s u)) ∨ M < pathWidth Y (K (b c)) (K (b d)) (f ∘ piece γ s u) := by
  by_contra hno
  push Not at hno
  refine absurd hw (not_lt.2 ((H₁.pathWidth_le hP₁ hγ hnt).trans (add_le_add_left ((width_le_of_overflow ?_).trans (width_bad_le (Y₁ := Y₁) (A := K i) (B := K j) H' hP' hP hR hf he hfI M)) _)))
  rintro _ ⟨γ, h1, h2, rfl⟩ hTa
  obtain ⟨s, u, c, d, h0, hsu, hu1, hs, hu, hm, h3, h4⟩ := hno γ h1 h2 hTa
  exact ⟨_, ⟨γ, h1, rfl, s, u, c, d, h0, hsu, hu1, hs, hu, hm, fun h => h3 h.1 h.2, h4⟩, hTa, Subset.rfl⟩

/-! ### The stable time -/

/-- **There is a time at which the wide classes are stable.** -/
theorem exists_stable_time {Y : ℕ → Set ℂ} {E : ℕ → Set ℂ} {z : ℕ → ℂ} {P : ℕ → ℂ → ℂ} {Pa : ℕ → Fin k → ℂ → ℂ} (H : ∀ t, HoledDomain (Y t) (E t) K (z t) (Pa t)) (hP : ∀ t, Dom (Y t) (P t)) (hsub : ∀ s t, s ≤ t → Y t ⊆ Y s) (hesc : ∀ s t, s ≤ t → Escapes (Y s) (Y t))
    {M : ℕ → ℝ≥0∞} (hM : Monotone M) (hM0 : (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError ≤ M 0) :
    ∃ t ≤ 27 * k, ∀ (i j : Fin k) (δ : ℝ → ℂ), IsPath (Y t) (K i) (K j) δ → (i = j → ¬ Trivial (Y 0) (K i) δ) → M t < pathWidth (Y t) (K i) (K j) δ →
      ∃ δ', IsPath (Y (t + 1)) (K i) (K j) δ' ∧ SameLifts (P 0) (Pa 0 i) (Pa 0 j) δ' δ ∧ M (t + 1) < pathWidth (Y (t + 1)) (K i) (K j) δ' := by
  classical
  have hmono : ∀ {s t : ℕ} (i j : Fin k) (δ : ℝ → ℂ), s ≤ t → pathWidth (Y t) (K i) (K j) δ ≤ pathWidth (Y s) (K i) (K j) δ := fun {s t} i j δ h => pathWidth_le_of_subdomain (hP s) (hsub s t h) (hesc s t h) ((H s).ringCov i) ((H s).ringCov j)
  have hpath : ∀ {s t : ℕ} {i j : Fin k} {δ : ℝ → ℂ}, s ≤ t → IsPath (Y t) (K i) (K j) δ → IsPath (Y s) (K i) (K j) δ := fun {s t i j δ} h h' => ⟨h'.cont, h'.maps.mono_right (hsub s t h), h'.first, h'.last⟩
  by_contra hno
  push Not at hno
  -- a failure at every time, with the holes in their order
  have hno' : ∀ t : Fin (27 * k + 1), ∃ (p : Fin k × Fin k) (δ : ℝ → ℂ), p.1 ≤ p.2 ∧ IsPath (Y t) (K p.1) (K p.2) δ ∧ (p.1 = p.2 → ¬ Trivial (Y 0) (K p.1) δ) ∧ M t < pathWidth (Y t) (K p.1) (K p.2) δ ∧
      ∀ δ', IsPath (Y (t + 1)) (K p.1) (K p.2) δ' → SameLifts (P 0) (Pa 0 p.1) (Pa 0 p.2) δ' δ → pathWidth (Y (t + 1)) (K p.1) (K p.2) δ' ≤ M (t + 1) := fun t => by
    obtain ⟨i, j, δ, h1, h2, h3, h4⟩ := hno t (by omega)
    rcases le_or_gt i j with h | h
    · exact ⟨(i, j), δ, h, h1, h2, h3, h4⟩
    · refine ⟨(j, i), rev δ, h.le, ⟨h1.cont.comp (by fun_prop) fun _ ht => mem_rev ht, fun _ ht => h1.maps (mem_rev ht), h1.last, by rw [rev_rev]; exact h1.first⟩, fun e => absurd e h.ne, by rw [pathWidth_rev]; exact h3, fun δ' g1 g2 => ?_⟩
      have g3 := h4 (rev δ') ⟨g1.cont.comp (by fun_prop) fun _ ht => mem_rev ht, fun _ ht => g1.maps (mem_rev ht), g1.last, by rw [rev_rev]; exact g1.first⟩ (by have := g2.reverse; rwa [rev_rev] at this)
      rwa [pathWidth_rev] at g3
  choose p δ h1 h2 h3 h4 h5 using hno'
  have hR := (H 0).ringCov
  -- a later failure is not of the class of an earlier one
  have key : ∀ s t : Fin (27 * k + 1), s < t → p t = p s → ¬ SameLifts (P 0) (Pa 0 (p s).1) (Pa 0 (p s).2) (δ t) (δ s) ∧ ((p s).1 = (p s).2 → ¬ SameLifts (P 0) (Pa 0 (p s).1) (Pa 0 (p s).2) (δ t) (rev (δ s))) := fun s t hst e => by
    have hst' : (s : ℕ) + 1 ≤ t := hst
    have g2 := h2 t; have g4 := h4 t
    rw [e] at g2 g4
    have g5 : M (s + 1) < pathWidth (Y (s + 1)) (K (p s).1) (K (p s).2) (δ t) := (hM hst').trans_lt (g4.trans_le (hmono _ _ _ hst'))
    refine ⟨fun h => absurd (h5 s _ (hpath hst' g2) h) (not_le.2 g5), fun e' h => ?_⟩
    have g6 := hpath hst' g2
    have g7 := h5 s (rev (δ t))
    rw [← e'] at g5 g6 g7 h
    have g8 := h.reverse
    rw [rev_rev] at g8
    have g9 := g7 ⟨g6.cont.comp (by fun_prop) fun _ ht => mem_rev ht, fun _ ht => g6.maps (mem_rev ht), g6.last, by rw [rev_rev]; exact g6.first⟩ g8
    rw [pathWidth_rev] at g9
    exact absurd g9 (not_le.2 g5)
  have hcard := (H 0).card_wide_le (hP 0) p δ h1 (fun t => hpath (Nat.zero_le _) (h2 t)) h3 (fun s t hst e => ?_) fun t => ?_
  · rw [Fintype.card_fin] at hcard; omega
  · rcases lt_or_gt_of_ne hst with h | h
    · -- exchange the two
      obtain ⟨n1, n2⟩ := key s t h e.symm
      rw [e] at n1 n2
      refine ⟨fun h' => n1 h'.symm, fun e' h' => n2 e' ?_⟩
      have h6 := h'.symm
      rw [← e'] at h6 ⊢
      have h7 := h6.reverse
      rwa [rev_rev] at h7
    · exact key t s h e
  · rw [Fintype.card_fin]
    exact hM0.trans_lt ((hM (Nat.zero_le _)).trans_lt ((h4 t).trans_le (hmono _ _ _ (Nat.zero_le _))))

end

end MLC.Waves
