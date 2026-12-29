import MlcUnconditional.ReachStep
import MlcUnconditional.SumWidths
import MlcUnconditional.OuterRing

/-!
# The system of the wide classes

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal.

* **`exists_wide_system`**: given a set of paths between the holes that belong to wide classes, there are finitely many disjoint embedded perpendiculars such that each of the paths is in the class of one of them, in one of the two directions.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

noncomputable section

variable {Y : Set ℂ} {k : ℕ} {E₀ : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ}

/-- **The perpendiculars of the wide classes.** `S` is a marked covering for the holes `K i` and one more hole `B`, the outer boundary, over infinity. `D` is a set of paths `(i, j, δ)` from `K i` to `K j` in wide classes. -/
theorem exists_wide_system (H : HoledDomain Y E₀ K z₀ Pa) {B : Set ℂ} {P₁ P₀ : ℂ → ℂ} {l : Fin (k + 1) → ℝ} (S : HoleSystem Y (Fin.cons B K : Fin (k + 1) → Set ℂ) (Fin.cons P₁ Pa) l 0 P₀)
    {D : Set (Fin k × Fin k × (ℝ → ℂ))} (hD : ∀ q ∈ D, IsPath Y (K q.1) (K q.2.1) q.2.2 ∧ (q.1 = q.2.1 → ¬ Trivial Y (K q.1) q.2.2) ∧ (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError < pathWidth Y (K q.1) (K q.2.1) q.2.2) :
    ∃ (n : ℕ) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (L M : Fin n → Seg) (xs ys : Fin n → ℝ), n ≤ 27 * k ∧ (∀ a, q a ∈ D) ∧ ArcSystem (P₀ ∘ uncayley) K L M xs ys (fun a => (q a).1) (fun a => (q a).2.1) ∧ (∀ a, L a ∈ marks (P₀ ∘ uncayley) (range (Fin.cons B K : Fin (k + 1) → Set ℂ)) ∧ M a ∈ marks (P₀ ∘ uncayley) (range (Fin.cons B K : Fin (k + 1) → Set ℂ))) ∧ (∀ a, InMark P₀ (Pa (q a).1) (xs a)) ∧ (∀ a, InMark P₀ (Pa (q a).2.1) (ys a)) ∧
      (∀ a, SameLifts P₀ (Pa (q a).1) (Pa (q a).2.1) (arcPath P₀ xs ys a) (q a).2.2) ∧ (∀ a b, a ≠ b → ((q a).1 = (q b).1 → (q a).2.1 = (q b).2.1 → ¬ SameLifts P₀ (Pa (q b).1) (Pa (q b).2.1) (q a).2.2 (q b).2.2) ∧ ((q a).1 = (q b).2.1 → (q a).2.1 = (q b).1 → ¬ SameLifts P₀ (Pa (q b).2.1) (Pa (q b).1) (q a).2.2 (rev (q b).2.2))) ∧
      ∀ i j δ, (i, j, δ) ∈ D → ∃ a, ((q a).1 = i ∧ (q a).2.1 = j ∧ SameLifts P₀ (Pa i) (Pa j) δ (arcPath P₀ xs ys a)) ∨ ((q a).2.1 = i ∧ (q a).1 = j ∧ SameLifts P₀ (Pa i) (Pa j) δ (rev (arcPath P₀ xs ys a))) := by
  classical
  have hP : Dom Y P₀ := S.dom
  have hR := H.ringCov
  have hG := S.goodCover
  -- two paths of different classes, in both directions
  set diff : (Fin k × Fin k × (ℝ → ℂ)) → (Fin k × Fin k × (ℝ → ℂ)) → Prop := fun q r => (q.1 = r.1 → q.2.1 = r.2.1 → ¬ SameLifts P₀ (Pa r.1) (Pa r.2.1) q.2.2 r.2.2) ∧ (q.1 = r.2.1 → q.2.1 = r.1 → ¬ SameLifts P₀ (Pa r.2.1) (Pa r.1) q.2.2 (rev r.2.2)) with hdiff
  have hrevPath : ∀ {i j : Fin k} {δ : ℝ → ℂ}, IsPath Y (K i) (K j) δ → IsPath Y (K j) (K i) (rev δ) := fun {i j δ} h => ⟨h.cont.comp (by fun_prop) fun _ ht => mem_rev ht, fun _ ht => h.maps (mem_rev ht), h.last, by rw [rev_rev]; exact h.first⟩
  -- a family of different classes is not large
  have hsmall : ∀ (n : ℕ) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)), (∀ a, q a ∈ D) → (∀ a b, a ≠ b → diff (q a) (q b)) → n ≤ 27 * k := by
    intro n q hq hd
    by_contra hn
    -- take `27 k + 1` of them, with the holes in their order
    set e : Fin (27 * k + 1) → Fin n := fun a => ⟨a, by omega⟩ with he
    have hei : Function.Injective e := fun a b h => Fin.ext (Fin.mk.inj h)
    set q' : Fin (27 * k + 1) → Fin k × Fin k × (ℝ → ℂ) := fun a => if (q (e a)).1 ≤ (q (e a)).2.1 then q (e a) else ((q (e a)).2.1, (q (e a)).1, rev (q (e a)).2.2) with hq'
    have hor : ∀ a, (q' a = q (e a) ∧ (q (e a)).1 ≤ (q (e a)).2.1) ∨ (q' a = ((q (e a)).2.1, (q (e a)).1, rev (q (e a)).2.2) ∧ (q (e a)).2.1 < (q (e a)).1) := fun a => by
      by_cases h : (q (e a)).1 ≤ (q (e a)).2.1
      · left; exact ⟨by simp only [hq', h, ite_true], h⟩
      · right; exact ⟨by simp only [hq', h, ite_false], not_le.1 h⟩
    have hcard := H.card_wide_le hP (fun a => ((q' a).1, (q' a).2.1)) (fun a => (q' a).2.2) (fun a => ?_) (fun a => ?_) (fun a => ?_) (fun a b hab hpp => ?_) fun a => ?_
    · rw [Fintype.card_fin] at hcard; omega
    · rcases hor a with ⟨h, h'⟩ | ⟨h, h'⟩
      · show (q' a).1 ≤ (q' a).2.1; rw [h]; exact h'
      · show (q' a).1 ≤ (q' a).2.1; rw [h]; exact h'.le
    · show IsPath Y (K (q' a).1) (K (q' a).2.1) (q' a).2.2
      rcases hor a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      exacts [(hD _ (hq _)).1, hrevPath (hD _ (hq _)).1]
    · show (q' a).1 = (q' a).2.1 → ¬ Trivial Y (K (q' a).1) (q' a).2.2
      rcases hor a with ⟨h, -⟩ | ⟨h, h'⟩ <;> rw [h]
      · exact (hD _ (hq _)).2.1
      · exact fun h2 => absurd h2 h'.ne
    · have hne := hd _ _ fun h => hab (hei h)
      have h1 : (q' a).1 = (q' b).1 := (Prod.mk.inj hpp).1
      have h2 : (q' a).2.1 = (q' b).2.1 := (Prod.mk.inj hpp).2
      show ¬ SameLifts P₀ (Pa (q' b).1) (Pa (q' b).2.1) (q' a).2.2 (q' b).2.2 ∧ ((q' b).1 = (q' b).2.1 → ¬ SameLifts P₀ (Pa (q' b).1) (Pa (q' b).2.1) (q' a).2.2 (rev (q' b).2.2))
      rcases hor a with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;> rcases hor b with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;> rw [ha, hb] at h1 h2 <;> rw [ha, hb]
      · refine ⟨hne.1 h1 h2, fun h3 h4 => hne.2 (h1.trans h3) (h2.trans h3.symm) ?_⟩
        rw [h3] at h4; rw [h3]; exact h4
      · refine ⟨hne.2 h1 h2, fun h3 => absurd h3 hb'.ne⟩
      · refine ⟨fun h4 => hne.2 h2 h1 ?_, fun h3 h4 => ?_⟩
        · have := h4.reverse; rwa [rev_rev] at this
        · exact absurd (h1.trans (h3.trans h2.symm)) ha'.ne
      · refine ⟨fun h4 => hne.1 h2 h1 ?_, fun h3 => absurd h3 hb'.ne⟩
        have := h4.reverse; rwa [rev_rev, rev_rev] at this
    · show _ < pathWidth Y (K (q' a).1) (K (q' a).2.1) (q' a).2.2
      rw [Fintype.card_fin]
      rcases hor a with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact (hD _ (hq _)).2.2
      · rw [pathWidth_rev]; exact (hD _ (hq _)).2.2
  -- a maximal family
  set Pn : ℕ → Prop := fun n => ∃ q : Fin n → Fin k × Fin k × (ℝ → ℂ), (∀ a, q a ∈ D) ∧ ∀ a b, a ≠ b → diff (q a) (q b) with hPn
  have h0 : Pn 0 := ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  obtain ⟨n, ⟨q, hq, hqd⟩, hmax⟩ : ∃ n, Pn n ∧ ¬ Pn (n + 1) := by
    by_contra hno
    push Not at hno
    have hall : ∀ n, Pn n := fun n => by induction n with
      | zero => exact h0
      | succ n ih => exact hno n ih
    obtain ⟨q, h1, h2⟩ := hall (27 * k + 1)
    have := hsmall _ q h1 h2; omega
  have hn := hsmall n q hq hqd
  -- disjoint simple arcs of these classes
  set F : Fin n → Set (Set ℂ) := fun a => {T | ∃ γ', Bridge Y (K (q a).1) (K (q a).2.1) γ' ∧ SameLifts P₀ (Pa (q a).1) (Pa (q a).2.1) γ' (q a).2.2 ∧ T = γ' '' Icc 0 1} with hF
  have hFw : ∀ a ∈ (Finset.univ : Finset (Fin n)), (Finset.univ : Finset (Fin n)).card * ENNReal.ofReal (81 * Real.pi) < width (F a) := fun a _ => by
    by_contra h
    refine absurd (hD _ (hq a)).2.2 (not_lt.2 ((H.pathWidth_le hP (hD _ (hq a)).1 (hD _ (hq a)).2.1).trans (add_le_add_left ((not_lt.1 h).trans ?_) _)))
    rw [Finset.card_univ, Fintype.card_fin]
    gcongr
    omega
  have h3 := H.three
  obtain ⟨l', hl'⟩ := H.exists_system
  obtain ⟨P', S'⟩ := hl' ⟨0, by omega⟩
  obtain ⟨ε₁, hε₁, hd₁⟩ := S'.exists_dist
  choose δ hδ hδt using S'.exists_trivial
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨o, ho⟩ := Finite.exists_min δ
  have hFd : ∀ a ∈ (Finset.univ : Finset (Fin n)), ∀ T ∈ F a, IsCompact T ∧ min ε₁ (δ o) ≤ diam T := by
    rintro a - _ ⟨γ', h1, h2, rfl⟩
    have hc := isCompact_Icc.image_of_continuousOn h1.cont
    refine ⟨hc, ?_⟩
    by_cases hij : (q a).1 = (q a).2.1
    · refine (min_le_right _ _).trans ?_
      by_contra hlt
      have h4 := (hD _ (hq a)).2.1 hij
      rw [← hij] at h1 h2
      refine h4 ((h2.trivial_iff hP (hR _)).1 (hδt _ _ h1.isPath fun t ht => ?_))
      exact ((infDist_le_dist_of_mem h1.first).trans (dist_le_diam_of_mem hc.isBounded ⟨t, Ioo_subset_Icc_self ht, rfl⟩ ⟨0, by simp, rfl⟩)).trans_lt ((not_le.1 hlt).trans_le (ho _))
    · exact (min_le_left _ _).trans ((hd₁ _ _ hij _ h1.first _ h1.last).trans (dist_le_diam_of_mem hc.isBounded ⟨0, by simp, rfl⟩ ⟨1, by simp, rfl⟩))
  obtain ⟨T, hT, hTd⟩ := exists_disjoint (lt_min hε₁ (hδ o)) Finset.univ F hFd hFw
  choose γ' hb hs hTe using fun a => (hT a (Finset.mem_univ a)).1
  -- their marks and perpendiculars
  have hb' : ∀ a, Bridge Y ((Fin.cons B K : Fin (k + 1) → Set ℂ) (q a).1.succ) ((Fin.cons B K : Fin (k + 1) → Set ℂ) (q a).2.1.succ) (γ' a) := fun a => hb a
  choose L M W hL hM hmk hlo hWi using fun a => S.exists_marks (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) (hb' a)
  have hLM : ∀ a, L a ≠ M a := fun a => S.marks_ne (Fin.succ_ne_zero _) (fun h => by
    have h' : (q a).1 = (q a).2.1 := Fin.succ_injective _ h
    show ¬ Trivial Y (K (q a).1) (γ' a)
    have h2 := hs a
    rw [← h'] at h2
    exact fun h4 => (hD _ (hq a)).2.1 h' ((h2.trivial_iff hP (hR _)).1 h4)) (hL a) (hM a) (hmk a)
  choose xs ys hperp hinj using fun a => S.exists_perp (hL a).1 (hM a).1 (hLM a) (hlo a) (hWi a)
  -- disjoint perpendiculars
  have hor : ∀ a, ∃ A C : Seg, A ∈ marks (P₀ ∘ uncayley) (range (Fin.cons B K : Fin (k + 1) → Set ℂ)) ∧ C ∈ marks (P₀ ∘ uncayley) (range (Fin.cons B K : Fin (k + 1) → Set ℂ)) ∧ A.Left C ∧ LiftOf (P₀ ∘ uncayley) (γ' a '' Icc 0 1) A C (W a) ∧ (P₀ ∘ uncayley) '' geod (xs a) (ys a) ⊆ (P₀ ∘ uncayley) '' orthoArc A C ∧ ((A = L a ∧ C = M a) ∨ (A = M a ∧ C = L a)) := fun a => by
    rcases (S.sep _ (hL a).1 _ (hM a).1).resolve_left (hLM a) with h1 | h1
    · exact ⟨_, _, (hL a).1, (hM a).1, h1, hlo a, image_mono fun z hz => ⟨_, _, (hperp a).ortho h1, hz⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, (hM a).1, (hL a).1, h1, (hlo a).symm, image_mono fun z hz => ⟨_, _, (hperp a).symm.ortho h1, by rw [geod_symm]; exact hz⟩, .inr ⟨rfl, rfl⟩⟩
  have hcons : ∀ i : Fin k, (Fin.cons P₁ Pa : Fin (k + 1) → ℂ → ℂ) i.succ = Pa i := fun i => rfl
  have hdisj : ∀ a b, a ≠ b → Disjoint ((P₀ ∘ uncayley) '' geod (xs a) (ys a)) ((P₀ ∘ uncayley) '' geod (xs b) (ys b)) := by
    intro a b hab
    obtain ⟨A, C, hA, hC, hAC, l1, s1, o1⟩ := hor a
    obtain ⟨A', C', hA', hC', -, l2, s2, o2⟩ := hor b
    have hTT : Disjoint (γ' a '' Icc 0 1) (γ' b '' Icc 0 1) := by rw [← hTe, ← hTe]; exact hTd a (Finset.mem_univ _) b (Finset.mem_univ _) hab
    refine ((orthoArcs_of_disjoint hG.cover hG.keeps hTT l1 l2 hA hC hA' hC' hAC).resolve_right ?_).mono s1 s2
    intro hsame
    obtain ⟨g, hg, hmv⟩ : ∃ g : Moebius, IsDeck (P₀ ∘ uncayley) g ∧ Moves g (L a) (M a) (L b) (M b) := by
      obtain ⟨g, hg, h, h', hm⟩ := hsame
      refine ⟨g, hg, ?_⟩
      clear l1 l2 s1 s2 hAC
      rcases o1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases o2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨h, h', hm⟩
      · exact ⟨h, h', hm.symm⟩
      · exact ⟨h', h, hm.symm.imp And.symm And.symm⟩
      · exact ⟨h', h, hm.imp And.symm And.symm⟩
    have hne := hqd a b hab
    obtain ⟨h, h', ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hmv
    · have q1 := S.hole_eq (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) (hL a) (hL b) hg h e1
      have q2 := S.hole_eq (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) (hM a) (hM b) hg h' e2
      have q1' : (q a).1 = (q b).1 := Fin.succ_injective _ q1
      have q2' : (q a).2.1 = (q b).2.1 := Fin.succ_injective _ q2
      have hma := hmk a
      rw [q1, q2] at hma
      have h5 : SameLifts P₀ (Pa (q b).1) (Pa (q b).2.1) (γ' b) (γ' a) := S.sameLifts_of_moved (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) (hmk b) hma hg h h' e1 e2
      have h6 := hs a
      rw [q1', q2'] at h6
      exact hne.1 q1' q2' ((h6.symm.trans hP.cov (hR _) (hR _) h5.symm).trans hP.cov (hR _) (hR _) (hs b))
    · have q1 := S.hole_eq (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) (hL a) (hM b) hg h e1
      have q2 := S.hole_eq (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) (hM a) (hL b) hg h' e2
      have q1' : (q a).1 = (q b).2.1 := Fin.succ_injective _ q1
      have q2' : (q a).2.1 = (q b).1 := Fin.succ_injective _ q2
      have hma := hmk a
      rw [q1, q2] at hma
      have h5 : SameLifts P₀ (Pa (q b).2.1) (Pa (q b).1) (rev (γ' b)) (γ' a) := S.sameLifts_of_moved (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) (hmk b).reverse hma hg h h' e1 e2
      have h6 := hs a
      rw [q1', q2'] at h6
      exact hne.2 q1' q2' ((h6.symm.trans hP.cov (hR _) (hR _) h5.symm).trans hP.cov (hR _) (hR _) (hs b).reverse)
  have hxL : ∀ a, xs a ∈ limitSet (P₀ ∘ uncayley) (K (q a).1) := fun a => interior_subset ((hL a).2 (hperp a).mem)
  have hyM : ∀ a, ys a ∈ limitSet (P₀ ∘ uncayley) (K (q a).2.1) := fun a => interior_subset ((hM a).2 (hperp a).mem')
  have hmk' : ∀ a, ∃ (σ : ℝ → ℂ) (m n : Moebius), IsLift P₀ (γ' a) σ ∧ Coord P₀ (Pa (q a).1) m ∧ Coord P₀ (Pa (q a).2.1) n ∧ Begins σ m ∧ Begins (rev σ) n ∧ (0 < m.r * m.s ∧ xs a ∈ Ioo (m.onLine 0) (m.p / m.r)) ∧ (0 < n.r * n.s ∧ ys a ∈ Ioo (n.onLine 0) (n.p / n.r)) := fun a => by
    obtain ⟨σ, m, n, l1, hm, hn, b1, b2, ⟨La, Lb⟩, ⟨Ma, Mb⟩⟩ := hmk a
    exact ⟨σ, m, n, l1, hm, hn, b1, b2, ⟨S.rs _ (Fin.succ_ne_zero _) m hm, by rw [← La, ← Lb]; exact (hperp a).mem⟩, ⟨S.rs _ (Fin.succ_ne_zero _) n hn, by rw [← Ma, ← Mb]; exact (hperp a).mem'⟩⟩
  have hsame : ∀ a, SameLifts P₀ (Pa (q a).1) (Pa (q a).2.1) (arcPath P₀ xs ys a) (γ' a) := fun a => by
    obtain ⟨σ, m, n, l1, hm, hn, b1, b2, ⟨r1, x1⟩, ⟨r2, y1⟩⟩ := hmk' a
    have hxy := (hperp a).ne
    have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
    refine ⟨geodPath (xs a) (ys a), σ, m, n, ⟨continuous_geodPath.continuousOn, fun t ht => geodPath_upper hxy ht, fun _ _ => rfl⟩, l1, hm, hn, ?_, b1, ?_, b2⟩
    · exact begins_of_tendsto r1 (by filter_upwards [hI] with t ht using geodPath_upper hxy ht) x1 ((tendsto_geodPath_zero hxy).mono_right nhdsWithin_le_nhds)
    · rw [rev_geodPath]
      exact begins_of_tendsto r2 (by filter_upwards [hI] with t ht using geodPath_upper hxy.symm ht) y1 ((tendsto_geodPath_zero hxy.symm).mono_right nhdsWithin_le_nhds)
  have hsameq : ∀ a, SameLifts P₀ (Pa (q a).1) (Pa (q a).2.1) (arcPath P₀ xs ys a) (q a).2.2 := fun a => (hsame a).trans hP.cov (hR _) (hR _) (hs a)
  refine ⟨n, q, L, M, xs, ys, hn, hq, ⟨hperp, hinj, hdisj, hxL, hyM⟩, fun a => ⟨(hL a).1, (hM a).1⟩, fun a => ?_, fun a => ?_, hsameq, hqd, fun i j δ hδD => ?_⟩
  · obtain ⟨σ, m, n, -, hm, -, -, -, h1, -⟩ := hmk' a; exact ⟨m, hm, h1⟩
  · obtain ⟨σ, m, n, -, -, hn, -, -, -, h1⟩ := hmk' a; exact ⟨n, hn, h1⟩
  · -- otherwise the family is not maximal
    by_contra hno
    push Not at hno
    refine hmax ⟨Fin.cons (i, j, δ) q, Fin.cases hδD hq, ?_⟩
    have hnew : ∀ a, diff (i, j, δ) (q a) ∧ diff (q a) (i, j, δ) := fun a => by
      obtain ⟨n1, n2⟩ := hno a
      have k1 : (q a).1 = i → (q a).2.1 = j → ¬ SameLifts P₀ (Pa i) (Pa j) δ (q a).2.2 := fun e1 e2 h => n1 e1 e2 (by
        have h7 := hsameq a
        rw [e1, e2] at h7
        exact h.trans hP.cov (hR _) (hR _) h7.symm)
      have k2 : (q a).2.1 = i → (q a).1 = j → ¬ SameLifts P₀ (Pa i) (Pa j) δ (rev (q a).2.2) := fun e1 e2 h => n2 e1 e2 (by
        have h7 := (hsameq a).reverse
        rw [e1, e2] at h7
        exact h.trans hP.cov (hR _) (hR _) h7.symm)
      refine ⟨⟨fun e1 e2 h => ?_, fun e1 e2 h => ?_⟩, ⟨fun e1 e2 h => ?_, fun e1 e2 h => ?_⟩⟩
      · have e1' : i = (q a).1 := e1
        have e2' : j = (q a).2.1 := e2
        refine k1 e1'.symm e2'.symm ?_
        rw [e1', e2']; exact h
      · have e1' : i = (q a).2.1 := e1
        have e2' : j = (q a).1 := e2
        refine k2 e1'.symm e2'.symm ?_
        rw [e1', e2']; exact h
      · exact k1 e1 e2 (SameLifts.symm h)
      · have e1' : (q a).1 = j := e1
        have e2' : (q a).2.1 = i := e2
        refine k2 e2' e1' ?_
        have h8 : SameLifts P₀ (Pa j) (Pa i) (q a).2.2 (rev δ) := h
        have := h8.reverse
        rw [rev_rev] at this; exact this.symm
    intro a b
    refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
    · exact fun h => absurd rfl h
    · exact fun _ => (hnew b).1
    · exact fun _ => (hnew a).2
    · exact fun h => hqd a b fun e => h (e ▸ rfl)

end

end MLC.Waves
