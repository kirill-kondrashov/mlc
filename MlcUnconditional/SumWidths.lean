import MlcUnconditional.WideClasses
import MlcUnconditional.ClassSums

/-!
# Sums of widths of classes

For stage 7 of `docs/plans/bounded_satellites.md`; Lemma "monotonicity" of `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

* `HoleSystem.sum_core_le`: families of arcs in the cores of different classes live in disjoint sets, so their widths add up to at most the width of the union.
* **`HoleSystem.sum_pathWidth_le`**: the widths of finitely many different classes add up to at most the width of the union of their simple closed arcs, up to an absolute constant for each class.
* **`HoleSystem.sum_pathWidth_le_vertical`**: when the domain shrinks, the sum of the widths of finitely many classes decreases at most by the width of the vertical arcs, and by an absolute constant for each class.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Research MLC.Foundations MLC.Foundations.Riem MLC.Covering

noncomputable section

variable {Y : Set ℂ} {k : ℕ} {K : Fin k → Set ℂ} {P : Fin k → ℂ → ℂ} {l : Fin k → ℝ} {i₀ : Fin k} {P₀ : ℂ → ℂ}

namespace HoleSystem

variable (S : HoleSystem Y K P l i₀ P₀)
include S

/-- **Families in the cores of different classes.** -/
theorem sum_core_le {ι : Type*} (s : Finset ι) (L M : ι → Seg) (hL : ∀ i ∈ s, L i ∈ marks (P₀ ∘ uncayley) (range K) ∧ M i ∈ marks (P₀ ∘ uncayley) (range K) ∧ (L i).Left (M i)) (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ SameClass (P₀ ∘ uncayley) (L i) (M i) (L j) (M j))
    {𝒯 : ι → Set (Set ℂ)} (h𝒯 : ∀ i ∈ s, 𝒯 i ⊆ coreArcs (P₀ ∘ uncayley) (L i) (M i)) : ∑ i ∈ s, width (𝒯 i) ≤ width (⋃ i ∈ s, 𝒯 i) := by
  refine sum_width_le s (U := fun i => (P₀ ∘ uncayley) '' coreOpen (L i) (M i)) (fun i hi => ?_) (fun i hi j hj hij => ?_) (fun i hi => ?_) fun i hi => subset_biUnion_of_mem (u := 𝒯) hi
  · have hsub := coreOpen_subset (hL i hi).2.2
    have hinj := (S.marked.injOn_region le_rfl (hL i hi).1 (hL i hi).2.1 (hL i hi).2.2).mono hsub
    exact (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_coreOpen (S.marked.holo.mono (hsub.trans region_subset_upper)) hinj).measurableSet
  · exact (S.marked.disjoint_image_region le_rfl (hL i hi).1 (hL i hi).2.1 (hL j hj).1 (hL j hj).2.1 (hL i hi).2.2 (hne i hi j hj hij)).mono (image_mono (coreOpen_subset (hL i hi).2.2)) (image_mono (coreOpen_subset (hL j hj).2.2))
  · intro T hT
    obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := h𝒯 i hi hT
    exact image_mono (halfCircle_subset_coreOpen (hL i hi).2.2 hr)

/-- The marks of a path that is not trivial are different. -/
theorem marks_ne {i j : Fin k} (hi : i ≠ i₀) {δ : ℝ → ℂ} (hnt : i = j → ¬ Trivial Y (K i) δ) {L M : Seg} (hL : L ∈ over₁ (P₀ ∘ uncayley) K i) (hM : M ∈ over₁ (P₀ ∘ uncayley) K j) (h : MarksOf P₀ (P i) (P j) δ L M) : L ≠ M := fun e => by
  obtain ⟨σ, m, n, l1, hm, hn, b, e', ⟨a1, a2⟩, ⟨a3, a4⟩⟩ := h
  by_cases hij : i = j
  · subst hij
    exact hnt rfl ⟨P₀, P i, m, n, S.dom, S.ringCov _, ⟨σ, l1, hm, hn, b, e'⟩, S.begins_iff_of_ends hi hm hn (by rw [← a1, ← a3, e]) (by rw [← a2, ← a4, e])⟩
  · have hx : (L.a + L.b) / 2 ∈ Ioo L.a L.b := ⟨by linarith [L.lt], by linarith [L.lt]⟩
    exact not_both (S.compact _) (S.nonempty _) (S.compact _) (S.nonempty _) (S.disj _ _ hij) (interior_subset (hL.2 hx)) (interior_subset (hM.2 (e ▸ hx)))

/-- Marks of any path. -/
theorem exists_marksOf {i j : Fin k} (hi : i ≠ i₀) (hj : j ≠ i₀) {δ : ℝ → ℂ} (hδ : IsPath Y (K i) (K j) δ) : ∃ L M, L ∈ over₁ (P₀ ∘ uncayley) K i ∧ M ∈ over₁ (P₀ ∘ uncayley) K j ∧ MarksOf P₀ (P i) (P j) δ L M := by
  obtain ⟨m, n, σ, l1, hm, hn, b, e⟩ := exists_hasMarks S.dom (S.ringCov i) (S.ringCov j) hδ
  obtain ⟨L, hL, La, Lb⟩ := S.exists_seg hi hm
  obtain ⟨M, hM, Ma, Mb⟩ := S.exists_seg hj hn
  exact ⟨L, M, hL, hM, σ, m, n, l1, hm, hn, b, e, ⟨La, Lb⟩, ⟨Ma, Mb⟩⟩

/-- Moved marks are over one hole. -/
lemma hole_eq {i j : Fin k} (hi : i ≠ i₀) (hj : j ≠ i₀) {L M : Seg} (hL : L ∈ over₁ (P₀ ∘ uncayley) K i) (hM : M ∈ over₁ (P₀ ∘ uncayley) K j) {g : Moebius} (hg : IsDeck (P₀ ∘ uncayley) g) (h : g.Fits L) (e : Moebius.seg h = M) : i = j := by
  by_contra hij
  exact (S.twoHoles hj hi (Ne.symm hij)).foreign _ hM _ hL g hg h e

/-- **The widths of different classes add up.** Two classes are different if no path of one is, in one of the two directions, a path of the other. -/
theorem sum_pathWidth_le (hYb : Bornology.IsBounded Y) {α : Type*} [Fintype α] (p : α → Fin k × Fin k) (δ : α → ℝ → ℂ) (hp : ∀ a, (p a).1 ≠ i₀ ∧ (p a).2 ≠ i₀) (hδ : ∀ a, IsPath Y (K (p a).1) (K (p a).2) (δ a)) (hnt : ∀ a, (p a).1 = (p a).2 → ¬ Trivial Y (K (p a).1) (δ a))
    (hne : ∀ a b, a ≠ b → (p a = p b → ¬ SameLifts P₀ (P (p b).1) (P (p b).2) (δ a) (δ b)) ∧ (p a = (p b).swap → ¬ SameLifts P₀ (P (p b).2) (P (p b).1) (δ a) (rev (δ b)))) :
    ∑ a, pathWidth Y (K (p a).1) (K (p a).2) (δ a) ≤ width (⋃ a, {T | ∃ γ, Bridge Y (K (p a).1) (K (p a).2) γ ∧ SameLifts P₀ (P (p a).1) (P (p a).2) γ (δ a) ∧ T = γ '' Icc 0 1}) + Fintype.card α * ENNReal.ofReal classError := by
  classical
  choose L M hL hM hmk using fun a => S.exists_marksOf (hp a).1 (hp a).2 (hδ a)
  have hLM : ∀ a, L a ≠ M a := fun a => S.marks_ne (hp a).1 (hnt a) (hL a) (hM a) (hmk a)
  -- the marks in their order on the line
  have hor : ∀ a, ∃ A B : Seg, A ∈ marks (P₀ ∘ uncayley) (range K) ∧ B ∈ marks (P₀ ∘ uncayley) (range K) ∧ A.Left B ∧ ((A = L a ∧ B = M a) ∨ (A = M a ∧ B = L a)) := fun a => by
    rcases (S.sep _ (hL a).1 _ (hM a).1).resolve_left (hLM a) with h | h
    · exact ⟨_, _, (hL a).1, (hM a).1, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, (hM a).1, (hL a).1, h, .inr ⟨rfl, rfl⟩⟩
  choose A B hA hB hAB ho using hor
  -- the core of one class
  have hone : ∀ a, pathWidth Y (K (p a).1) (K (p a).2) (δ a) ≤ width (coreArcs (P₀ ∘ uncayley) (A a) (B a)) + ENNReal.ofReal classError ∧
      ∀ T ∈ coreArcs (P₀ ∘ uncayley) (A a) (B a), μH[1] T ≠ ⊤ → ∃ γ, Bridge Y (K (p a).1) (K (p a).2) γ ∧ SameLifts P₀ (P (p a).1) (P (p a).2) γ (δ a) ∧ IsArc (γ '' Icc 0 1) ∧ μH[1] (γ '' Icc 0 1 \ T) = 0 := fun a => by
    have hab := hAB a
    rcases ho a with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at hab ⊢
      refine ⟨S.pathWidth_le_core (hp a).1 (hp a).2 (hL a) (hM a) hab (hmk a), fun T hT hlen => ?_⟩
      obtain ⟨γ, h1, h2, h3, -, h4⟩ := S.core_bridge (hp a).1 (hp a).2 (hL a) (hM a) hab (hmk a) hT hlen
      exact ⟨γ, h1, h2, h3, h4⟩
    · rw [e1, e2] at hab ⊢
      refine ⟨?_, fun T hT hlen => ?_⟩
      · rw [← pathWidth_rev]; exact S.pathWidth_le_core (hp a).2 (hp a).1 (hM a) (hL a) hab (hmk a).reverse
      · obtain ⟨γ, h1, h2, h3, -, h4⟩ := S.core_bridge (hp a).2 (hp a).1 (hM a) (hL a) hab (hmk a).reverse hT hlen
        refine ⟨rev γ, h1.reverse, ?_, by rw [Bridge.image_rev]; exact h3, by rw [Bridge.image_rev]; exact h4⟩
        have := h2.reverse; rwa [rev_rev] at this
  -- different classes have different pairs of marks
  have hdiff : ∀ a b, a ≠ b → ¬ SameClass (P₀ ∘ uncayley) (A a) (B a) (A b) (B b) := by
    intro a b hab hsame
    -- in the marks of the paths
    obtain ⟨g, hg, hmv⟩ : ∃ g : Moebius, IsDeck (P₀ ∘ uncayley) g ∧ Moves g (L a) (M a) (L b) (M b) := by
      obtain ⟨g, hg, h, h', hm⟩ := hsame
      refine ⟨g, hg, ?_⟩
      rcases ho a with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases ho b with ⟨e3, e4⟩ | ⟨e3, e4⟩ <;> (generalize A a = A₁ at *; generalize B a = B₁ at *; generalize A b = A₂ at *; generalize B b = B₂ at *; subst e1 e2 e3 e4)
      · exact ⟨h, h', hm⟩
      · exact ⟨h, h', hm.symm⟩
      · exact ⟨h', h, hm.symm.imp And.symm And.symm⟩
      · exact ⟨h', h, hm.imp And.symm And.symm⟩
    obtain ⟨h, h', ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hmv
    · have q1 := S.hole_eq (hp a).1 (hp b).1 (hL a) (hL b) hg h e1
      have q2 := S.hole_eq (hp a).2 (hp b).2 (hM a) (hM b) hg h' e2
      have hq : p a = p b := Prod.ext q1 q2
      have hma := hmk a
      rw [hq] at hma
      exact (hne a b hab).1 hq (S.sameLifts_of_moved (hp b).1 (hp b).2 (hmk b) hma hg h h' e1 e2).symm
    · have q1 := S.hole_eq (hp a).1 (hp b).2 (hL a) (hM b) hg h e1
      have q2 := S.hole_eq (hp a).2 (hp b).1 (hM a) (hL b) hg h' e2
      have hq : p a = (p b).swap := Prod.ext q1 q2
      have hma := hmk a
      rw [q1, q2] at hma
      exact (hne a b hab).2 hq (S.sameLifts_of_moved (hp b).2 (hp b).1 (hmk b).reverse hma hg h h' e1 e2).symm
  calc ∑ a, pathWidth Y (K (p a).1) (K (p a).2) (δ a) ≤ ∑ a, (width (coreArcs (P₀ ∘ uncayley) (A a) (B a)) + ENNReal.ofReal classError) := Finset.sum_le_sum fun a _ => (hone a).1
    _ = ∑ a, width (coreArcs (P₀ ∘ uncayley) (A a) (B a)) + Fintype.card α * ENNReal.ofReal classError := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ ≤ _ := by
      gcongr
      refine (S.sum_core_le Finset.univ A B (fun a _ => ⟨hA a, hB a, hAB a⟩) (fun a _ b _ hab => hdiff a b hab) (𝒯 := fun a => coreArcs (P₀ ∘ uncayley) (A a) (B a)) fun a _ => Subset.rfl).trans ?_
      refine width_le_of_core S hYb (fun T hT => ?_) fun T hT _ hlen => ?_
      · obtain ⟨a, -, h⟩ := mem_iUnion₂.1 hT; exact coreArcs_subset S T h
      · obtain ⟨a, -, h⟩ := mem_iUnion₂.1 hT
        obtain ⟨γ, h1, h2, h3, h4⟩ := (hone a).2 T h hlen
        exact ⟨_, mem_iUnion.2 ⟨a, γ, h1, h2, rfl⟩, h3, h4⟩

/-- The width in a smaller domain `Y'` of the class of a path `δ` of `Y`. -/
def _root_.MLC.Waves.classWidth (P₀ P₁ P₂ : ℂ → ℂ) (Y' A B : Set ℂ) (δ : ℝ → ℂ) : ℝ≥0∞ := ⨆ (γ : ℝ → ℂ) (_ : IsPath Y' A B γ ∧ SameLifts P₀ P₁ P₂ γ δ), pathWidth Y' A B γ

/-- The arcs from the hole `A` through `Y'` to the rest of `Y`. -/
def _root_.MLC.Waves.vertical (Y Y' A : Set ℂ) : Set (Set ℂ) := {T | ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ γ 0 ∈ A ∧ MapsTo γ (Ioo 0 1) Y' ∧ γ 1 ∈ Y \ Y' ∧ InjOn γ (Ioo 0 1) ∧ T = γ '' Icc 0 1}

/-- **The loss of width in a smaller domain**, for the union of the classes. `e a = (p a).1` is one of the ends of the class `a`. -/
theorem sum_pathWidth_le_union (hYb : Bornology.IsBounded Y) {Y' : Set ℂ} (hY' : IsOpen Y') {α : Type*} [Fintype α] (p : α → Fin k × Fin k) (δ : α → ℝ → ℂ) (hfar : ∀ a, ∃ ε > 0, ∀ y ∈ Y, infDist y (K (p a).1) < ε → y ∈ Y')
    (hp : ∀ a, (p a).1 ≠ i₀ ∧ (p a).2 ≠ i₀) (hδ : ∀ a, IsPath Y (K (p a).1) (K (p a).2) (δ a)) (hnt : ∀ a, (p a).1 = (p a).2 → ¬ Trivial Y (K (p a).1) (δ a))
    (hne : ∀ a b, a ≠ b → (p a = p b → ¬ SameLifts P₀ (P (p b).1) (P (p b).2) (δ a) (δ b)) ∧ (p a = (p b).swap → ¬ SameLifts P₀ (P (p b).2) (P (p b).1) (δ a) (rev (δ b)))) :
    ∑ a, pathWidth Y (K (p a).1) (K (p a).2) (δ a) ≤ width (⋃ a, {T | ∃ γ, Bridge Y' (K (p a).1) (K (p a).2) γ ∧ SameLifts P₀ (P (p a).1) (P (p a).2) γ (δ a) ∧ T = γ '' Icc 0 1}) + ∑ i ∈ Finset.univ.image fun a => (p a).1, width (vertical Y Y' (K i)) + Fintype.card α * ENNReal.ofReal classError := by
  classical
  refine (S.sum_pathWidth_le hYb p δ hp hδ hnt hne).trans ?_
  gcongr
  -- the arcs that stay in the smaller domain, and the others
  set 𝒜 : α → Set (Set ℂ) := fun a => {T | ∃ γ, Bridge Y' (K (p a).1) (K (p a).2) γ ∧ SameLifts P₀ (P (p a).1) (P (p a).2) γ (δ a) ∧ T = γ '' Icc 0 1} with h𝒜
  have hcov : ∀ T ∈ ⋃ a, {T | ∃ γ, Bridge Y (K (p a).1) (K (p a).2) γ ∧ SameLifts P₀ (P (p a).1) (P (p a).2) γ (δ a) ∧ T = γ '' Icc 0 1}, IsArc T → ∃ S' ∈ (⋃ a, 𝒜 a) ∪ ⋃ i ∈ Finset.univ.image fun a => (p a).1, vertical Y Y' (K i), IsArc S' ∧ S' ⊆ T := by
    intro T hT hTa
    obtain ⟨a, γ, h1, h2, rfl⟩ := mem_iUnion.1 hT
    by_cases hst : MapsTo γ (Ioo 0 1) Y'
    · exact ⟨_, .inl (mem_iUnion.2 ⟨a, γ, ⟨h1.cont, h1.first, h1.last, hst, h1.inj⟩, h2, rfl⟩), hTa, Subset.rfl⟩
    · -- the first exit
      obtain ⟨t₁, ht₁, hout⟩ : ∃ t ∈ Ioo (0 : ℝ) 1, γ t ∉ Y' := by
        by_contra h; push Not at h; exact hst fun t ht => h t ht
      obtain ⟨ε, hε, hnear⟩ := hfar a
      -- the times of the exits are closed and not near `0`
      set G : Set ℝ := Icc 0 t₁ ∩ γ ⁻¹' (Y'ᶜ ∩ {z | ε ≤ infDist z (K (p a).1)}) with hG
      have hsub1 : Icc 0 t₁ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right ht₁.2.le
      have hGc : IsClosed G := (h1.cont.mono hsub1).preimage_isClosed_of_isClosed isClosed_Icc (hY'.isClosed_compl.inter (isClosed_le continuous_const (continuous_infDist_pt _)))
      have hmemG : ∀ t ∈ Ioc 0 t₁, γ t ∉ Y' → t ∈ G := fun t ht hn => by
        refine ⟨Ioc_subset_Icc_self ht, hn, ?_⟩
        by_contra hlt
        exact hn (hnear _ (h1.maps ⟨ht.1, ht.2.trans_lt ht₁.2⟩) (not_le.1 hlt))
      have hGne : G.Nonempty := ⟨t₁, hmemG t₁ ⟨ht₁.1, le_rfl⟩ hout⟩
      have hGb : BddBelow G := ⟨0, fun t ht => ht.1.1⟩
      set u := sInf G with hu
      have huG : u ∈ G := hGc.csInf_mem hGne hGb
      have hu0 : 0 < u := lt_of_le_of_ne huG.1.1 fun e => by
        have h5 : ε ≤ infDist (γ u) (K (p a).1) := huG.2.2
        rw [← e, infDist_zero_of_mem h1.first] at h5; linarith
      have hu1 : u < 1 := huG.1.2.trans_lt ht₁.2
      have hb : Bridge Y' (K (p a).1) {z | z ∈ Y \ Y'} (piece γ 0 u) := by
        refine h1.piece le_rfl hu0 hu1.le h1.first ⟨h1.maps ⟨hu0, hu1⟩, huG.2.1⟩ fun t ht => ?_
        by_contra hn
        exact absurd (csInf_le hGb (hmemG t ⟨ht.1, ht.2.le.trans huG.1.2⟩ hn)) (not_le.2 ht.2)
      have hsubT : piece γ 0 u '' Icc 0 1 ⊆ γ '' Icc 0 1 := by rw [piece_image γ hu0]; exact image_mono (Icc_subset_Icc le_rfl hu1.le)
      refine ⟨_, .inr (mem_iUnion₂.2 ⟨(p a).1, Finset.mem_image_of_mem _ (Finset.mem_univ a), piece γ 0 u, hb.cont, hb.first, hb.maps, hb.last, hb.inj, rfl⟩), ⟨(isCompact_Icc.image_of_continuousOn hb.cont).isSigmaCompact, isPreconnected_Icc.image _ hb.cont, ?_⟩, hsubT⟩
      have := hTa.sigmaFinite
      exact Measure.sigmaFinite_of_le _ (Measure.restrict_mono hsubT le_rfl)
  exact (width_le_of_overflow hcov).trans ((width_union_le _ _).trans (add_le_add le_rfl (width_biUnion_le _ _)))

/-- **The loss of width in a smaller domain** is at most the width of the vertical arcs. `e a` is one of the ends of the class `a`. -/
theorem sum_pathWidth_le_vertical (hYb : Bornology.IsBounded Y) {Y' : Set ℂ} {P' : ℂ → ℂ} {Pa' : Fin k → ℂ → ℂ} (hY' : Dom Y' P') (hR' : ∀ i, RingCov Y' (K i) (Pa' i)) (hsub : Y' ⊆ Y) (hesc : Escapes Y Y') (hfar : ∀ i, ∃ ε > 0, ∀ y ∈ Y, infDist y (K i) < ε → y ∈ Y')
    {α : Type*} [Fintype α] (p : α → Fin k × Fin k) (δ : α → ℝ → ℂ) (hp : ∀ a, (p a).1 ≠ i₀ ∧ (p a).2 ≠ i₀) (hδ : ∀ a, IsPath Y (K (p a).1) (K (p a).2) (δ a)) (hnt : ∀ a, (p a).1 = (p a).2 → ¬ Trivial Y (K (p a).1) (δ a))
    (hne : ∀ a b, a ≠ b → (p a = p b → ¬ SameLifts P₀ (P (p b).1) (P (p b).2) (δ a) (δ b)) ∧ (p a = (p b).swap → ¬ SameLifts P₀ (P (p b).2) (P (p b).1) (δ a) (rev (δ b)))) :
    ∑ a, pathWidth Y (K (p a).1) (K (p a).2) (δ a) ≤ ∑ a, classWidth P₀ (P (p a).1) (P (p a).2) Y' (K (p a).1) (K (p a).2) (δ a) + ∑ i ∈ Finset.univ.image fun a => (p a).1, width (vertical Y Y' (K i)) + Fintype.card α * ENNReal.ofReal classError := by
  classical
  refine (S.sum_pathWidth_le_union hYb hY'.isOpen p δ (fun a => hfar _) hp hδ hnt hne).trans ?_
  gcongr
  set 𝒜 : α → Set (Set ℂ) := fun a => {T | ∃ γ, Bridge Y' (K (p a).1) (K (p a).2) γ ∧ SameLifts P₀ (P (p a).1) (P (p a).2) γ (δ a) ∧ T = γ '' Icc 0 1} with h𝒜
  have hU : (⋃ a, 𝒜 a) = ⋃ a ∈ (Finset.univ : Finset α), 𝒜 a := by simp
  rw [hU]
  refine (width_biUnion_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  -- one class in the smaller domain
  rcases (𝒜 a).eq_empty_or_nonempty with h0 | ⟨T, γ₁, h1, h2, -⟩
  · rw [h0]
    have : width (∅ : Set (Set ℂ)) = 0 := by simpa using width_biUnion_le (∅ : Finset ℕ) fun _ => (∅ : Set (Set ℂ))
    rw [this]; exact zero_le
  refine le_trans ?_ (le_iSup₂_of_le γ₁ ⟨h1.isPath, h2⟩ le_rfl)
  refine (width_mono ?_).trans (width_class_le hY' (hR' _) (hR' _) h1.isPath)
  rintro _ ⟨γ, h3, h4, rfl⟩
  refine ⟨γ, h3.inj, ?_, image_mono Ioo_subset_Icc_self⟩
  obtain ⟨ε₁, hε₁, f1⟩ := hfar (p a).1
  obtain ⟨ε₂, hε₂, f2⟩ := hfar (p a).2
  obtain ⟨l₁, r1⟩ := (S.ringCov (p a).1).ring
  obtain ⟨l₂, r2⟩ := (S.ringCov (p a).2).ring
  obtain ⟨l₃, r3⟩ := (hR' (p a).1).ring
  obtain ⟨l₄, r4⟩ := (hR' (p a).2).ring
  exact (sameLifts_iff S.cover hY'.cov S.isOpen hY'.isOpen S.conn hY'.conn hsub hesc (S.cov _) (S.cov _) (hR' _).cov (hR' _).cov r1 r2 r3 r4 (lt_min hε₁ hε₂)
    (fun y hy h => h.elim (fun h => f1 y hy (h.trans_le (min_le_left _ _))) fun h => f2 y hy (h.trans_le (min_le_right _ _))) h3.maps h1.maps).2 (h4.trans S.cover (S.ringCov _) (S.ringCov _) h2.symm)

end HoleSystem

end

end MLC.Waves
