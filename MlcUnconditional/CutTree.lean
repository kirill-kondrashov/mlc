import MlcUnconditional.ShortestCut
import MlcUnconditional.Tripods

/-!
# A tree of cuts that makes a plane domain simply connected

For stage 4 of `docs/plans/bounded_satellites.md`, the third way of `docs/plans/literature_gaps.md`. No code of Kurik, no result of Jaswal, no hyperbolic geometry.

Let `K i`, `i ∈ ι`, be finitely many disjoint compact sets, the holes of a plane domain. They are joined one after another: `X 0` is one hole, and `X (k + 1)` has one hole more than `X k`, joined to it by a segment `[a k, b k]` that is shortest between the holes of `X k` and the others (the algorithm of Prim for a minimal spanning tree).

* `exists_cutTree`: such a sequence exists.
* `CutTree.meet`: two cuts meet only at a common end; `CutTree.cut_inter`: a cut meets the holes only at its two ends.
* **`CutTree.full`**: if the holes are connected and do not separate the plane, the union of all holes and cuts is compact, connected, and does not separate the plane. So the domain without the cuts is simply connected on the sphere.
-/

open Set Filter Topology Metric

namespace MLC.Plane

open MLC.Waves

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → Set ℂ}

/-- The union of some holes. -/
def holes (K : ι → Set ℂ) (X : Finset ι) : Set ℂ := ⋃ i ∈ X, K i

omit [Fintype ι] in
lemma holes_insert (j : ι) (X : Finset ι) : holes K (insert j X) = K j ∪ holes K X := by
  simp [holes]

omit [Fintype ι] [DecidableEq ι] in
lemma holes_mono {X X' : Finset ι} (h : X ⊆ X') : holes K X ⊆ holes K X' := biUnion_subset_biUnion_left h

/-- **The holes joined one after another by shortest segments.** -/
structure CutTree (K : ι → Set ℂ) (X : ℕ → Finset ι) (a b : ℕ → ℂ) : Prop where
  start : ∃ i, X 0 = {i}
  step : ∀ k, k + 1 < Fintype.card ι → ∃ j ∉ X k, X (k + 1) = insert j (X k) ∧ b k ∈ K j
  first : ∀ k, k + 1 < Fintype.card ι → a k ∈ holes K (X k)
  shortest : ∀ k, k + 1 < Fintype.card ι → ∀ x ∈ holes K (X k), ∀ y ∈ holes K (X k)ᶜ, dist (a k) (b k) ≤ dist x y

theorem exists_cutTree [Nonempty ι] (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty) : ∃ X a b, CutTree K X a b := by
  classical
  -- one step
  have hstep : ∀ X : Finset ι, ∃ (j : ι) (a b : ℂ), X.Nonempty → X ≠ Finset.univ → j ∉ X ∧ b ∈ K j ∧ a ∈ holes K X ∧ ∀ x ∈ holes K X, ∀ y ∈ holes K Xᶜ, dist a b ≤ dist x y := by
    intro X
    by_cases h : X.Nonempty ∧ X ≠ Finset.univ
    · obtain ⟨⟨i, hi⟩, hu⟩ := h
      obtain ⟨i', hi'⟩ : (Xᶜ).Nonempty := by rwa [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
      have c1 : ∀ Y : Finset ι, IsCompact (holes K Y) := fun Y => Y.isCompact_biUnion fun i _ => hK i
      obtain ⟨x, hx⟩ := hne i
      obtain ⟨y, hy⟩ := hne i'
      obtain ⟨a, ha, b, hb, hab⟩ := exists_shortest (c1 X) ⟨x, mem_biUnion hi hx⟩ (c1 Xᶜ).isClosed ⟨y, mem_biUnion hi' hy⟩
      obtain ⟨j, hj, hbj⟩ := mem_iUnion₂.1 hb
      exact ⟨j, a, b, fun _ _ => ⟨Finset.mem_compl.1 hj, hbj, ha, hab⟩⟩
    · exact ⟨Classical.arbitrary ι, 0, 0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose j a b h using hstep
  set X : ℕ → Finset ι := fun k => Nat.rec {Classical.arbitrary ι} (fun _ X => insert (j X) X) k with hX
  have hXs : ∀ k, X (k + 1) = insert (j (X k)) (X k) := fun k => rfl
  have hXne : ∀ k, (X k).Nonempty := fun k => by
    induction k with
    | zero => exact Finset.singleton_nonempty _
    | succ k ih => rw [hXs]; exact Finset.insert_nonempty _ _
  have hcard : ∀ k, (X k).card ≤ k + 1 := fun k => by
    induction k with
    | zero => exact (Finset.card_singleton _).le
    | succ k ih => rw [hXs]; exact (Finset.card_insert_le _ _).trans (by omega)
  have hnu : ∀ k, k + 1 < Fintype.card ι → X k ≠ Finset.univ := fun k hk e => by
    have := hcard k
    rw [e, Finset.card_univ] at this; omega
  refine ⟨X, fun k => a (X k), fun k => b (X k), ⟨_, rfl⟩, fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨h1, h2, -, -⟩ := h (X k) (hXne k) (hnu k hk)
    exact ⟨_, h1, hXs k, h2⟩
  · exact (h (X k) (hXne k) (hnu k hk)).2.2.1
  · exact (h (X k) (hXne k) (hnu k hk)).2.2.2

namespace CutTree

variable {X : ℕ → Finset ι} {a b : ℕ → ℂ}

lemma mono (T : CutTree K X a b) {k l : ℕ} (hkl : k ≤ l) (hl : l < Fintype.card ι) : X k ⊆ X l := by
  induction l, hkl using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ l _ ih =>
    obtain ⟨j, -, e, -⟩ := T.step l hl
    rw [e]; exact (ih (by omega)).trans (Finset.subset_insert _ _)

lemma second (T : CutTree K X a b) {k : ℕ} (hk : k + 1 < Fintype.card ι) : b k ∈ holes K (X (k + 1)) ∧ b k ∈ holes K (X k)ᶜ := by
  obtain ⟨j, hj, e, hb⟩ := T.step k hk
  exact ⟨mem_biUnion (by rw [e]; exact Finset.mem_insert_self _ _ : j ∈ X (k + 1)) hb, mem_biUnion (Finset.mem_compl.2 hj : j ∈ (X k)ᶜ) hb⟩

omit [Fintype ι] [DecidableEq ι] in
lemma disjoint_holes (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {Y Z : Finset ι} (h : Disjoint Y Z) : Disjoint (holes K Y) (holes K Z) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨i, hi, h1⟩ := mem_iUnion₂.1 hz
  obtain ⟨j, hj, h2⟩ := mem_iUnion₂.1 hz'
  exact disjoint_left.1 (hd i j fun e => Finset.disjoint_left.1 h hi (e ▸ hj)) h1 h2

lemma ne (T : CutTree K X a b) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {k : ℕ} (hk : k + 1 < Fintype.card ι) : a k ≠ b k := fun e =>
  disjoint_left.1 (disjoint_holes hd disjoint_compl_right) (T.first k hk) (e ▸ (T.second hk).2)

/-- **Two cuts meet only at a common end.** -/
theorem meet (T : CutTree K X a b) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) {k l : ℕ} (hkl : k < l) (hl : l + 1 < Fintype.card ι) {w : ℂ} (h1 : w ∈ segment ℝ (a k) (b k)) (h2 : w ∈ segment ℝ (a l) (b l)) : w = a l ∧ (w = a k ∨ w = b k) := by
  have hk : k + 1 < Fintype.card ι := by omega
  have hXX := T.mono hkl.le (by omega : l < _)
  refine cuts_meet_at_end (X := holes K (X k)) (X' := holes K (X l)) (Y := holes K (X k)ᶜ) (Y' := holes K (X l)ᶜ) (holes_mono hXX) (holes_mono (Finset.compl_subset_compl.2 hXX)) (fun z hz => ?_) (T.first k hk) (T.second hk).2
    (holes_mono (T.mono hkl (by omega)) (T.second hk).1) (T.first l hl) (T.second hl).2 (T.ne hd hk) (T.ne hd hl) (T.shortest k hk) (T.shortest l hl) h1 h2
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
  by_cases h : i ∈ X k
  · exact .inl (mem_biUnion h hzi)
  · exact .inr (mem_biUnion (Finset.mem_compl.2 h : i ∈ (X k)ᶜ) hzi)

/-- **A cut meets the holes only at its ends.** -/
theorem cut_inter (T : CutTree K X a b) {k : ℕ} (hk : k + 1 < Fintype.card ι) {w : ℂ} (hw : w ∈ segment ℝ (a k) (b k)) : (w ∈ holes K (X k) → w = a k) ∧ (w ∈ holes K (X k)ᶜ → w = b k) := by
  have h := T.shortest k hk
  constructor
  · intro h1
    have := dist_le_of_mem_segment (T.second hk).2 h hw w h1
    rw [dist_self] at this
    exact dist_le_zero.1 this
  · intro h1
    have := dist_le_of_mem_segment (A := holes K (X k)ᶜ) (B := holes K (X k)) (T.first k hk) (fun x hx y hy => by rw [dist_comm (b k), dist_comm x y]; exact h y hy x hx) (segment_symm ℝ (a k) (b k) ▸ hw) w h1
    rw [dist_self] at this
    exact dist_le_zero.1 this

/-- The first holes with their cuts. -/
noncomputable def part (K : ι → Set ℂ) (X : ℕ → Finset ι) (a b : ℕ → ℂ) (k : ℕ) : Set ℂ := holes K (X k) ∪ ⋃ l ∈ Finset.range k, segment ℝ (a l) (b l)

/-- **The holes with the cuts are connected and do not separate the plane.** -/
theorem full (T : CutTree K X a b) (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, IsPreconnected (K i)) (hf : ∀ i, IsPreconnected (K i)ᶜ) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    ∀ k < Fintype.card ι, IsCompact (part K X a b k) ∧ IsPreconnected (part K X a b k) ∧ IsPreconnected (part K X a b k)ᶜ := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨i, hi⟩ := T.start
    have e : part K X a b 0 = K i := by simp [part, hi, holes]
    rw [e]; exact ⟨hK i, hc i, hf i⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨j, hj, e, hb⟩ := T.step k hk
    set S := segment ℝ (a k) (b k) with hS
    have hSc : IsCompact S := by rw [hS, segment_eq_image_lineMap]; exact isCompact_Icc.image (by fun_prop)
    have hSp : IsPreconnected S := (convex_segment _ _).isPreconnected
    have e1 : part K X a b (k + 1) = part K X a b k ∪ (S ∪ K j) := by
      simp only [part, e, holes_insert, Finset.range_add_one, Finset.set_biUnion_insert]
      ext z; simp only [mem_union]; tauto
    have haS : a k ∈ S := left_mem_segment ℝ _ _
    have hbS : b k ∈ S := right_mem_segment ℝ _ _
    have hap : a k ∈ part K X a b k := .inl (T.first k hk)
    -- the new piece meets the old part in one point
    have hint : part K X a b k ∩ (S ∪ K j) = {a k} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨hap, .inl haS⟩)
      rintro z ⟨hz1 | hz1, hz2 | hz2⟩
      · exact (T.cut_inter hk hz2).1 hz1
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz1
        exact absurd hz2 (disjoint_left.1 (hd i j fun h => hj (h ▸ hi)) hzi)
      · obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz1
        exact (T.meet hd (Finset.mem_range.1 hl) hk hzl hz2).1
      · obtain ⟨l, hl, hzl⟩ := mem_iUnion₂.1 hz1
        have hl' := Finset.mem_range.1 hl
        have hjl : j ∈ (X l)ᶜ := Finset.mem_compl.2 fun h => hj (T.mono hl'.le (by omega) h)
        have h4 := (T.cut_inter (by omega : l + 1 < _) hzl).2 (mem_biUnion hjl hz2)
        obtain ⟨i, hi, hbi⟩ := mem_iUnion₂.1 (T.second (by omega : l + 1 < _)).1
        rw [← h4] at hbi
        exact absurd hz2 (disjoint_left.1 (hd i j fun h => hj (h ▸ T.mono hl' (by omega) hi)) hbi)
    have hSK : IsPreconnected (S ∪ K j) := hSp.union (b k) hbS hb (hc j)
    -- the new piece does not separate
    have hsep : ∀ {C D : Set ℂ}, IsCompact C → IsCompact D → IsPreconnected (C ∩ D) → IsPreconnected Cᶜ → IsPreconnected Dᶜ → IsPreconnected (C ∪ D)ᶜ := by
      intro C D hC hD hCD hC' hD'
      refine isPreconnected_of_forall_pair fun p hp q hq => ?_
      have hpC : p ∉ C := fun h => hp (.inl h)
      have hpD : p ∉ D := fun h => hp (.inr h)
      have hqC : q ∉ C := fun h => hq (.inl h)
      have hqD : q ∉ D := fun h => hq (.inr h)
      have h := Foundations.Wind.janiszewski hC hD hCD hpC hpD hqC hqD (hC'.subset_connectedComponentIn hpC Subset.rfl hqC) (hD'.subset_connectedComponentIn hpD Subset.rfl hqD)
      exact ⟨connectedComponentIn (C ∪ D)ᶜ p, connectedComponentIn_subset _ _, mem_connectedComponentIn hp, h, isPreconnected_connectedComponentIn⟩
    have hSf : IsPreconnected Sᶜ := by
      have hne := T.ne hd hk
      set γ : C(unitInterval, ℂ) := ⟨fun t => a k + (t : ℝ) • (b k - a k), by fun_prop⟩ with hγ
      have hγi : Function.Injective γ := fun s t e => by
        have e1 : (s : ℝ) • (b k - a k) = (t : ℝ) • (b k - a k) := add_left_cancel (a := a k) e
        exact Subtype.ext (smul_left_injective ℝ (sub_ne_zero.2 hne.symm) e1)
      have hr : range γ = S := by
        rw [hS, segment_eq_image']
        ext z
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨t, t.2, rfl⟩
        · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
      rw [← hr]
      exact (Foundations.Wind.isConnected_compl_arc γ hγi).isPreconnected
    have hSKi : IsPreconnected (S ∩ K j) := by
      have : S ∩ K j = {b k} := Subset.antisymm (fun z hz => (T.cut_inter hk hz.1).2 (mem_biUnion (Finset.mem_compl.2 hj : j ∈ (X k)ᶜ) hz.2)) (singleton_subset_iff.2 ⟨hbS, hb⟩)
      rw [this]; exact isPreconnected_singleton
    rw [e1]
    exact ⟨h1.union (hSc.union (hK j)), h2.union (a k) hap (.inl haS) hSK, hsep h1 (hSc.union (hK j)) (by rw [hint]; exact isPreconnected_singleton) h3 (hsep hSc (hK j) hSKi hSf (hf j))⟩

end CutTree

end MLC.Plane
