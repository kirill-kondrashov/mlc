import MlcUnconditional.LinearClasses

/-!
# Two disjoint loops at one hole that enclose the same holes

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

* `IsArcAt K i A`: an open arc `A` with both ends at the hole `K i`, as a set.
* **`exists_region_between`**: if two disjoint loops at one hole enclose the same holes, and at least one, then there is a component of the complement of both, without holes, that comes near both and lies on one side of each: it misses another component that comes near the loop.
* `exists_region_inside`: a loop that encloses no hole has a component of the complement without holes on one side.
-/

open Set Filter Topology Metric

namespace MLC.Plane

variable {n : ℕ} {K : Fin n → Set ℂ} {z₀ : ℂ} {A B : Set ℂ} {i : Fin n}

/-- An open arc with both ends at one hole. -/
structure IsArcAt (K : Fin n → Set ℂ) (z₀ : ℂ) (i : Fin n) (A : Set ℂ) : Prop where
  conn : IsPreconnected A
  nonempty : A.Nonempty
  compact : IsCompact (K i ∪ A)
  union : IsPreconnected (K i ∪ A)
  off : ∀ k, Disjoint A (K k)
  base : z₀ ∉ A

/-- What the region between two arcs satisfies: another component on the other side of the arc. -/
def OneSided (D A : Set ℂ) : Prop := ∃ O : Set ℂ, Disjoint O D ∧ Disjoint O A ∧ (closure O ∩ A).Nonempty

namespace IsArcAt

lemma isRing (hK : Holes K z₀) (h : IsArcAt K z₀ i A) : IsRing K z₀ {i} (K i ∪ A) := by
  obtain ⟨x, hx⟩ := hK.nonempty i
  refine ⟨h.compact, h.union, ⟨x, .inl hx⟩, fun h1 => h1.elim (hK.base i) h.base, fun v hv => by rw [Finset.mem_singleton.1 hv]; exact subset_union_left, fun k hk => ?_⟩
  exact (hK.disj k i (by simpa using hk)).union_right (h.off k).symm

/-- Every component off a loop comes near the loop. -/
lemma touch (hK : Holes K z₀) (h : IsArcAt K z₀ i A) {w : ℂ} (hw : w ∉ K i ∪ A) : (closure (connectedComponentIn (K i ∪ A)ᶜ w) ∩ A).Nonempty := by
  by_contra hno
  have h1 := component_of_not_touch h.compact.isClosed hw hno (hK.full i) disjoint_compl_left (fun h => hw (.inl h))
  obtain ⟨a, ha⟩ := h.nonempty
  exact connectedComponentIn_subset _ _ (h1 (disjoint_left.1 (h.off i) ha)) (.inr ha)

/-- Two components are equal or disjoint. -/
lemma _root_.MLC.Plane.component_disjoint {F : Set ℂ} {x y : ℂ} (hx : x ∉ F) (h : x ∉ connectedComponentIn Fᶜ y) : Disjoint (connectedComponentIn Fᶜ x) (connectedComponentIn Fᶜ y) :=
  disjoint_left.2 fun z hz hz' => h (by rw [connectedComponentIn_eq hz', ← connectedComponentIn_eq hz]; exact mem_connectedComponentIn hx)

/-- **A region between two loops.** -/
theorem exists_region_between (hK : Holes K z₀) (hA : IsArcAt K z₀ i A) (hB : IsArcAt K z₀ i B) (hAB : Disjoint A B) (he : enc K z₀ {i} (K i ∪ A) = enc K z₀ {i} (K i ∪ B)) (hne : (enc K z₀ {i} (K i ∪ A)).Nonempty) :
    ∃ w ∉ K i ∪ (A ∪ B), (∀ k, k ≠ i → Disjoint (K k) (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w)) ∧ z₀ ∉ connectedComponentIn (K i ∪ (A ∪ B))ᶜ w ∧ (closure (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w) ∩ A).Nonempty ∧
      OneSided (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w) A ∧ OneSided (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w) B ∧ (closure (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w) ∩ B).Nonempty := by
  -- if the second loop misses the outer part of the first one
  have key : ∀ {A B : Set ℂ}, IsArcAt K z₀ i A → IsArcAt K z₀ i B → Disjoint A B → enc K z₀ {i} (K i ∪ A) = enc K z₀ {i} (K i ∪ B) → (enc K z₀ {i} (K i ∪ A)).Nonempty → Disjoint B (outer (K i ∪ A) z₀) →
      ∃ w ∉ K i ∪ (A ∪ B), (∀ k, k ≠ i → Disjoint (K k) (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w)) ∧ z₀ ∉ connectedComponentIn (K i ∪ (A ∪ B))ᶜ w ∧ (closure (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w) ∩ A).Nonempty ∧
        OneSided (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w) A ∧ OneSided (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w) B ∧ (closure (connectedComponentIn (K i ∪ (A ∪ B))ᶜ w) ∩ B).Nonempty := by
    intro A B hA hB hAB he hne hd
    have rA := hA.isRing hK
    have rB := hB.isRing hK
    have hi : (K i ∪ A) ∩ (K i ∪ B) = K i := by rw [← union_inter_distrib_left, hAB.inter_eq, union_empty]
    have hBO : Disjoint (K i ∪ B) (outer (K i ∪ A) z₀) := Disjoint.union_left (outer_disjoint.mono_right subset_union_left).symm hd
    have hOO : outer (K i ∪ A) z₀ ⊆ outer (K i ∪ B) z₀ := outer_subset rA.base hBO
    -- the first loop is in the outer part of the second one
    have hAO : A ⊆ outer (K i ∪ B) z₀ := by
      have hoff : Disjoint A (K i ∪ B) := (hA.off i).union_right hAB
      by_contra hno
      have h1 : Disjoint A (outer (K i ∪ B) z₀) := by
        by_contra h2; exact hno (subset_of_meets hA.conn hoff (not_disjoint_iff_nonempty_inter.1 h2))
      have h2 : outer (K i ∪ B) z₀ ⊆ outer (K i ∪ A) z₀ := outer_subset rB.base (Disjoint.union_left (outer_disjoint.mono_right subset_union_left).symm h1)
      have h3 := component_eq_of_both rA.compact.isClosed rA.base rB.base (by rw [hi]; exact hK.full i) (Subset.antisymm hOO h2)
      rw [hi] at h3
      obtain ⟨a, ha⟩ := hA.nonempty
      exact connectedComponentIn_subset _ _ (h3 (disjoint_left.1 (hA.off i) ha)) (.inr ha)
    obtain ⟨b, hb⟩ := hB.nonempty
    have hbA : b ∉ K i ∪ A := fun h => h.elim (disjoint_left.1 (hB.off i) hb) (disjoint_right.1 hAB hb)
    set W := connectedComponentIn (K i ∪ A)ᶜ b with hW
    have hWO : Disjoint W (outer (K i ∪ A) z₀) := component_disjoint hbA (disjoint_left.1 hd hb)
    -- a point of `W` next to the first loop
    obtain ⟨a, haW, haA⟩ := hA.touch hK hbA
    have hO'o : IsOpen (outer (K i ∪ B) z₀) := rB.compact.isClosed.isOpen_compl.connectedComponentIn
    obtain ⟨x, hxO, hxW⟩ := mem_closure_iff.1 haW _ hO'o (hAO haA)
    have hxA : x ∉ K i ∪ A := connectedComponentIn_subset _ _ hxW
    have hxB : x ∉ K i ∪ B := connectedComponentIn_subset _ _ hxO
    have hx : x ∉ K i ∪ (A ∪ B) := fun h => h.elim (fun h => hxA (.inl h)) fun h => h.elim (fun h => hxA (.inr h)) fun h => hxB (.inr h)
    set D := connectedComponentIn (K i ∪ (A ∪ B))ᶜ x with hD
    have hDoff : Disjoint D (K i ∪ (A ∪ B)) := disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz
    have hxD : x ∈ D := mem_connectedComponentIn hx
    have hDW : D ⊆ W := subset_of_meets isPreconnected_connectedComponentIn (hDoff.mono_right (union_subset_union_right _ subset_union_left)) ⟨x, hxD, hxW⟩
    have hDO : D ⊆ outer (K i ∪ B) z₀ := subset_of_meets isPreconnected_connectedComponentIn (hDoff.mono_right (union_subset_union_right _ subset_union_right)) ⟨x, hxD, hxO⟩
    have hcl : IsClosed (K i ∪ (A ∪ B)) := by
      have : K i ∪ (A ∪ B) = (K i ∪ A) ∪ (K i ∪ B) := by ext z; simp only [mem_union]; tauto
      rw [this]; exact rA.compact.isClosed.union rB.compact.isClosed
    have eB : K i ∪ (A ∪ B) = (K i ∪ B) ∪ A := by ext z; simp only [mem_union]; tauto
    have eA : K i ∪ (A ∪ B) = (K i ∪ A) ∪ B := by ext z; simp only [mem_union]; tauto
    refine ⟨x, hx, fun k hk => ?_, fun hz => disjoint_left.1 hWO (hDW hz) (mem_connectedComponentIn rA.base), ?_, ⟨outer (K i ∪ A) z₀, (hWO.mono_left hDW).symm, outer_disjoint.mono_right subset_union_right, hA.touch hK rA.base⟩, ?_, ?_⟩
    · -- no holes
      by_contra hno
      have hkV : k ∉ ({i} : Finset (Fin n)) := by simpa using hk
      have h1 : K k ⊆ D := subset_of_meets (hK.conn k) ((hK.disj k i hk).union_right ((hA.off k).symm.union_right (hB.off k).symm)) (not_disjoint_iff_nonempty_inter.1 hno)
      have h2 : k ∈ enc K z₀ {i} (K i ∪ A) := mem_enc.2 ⟨hkV, hWO.mono_left (h1.trans hDW)⟩
      rw [he] at h2
      obtain ⟨y, hy⟩ := hK.nonempty k
      exact disjoint_left.1 (mem_enc.1 h2).2 hy (hDO (h1 hy))
    · by_contra hno
      have h1 := component_of_not_touch (F := K i ∪ B) (A := A) (eB ▸ hcl) (eB ▸ hx) (by rw [← eB]; exact hno) isPreconnected_connectedComponentIn (outer_disjoint (F := K i ∪ B) (z₀ := z₀)) hxO
      rw [← eB] at h1
      exact disjoint_left.1 hDoff (h1 (hAO haA)) (.inr (.inl haA))
    · -- the other side of the second loop
      obtain ⟨k, hk⟩ := hne
      rw [he] at hk
      obtain ⟨k1, k2⟩ := mem_enc.1 hk
      obtain ⟨y, hy⟩ := hK.nonempty k
      have hyB : y ∉ K i ∪ B := disjoint_left.1 (rB.off k k1) hy
      exact ⟨connectedComponentIn (K i ∪ B)ᶜ y, (component_disjoint hyB (disjoint_left.1 k2 hy)).mono_right hDO, disjoint_left.2 fun z hz hzB => connectedComponentIn_subset _ _ hz (.inr hzB), hB.touch hK hyB⟩
    · by_contra hno
      have h1 := component_of_not_touch (F := K i ∪ A) (A := B) (eA ▸ hcl) (eA ▸ hx) (by rw [← eA]; exact hno) isPreconnected_connectedComponentIn (disjoint_left.2 fun z (hz : z ∈ W) => connectedComponentIn_subset _ _ hz) hxW
      rw [← eA] at h1
      exact disjoint_left.1 hDoff (h1 (mem_connectedComponentIn hbA)) (.inr (.inr hb))
  by_cases a : Disjoint B (outer (K i ∪ A) z₀)
  · exact key hA hB hAB he hne a
  by_cases b : Disjoint A (outer (K i ∪ B) z₀)
  · obtain ⟨w, w1, w2, w3, w4, w5, w6, w7⟩ := key hB hA hAB.symm he.symm (he ▸ hne) b
    rw [union_comm B A] at w1 w2 w3 w4 w5 w6 w7
    exact ⟨w, w1, w2, w3, w7, w6, w5, w4⟩
  -- otherwise they enclose disjoint sets
  exfalso
  have hi : (K i ∪ A) ∩ (K i ∪ B) = K i := by rw [← union_inter_distrib_left, hAB.inter_eq, union_empty]
  have a1 : B ⊆ outer (K i ∪ A) z₀ := subset_of_meets hB.conn ((hB.off i).union_right hAB.symm) (not_disjoint_iff_nonempty_inter.1 a)
  have b1 : A ⊆ outer (K i ∪ B) z₀ := subset_of_meets hA.conn ((hA.off i).union_right hAB) (not_disjoint_iff_nonempty_inter.1 b)
  have hd := (hA.isRing hK).enc_disjoint (hB.isRing hK) hK.nonempty (by rw [hi]; exact hK.full i) (fun z hz => a1 (hz.1.resolve_left fun h => hz.2 (.inl h))) fun z hz => b1 (hz.1.resolve_left fun h => hz.2 (.inl h))
  rw [← he, Finset.disjoint_self_iff_empty] at hd
  exact hne.ne_empty hd

end IsArcAt

end MLC.Plane
