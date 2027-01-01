import MlcUnconditional.Laminar
import MlcUnconditional.ConnectedSeparator

/-!
# Disjoint loops at the holes of a plane domain: at most two for each hole

For stage 4 of `docs/plans/bounded_satellites.md`: the arcs from a hole to itself. No code of Kurik, no result of Jaswal.

Let `K_i` be disjoint compact connected holes and `z₀` a point off them. A set `T` at the hole `K_i` (an arc from `K_i` to itself) *encloses* the holes that `K_i ∪ T` separates from `z₀`; `enclosed K z₀ i T` is the set of their indices.

* `outer F z₀`: the component of `z₀` off `F`; `outer_subset`, `union_outer`: how two of them lie.
* `nested_or_disjoint_of_ne`, `nested_or_disjoint_same`: for disjoint `T`, `S`, at different holes or at the same full hole, the enclosed sets are nested or disjoint, and they are different for different holes.
* **`card_loops_le`**: disjoint loops with different holes or different enclosed sets, none of them empty, are at most `2 n`.
-/

open Set Filter Topology Metric

namespace MLC.Plane

/-- The component of `z₀` off `F`. -/
noncomputable def outer (F : Set ℂ) (z₀ : ℂ) : Set ℂ := connectedComponentIn Fᶜ z₀

variable {F F' : Set ℂ} {z₀ : ℂ}

lemma outer_disjoint : Disjoint (outer F z₀) F := disjoint_left.2 fun _ hz hz' => connectedComponentIn_subset _ _ hz hz'

/-- A connected set off `F` that meets the component of `y` is in it. -/
lemma subset_of_meets {C : Set ℂ} {y : ℂ} (hC : IsPreconnected C) (hCF : Disjoint C F) (h : (C ∩ connectedComponentIn Fᶜ y).Nonempty) : C ⊆ connectedComponentIn Fᶜ y := by
  obtain ⟨x, hx, hxy⟩ := h
  rw [connectedComponentIn_eq hxy]
  exact hC.subset_connectedComponentIn hx fun z hz hzF => disjoint_left.1 hCF hz hzF

/-- The component touches `F`. -/
lemma isPreconnected_union_component (hF : IsClosed F) (hFne : F.Nonempty) (hFc : IsPreconnected F) {y : ℂ} (hy : y ∉ F) : IsPreconnected (connectedComponentIn Fᶜ y ∪ F) := by
  set O := connectedComponentIn Fᶜ y with hO
  have hOo : IsOpen O := hF.isOpen_compl.connectedComponentIn
  have hyO : y ∈ O := mem_connectedComponentIn hy
  have : (closure O ∩ F).Nonempty := by
    by_contra h
    have h1 : closure O ⊆ O := by
      refine subset_of_meets isPreconnected_connectedComponentIn.closure (disjoint_left.2 fun z hz hz' => h ⟨z, hz, hz'⟩) ⟨y, subset_closure hyO, hyO⟩
    have h2 : IsClopen O := ⟨closure_subset_iff_isClosed.1 h1, hOo⟩
    have h3 : O = univ := h2.eq_univ ⟨y, hyO⟩
    obtain ⟨z, hz⟩ := hFne
    exact connectedComponentIn_subset _ _ (h3 ▸ mem_univ z : z ∈ O) hz
  obtain ⟨x, hx, hxF⟩ := this
  have h1 : IsPreconnected (insert x O) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hx subset_closure)
  have := h1.union x (mem_insert _ _) hxF hFc
  rwa [insert_union, insert_eq_of_mem (mem_union_right _ hxF)] at this

/-- **If `F'` misses the outer part of `F`, then `F` and its outer part are in the outer part of `F'`.** -/
lemma union_outer (hF : IsClosed F) (hFne : F.Nonempty) (hFc : IsPreconnected F) (hz : z₀ ∉ F) (hd : Disjoint F F') (h : Disjoint F' (outer F z₀)) : outer F z₀ ∪ F ⊆ outer F' z₀ :=
  (isPreconnected_union_component hF hFne hFc hz).subset_connectedComponentIn (.inl (mem_connectedComponentIn hz)) fun _ hz hz' => hz.elim (disjoint_left.1 h hz') fun h => disjoint_left.1 hd h hz'

lemma outer_subset (hz : z₀ ∉ F) (h : Disjoint F' (outer F z₀)) : outer F z₀ ⊆ outer F' z₀ :=
  isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hz) fun _ hz hz' => disjoint_left.1 h hz' hz

variable {n : ℕ} {K : Fin n → Set ℂ}

/-- The holes that `K i ∪ T` separates from `z₀`. -/
noncomputable def enclosed (K : Fin n → Set ℂ) (z₀ : ℂ) (i : Fin n) (T : Set ℂ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun k => k ≠ i ∧ Disjoint (K k) (outer (K i ∪ T) z₀)

lemma mem_enclosed {i k : Fin n} {T : Set ℂ} : k ∈ enclosed K z₀ i T ↔ k ≠ i ∧ Disjoint (K k) (outer (K i ∪ T) z₀) := by simp [enclosed]

/-- A loop at a hole. -/
structure IsLoop (K : Fin n → Set ℂ) (z₀ : ℂ) (i : Fin n) (T : Set ℂ) : Prop where
  compact : IsCompact T
  connected : IsPreconnected (K i ∪ T)
  inner : IsPreconnected (T \ K i)
  off : ∀ k ≠ i, Disjoint T (K k)
  base : z₀ ∉ T

variable (hK : ∀ i, IsCompact (K i)) (hne : ∀ i, (K i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hz : ∀ i, z₀ ∉ K i)

include hd in
lemma IsLoop.disjoint_hole {i k : Fin n} {T : Set ℂ} (h : IsLoop K z₀ i T) (hk : k ≠ i) : Disjoint (K k) (K i ∪ T) := (hd k i hk).union_right (h.off k hk).symm

include hK hne hd hz in
/-- **Loops at different holes.** -/
theorem nested_or_disjoint_of_ne {i j : Fin n} (hij : i ≠ j) {T S : Set ℂ} (hT : IsLoop K z₀ i T) (hS : IsLoop K z₀ j S) (hTS : Disjoint T S) (hneT : (enclosed K z₀ i T).Nonempty) :
    (enclosed K z₀ i T).NestedOrDisjoint (enclosed K z₀ j S) ∧ enclosed K z₀ i T ≠ enclosed K z₀ j S := by
  have hFF : Disjoint (K i ∪ T) (K j ∪ S) := ((hd i j hij).union_right (hS.off i hij).symm).union_left ((hT.off j hij.symm).union_right hTS)
  -- one set misses the outer part of the other
  have key : ∀ {i j : Fin n} {T S : Set ℂ}, i ≠ j → IsLoop K z₀ i T → IsLoop K z₀ j S → Disjoint (K i ∪ T) (K j ∪ S) → Disjoint (K j ∪ S) (outer (K i ∪ T) z₀) → enclosed K z₀ j S ⊆ enclosed K z₀ i T ∧ enclosed K z₀ i T ≠ enclosed K z₀ j S := by
    intro i j T S hij hT hS hFF h
    have h1 := union_outer ((hK i).union hT.compact).isClosed ((hne i).inl) hT.connected (fun h => h.elim (hz i) hT.base) hFF h
    refine ⟨fun k hk => ?_, fun e => ?_⟩
    · obtain ⟨h2, h3⟩ := mem_enclosed.1 hk
      refine mem_enclosed.2 ⟨fun e => ?_, h3.mono_right (subset_union_left.trans h1)⟩
      obtain ⟨x, hx⟩ := hne i
      exact disjoint_left.1 h3 (e ▸ hx) (h1 (.inr (.inl hx)))
    · have h4 : j ∈ enclosed K z₀ i T := mem_enclosed.2 ⟨hij.symm, h.mono_left subset_union_left⟩
      rw [e] at h4
      exact (mem_enclosed.1 h4).1 rfl
  by_cases h1 : Disjoint (K j ∪ S) (outer (K i ∪ T) z₀)
  · obtain ⟨h2, h3⟩ := key hij hT hS hFF h1
    exact ⟨.inr (.inl h2), h3⟩
  by_cases h2 : Disjoint (K i ∪ T) (outer (K j ∪ S) z₀)
  · obtain ⟨h3, h4⟩ := key hij.symm hS hT hFF.symm h2
    exact ⟨.inl h3, h4.symm⟩
  -- otherwise each is in the outer part of the other
  have h3 : K i ∪ T ⊆ outer (K j ∪ S) z₀ := subset_of_meets hT.connected hFF (not_disjoint_iff_nonempty_inter.1 h2)
  have h4 : K j ∪ S ⊆ outer (K i ∪ T) z₀ := subset_of_meets hS.connected hFF.symm (not_disjoint_iff_nonempty_inter.1 h1)
  have hdis : Disjoint (enclosed K z₀ i T) (enclosed K z₀ j S) := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    obtain ⟨a1, a2⟩ := mem_enclosed.1 hk
    obtain ⟨b1, b2⟩ := mem_enclosed.1 hk'
    obtain ⟨x, hx⟩ := hne k
    have hxF : x ∉ K i ∪ T := disjoint_left.1 (hT.disjoint_hole hd a1) hx
    have h5 := isPreconnected_union_component ((hK i).union hT.compact).isClosed ((hne i).inl) hT.connected hxF
    -- the component of `x` misses `K j ∪ S`
    have h6 : Disjoint (connectedComponentIn (K i ∪ T)ᶜ x ∪ (K i ∪ T)) (K j ∪ S) := by
      refine Disjoint.union_left (disjoint_left.2 fun y hy hy' => ?_) hFF
      have h7 : y ∈ outer (K i ∪ T) z₀ := h4 hy'
      have h8 : x ∈ outer (K i ∪ T) z₀ := by
        rw [outer, connectedComponentIn_eq h7, ← connectedComponentIn_eq hy]; exact mem_connectedComponentIn hxF
      exact disjoint_left.1 a2 hx h8
    obtain ⟨y, hy⟩ := hne i
    have h9 := subset_of_meets h5 h6 ⟨y, .inr (.inl hy), h3 (.inl hy)⟩
    exact disjoint_left.1 b2 hx (h9 (.inl (mem_connectedComponentIn hxF)))
  refine ⟨.inr (.inr hdis), fun e => ?_⟩
  rw [← e, Finset.disjoint_self_iff_empty] at hdis
  exact hneT.ne_empty hdis

include hK hne hd hz in
/-- **Loops at one full hole.** -/
theorem nested_or_disjoint_same {i : Fin n} (hf : IsPreconnected (K i)ᶜ) {T S : Set ℂ} (hT : IsLoop K z₀ i T) (hS : IsLoop K z₀ i S) (hTS : Disjoint T S) :
    (enclosed K z₀ i T).NestedOrDisjoint (enclosed K z₀ i S) := by
  have key : ∀ {T S : Set ℂ}, IsLoop K z₀ i T → Disjoint (S \ K i) (outer (K i ∪ T) z₀) → enclosed K z₀ i S ⊆ enclosed K z₀ i T := by
    intro T S hT h
    have h1 : outer (K i ∪ T) z₀ ⊆ outer (K i ∪ S) z₀ := outer_subset (fun h => h.elim (hz i) hT.base) (disjoint_left.2 fun x hx hx' => by
      have hxK : x ∉ K i := fun h => disjoint_left.1 outer_disjoint hx' (.inl h)
      exact disjoint_left.1 h ⟨hx.resolve_left hxK, hxK⟩ hx')
    intro k hk
    obtain ⟨h2, h3⟩ := mem_enclosed.1 hk
    exact mem_enclosed.2 ⟨h2, h3.mono_right h1⟩
  by_cases h1 : Disjoint (S \ K i) (outer (K i ∪ T) z₀)
  · exact .inr (.inl (key hT h1))
  by_cases h2 : Disjoint (T \ K i) (outer (K i ∪ S) z₀)
  · exact .inl (key hS h2)
  have hTF : Disjoint (T \ K i) (K i ∪ S) := disjoint_left.2 fun x hx hx' => hx'.elim hx.2 (disjoint_left.1 hTS hx.1)
  have hSF : Disjoint (S \ K i) (K i ∪ T) := disjoint_left.2 fun x hx hx' => hx'.elim hx.2 fun h => disjoint_left.1 hTS h hx.1
  have h3 : T \ K i ⊆ outer (K i ∪ S) z₀ := subset_of_meets hT.inner hTF (not_disjoint_iff_nonempty_inter.1 h2)
  have h4 : S \ K i ⊆ outer (K i ∪ T) z₀ := subset_of_meets hS.inner hSF (not_disjoint_iff_nonempty_inter.1 h1)
  refine .inr (.inr ?_)
  rw [Finset.disjoint_left]
  intro k hk hk'
  obtain ⟨a1, a2⟩ := mem_enclosed.1 hk
  obtain ⟨b1, b2⟩ := mem_enclosed.1 hk'
  obtain ⟨x, hx⟩ := hne k
  have hxF : x ∉ K i ∪ T := disjoint_left.1 (hT.disjoint_hole hd a1) hx
  have hxF' : x ∉ K i ∪ S := disjoint_left.1 (hS.disjoint_hole hd b1) hx
  -- the two components of `x` are equal
  have e1 : ∀ {T S : Set ℂ}, x ∉ K i ∪ T → x ∉ K i ∪ S → S \ K i ⊆ outer (K i ∪ T) z₀ → x ∉ outer (K i ∪ T) z₀ → connectedComponentIn (K i ∪ T)ᶜ x ⊆ connectedComponentIn (K i ∪ S)ᶜ x := by
    intro T S h5 h6 h7 h8
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn h5) fun y hy hy' => ?_
    have hyF := connectedComponentIn_subset _ _ hy
    have h9 : y ∈ outer (K i ∪ T) z₀ := h7 ⟨hy'.resolve_left fun h => hyF (.inl h), fun h => hyF (.inl h)⟩
    exact h8 (by rw [outer, connectedComponentIn_eq h9, ← connectedComponentIn_eq hy]; exact mem_connectedComponentIn h5)
  set D := connectedComponentIn (K i ∪ T)ᶜ x with hD
  have e2 : D = connectedComponentIn (K i ∪ S)ᶜ x := (e1 hxF hxF' h4 (disjoint_left.1 a2 hx)).antisymm (e1 hxF' hxF h3 (disjoint_left.1 b2 hx))
  -- so its frontier is in the hole
  have hDo : IsOpen D := ((hK i).union hT.compact).isClosed.isOpen_compl.connectedComponentIn
  have hxD : x ∈ D := mem_connectedComponentIn hxF
  have hcl : closure D ⊆ D ∪ K i := by
    have e3 : ∀ {T : Set ℂ}, connectedComponentIn (K i ∪ T)ᶜ x ⊆ closure D → D = connectedComponentIn (K i ∪ T)ᶜ x → ∀ y ∈ closure D, y ∉ D → y ∈ K i ∪ T := by
      intro T _ e y hy hyD
      by_contra hyF
      have h5 : IsPreconnected (insert y D) := (e ▸ isPreconnected_connectedComponentIn : IsPreconnected D).subset_closure (subset_insert _ _) (insert_subset hy subset_closure)
      have h6 : insert y D ⊆ D := by
        conv_rhs => rw [e]
        refine subset_of_meets h5 (disjoint_left.2 ?_) ⟨x, mem_insert_of_mem _ hxD, e ▸ hxD⟩
        rintro w (rfl | hw) hw'
        · exact hyF hw'
        · rw [e] at hw; exact connectedComponentIn_subset _ _ hw hw'
      exact hyD (h6 (mem_insert _ _))
    intro y hy
    by_cases hyD : y ∈ D
    · exact .inl hyD
    · have h5 := e3 subset_closure rfl y hy hyD
      have h6 := e3 (e2 ▸ subset_closure) e2 y hy hyD
      rcases h5 with h5 | h5
      · exact .inr h5
      · exact .inr (h6.resolve_right fun h => disjoint_left.1 hTS h5 h)
  -- and it is the whole complement of the hole
  have h5 : (K i)ᶜ ⊆ D := by
    refine hf.subset_of_closure_inter_subset hDo ⟨x, fun h => hxF (.inl h), hxD⟩ ?_
    rintro y ⟨hy, hyK⟩
    exact (hcl hy).resolve_right hyK
  have h6 : z₀ ∈ D := h5 (hz i)
  exact disjoint_left.1 a2 hx (by rw [outer, ← connectedComponentIn_eq h6]; exact hxD)

include hK hne hd hz in
/-- **At most `2 n` disjoint loops with different data.** -/
theorem card_loops_le (hf : ∀ i, IsPreconnected (K i)ᶜ) (s : Finset (Fin n × Finset (Fin n))) (T : Fin n × Finset (Fin n) → Set ℂ) (hT : ∀ p ∈ s, IsLoop K z₀ p.1 (T p) ∧ enclosed K z₀ p.1 (T p) = p.2 ∧ p.2.Nonempty)
    (hdis : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (T p) (T q)) : s.card ≤ 2 * n := by
  classical
  have key : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → p.2.NestedOrDisjoint q.2 ∧ p.2 ≠ q.2 := fun p hp q hq hpq => by
    obtain ⟨a1, a2, a3⟩ := hT p hp
    obtain ⟨b1, b2, b3⟩ := hT q hq
    by_cases h : p.1 = q.1
    · refine ⟨?_, fun e => hpq (Prod.ext h e)⟩
      rw [← a2, ← b2, h]
      rw [h] at a1
      exact nested_or_disjoint_same hK hne hd hz (hf _) a1 b1 (hdis p hp q hq hpq)
    · rw [← a2, ← b2]
      exact nested_or_disjoint_of_ne hK hne hd hz h a1 b1 (hdis p hp q hq hpq) (by rw [a2]; exact a3)
  have hinj : Set.InjOn Prod.snd (s : Set (Fin n × Finset (Fin n))) := fun p hp q hq e => by
    by_contra hpq
    exact (key p hp q hq hpq).2 e
  rw [← Finset.card_image_of_injOn hinj]
  refine (Graph.card_laminar_le Finset.univ (s.image Prod.snd) (fun A hA B hB => ?_) fun A hA => ?_).trans (by simp)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hB
    by_cases h : p = q
    · rw [h]; exact .inl (Finset.Subset.refl _)
    · exact (key p hp q hq h).1
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
    exact ⟨(hT p hp).2.2, Finset.subset_univ _⟩

end MLC.Plane
