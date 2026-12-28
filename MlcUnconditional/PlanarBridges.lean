import MlcUnconditional.Tripods
import MlcUnconditional.LinearCount

/-!
# Disjoint bridges between holes: at most five for each hole

For stage 4 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem, no Euler formula.

`Drawn S E` says that the graph `E` on `S` is drawn in the plane with disjoint compact connected sets as vertices and disjoint compact connected bridges as edges.

* `Drawn.contract`: an edge can be contracted: the bridge with its two ends is the new vertex.
* `Drawn.bipartite`: `K_{3,3}` cannot be drawn (`not_three_tripods`).
* **`Drawn.card_le`**: so there are at most `5 n` edges for `n` vertices (`10 n` ordered ones).
-/

open Set Filter Topology Metric

namespace MLC.Plane

/-- A bridge between two sets. -/
structure IsBridge (A B T : Set ℂ) : Prop where
  compact : IsCompact T
  connected : IsPreconnected T
  left : IsPreconnected (T \ B)
  left_ne : ((T \ B) ∩ A).Nonempty
  right : IsPreconnected (T \ A)
  right_ne : ((T \ A) ∩ B).Nonempty

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A graph drawn in the plane**, with sets as vertices and bridges as edges. -/
structure Drawing (S : Finset ι) (E : Finset (ι × ι)) (H : ι → Set ℂ) (T : ι × ι → Set ℂ) : Prop where
  symm : ∀ x y, (x, y) ∈ E → (y, x) ∈ E
  irrefl : ∀ x, (x, x) ∉ E
  support : ∀ x y, (x, y) ∈ E → x ∈ S
  compact : ∀ x ∈ S, IsCompact (H x)
  connected : ∀ x ∈ S, IsPreconnected (H x)
  nonempty : ∀ x ∈ S, (H x).Nonempty
  disjoint : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Disjoint (H x) (H y)
  bridge : ∀ x y, (x, y) ∈ E → IsBridge (H x) (H y) (T (x, y))
  off : ∀ x y, (x, y) ∈ E → ∀ z ∈ S, z ≠ x → z ≠ y → Disjoint (T (x, y)) (H z)
  apart : ∀ p ∈ E, ∀ q ∈ E, p ≠ q → p ≠ q.swap → Disjoint (T p) (T q)

def Drawn (S : Finset ι) (E : Finset (ι × ι)) : Prop := ∃ H T, Drawing S E H T

variable {S : Finset ι} {E : Finset (ι × ι)} {H : ι → Set ℂ} {T : ι × ι → Set ℂ}

omit [Fintype ι] [DecidableEq ι] in
lemma Drawing.subgraph (D : Drawing S E H T) {S' : Finset ι} {E' : Finset (ι × ι)} (hS : S' ⊆ S) (hE : E' ⊆ E) (hs : ∀ x y, (x, y) ∈ E' → (y, x) ∈ E') (hsup : ∀ x y, (x, y) ∈ E' → x ∈ S') : Drawing S' E' H T where
  symm := hs
  irrefl x h := D.irrefl x (hE h)
  support := hsup
  compact x hx := D.compact x (hS hx)
  connected x hx := D.connected x (hS hx)
  nonempty x hx := D.nonempty x (hS hx)
  disjoint x hx y hy := D.disjoint x (hS hx) y (hS hy)
  bridge x y h := D.bridge x y (hE h)
  off x y h z hz := D.off x y (hE h) z (hS hz)
  apart p hp q hq := D.apart p (hE hp) q (hE hq)

omit [Fintype ι] in
/-- **Contraction of an edge.** -/
theorem Drawing.contract (D : Drawing S E H T) {u v : ι} (huv : (u, v) ∈ E) : Drawn (S.erase v) (Graph.contract E u v) := by
  have hne : u ≠ v := fun e => D.irrefl u (by rw [← e] at huv; exact huv)
  have huS := D.support _ _ huv
  have hvS := D.support _ _ (D.symm _ _ huv)
  set φ : ι → ι := fun x => if x = v then u else x with hφ
  have hφv : φ v = u := by simp [hφ]
  have hφo : ∀ x, x ≠ v → φ x = x := fun x h => by simp [hφ, h]
  have hφu : ∀ x, φ x = u → x = u ∨ x = v := fun x h => by
    by_cases hx : x = v
    · exact .inr hx
    · exact .inl (by rw [hφo x hx] at h; exact h)
  have hφne : ∀ x, φ x ≠ v := fun x h => by
    by_cases hx : x = v
    · rw [hx, hφv] at h; exact hne h
    · rw [hφo x hx] at h; exact hx h
  have hmem : ∀ q, q ∈ Graph.contract E u v ↔ ∃ p ∈ E, (φ p.1, φ p.2) = q ∧ φ p.1 ≠ φ p.2 := by
    intro q
    simp only [Graph.contract, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, h⟩; exact ⟨p, hp, rfl, h⟩
    · rintro ⟨p, hp, rfl, h⟩; exact ⟨⟨p, hp, rfl⟩, h⟩
  choose! f hfE hf hfn using fun q hq => (hmem q).1 hq
  set H' : ι → Set ℂ := fun x => if x = u then H u ∪ T (u, v) ∪ H v else H x with hH'
  have hH'u : H' u = H u ∪ T (u, v) ∪ H v := by simp [hH']
  have hH'o : ∀ x, x ≠ u → H' x = H x := fun x h => by simp [hH', h]
  have B := D.bridge _ _ huv
  -- an old edge that survives
  have hedge : ∀ p ∈ E, φ p.1 ≠ φ p.2 → p ≠ (u, v) ∧ p ≠ (u, v).swap := fun p _ h => ⟨fun e => h (by rw [e]; simp only [hφv, hφo u hne]), fun e => h (by rw [e]; simp only [Prod.swap, hφv, hφo u hne])⟩
  -- a set `T p` meets the new vertex of its end only in the old end
  have hsnd : ∀ p ∈ E, φ p.1 ≠ φ p.2 → T p \ H' (φ p.2) = T p \ H p.2 ∧ H p.2 ⊆ H' (φ p.2) := by
    rintro ⟨x, y⟩ hp h
    obtain ⟨h1, h2⟩ := hedge _ hp h
    simp only at h ⊢
    by_cases hy : φ y = u
    · have hx : φ x ≠ u := fun e => h (e.trans hy.symm)
      have hxu : x ≠ u := fun e => hx (by rw [e]; exact hφo u hne)
      have hxv : x ≠ v := fun e => hx (by rw [e]; exact hφv)
      have h3 := D.apart _ hp _ huv h1 h2
      rw [hy, hH'u]
      rcases hφu y hy with rfl | rfl
      · have h4 := D.off _ _ hp v hvS hxv.symm hne.symm
        refine ⟨?_, fun z hz => .inl (.inl hz)⟩
        ext z; constructor
        · exact fun ⟨hz, hz'⟩ => ⟨hz, fun h => hz' (.inl (.inl h))⟩
        · exact fun ⟨hz, hz'⟩ => ⟨hz, fun h => h.elim (fun h => h.elim hz' (disjoint_left.1 h3 hz)) (disjoint_left.1 h4 hz)⟩
      · have h4 := D.off _ _ hp u huS hxu.symm hne
        refine ⟨?_, fun z hz => .inr hz⟩
        ext z; constructor
        · exact fun ⟨hz, hz'⟩ => ⟨hz, fun h => hz' (.inr h)⟩
        · exact fun ⟨hz, hz'⟩ => ⟨hz, fun h => h.elim (fun h => h.elim (disjoint_left.1 h4 hz) (disjoint_left.1 h3 hz)) hz'⟩
    · have hyv : y ≠ v := fun e => hy (by rw [e]; exact hφv)
      rw [hH'o _ hy, hφo y hyv]
      exact ⟨rfl, Subset.rfl⟩
  have hfst : ∀ p ∈ E, φ p.1 ≠ φ p.2 → T p \ H' (φ p.1) = T p \ H p.1 ∧ H p.1 ⊆ H' (φ p.1) := by
    rintro ⟨x, y⟩ hp h
    obtain ⟨h1, h2⟩ := hedge _ hp h
    simp only at h ⊢
    by_cases hx : φ x = u
    · have hy : φ y ≠ u := fun e => h (hx.trans e.symm)
      have hyu : y ≠ u := fun e => hy (by rw [e]; exact hφo u hne)
      have hyv : y ≠ v := fun e => hy (by rw [e]; exact hφv)
      have h3 := D.apart _ hp _ huv h1 h2
      rw [hx, hH'u]
      rcases hφu x hx with rfl | rfl
      · have h4 := D.off _ _ hp v hvS hne.symm hyv.symm
        refine ⟨?_, fun z hz => .inl (.inl hz)⟩
        ext z; constructor
        · exact fun ⟨hz, hz'⟩ => ⟨hz, fun h => hz' (.inl (.inl h))⟩
        · exact fun ⟨hz, hz'⟩ => ⟨hz, fun h => h.elim (fun h => h.elim hz' (disjoint_left.1 h3 hz)) (disjoint_left.1 h4 hz)⟩
      · have h4 := D.off _ _ hp u huS hne hyu.symm
        refine ⟨?_, fun z hz => .inr hz⟩
        ext z; constructor
        · exact fun ⟨hz, hz'⟩ => ⟨hz, fun h => hz' (.inr h)⟩
        · exact fun ⟨hz, hz'⟩ => ⟨hz, fun h => h.elim (fun h => h.elim (disjoint_left.1 h4 hz) (disjoint_left.1 h3 hz)) hz'⟩
    · have hxv : x ≠ v := fun e => hx (by rw [e]; exact hφv)
      rw [hH'o _ hx, hφo x hxv]
      exact ⟨rfl, Subset.rfl⟩
  have hoffT : ∀ x ∈ S, x ≠ u → x ≠ v → Disjoint (H u ∪ T (u, v) ∪ H v) (H x) := fun x hx h1 h2 => ((D.disjoint u huS x hx h1.symm).union_left (D.off _ _ huv x hx h1 h2)).union_left (D.disjoint v hvS x hx h2.symm)
  refine ⟨H', fun q => T (f q), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨p, hp, e, hn⟩ := (hmem _).1 h
    rw [Prod.mk.injEq] at e
    exact (hmem _).2 ⟨p.swap, D.symm _ _ hp, Prod.ext e.2 e.1, hn.symm⟩
  · intro x h
    obtain ⟨p, hp, e, hn⟩ := (hmem _).1 h
    rw [Prod.mk.injEq] at e
    exact hn (e.1.trans e.2.symm)
  · intro x y h
    obtain ⟨p, hp, e, hn⟩ := (hmem _).1 h
    rw [Prod.mk.injEq] at e
    rw [← e.1]
    refine Finset.mem_erase.2 ⟨hφne _, ?_⟩
    by_cases h1 : p.1 = v
    · rw [h1, hφv]; exact huS
    · rw [hφo _ h1]; exact D.support _ _ hp
  · intro x hx
    obtain ⟨hxv, hxS⟩ := Finset.mem_erase.1 hx
    by_cases h : x = u
    · rw [h, hH'u]; exact ((D.compact u huS).union B.compact).union (D.compact v hvS)
    · rw [hH'o x h]; exact D.compact x hxS
  · intro x hx
    obtain ⟨hxv, hxS⟩ := Finset.mem_erase.1 hx
    by_cases h : x = u
    · rw [h, hH'u]
      obtain ⟨z, hz, hz'⟩ := B.left_ne
      obtain ⟨w, hw, hw'⟩ := B.right_ne
      exact ((D.connected u huS).union z hz' hz.1 B.connected).union w (.inr hw.1) hw' (D.connected v hvS)
    · rw [hH'o x h]; exact D.connected x hxS
  · intro x hx
    obtain ⟨hxv, hxS⟩ := Finset.mem_erase.1 hx
    by_cases h : x = u
    · rw [h, hH'u]; exact ((D.nonempty u huS).inl).inl
    · rw [hH'o x h]; exact D.nonempty x hxS
  · intro x hx y hy hxy
    obtain ⟨hxv, hxS⟩ := Finset.mem_erase.1 hx
    obtain ⟨hyv, hyS⟩ := Finset.mem_erase.1 hy
    by_cases h : x = u
    · have h' : y ≠ u := fun e => hxy (h.trans e.symm)
      rw [h, hH'u, hH'o y h']; exact hoffT y hyS h' hyv
    · by_cases h' : y = u
      · rw [h', hH'u, hH'o x h]; exact (hoffT x hxS h hxv).symm
      · rw [hH'o x h, hH'o y h']; exact D.disjoint x hxS y hyS hxy
  · intro x y h
    have e := hf _ h
    rw [Prod.mk.injEq] at e
    obtain ⟨a1, a2⟩ := hfst _ (hfE _ h) (hfn _ h)
    obtain ⟨b1, b2⟩ := hsnd _ (hfE _ h) (hfn _ h)
    rw [e.1] at a1 a2
    rw [e.2] at b1 b2
    have B' := D.bridge (f (x, y)).1 (f (x, y)).2 (hfE _ h)
    simp only [Prod.mk.eta] at B'
    exact ⟨B'.compact, B'.connected, by rw [b1]; exact B'.left, by rw [b1]; exact B'.left_ne.mono (inter_subset_inter_right _ a2), by rw [a1]; exact B'.right, by rw [a1]; exact B'.right_ne.mono (inter_subset_inter_right _ b2)⟩
  · intro x y h z hz hzx hzy
    obtain ⟨hzv, hzS⟩ := Finset.mem_erase.1 hz
    have e := hf _ h
    rw [Prod.mk.injEq] at e
    have hp := hfE _ h
    have hoff : ∀ w ∈ S, φ w = z → Disjoint (T (f (x, y))) (H w) := fun w hw hwz => by
      have := D.off (f (x, y)).1 (f (x, y)).2 hp w hw (fun e' => hzx (by rw [← hwz, e', e.1])) (fun e' => hzy (by rw [← hwz, e', e.2]))
      simpa using this
    by_cases h' : z = u
    · rw [h', hH'u]
      obtain ⟨h1, h2⟩ := hedge _ hp (hfn _ h)
      exact ((hoff u huS ((hφo u hne).trans h'.symm)).union_right (D.apart _ hp _ huv h1 h2)).union_right (hoff v hvS (hφv.trans h'.symm))
    · rw [hH'o z h']; exact hoff z hzS (hφo z hzv)
  · intro p hp q hq hpq hpq'
    refine D.apart _ (hfE _ hp) _ (hfE _ hq) (fun e => hpq ?_) fun e => hpq' ?_
    · rw [← hf _ hp, ← hf _ hq, e]
    · rw [← hf _ hp, ← hf _ hq, e]; rfl

omit [Fintype ι] [DecidableEq ι] in
/-- **`K_{3,3}` cannot be drawn.** -/
theorem Drawing.bipartite (D : Drawing S E H T) {a b : Fin 3 → ι} (ha : Function.Injective a) (hb : Function.Injective b) (h : ∀ i j, (a i, b j) ∈ E) : False := by
  have haS : ∀ i, a i ∈ S := fun i => D.support _ _ (h i 0)
  have hbS : ∀ j, b j ∈ S := fun j => D.support _ _ (D.symm _ _ (h 0 j))
  have hab : ∀ i j, a i ≠ b j := fun i j e => D.irrefl (b j) (by have := h i j; rwa [e] at this)
  have hB := fun i j => D.bridge _ _ (h i j)
  have hoff : ∀ i j l, j ≠ l → Disjoint (T (a i, b j)) (H (b l)) := fun i j l hjl => D.off _ _ (h i j) _ (hbS l) (hab i l).symm fun e => hjl (hb e).symm
  have hoff' : ∀ i j l, i ≠ l → Disjoint (T (a i, b j)) (H (a l)) := fun i j l hil => D.off _ _ (h i j) _ (haS l) (fun e => hil (ha e).symm) (hab l j)
  have hTT : ∀ i j i' j', i ≠ i' → Disjoint (T (a i, b j)) (T (a i', b j')) := fun i j i' j' hii => D.apart _ (h i j) _ (h i' j') (fun e => hii (ha (Prod.mk.inj e).1)) fun e => hab i j' (Prod.mk.inj e).1
  have hHab : ∀ i j, Disjoint (H (a i)) (H (b j)) := fun i j => D.disjoint _ (haS i) _ (hbS j) (hab i j)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  refine not_three_tripods (K₁ := H (b 0)) (K₂ := H (b 1)) (K₃ := H (b 2)) (D.compact _ (hbS 0)) (D.compact _ (hbS 1)) (D.connected _ (hbS 0)) (D.connected _ (hbS 1)) (D.nonempty _ (hbS 2))
    (D.disjoint _ (hbS 0) _ (hbS 1) (hb.ne h01)) (D.disjoint _ (hbS 0) _ (hbS 2) (hb.ne h02)) (D.disjoint _ (hbS 1) _ (hbS 2) (hb.ne h12))
    (B := fun i => T (a i, b 0) ∪ H (a i) ∪ T (a i, b 1)) (T := fun i => (T (a i, b 0) \ H (b 0)) ∪ H (a i) ∪ (T (a i, b 1) \ H (b 1)) ∪ T (a i, b 2)) (fun i => ?_) fun i j hij => ?_
  · obtain ⟨z0, p0, q0⟩ := (hB i 0).left_ne
    obtain ⟨z1, p1, q1⟩ := (hB i 1).left_ne
    obtain ⟨z2, p2, q2⟩ := (hB i 2).left_ne
    obtain ⟨w0, r0, s0⟩ := (hB i 0).right_ne
    obtain ⟨w1, r1, s1⟩ := (hB i 1).right_ne
    obtain ⟨w2, r2, s2⟩ := (hB i 2).right_ne
    refine ⟨((hB i 0).compact.union (D.compact _ (haS i))).union (hB i 1).compact, ((hB i 0).connected.union z0 p0.1 q0 (D.connected _ (haS i))).union z1 (.inr q1) p1.1 (hB i 1).connected, ⟨w0, .inl (.inl r0.1), s0⟩, ⟨w1, .inr r1.1, s1⟩, ?_, ?_, ?_, ?_⟩
    · rintro z ⟨(hz | hz) | hz, hz'⟩
      · exact .inl (.inl (.inl ⟨hz, fun h => hz' (.inl h)⟩))
      · exact .inl (.inl (.inr hz))
      · exact .inl (.inr ⟨hz, fun h => hz' (.inr h)⟩)
    · refine (D.connected _ (hbS 2)).union w2 s2 (.inr r2.1) ?_
      exact (((hB i 0).left.union z0 p0 q0 (D.connected _ (haS i))).union z1 (mem_union_right _ q1) p1 (hB i 1).left).union z2 (mem_union_left _ (mem_union_right _ q2)) p2.1 (hB i 2).connected
    · rw [disjoint_left]
      rintro z (((hz | hz) | hz) | hz) (h0 | h1)
      · exact hz.2 h0
      · exact disjoint_left.1 (hoff i 0 1 h01) hz.1 h1
      · exact disjoint_left.1 (hHab i 0) hz h0
      · exact disjoint_left.1 (hHab i 1) hz h1
      · exact disjoint_left.1 (hoff i 1 0 h01.symm) hz.1 h0
      · exact hz.2 h1
      · exact disjoint_left.1 (hoff i 2 0 h02.symm) hz h0
      · exact disjoint_left.1 (hoff i 2 1 h12.symm) hz h1
    · rw [disjoint_left]
      rintro z hz ((h0 | h0) | h0)
      · exact disjoint_left.1 (hoff i 0 2 h02) h0 hz
      · exact disjoint_left.1 (hHab i 2) h0 hz
      · exact disjoint_left.1 (hoff i 1 2 h12) h0 hz
  · have hHH : Disjoint (H (a j)) (H (a i)) := D.disjoint _ (haS j) _ (haS i) (ha.ne hij.symm)
    have key : ∀ l, Disjoint (T (a j, b l)) (T (a i, b 0) ∪ H (a i) ∪ T (a i, b 1)) := fun l => ((hTT j l i 0 hij.symm).union_right (hoff' j l i hij.symm)).union_right (hTT j l i 1 hij.symm)
    exact ((((key 0).mono_left sdiff_subset).union_left (((hoff' i 0 j hij).symm.union_right hHH).union_right (hoff' i 1 j hij).symm)).union_left ((key 1).mono_left sdiff_subset)).union_left (key 2)

/-- The drawn graphs are closed under minors. -/
theorem minorClosed_drawn : Graph.MinorClosed (Drawn : Finset ι → Finset (ι × ι) → Prop) where
  symm := fun ⟨_, _, D⟩ => D.symm
  irrefl := fun ⟨_, _, D⟩ => D.irrefl
  support := fun ⟨_, _, D⟩ => D.support
  delete := fun ⟨H, T, D⟩ x y => ⟨H, T, D.subgraph Subset.rfl ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (fun z w h => by
    simp only [Finset.mem_erase, ne_eq, Prod.mk.injEq] at h ⊢
    exact ⟨fun e => h.2.1 ⟨e.2, e.1⟩, fun e => h.1 ⟨e.2, e.1⟩, D.symm _ _ h.2.2⟩) fun z w h => D.support z w (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))⟩
  remove := fun ⟨H, T, D⟩ v _ hv => ⟨H, T, D.subgraph (Finset.erase_subset _ _) Subset.rfl D.symm fun x y h => Finset.mem_erase.2 ⟨fun e => by
    have : y ∈ Graph.nb _ v := Graph.mem_nb.2 (e ▸ h)
    rw [hv] at this; exact absurd this (Finset.notMem_empty _), D.support _ _ h⟩⟩
  contract := fun ⟨_, _, D⟩ _ _ h => D.contract h
  bipartite := fun ⟨_, _, D⟩ _ _ ha hb h => D.bipartite ha hb h

/-- **At most `5 n` disjoint bridges between different pairs of `n` holes.** -/
theorem Drawn.card_le (h : Drawn S E) : E.card ≤ 10 * S.card := Graph.card_edges_le minorClosed_drawn _ S E rfl h

end MLC.Plane
