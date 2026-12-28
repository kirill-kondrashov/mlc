import Mathlib

/-!
# Graphs without `K_{3,3}` after contractions have few edges

For stage 4 of `docs/plans/bounded_satellites.md`: the number of wide classes of arcs is linear in the number of holes. No code of Kurik, no result of Jaswal. Euler's formula is not used, and there is no notion of a planar graph.

A graph on a finite type is given by the set `E` of its ordered edges, with a set `S` of vertices. `MinorClosed P` says that the property `P S E` is kept when an edge is deleted, when a vertex without edges is deleted, and when an edge is contracted, and that no graph with `P` contains `K_{3,3}`.

* **`card_edges_le`**: then a graph with `P` has at most `10 |S|` ordered edges, so at most `5 |S|` edges.

The argument is that of Mader: in a smallest counterexample both ends of every edge have five common neighbours, and there is a vertex with at most ten neighbours; two of these have three common neighbours among the others.
Searched on 2026-12-28: Mathlib and Tau Ceti have neither graph minors nor a bound for the edges of a planar graph.
-/

namespace MLC.Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The neighbours. -/
def nb (E : Finset (ι × ι)) (x : ι) : Finset ι := Finset.univ.filter fun y => (x, y) ∈ E

lemma mem_nb {E : Finset (ι × ι)} {x y : ι} : y ∈ nb E x ↔ (x, y) ∈ E := by simp [nb]

/-- The edges after `v` is moved to `u`. -/
def contract (E : Finset (ι × ι)) (u v : ι) : Finset (ι × ι) := (E.image fun p => (if p.1 = v then u else p.1, if p.2 = v then u else p.2)).filter fun p => p.1 ≠ p.2

/-- A property of graphs that is closed under minors and excludes `K_{3,3}`. -/
structure MinorClosed (P : Finset ι → Finset (ι × ι) → Prop) : Prop where
  symm : ∀ {S E}, P S E → ∀ x y, (x, y) ∈ E → (y, x) ∈ E
  irrefl : ∀ {S E}, P S E → ∀ x, (x, x) ∉ E
  support : ∀ {S E}, P S E → ∀ x y, (x, y) ∈ E → x ∈ S
  delete : ∀ {S E}, P S E → ∀ x y, P S ((E.erase (x, y)).erase (y, x))
  remove : ∀ {S E}, P S E → ∀ v ∈ S, nb E v = ∅ → P (S.erase v) E
  contract : ∀ {S E}, P S E → ∀ u v, (u, v) ∈ E → P (S.erase v) (contract E u v)
  bipartite : ∀ {S E}, P S E → ∀ a b : Fin 3 → ι, Function.Injective a → Function.Injective b → ¬ ∀ i j, (a i, b j) ∈ E

variable {P : Finset ι → Finset (ι × ι) → Prop}

/-- The sum of the degrees. -/
lemma card_eq_sum_nb (hP : MinorClosed P) {S : Finset ι} {E : Finset (ι × ι)} (h : P S E) : E.card = ∑ x ∈ S, (nb E x).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S) fun p hp => hP.support h p.1 p.2 hp]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp q hq e => ?_) fun y hy => ?_
  · rw [Finset.mem_filter] at hp
    obtain ⟨h1, h2⟩ := hp
    rw [mem_nb, ← h2]; exact h1
  · rw [Finset.mem_filter] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) e
  · exact ⟨(x, y), Finset.mem_filter.2 ⟨mem_nb.1 hy, rfl⟩, rfl⟩

/-- **A contraction loses the edge and the common neighbours only.** -/
lemma card_le_contract (hP : MinorClosed P) {S : Finset ι} {E : Finset (ι × ι)} (h : P S E) {u v : ι} (huv : (u, v) ∈ E) : E.card ≤ (contract E u v).card + 2 + 2 * (nb E u ∩ nb E v).card := by
  have hs := hP.symm h
  have hne : u ≠ v := fun e => hP.irrefl h u (by rw [← e] at huv; exact huv)
  set N := (nb E v \ nb E u).erase u with hN
  set A := E.filter fun p => p.1 ≠ v ∧ p.2 ≠ v with hA
  have hNmem : ∀ w, w ∈ N ↔ w ≠ u ∧ (v, w) ∈ E ∧ (u, w) ∉ E := fun w => by simp [hN, mem_nb]
  -- the edges at `v`
  have h1 : E.card ≤ A.card + 2 * (nb E v).card := by
    have : E ⊆ A ∪ ((nb E v).image (fun w => (v, w)) ∪ (nb E v).image fun w => (w, v)) := by
      rintro ⟨x, y⟩ hxy
      simp only [Finset.mem_union, Finset.mem_image, hA, Finset.mem_filter, Prod.mk.injEq, mem_nb]
      by_cases h1 : x = v
      · subst h1; exact .inr (.inl ⟨y, hxy, rfl, rfl⟩)
      by_cases h2 : y = v
      · subst h2; exact .inr (.inr ⟨x, hs _ _ hxy, rfl, rfl⟩)
      exact .inl ⟨hxy, h1, h2⟩
    have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le ((nb E v).image (fun w => (v, w))) ((nb E v).image fun w => (w, v))
    have h4 := Finset.card_image_le (s := nb E v) (f := fun w => (v, w))
    have h5 := Finset.card_image_le (s := nb E v) (f := fun w => (w, v))
    omega
  have h2 : (nb E v).card ≤ N.card + 1 + (nb E u ∩ nb E v).card := by
    have : nb E v ⊆ N ∪ {u} ∪ (nb E u ∩ nb E v) := by
      intro w hw
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton, hNmem, mem_nb]
      rw [mem_nb] at hw
      by_cases h1 : w = u
      · exact .inl (.inr h1)
      by_cases h2 : (u, w) ∈ E
      · exact .inr ⟨h2, hw⟩
      · exact .inl (.inl ⟨h1, hw, h2⟩)
    have h3 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
    have h4 := Finset.card_union_le N {u}
    rw [Finset.card_singleton] at h4
    omega
  -- three disjoint parts of the contraction
  have hmem : ∀ x y, (x, y) ∈ E → (if x = v then u else x) ≠ (if y = v then u else y) → ((if x = v then u else x), (if y = v then u else y)) ∈ contract E u v := fun x y hxy hn =>
    Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨(x, y), hxy, rfl⟩, hn⟩
  have hv : ∀ w, (v, w) ∈ E → w ≠ v := fun w hw e => hP.irrefl h v (by rw [e] at hw; exact hw)
  have h3 : A ∪ (N.image (fun w => (u, w)) ∪ N.image fun w => (w, u)) ⊆ contract E u v := by
    rintro ⟨x, y⟩ hxy
    simp only [Finset.mem_union, Finset.mem_image, hA, Finset.mem_filter, Prod.mk.injEq] at hxy
    rcases hxy with ⟨h1, h2, h3⟩ | ⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩
    · have := hmem x y h1
      rw [ite_eq_right h2, ite_eq_right h3] at this
      exact this fun e => hP.irrefl h x (by rw [← e] at h1; exact h1)
    · obtain ⟨h1, h2, -⟩ := (hNmem _).1 hw
      have := hmem v w h2
      rw [ite_eq_left rfl, ite_eq_right (hv w h2)] at this
      exact this h1.symm
    · obtain ⟨h1, h2, -⟩ := (hNmem _).1 hw
      have := hmem w v (hs _ _ h2)
      rw [ite_eq_left rfl, ite_eq_right (hv w h2)] at this
      exact this h1
  have d1 : Disjoint (N.image fun w => (u, w)) (N.image fun w => (w, u)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h1
    obtain ⟨w', hw', e'⟩ := Finset.mem_image.1 h2
    simp only [Prod.mk.injEq] at e e'
    exact ((hNmem _).1 hw).1 (e.2.trans e'.2.symm)
  have d2 : Disjoint A (N.image (fun w => (u, w)) ∪ N.image fun w => (w, u)) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    have h1' := (Finset.mem_filter.1 h1).1
    rcases Finset.mem_union.1 h2 with h2 | h2
    · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h2
      rw [← e] at h1'
      exact ((hNmem _).1 hw).2.2 h1'
    · obtain ⟨w, hw, e⟩ := Finset.mem_image.1 h2
      rw [← e] at h1'
      exact ((hNmem _).1 hw).2.2 (hs _ _ h1')
  have h4 := Finset.card_le_card h3
  rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, Finset.card_image_of_injective _ (fun a b e => (Prod.mk.inj e).2), Finset.card_image_of_injective _ (fun a b e => (Prod.mk.inj e).1)] at h4
  omega

/-- **Few neighbours, many of them common: `K_{3,3}`.** -/
lemma exists_bipartite (hP : MinorClosed P) {S : Finset ι} {E : Finset (ι × ι)} (h : P S E) (hc : ∀ x y, (x, y) ∈ E → 5 ≤ (nb E x ∩ nb E y).card) {v : ι} (hv : (nb E v).Nonempty) (hv' : (nb E v).card ≤ 10) : False := by
  have hs := hP.symm h
  set N := nb E v with hN
  -- two neighbours of `v` with three common neighbours among them
  have key : ∃ p ∈ N.offDiag, 3 ≤ (N.filter fun w => (w, p.1) ∈ E ∧ (w, p.2) ∈ E).card := by
    by_contra hno
    push Not at hno
    have h1 : ∑ w ∈ N, (N.offDiag.filter fun p => (w, p.1) ∈ E ∧ (w, p.2) ∈ E).card = ∑ p ∈ N.offDiag, (N.filter fun w => (w, p.1) ∈ E ∧ (w, p.2) ∈ E).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow fun w (p : ι × ι) => (w, p.1) ∈ E ∧ (w, p.2) ∈ E
    have h2 : ∑ p ∈ N.offDiag, (N.filter fun w => (w, p.1) ∈ E ∧ (w, p.2) ∈ E).card ≤ N.offDiag.card * 2 := by
      rw [← smul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun p hp => Nat.lt_succ_iff.1 (hno p hp)
    have h3 : N.card * 20 ≤ ∑ w ∈ N, (N.offDiag.filter fun p => (w, p.1) ∈ E ∧ (w, p.2) ∈ E).card := by
      rw [← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun w hw => ?_
      have h4 := hc v w (mem_nb.1 hw)
      have h5 : (nb E v ∩ nb E w).offDiag ⊆ N.offDiag.filter fun p => (w, p.1) ∈ E ∧ (w, p.2) ∈ E := by
        rintro ⟨x, y⟩ hxy
        simp only [Finset.mem_offDiag, Finset.mem_inter, Finset.mem_filter, mem_nb, hN] at hxy ⊢
        exact ⟨⟨hxy.1.1, hxy.2.1.1, hxy.2.2⟩, hxy.1.2, hxy.2.1.2⟩
      refine le_trans ?_ (Finset.card_le_card h5)
      rw [Finset.offDiag_card]
      have h6 : (nb E v ∩ nb E w).card * 5 ≤ (nb E v ∩ nb E w).card * (nb E v ∩ nb E w).card := Nat.mul_le_mul_left _ h4
      omega
    rw [Finset.offDiag_card] at h2
    have h7 : N.card * N.card ≤ N.card * 10 := Nat.mul_le_mul_left _ hv'
    have h8 : 0 < N.card := hv.card_pos
    omega
  obtain ⟨⟨x, y⟩, hxy, h3⟩ := key
  obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.1 hxy
  obtain ⟨T, hT, hT3⟩ := Finset.exists_subset_card_eq h3
  have hx' := mem_nb.1 hx
  have hy' := mem_nb.1 hy
  have hvx : v ≠ x := fun e => hP.irrefl h v (by rw [← e] at hx'; exact hx')
  have hvy : v ≠ y := fun e => hP.irrefl h v (by rw [← e] at hy'; exact hy')
  have hne' : x ≠ y := hne
  set b := (T.equivFinOfCardEq hT3).symm with hb
  have hbT : ∀ j, (b j : ι) ∈ N ∧ ((b j : ι), x) ∈ E ∧ ((b j : ι), y) ∈ E := fun j => Finset.mem_filter.1 (hT (b j).2)
  refine hP.bipartite h ![v, x, y] (fun j => b j) ?_ (Subtype.val_injective.comp b.injective) fun i j => ?_
  · intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd e hvx | exact absurd e hvy | exact absurd e hne' | exact absurd e.symm hvx | exact absurd e.symm hvy | exact absurd e.symm hne'
  · obtain ⟨h1, h2, h4⟩ := hbT j
    fin_cases i
    · exact mem_nb.1 h1
    · exact hs _ _ h2
    · exact hs _ _ h4

/-- **At most `5 n` edges**: a property that is closed under minors and excludes `K_{3,3}` bounds the number of edges linearly. -/
theorem card_edges_le (hP : MinorClosed P) : ∀ (n : ℕ) (S : Finset ι) (E : Finset (ι × ι)), S.card = n → P S E → E.card ≤ 10 * n := by
  intro n
  induction n with
  | zero =>
    intro S E hS h
    rw [Finset.card_eq_zero] at hS
    subst hS
    rw [card_eq_sum_nb hP h]; simp
  | succ n ih =>
    intro S E hS h
    induction hm : E.card using Nat.strong_induction_on generalizing E with
    | _ m ihm =>
    subst hm
    by_contra hlt
    push Not at hlt
    -- every vertex has a neighbour
    have h1 : ∀ v ∈ S, (nb E v).Nonempty := fun v hv => by
      by_contra hno
      have := ih (S.erase v) E (by rw [Finset.card_erase_of_mem hv, hS]; rfl) (hP.remove h v hv (Finset.not_nonempty_iff_eq_empty.1 hno))
      omega
    -- every edge has five common neighbours
    have h2 : ∀ x y, (x, y) ∈ E → 5 ≤ (nb E x ∩ nb E y).card := fun x y hxy => by
      have h3 := card_le_contract hP h hxy
      have h4 := ih (S.erase y) (contract E x y) (by rw [Finset.card_erase_of_mem (hP.support h _ _ (hP.symm h _ _ hxy)), hS]; rfl) (hP.contract h x y hxy)
      omega
    -- the graph is not too large
    have h3 : E.card ≤ 10 * (n + 1) + 2 := by
      by_contra hbig
      push Not at hbig
      obtain ⟨⟨x, y⟩, hxy⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
      have h4 := hP.delete h x y
      have h5 : ((E.erase (x, y)).erase (y, x)).card < E.card := (Finset.card_le_card (Finset.erase_subset _ _)).trans_lt (Finset.card_erase_lt_of_mem hxy)
      have h6 := ihm _ h5 _ h4 rfl
      have h7 := Finset.pred_card_le_card_erase (s := E.erase (x, y)) (a := (y, x))
      rw [Finset.card_erase_of_mem hxy] at h7
      omega
    -- so there is a vertex with few neighbours
    obtain ⟨v, hv, hv'⟩ : ∃ v ∈ S, (nb E v).card ≤ 10 := by
      by_contra hno
      push Not at hno
      have h4 : S.card * 11 ≤ E.card := by
        rw [card_eq_sum_nb hP h, ← smul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun v hv => hno v hv
      obtain ⟨⟨x, y⟩, hxy⟩ : E.Nonempty := Finset.card_pos.1 (by omega)
      have h5 : (nb E x ∩ nb E y) ⊆ S := fun w hw => hP.support h _ _ (hP.symm h _ _ (mem_nb.1 (Finset.mem_inter.1 hw).1))
      have h6 := (h2 x y hxy).trans (Finset.card_le_card h5)
      omega
    exact exists_bipartite hP h h2 (h1 v hv) hv'

end MLC.Graph
