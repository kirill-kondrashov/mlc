import MlcUnconditional.ThreeBridges
import MlcUnconditional.ConnectedSeparator

/-!
# At most two tripods for three holes

For stage 4 of `docs/plans/bounded_satellites.md`, the way by tripods (`docs/plans/literature_gaps.md`). No code of Kurik, no result of Jaswal, no hyperbolic geometry.

A *tripod* to three disjoint holes `K₁`, `K₂`, `K₃` is a compact connected set `B` that meets `K₁` and `K₂`, with a connected set `T` that contains `B` off `K₁ ∪ K₂` and joins it to `K₃`.

* `isPreconnected_compl_union`: two disjoint full compact sets have a connected complement together.
* **`not_three_tripods`**: there are no three tripods to the same three holes, such that `T` of each is disjoint from `B` of the others.
* **`card_tripods_le`**: so for `n` holes a family of disjoint tripods has at most `2 n³` elements.

This is to bound the thick part of a plane domain with `n` holes: a point is thick if a tripod of bounded size starts there. That the domain is a union of rectangles between two holes off such points is not proved here.
-/

open Set Filter Topology Metric

namespace MLC.Plane

/-- Two disjoint full closed sets have a connected complement together. -/
theorem isPreconnected_compl_union {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hA' : IsPreconnected Aᶜ) (hB' : IsPreconnected Bᶜ) : IsPreconnected (A ∪ B)ᶜ := by
  refine isPreconnected_of_forall_pair fun p hp q hq => ?_
  have hpA : p ∉ A := fun h => hp (.inl h)
  have hpB : p ∉ B := fun h => hp (.inr h)
  have hqA : q ∉ A := fun h => hq (.inl h)
  have hqB : q ∉ B := fun h => hq (.inr h)
  have h := Waves.not_separates_union hA hB hAB hpA hpB hqA hqB (hA'.subset_connectedComponentIn hpA Subset.rfl hqA) (hB'.subset_connectedComponentIn hpB Subset.rfl hqB)
  exact ⟨connectedComponentIn (A ∪ B)ᶜ p, connectedComponentIn_subset _ _, mem_connectedComponentIn hp, h, isPreconnected_connectedComponentIn⟩

/-- A connected set off a closed set has a connected open neighbourhood off it. -/
theorem exists_open_connected {Y F : Set ℂ} (hY : IsPreconnected Y) (hF : IsClosed F) (hYF : Disjoint Y F) : ∃ X, IsOpen X ∧ IsPreconnected X ∧ Y ⊆ X ∧ Disjoint X F := by
  have hr : ∀ x ∈ Y, ∃ r > 0, ball x r ⊆ Fᶜ := fun x hx => Metric.isOpen_iff.1 hF.isOpen_compl x fun h => disjoint_left.1 hYF hx h
  choose! r hr hrF using hr
  refine ⟨⋃ x ∈ Y, ball x (r x), isOpen_biUnion fun _ _ => isOpen_ball, ?_, fun x hx => mem_biUnion hx (mem_ball_self (hr x hx)), disjoint_left.2 fun z hz hzF => ?_⟩
  · rcases Y.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simpa using isPreconnected_empty
    refine isPreconnected_of_forall x₀ fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    refine ⟨Y ∪ ball x (r x), union_subset (fun y hy => mem_biUnion hy (mem_ball_self (hr y hy))) (subset_biUnion_of_mem (u := fun x => ball x (r x)) hx), .inl hx₀, .inr hzx, ?_⟩
    exact hY.union x hx (mem_ball_self (hr x hx)) (convex_ball x (r x)).isPreconnected
  · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz
    exact hrF x hx hzx hzF

/-- **A tripod** to three sets: a bridge `B` between the first two, and a connected set `T` that joins it to the third. -/
structure IsTripod (K₁ K₂ K₃ B T : Set ℂ) : Prop where
  compact : IsCompact B
  connected : IsPreconnected B
  first : (B ∩ K₁).Nonempty
  second : (B ∩ K₂).Nonempty
  bridge : B \ (K₁ ∪ K₂) ⊆ T
  joined : IsPreconnected (K₃ ∪ T)
  off : Disjoint T (K₁ ∪ K₂)
  third : Disjoint K₃ B

/-- **There are no three disjoint tripods to the same three holes.** -/
theorem not_three_tripods {K₁ K₂ K₃ : Set ℂ} (h1 : IsCompact K₁) (h2 : IsCompact K₂) (c1 : IsPreconnected K₁) (c2 : IsPreconnected K₂) (f1 : IsPreconnected K₁ᶜ) (f2 : IsPreconnected K₂ᶜ) (h3 : K₃.Nonempty)
    (d12 : Disjoint K₁ K₂) (d13 : Disjoint K₁ K₃) (d23 : Disjoint K₂ K₃) {B T : Fin 3 → Set ℂ} (h : ∀ j, IsTripod K₁ K₂ K₃ (B j) (T j)) (hdis : ∀ i j, i ≠ j → Disjoint (T j) (B i)) : False := by
  obtain ⟨k, hk⟩ := h3
  -- the neighbourhoods
  have hX : ∀ j, ∃ X, IsOpen X ∧ IsPreconnected X ∧ K₃ ∪ T j ⊆ X ∧ Disjoint X (K₁ ∪ K₂ ∪ ⋃ i ∈ {i : Fin 3 | i ≠ j}, B i) := by
    intro j
    refine exists_open_connected (h j).joined (((h1.union h2).isClosed).union (Set.Finite.isClosed_biUnion (toFinite _) fun i _ => (h i).compact.isClosed)) (disjoint_left.2 ?_)
    rintro z (hz | hz) ((hz' | hz') | hz')
    · exact disjoint_left.1 d13 hz' hz
    · exact disjoint_left.1 d23 hz' hz
    · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hz'
      exact disjoint_left.1 (h i).third hz hi
    · exact disjoint_left.1 (h j).off hz (.inl hz')
    · exact disjoint_left.1 (h j).off hz (.inr hz')
    · obtain ⟨i, hij, hi⟩ := mem_iUnion₂.1 hz'
      exact disjoint_left.1 (hdis i j hij) hz hi
  choose X hXo hXc hXs hXd using hX
  refine not_three_bridges (k := k) (E := fun j => K₁ ∪ K₂ ∪ B j) (X := X) h1 h2 d12 ((h 0).first.mono inter_subset_right) ((h 0).second.mono inter_subset_right) (isPreconnected_compl_union h1.isClosed h2.isClosed d12 f1 f2)
    (fun j => (h1.union h2).union (h j).compact) (fun j => ?_) (fun j => subset_union_left) hXo hXc (fun j => hXs j (.inl hk)) (fun j z hz => ?_) (fun i j hij => ?_)
  · -- the bridge with the two holes is connected
    obtain ⟨x, hxB, hx⟩ := (h j).first
    obtain ⟨y, hyB, hy⟩ := (h j).second
    have e : K₁ ∪ K₂ ∪ B j = K₁ ∪ B j ∪ K₂ := by rw [union_right_comm]
    rw [e]
    exact (c1.union x hx hxB (h j).connected).union y (.inr hyB) hy c2
  · obtain ⟨hz1 | hz1, hz2⟩ := hz
    · exact absurd hz1 hz2
    · exact hXs j (.inr ((h j).bridge ⟨hz1, hz2⟩))
  · refine (hXd j).mono_right (union_subset subset_union_left fun z hz => .inr (mem_iUnion₂.2 ⟨i, hij, hz⟩))

/-- **For `n` holes there are at most `2 n³` disjoint tripods.** -/
theorem card_tripods_le {n : ℕ} {K : Fin n → Set ℂ} (hK : ∀ i, IsCompact (K i)) (hc : ∀ i, IsPreconnected (K i)) (hf : ∀ i, IsPreconnected (K i)ᶜ) (hne : ∀ i, (K i).Nonempty) (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    {ι : Type*} (s : Finset ι) (t : ι → Fin n × Fin n × Fin n) (B T : ι → Set ℂ) (ht : ∀ x ∈ s, (t x).1 ≠ (t x).2.1 ∧ (t x).1 ≠ (t x).2.2 ∧ (t x).2.1 ≠ (t x).2.2)
    (h : ∀ x ∈ s, IsTripod (K (t x).1) (K (t x).2.1) (K (t x).2.2) (B x) (T x)) (hdis : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Disjoint (T x) (B y)) : s.card ≤ 2 * n ^ 3 := by
  classical
  have hle : ∀ a ∈ (Finset.univ : Finset (Fin n × Fin n × Fin n)), (s.filter fun x => t x = a).card ≤ 2 := by
    intro a _
    by_contra hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 (not_le.1 hlt)
    rw [Finset.mem_filter] at hx hy hz
    have hm : ∀ j : Fin 3, (![x, y, z] j) ∈ s ∧ t (![x, y, z] j) = a := by
      intro j; fin_cases j
      · exact hx
      · exact hy
      · exact hz
    have hinj : ∀ i j : Fin 3, i ≠ j → ![x, y, z] j ≠ ![x, y, z] i := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (simp; first | exact hxy | exact hxz | exact hyz | exact hxy.symm | exact hxz.symm | exact hyz.symm)
    obtain ⟨n1, n2, n3⟩ := ht x hx.1
    rw [hx.2] at n1 n2 n3
    refine not_three_tripods (hK a.1) (hK a.2.1) (hc _) (hc _) (hf _) (hf _) (hne a.2.2) (hd _ _ n1) (hd _ _ n2) (hd _ _ n3) (B := fun j => B (![x, y, z] j)) (T := fun j => T (![x, y, z] j)) (fun j => ?_) fun i j hij => hdis _ (hm j).1 _ (hm i).1 (hinj i j hij)
    have := h _ (hm j).1
    rwa [(hm j).2] at this
  have h1 := Finset.card_le_mul_card_image_of_maps_to (s := s) (t := (Finset.univ : Finset (Fin n × Fin n × Fin n))) (f := t) (fun x _ => Finset.mem_univ _) 2 hle
  refine h1.trans (le_of_eq ?_)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  ring

end MLC.Plane
