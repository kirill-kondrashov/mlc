import MlcUnconditional.IslandWalks

/-!
# When two vertical arcs give the same sides

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/plans/literature_gaps.md`, "A shorter way through stage 7", point 6. No code of Kurik, no result of Jaswal.

The growth of `visits` needs that the sides of the bushes are the same at all times (`visits_congr`), but the arc `v_1` in the set `E` depends on the time. Only the relation "`C_a` and `C_b` are on one side" matters.

* `Fold`: `f` is even, continuous, and injective on each side; so `z` and `-z` are never on one side.
* **`side_iff_of_link`**: two sets `E`, `E'` give the same relation if there is a connected set `N` off both preimages such that every bush is joined with `N` or with `-N` off both preimages. This is used at a bush that does not separate the others: there `N` consists of a lift of all other bushes of the system with the arcs between them.
* **`side_iff_of_homotopy`**: `E 0` and `E 1` give the same relation if `E t` depends continuously on `t`, in the sense that a compact set off `E t` is off `E t'` for all `t'` near `t`. So a vertical arc may be replaced by one that is homotopic to it: `eventually_disjoint` gives the continuity for a homotopy whose ends slide on the bush and on the outside.
-/

open Set Topology
open scoped Pointwise

namespace MLC.Tiles

variable {p : ℕ} {f : ℂ → ℂ} {C : ZMod p → Set ℂ} {E E' : Set ℂ} {U U' : Bool → Set ℂ} {s s' : ZMod p → Bool}

/-- The symmetry of a quadratic polynomial. -/
structure Fold (f : ℂ → ℂ) (E : Set ℂ) (U : Bool → Set ℂ) : Prop where
  even : ∀ z, f (-z) = f z
  zero : f 0 ∈ E
  inj : ∀ σ, InjOn f (U σ)

namespace Sides

variable (H : Sides f C E U s) (F : Fold f E U)

include H F

lemma not_both {σ : Bool} {z : ℂ} (h : z ∈ U σ) : -z ∉ U σ := fun h' => by
  have h1 := F.inj σ h' h (F.even z)
  have h2 : z = 0 := by
    have : z + z = 0 := by nth_rw 1 [← h1]; ring
    simpa using this
  subst h2
  exact (H.cover 0).2 ⟨σ, h⟩ F.zero

/-- The opposite set is on the opposite side. -/
lemma neg_side {A : Set ℂ} {σ : Bool} (h : A ⊆ U σ) : -A ⊆ U !σ := fun z hz => by
  have hz' : -z ∈ U σ := h hz
  obtain ⟨τ, hτ⟩ := (H.cover z).1 (by rw [← F.even z]; exact (H.cover (-z)).2 ⟨σ, hz'⟩)
  have h1 : τ ≠ σ := by
    rintro rfl
    exact H.not_both F hτ hz'
  have h2 : τ = !σ := by revert h1; cases τ <;> cases σ <;> simp
  exact h2 ▸ hτ

end Sides

/-- `C_a` is joined off the preimage of `E` with `N`, if `ε`, and else with `-N`. -/
def Linked (f : ℂ → ℂ) (E N A : Set ℂ) (ε : Bool) : Prop := ∃ W : Set ℂ, IsPreconnected W ∧ A ⊆ W ∧ Disjoint (f '' W) E ∧ (W ∩ (bif ε then N else -N)).Nonempty

lemma Linked.side (H : Sides f C E U s) (F : Fold f E U) {N : Set ℂ} {σ : Bool} (hN : N ⊆ U σ) {a : ZMod p} (ha : a ≠ 0) {ε : Bool} (h : Linked f E N (C a) ε) : s a = bif ε then σ else !σ := by
  obtain ⟨W, h1, h2, h3, z, hz, hzN⟩ := h
  obtain ⟨τ, hτ⟩ := H.one_side h1 h3
  have e1 := H.side_unique (H.nonempty a) (H.side a ha) (h2.trans hτ)
  have hz' : z ∈ U (bif ε then σ else !σ) := by
    cases ε
    · exact H.neg_side F hN hzN
    · exact hN hzN
  rw [e1]
  exact H.side_unique (singleton_nonempty z) (singleton_subset_iff.2 (hτ hz)) (singleton_subset_iff.2 hz')

/-- **Two sets with a common link give the same relation.** -/
theorem side_iff_of_link (H : Sides f C E U s) (F : Fold f E U) (H' : Sides f C E' U' s') (F' : Fold f E' U') {N : Set ℂ} (hN : IsPreconnected N) (h1 : Disjoint (f '' N) E) (h2 : Disjoint (f '' N) E')
    {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) (hla : ∃ ε, Linked f E N (C a) ε ∧ Linked f E' N (C a) ε) (hlb : ∃ ε, Linked f E N (C b) ε ∧ Linked f E' N (C b) ε) : s a = s b ↔ s' a = s' b := by
  obtain ⟨σ, hσ⟩ := H.one_side hN h1
  obtain ⟨σ', hσ'⟩ := H'.one_side hN h2
  obtain ⟨ε, a1, a2⟩ := hla
  obtain ⟨δ, b1, b2⟩ := hlb
  rw [a1.side H F hσ ha, b1.side H F hσ hb, a2.side H' F' hσ' ha, b2.side H' F' hσ' hb]
  cases ε <;> cases δ <;> cases σ <;> cases σ' <;> simp

/-! ### Homotopic arcs -/

/-- Each side is mapped onto the complement of `E`. -/
lemma Sides.image_side (H : Sides f C E U s) (F : Fold f E U) (himg : Eᶜ ⊆ range f) (σ : Bool) : f '' U σ = Eᶜ := by
  refine Subset.antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, hz, rfl⟩; exact (H.cover z).2 ⟨σ, hz⟩
  · obtain ⟨z, rfl⟩ := himg hw
    obtain ⟨τ, hτ⟩ := (H.cover z).1 hw
    by_cases h : τ = σ
    · exact ⟨z, h ▸ hτ, rfl⟩
    · refine ⟨-z, ?_, F.even z⟩
      have h2 := H.neg_side F (singleton_subset_iff.2 hτ) (show -z ∈ -({z} : Set ℂ) by simp)
      have h3 : (!τ) = σ := by revert h; cases τ <;> cases σ <;> simp
      exact h3 ▸ h2

/-- If the complement of `E` is connected, so is each side. -/
lemma Sides.isPreconnected_side (H : Sides f C E U s) (F : Fold f E U) (hf : Differentiable ℂ f) (hE : IsPreconnected Eᶜ) (himg : Eᶜ ⊆ range f) (σ : Bool) : IsPreconnected (U σ) := by
  have h1 := H.image_side F himg σ
  have e : Function.invFunOn f (U σ) '' Eᶜ = U σ := by
    rw [← h1, ← image_comp]
    exact (image_congr fun z hz => (F.inj σ).leftInvOn_invFunOn hz).trans (image_id _)
  rw [← e]
  exact hE.image _ (by rw [← h1]; exact (hf.differentiableOn.invFunOn (H.isOpen σ) (F.inj σ)).continuousOn)

/-- A compact connected set on one side that contains two given ones. -/
lemma exists_compact_link {V A B : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V) (hA : IsCompact A) (hB : IsCompact B) (hAc : IsPreconnected A) (hBc : IsPreconnected B) (hAn : A.Nonempty) (hBn : B.Nonempty) (hAV : A ⊆ V) (hBV : B ⊆ V) :
    ∃ W, IsCompact W ∧ IsPreconnected W ∧ A ⊆ W ∧ B ⊆ W ∧ W ⊆ V := by
  obtain ⟨x, hx⟩ := hAn
  obtain ⟨y, hy⟩ := hBn
  have h1 : IsPathConnected V := hV.isConnected_iff_isPathConnected.1 ⟨⟨x, hAV hx⟩, hVc⟩
  obtain ⟨γ, hγ⟩ := h1.joinedIn x (hAV hx) y (hBV hy)
  have hr : IsPreconnected (range γ) := isPreconnected_range γ.continuous
  refine ⟨A ∪ range γ ∪ B, (hA.union (isCompact_range γ.continuous)).union hB, ?_, fun z hz => .inl (.inl hz), fun z hz => .inr hz, union_subset (union_subset hAV (range_subset_iff.2 hγ)) hBV⟩
  exact (hAc.union x hx (⟨0, γ.source⟩ : x ∈ range γ) hr).union y (.inr (⟨1, γ.target⟩ : y ∈ range γ)) hy hBc

/-- **Homotopic arcs give the same relation.** The sets `E t` depend continuously on `t`, and their complements are connected. -/
theorem side_iff_of_homotopy {E : ℝ → Set ℂ} {U : ℝ → Bool → Set ℂ} {s : ℝ → ZMod p → Bool} (H : ∀ t ∈ Icc (0 : ℝ) 1, Sides f C (E t) (U t) (s t)) (F : ∀ t ∈ Icc (0 : ℝ) 1, Fold f (E t) (U t)) (hf : Differentiable ℂ f) (hsurj : Function.Surjective f)
    (hE : ∀ t ∈ Icc (0 : ℝ) 1, IsPreconnected (E t)ᶜ) (hcont : ∀ W : Set ℂ, IsCompact W → ∀ t ∈ Icc (0 : ℝ) 1, Disjoint W (E t) → ∀ᶠ t' in 𝓝[Icc 0 1] t, Disjoint W (E t'))
    (hC : ∀ a, IsCompact (C a) ∧ IsPreconnected (C a)) {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0) : s 0 a = s 0 b ↔ s 1 a = s 1 b := by
  have hconn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ σ, IsPreconnected (U t σ) := fun t ht σ => (H t ht).isPreconnected_side (F t ht) hf (hE t ht) (by rw [hsurj.range_eq]; exact subset_univ _) σ
  -- the relation is locally constant
  have hloc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ t' in 𝓝[Icc 0 1] t, (s t' a = s t' b ↔ s t a = s t b) := fun t ht => by
    have hta := (H t ht).side a ha
    have htb := (H t ht).side b hb
    by_cases h : s t a = s t b
    · obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_compact_link ((H t ht).isOpen _) (hconn t ht _) (hC a).1 (hC b).1 (hC a).2 (hC b).2 ((H t ht).nonempty a) ((H t ht).nonempty b) hta (h ▸ htb)
      have hd : Disjoint (f '' W) (E t) := by
        rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact ((H t ht).cover z).2 ⟨_, w5 hz⟩
      filter_upwards [hcont _ (w1.image hf.continuous) t ht hd, self_mem_nhdsWithin] with t' h1 ht'
      obtain ⟨τ, hτ⟩ := (H t' ht').one_side w2 h1
      have e1 := (H t' ht').side_unique ((H t' ht').nonempty a) ((H t' ht').side a ha) (w3.trans hτ)
      have e2 := (H t' ht').side_unique ((H t' ht').nonempty b) ((H t' ht').side b hb) (w4.trans hτ)
      simp [h, e1, e2]
    · have hneg : -C b ⊆ U t (s t a) := by
        have h1 := (H t ht).neg_side (F t ht) htb
        have h2 : (!s t b) = s t a := by revert h; cases s t a <;> cases s t b <;> simp
        exact h2 ▸ h1
      obtain ⟨W, w1, w2, w3, w4, w5⟩ := exists_compact_link ((H t ht).isOpen _) (hconn t ht _) (hC a).1 (hC b).1.neg (hC a).2 (by rw [← image_neg_eq_neg]; exact (hC b).2.image _ continuous_neg.continuousOn) ((H t ht).nonempty a) ((H t ht).nonempty b).neg hta hneg
      have hd : Disjoint (f '' W) (E t) := by
        rw [disjoint_left]; rintro _ ⟨z, hz, rfl⟩; exact ((H t ht).cover z).2 ⟨_, w5 hz⟩
      filter_upwards [hcont _ (w1.image hf.continuous) t ht hd, self_mem_nhdsWithin] with t' h1 ht'
      obtain ⟨τ, hτ⟩ := (H t' ht').one_side w2 h1
      have e1 := (H t' ht').side_unique ((H t' ht').nonempty a) ((H t' ht').side a ha) (w3.trans hτ)
      have e2 := (H t' ht').side_unique ((H t' ht').nonempty b).neg ((H t' ht').neg_side (F t' ht') ((H t' ht').side b hb)) (w4.trans hτ)
      refine iff_of_false (fun h3 => ?_) h
      rw [e1, ← e2] at h3
      revert h3; cases s t' b <;> simp
  -- the unit interval is connected
  have hpre : IsPreconnected (Icc (0 : ℝ) 1) := isPreconnected_Icc
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h2 : ContinuousOn (fun t => decide (s t a = s t b)) (Icc (0 : ℝ) 1) := fun t ht => by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hloc t ht] with t' h3
    simp [h3]
  have h3 := hpre.constant h2 h01 h11
  simpa using h3

/-- **A homotopy of arcs with ends that slide on `K`** moves the set continuously. The ends are not assumed to converge: near its ends the arc leaves every compact set off `K`, uniformly in `t`. -/
theorem eventually_disjoint {K : Set ℂ} {h : ℝ × ℝ → ℂ} (hh : ContinuousOn h (Icc 0 1 ×ˢ Ioo 0 1)) (hend : ∀ W : Set ℂ, IsCompact W → Disjoint W K → ∃ δ > 0, ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ioo (0 : ℝ) 1, h (t, u) ∈ W → δ ≤ u ∧ u ≤ 1 - δ)
    {W : Set ℂ} (hW : IsCompact W) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hd : Disjoint W (K ∪ (fun u => h (t, u)) '' Ioo 0 1)) : ∀ᶠ t' in 𝓝[Icc 0 1] t, Disjoint W (K ∪ (fun u => h (t', u)) '' Ioo 0 1) := by
  obtain ⟨hdK, hdA⟩ := disjoint_union_right.1 hd
  obtain ⟨δ, hδ, hb⟩ := hend W hW hdK
  -- the times at which the arc meets `W` form a closed set
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc δ (1 - δ) ⊆ Icc 0 1 ×ˢ Ioo 0 1 := prod_mono Subset.rfl fun u hu => ⟨hδ.trans_le hu.1, by linarith [hu.2]⟩
  have hB : IsCompact ((Icc (0 : ℝ) 1 ×ˢ Icc δ (1 - δ)) ∩ h ⁻¹' W) :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ((hh.mono hsub).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hW.isClosed) inter_subset_left
  have hT : IsClosed (Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc δ (1 - δ)) ∩ h ⁻¹' W)) := (hB.image continuous_fst).isClosed
  have htT : t ∉ Prod.fst '' ((Icc (0 : ℝ) 1 ×ˢ Icc δ (1 - δ)) ∩ h ⁻¹' W) := by
    rintro ⟨⟨t', u⟩, ⟨h1, h2⟩, rfl⟩
    exact disjoint_left.1 hdA h2 ⟨u, (hsub h1).2, rfl⟩
  filter_upwards [nhdsWithin_le_nhds (hT.isOpen_compl.mem_nhds htT), self_mem_nhdsWithin] with t' h1 h2
  refine disjoint_union_right.2 ⟨hdK, disjoint_left.2 ?_⟩
  rintro _ hzW ⟨u, hu, rfl⟩
  exact h1 ⟨(t', u), ⟨⟨h2, hb t' h2 u hu hzW⟩, hzW⟩, rfl⟩

open MLC.Quadratic in
/-- The sides of `exists_halves` have the symmetry. -/
lemma fold_fc {c : ℂ} (hc : c ∈ E) (hi : ∀ σ, InjOn (fc c) (U σ)) : Fold (fc c) E U := ⟨fun z => by simp [fc_eq], by simpa [fc_eq] using hc, hi⟩

end MLC.Tiles
