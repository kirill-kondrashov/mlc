import MlcUnconditional.Islands

/-!
# Quadratic-like maps as folds

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Primitive levels inside a bush". No code of Kurik, no result of Jaswal.

A quadratic-like map near its filled Julia set is `f_c ∘ ω`, where `f_c = z² + c` and `ω` is a homeomorphism of the plane that is holomorphic on the domain. For `ω = id` this is the polynomial. So the topological facts on preimages, on outer components and on rays to infinity carry over from `f_c`.

* `fold ω c`: the map `f_c ∘ ω`; `foldNeg ω`: its covering involution.
* `exists_islands_fold`: the islands of any time over disjoint full continua.
* `outer_image`, `preimage_outer_fold`, `touches_preimage_fold`: the outer component upstairs.
* `island_eq_fold`: over a full continuum without the critical value an island is determined by one point.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

/-- The fold `f_c ∘ ω`. -/
def fold (ω : ℂ ≃ₜ ℂ) (c : ℂ) (z : ℂ) : ℂ := fc c (ω z)

/-- Its covering involution. -/
def foldNeg (ω : ℂ ≃ₜ ℂ) (z : ℂ) : ℂ := ω.symm (-(ω z))

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ}

lemma fold_refl : fold (Homeomorph.refl ℂ) c = fc c := rfl

lemma continuous_fold : Continuous (fold ω c) := (continuous_fc' c).comp ω.continuous

lemma continuous_foldNeg : Continuous (foldNeg ω) := ω.symm.continuous.comp (continuous_neg.comp ω.continuous)

lemma foldNeg_foldNeg (z : ℂ) : foldNeg ω (foldNeg ω z) = z := by simp [foldNeg]

lemma fold_foldNeg (z : ℂ) : fold ω c (foldNeg ω z) = fold ω c z := by simp only [fold, foldNeg, ω.apply_symm_apply]; rw [fc_eq, fc_eq]; ring

/-- The only fixed point of the involution is the critical point. -/
lemma eq_crit_of_foldNeg {z : ℂ} (h : z = foldNeg ω z) : z = ω.symm 0 := by
  have h1 : ω z = -(ω z) := by nth_rw 1 [h]; rw [foldNeg, ω.apply_symm_apply]
  rw [← self_eq_neg.1 h1, ω.symm_apply_apply]

lemma fold_eq_iff {z w : ℂ} : fold ω c z = fold ω c w ↔ z = w ∨ z = foldNeg ω w := by
  constructor
  · intro h
    have h1 : fc c (ω z) = fc c (ω w) := h
    rw [fc_eq, fc_eq, add_left_inj] at h1
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exact .inl (ω.injective h2)
    · exact .inr (by rw [foldNeg, ← h2, ω.symm_apply_apply])
  · rintro (rfl | rfl)
    · rfl
    · exact fold_foldNeg w

lemma exists_fold_eq (w : ℂ) : ∃ z, fold ω c z = w := by
  obtain ⟨z, hz⟩ := exists_fc_eq c w
  exact ⟨ω.symm z, by rw [fold, ω.apply_symm_apply]; exact hz⟩

lemma fold_crit : fold ω c (ω.symm 0) = c := by rw [fold, ω.apply_symm_apply, fc_eq]; ring

/-- The preimages under the fold are the images under `ω⁻¹` of the preimages under `f_c`. -/
lemma preimage_fold (A : Set ℂ) : fold ω c ⁻¹' A = ω.symm '' (fc c ⁻¹' A) := by
  ext z; constructor
  · exact fun hz => ⟨ω z, hz, ω.symm_apply_apply z⟩
  · rintro ⟨w, hw, rfl⟩; show fc c (ω (ω.symm w)) ∈ A; rw [ω.apply_symm_apply]; exact hw

lemma isCompact_preimage_fold {A : Set ℂ} (hA : IsCompact A) : IsCompact (fold ω c ⁻¹' A) := by
  rw [preimage_fold]; exact (isCompact_preimage_fc hA).image ω.symm.continuous

/-- Full continua are taken to full continua by a homeomorphism of the plane. -/
lemma full_image {A : Set ℂ} (hA : IsPreconnected Aᶜ) : IsPreconnected (ω.symm '' A)ᶜ := by
  rw [← image_compl_eq ω.symm.bijective]; exact hA.image _ ω.symm.continuous.continuousOn

variable {k : ℕ} {K : Fin k → Set ℂ}

/-- **The islands under a fold.** -/
theorem exists_islands_fold (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (r : ℕ) :
    ∃ (k' : ℕ) (I : Fin k' → Set ℂ) (b : Fin k' → Fin k), k ≤ k' ∧ k' ≤ 2 ^ r * k ∧ (∀ a, IsCompact (I a) ∧ IsPreconnected (I a) ∧ IsPreconnected (I a)ᶜ ∧ (I a).Nontrivial ∧ MapsTo (fold ω c)^[r] (I a) (K (b a))) ∧ (∀ a a', a ≠ a' → Disjoint (I a) (I a')) ∧ ∀ i y, (fold ω c)^[r] y ∈ K i → ∃ a, b a = i ∧ y ∈ I a := by
  induction r with
  | zero => exact ⟨k, K, id, le_rfl, by simp, fun a => ⟨hK a, hKc a, hKf a, hKn a, fun _ h => h⟩, hKd, fun i y h => ⟨i, rfl, h⟩⟩
  | succ r ih =>
    obtain ⟨k₁, I₁, b₁, h1, h2, h3, h4, h5⟩ := ih
    obtain ⟨k₂, I₂, b₂, g1, g2, g3, g4, g5⟩ := exists_islands (c := c) (fun a => (h3 a).1) (fun a => (h3 a).2.1) (fun a => (h3 a).2.2.1) (fun a => (h3 a).2.2.2.1) h4
    have hm : ∀ a, MapsTo (fold ω c) (ω.symm '' I₂ a) (I₁ (b₂ a)) := fun a => by
      rintro _ ⟨w, hw, rfl⟩
      have := (g3 a).2.2.2.2 hw
      show fc c (ω (ω.symm w)) ∈ _; rw [ω.apply_symm_apply]; exact this
    refine ⟨k₂, fun a => ω.symm '' I₂ a, fun a => b₁ (b₂ a), h1.trans g1, ?_, fun a => ⟨(g3 a).1.image ω.symm.continuous, (g3 a).2.1.image _ ω.symm.continuous.continuousOn, full_image (g3 a).2.2.1, (g3 a).2.2.2.1.image ω.symm.injective, fun z hz => ?_⟩, fun a a' h => (disjoint_image_iff ω.symm.injective).2 (g4 a a' h), fun i y hy => ?_⟩
    · calc k₂ ≤ 2 * k₁ := g2
        _ ≤ 2 * (2 ^ r * k) := Nat.mul_le_mul_left _ h2
        _ = _ := by rw [pow_succ]; ring
    · rw [Function.iterate_succ_apply]; exact (h3 _).2.2.2.2 (hm a hz)
    · rw [Function.iterate_succ_apply] at hy
      obtain ⟨a, ha, hya⟩ := h5 i _ hy
      obtain ⟨a', ha', hya'⟩ := g5 a (ω y) hya
      exact ⟨a', by show b₁ (b₂ a') = i; rw [ha', ha], ω y, hya', ω.symm_apply_apply y⟩

/-- **Outer components under a homeomorphism of the plane.** -/
theorem outer_image (φ : ℂ ≃ₜ ℂ) {A : Set ℂ} (hA : IsCompact A) : outer (φ '' A) = φ '' outer A := by
  have hA' : IsCompact (φ '' A) := hA.image φ.continuous
  have h1 : IsPreconnected (φ '' outer A) := (isPreconnected_outer hA).image _ φ.continuous.continuousOn
  have h2 : φ '' outer A ⊆ (φ '' A)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
    exact outer_subset A hz (φ.injective e ▸ hw)
  -- the image is not bounded
  have h3 : ¬ Bornology.IsBounded (φ '' outer A) := fun h => by
    refine not_isBounded_outer hA ?_
    have h4 : IsCompact (closure (φ '' outer A)) := h.isCompact_closure
    refine ((h4.image φ.symm.continuous).isBounded).subset fun z hz => ⟨φ z, subset_closure ⟨z, hz, rfl⟩, φ.symm_apply_apply z⟩
  obtain ⟨z, hz⟩ := outer_nonempty hA
  have h5 : φ z ∈ outer (φ '' A) := by
    refine ⟨h2 ⟨z, hz, rfl⟩, fun hb => h3 (hb.subset (h1.subset_connectedComponentIn ⟨z, hz, rfl⟩ h2))⟩
  refine Subset.antisymm (fun y hy => ?_) ?_
  · -- the other inclusion with the inverse map
    have h6 : IsPreconnected (φ.symm '' outer (φ '' A)) := (isPreconnected_outer hA').image _ φ.symm.continuous.continuousOn
    have h7 : φ.symm '' outer (φ '' A) ⊆ Aᶜ := by
      rintro _ ⟨w, hw, rfl⟩ h
      exact outer_subset _ hw ⟨φ.symm w, h, φ.apply_symm_apply w⟩
    have h8 : φ.symm y ∈ outer A := by
      rw [← outer_eq hA hz]
      exact h6.subset_connectedComponentIn ⟨φ z, h5, φ.symm_apply_apply z⟩ h7 ⟨y, hy, rfl⟩
    exact ⟨φ.symm y, h8, φ.apply_symm_apply y⟩
  · rw [← outer_eq hA' h5]
    exact h1.subset_connectedComponentIn ⟨z, hz, rfl⟩ h2

/-- **The outer component upstairs** is the preimage of the outer component. -/
theorem preimage_outer_fold {A : Set ℂ} (hA : IsCompact A) : fold ω c ⁻¹' outer A = outer (fold ω c ⁻¹' A) := by
  rw [preimage_fold, preimage_fold, preimage_outer hA, outer_image ω.symm (isCompact_preimage_fc hA)]

/-- **A set over a set that comes near the outer component** comes near the outer component upstairs. -/
theorem touches_preimage_fold {F A B : Set ℂ} (hF : IsCompact F) (hAB : fold ω c '' A = B) (h : (closure (outer F) ∩ B).Nonempty) : (closure (outer (fold ω c ⁻¹' F)) ∩ A).Nonempty := by
  have h1 : fc c '' (ω '' A) = B := by rw [← hAB, image_image]; rfl
  obtain ⟨x, hx, ⟨a, ha, rfl⟩⟩ := touches_preimage hF h1 h
  refine ⟨a, ?_, ha⟩
  rw [preimage_fold, outer_image ω.symm (isCompact_preimage_fc hF), ← ω.symm.image_closure]
  exact ⟨ω a, hx, ω.symm_apply_apply a⟩

/-- **An island over a full continuum without the critical value.** -/
theorem island_eq_fold {A : Set ℂ} (hA : IsCompact A) (hAc : IsPreconnected A) (hAf : IsPreconnected Aᶜ) (hc : c ∉ A) {S B : Set ℂ} (hS : IsPreconnected S) (hSA : MapsTo (fold ω c) S A) (hBS : B ⊆ S) (hBn : B.Nonempty) (hB : fold ω c '' B = A) : S = B := by
  have h1 : ω '' S = ω '' B := island_eq hA hAc hAf hc (hS.image _ ω.continuous.continuousOn) (by rintro _ ⟨z, hz, rfl⟩; exact hSA hz) (image_mono hBS) (hBn.image _) (by rw [image_image]; exact hB)
  exact ω.injective.image_injective h1

end

end MLC.Waves
