import Mathlib

/-!
# A cyclically monotone bijection of a finite set of reals is a rotation of the ranks

Pure combinatorics. Let `L` be a finite set of reals and `σ : L → L` a map that is strictly increasing on the
part `u ≤ cut`, strictly increasing on the part `cut < u`, and sends every point of the upper part below every
point of the lower part. Then `σ` is injective, hence a bijection of `L`, and it acts on the ranks
`rank t = #{s ∈ L | s < t}` as the rotation `r ↦ r + p (mod q)`, where `q = #L` and `p = #{u ∈ L | cut < u}`.

* `rank_rotation`: `rank (σ t) + (if t ≤ cut then 0 else q) = rank t + p`.

By hand: this is the standard fact that a cyclic-order preserving bijection of a finite cyclically ordered set
is a rotation. It is applied to the lifts of the rays at `α` in the next step. No improvement on the
literature.
-/

open Set

namespace MLC.Quadratic

/-- The rank of `x` in the finite set `L`: the number of elements below `x`. -/
noncomputable def rank (L : Finset ℝ) (x : ℝ) : ℕ := (L.filter (· < x)).card

section

variable {L : Finset ℝ} {σ : ℝ → ℝ} {cut : ℝ}

/-- A cyclically monotone self-map of a finite set of reals is injective. -/
lemma cyclic_injOn (hlow : ∀ u ∈ L, ∀ v ∈ L, u ≤ cut → v ≤ cut → (σ u < σ v ↔ u < v))
    (hhigh : ∀ u ∈ L, ∀ v ∈ L, cut < u → cut < v → (σ u < σ v ↔ u < v))
    (hcross : ∀ u ∈ L, ∀ v ∈ L, u ≤ cut → cut < v → σ v < σ u) :
    Set.InjOn σ (L : Set ℝ) := by
  intro u hu v hv huv
  have hu' := Finset.mem_coe.1 hu
  have hv' := Finset.mem_coe.1 hv
  by_cases h1 : u ≤ cut <;> by_cases h2 : v ≤ cut
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (hlow u hu' v hv' h1 h2).2 h; linarith
    · have := (hlow v hv' u hu' h2 h1).2 h; linarith
  · have := hcross u hu' v hv' h1 (not_le.1 h2); linarith
  · have := hcross v hv' u hu' h2 (not_le.1 h1); linarith
  · by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := (hhigh u hu' v hv' (not_le.1 h1) (not_le.1 h2)).2 h; linarith
    · have := (hhigh v hv' u hu' (not_le.1 h2) (not_le.1 h1)).2 h; linarith

/-- **A cyclically monotone bijection acts on the ranks as a rotation.** -/
theorem rank_rotation (hmap : ∀ t ∈ L, σ t ∈ L)
    (hlow : ∀ u ∈ L, ∀ v ∈ L, u ≤ cut → v ≤ cut → (σ u < σ v ↔ u < v))
    (hhigh : ∀ u ∈ L, ∀ v ∈ L, cut < u → cut < v → (σ u < σ v ↔ u < v))
    (hcross : ∀ u ∈ L, ∀ v ∈ L, u ≤ cut → cut < v → σ v < σ u) {t : ℝ} (ht : t ∈ L) :
    rank L (σ t) + (if t ≤ cut then 0 else L.card) = rank L t + (L.filter (cut < ·)).card := by
  classical
  have hinj := cyclic_injOn hlow hhigh hcross
  have himg : L.image σ = L :=
    Finset.eq_of_subset_of_card_le (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hmap x hx) (by rw [Finset.card_image_of_injOn hinj])
  have key : ∀ x, rank L x = (L.filter (fun u => σ u < x)).card := by
    intro x
    unfold rank
    conv_lhs => rw [← himg]
    rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (by
      intro u hu; exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).1))]
  rw [key (σ t)]
  by_cases hc : t ≤ cut
  · rw [ite_eq_left hc, add_zero]
    have hU : L.filter (fun u => σ u < σ t) = L.filter (· < t) ∪ L.filter (cut < ·) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu, hlt⟩
        by_cases hu1 : u ≤ cut
        · exact Or.inl ⟨hu, (hlow u hu t ht hu1 hc).1 hlt⟩
        · exact Or.inr ⟨hu, not_le.1 hu1⟩
      · rintro (⟨hu, hlt⟩ | ⟨hu, hlt⟩)
        · exact ⟨hu, (hlow u hu t ht (by linarith) hc).2 hlt⟩
        · exact ⟨hu, hcross t ht u hu hc hlt⟩
    rw [hU, Finset.card_union_of_disjoint]
    · rfl
    · rw [Finset.disjoint_filter]
      intro u _ h1 h2; linarith
  · rw [ite_eq_right hc]
    have hc' : cut < t := not_le.1 hc
    have hU : L.filter (fun u => σ u < σ t) = L.filter (fun u => cut < u ∧ u < t) := by
      ext u
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hu, hlt⟩
        by_cases hu1 : u ≤ cut
        · exact absurd (hcross u hu t ht hu1 hc') (by linarith)
        · exact ⟨hu, not_le.1 hu1, (hhigh u hu t ht (not_le.1 hu1) hc').1 hlt⟩
      · rintro ⟨hu, h1, h2⟩
        exact ⟨hu, (hhigh u hu t ht h1 hc').2 h2⟩
    have hR : L.filter (· < t) = L.filter (· ≤ cut) ∪ L.filter (fun u => cut < u ∧ u < t) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu, hlt⟩
        by_cases hu1 : u ≤ cut
        · exact Or.inl ⟨hu, hu1⟩
        · exact Or.inr ⟨hu, not_le.1 hu1, hlt⟩
      · rintro (⟨hu, h1⟩ | ⟨hu, h1, h2⟩)
        · exact ⟨hu, by linarith⟩
        · exact ⟨hu, h2⟩
    have hQ : L.card = (L.filter (· ≤ cut)).card + (L.filter (cut < ·)).card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hu; by_cases h : u ≤ cut
          · exact Or.inl ⟨hu, h⟩
          · exact Or.inr ⟨hu, not_le.1 h⟩
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      · rw [Finset.disjoint_filter]; intro u _ h1 h2; linarith
    have hR' : rank L t = (L.filter (· ≤ cut)).card +
        (L.filter (fun u => cut < u ∧ u < t)).card := by
      unfold rank
      rw [hR, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]; intro u _ h1 h2; linarith [h2.1]
    rw [hU, hQ, hR']
    ring

end

end MLC.Quadratic
