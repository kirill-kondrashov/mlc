import Mathlib

/-!
# Colourings without triangles of one colour

For stages 4 and 7 of `docs/plans/bounded_satellites.md`: the number of classes of arcs between two holes. No code of Kurik, no result of Jaswal.

* **`card_le_of_no_triangle`**: if the pairs of a finite set are coloured with `n` colours and no triangle has one colour, the set has at most `bound n` elements, `bound 0 = 1`, `bound (n + 1) = (n + 1) * bound n + 1`.

This is the easy bound for the Ramsey number of triangles in `n` colours. Searched on 2026-12-28: Mathlib and Tau Ceti have no such statement for several colours.
-/

namespace MLC.Graph

/-- The bound. -/
def bound : ℕ → ℕ
  | 0 => 1
  | n + 1 => (n + 1) * bound n + 1

theorem card_le_of_no_triangle {α κ : Type*} [DecidableEq α] [DecidableEq κ] (c : α → α → κ) : ∀ (n : ℕ) (C : Finset κ), C.card = n → ∀ s : Finset α, (∀ a ∈ s, ∀ b ∈ s, a ≠ b → c a b ∈ C) →
    (∀ a ∈ s, ∀ b ∈ s, ∀ d ∈ s, a ≠ b → a ≠ d → b ≠ d → ¬ (c a b = c a d ∧ c a b = c b d)) → s.card ≤ bound n := by
  intro n
  induction n with
  | zero =>
    intro C hC s h1 _
    rw [Finset.card_eq_zero] at hC
    subst hC
    rw [bound, Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    exact absurd (h1 a ha b hb hab) (Finset.notMem_empty _)
  | succ n ih =>
    intro C hC s h1 h2
    rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    -- the others, sorted by the colour of their pair with `a`
    have hcov : s.erase a ⊆ C.biUnion fun k => (s.erase a).filter fun b => c a b = k := fun b hb => by
      have hb' := Finset.mem_erase.1 hb
      exact Finset.mem_biUnion.2 ⟨c a b, h1 a ha b hb'.2 hb'.1.symm, Finset.mem_filter.2 ⟨hb, rfl⟩⟩
    have hpart : ∀ k ∈ C, ((s.erase a).filter fun b => c a b = k).card ≤ bound n := by
      intro k hk
      refine ih (C.erase k) (by rw [Finset.card_erase_of_mem hk, hC]; rfl) _ (fun b hb d hd hbd => ?_) fun b hb d hd e he => ?_
      · obtain ⟨hb1, hb2⟩ := Finset.mem_filter.1 hb
        obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
        have hb' := Finset.mem_erase.1 hb1
        have hd' := Finset.mem_erase.1 hd1
        exact Finset.mem_erase.2 ⟨fun e => h2 a ha b hb'.2 d hd'.2 hb'.1.symm hd'.1.symm hbd ⟨hb2.trans hd2.symm, hb2.trans e.symm⟩, h1 b hb'.2 d hd'.2 hbd⟩
      · have m := fun {z : α} (hz : z ∈ (s.erase a).filter fun b => c a b = k) => (Finset.mem_erase.1 (Finset.mem_filter.1 hz).1).2
        exact h2 b (m hb) d (m hd) e (m he)
    have h3 : (s.erase a).card ≤ C.card * bound n := (Finset.card_le_card hcov).trans (Finset.card_biUnion_le_card_mul _ _ _ hpart)
    rw [Finset.card_erase_of_mem ha, hC] at h3
    have h4 : 0 < s.card := Finset.card_pos.2 ⟨a, ha⟩
    rw [bound]; omega

end MLC.Graph
