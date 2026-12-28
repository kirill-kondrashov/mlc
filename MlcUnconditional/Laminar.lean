import Mathlib
import TauCeti.Data.Finset.Laminar

/-!
# Laminar families are small

For stage 4 of `docs/plans/bounded_satellites.md`: loops at the holes of a plane domain. A family of finite sets is *laminar* if two of them are nested or disjoint.

* **`card_laminar_le`**: a laminar family of nonempty subsets of a set of `n` elements has at most `2 n` members.

The relation is `Finset.NestedOrDisjoint` of Tau Ceti. Searched on 2026-12-28: neither Mathlib nor Tau Ceti has the count.
-/

namespace MLC.Graph

variable {ι : Type*} [DecidableEq ι]

/-- Any two members are nested or disjoint. -/
def Laminar (𝓛 : Finset (Finset ι)) : Prop := ∀ A ∈ 𝓛, ∀ B ∈ 𝓛, A.NestedOrDisjoint B

theorem card_laminar_le (S : Finset ι) : ∀ 𝓛 : Finset (Finset ι), Laminar 𝓛 → (∀ A ∈ 𝓛, A.Nonempty ∧ A ⊆ S) → 𝓛.card ≤ 2 * S.card := by
  induction S using Finset.induction_on with
  | empty =>
    intro 𝓛 _ h
    have : 𝓛 = ∅ := Finset.eq_empty_of_forall_notMem fun A hA => by
      obtain ⟨h1, h2⟩ := h A hA
      exact h1.ne_empty (Finset.subset_empty.1 h2)
    simp [this]
  | insert x S hx ih =>
    intro 𝓛 hL h
    -- the sets without `x`, and the sets with `x` that become new sets without it
    set 𝓐 := 𝓛.filter fun A => x ∉ A with h𝓐
    set 𝓑 := 𝓛.filter fun A => x ∈ A ∧ A ≠ {x} ∧ A.erase x ∉ 𝓛 with h𝓑
    set 𝓒 := 𝓛.filter fun A => x ∈ A ∧ A ≠ {x} ∧ A.erase x ∈ 𝓛 with h𝓒
    have hcov : 𝓛 ⊆ 𝓐 ∪ 𝓑 ∪ 𝓒 ∪ {{x}} := fun A hA => by
      simp only [Finset.mem_union, Finset.mem_singleton, h𝓐, h𝓑, h𝓒, Finset.mem_filter]
      by_cases h1 : x ∈ A <;> by_cases h2 : A = {x} <;> by_cases h3 : A.erase x ∈ 𝓛 <;> simp [*]
    -- there is at most one of the third kind
    have hC : 𝓒.card ≤ 1 := by
      rw [Finset.card_le_one]
      have key : ∀ A ∈ 𝓒, ∀ B ∈ 𝓒, A ⊆ B → A = B := by
        intro A hA B hB hAB
        obtain ⟨a1, a2, a3, a4⟩ := Finset.mem_filter.1 hA
        obtain ⟨b1, b2, b3, b4⟩ := Finset.mem_filter.1 hB
        have hne : (A.erase x).Nonempty := (h _ a4).1
        obtain ⟨y, hy⟩ := hne
        have hyA := Finset.mem_of_mem_erase hy
        have hyx := Finset.ne_of_mem_erase hy
        rcases hL A a1 _ b4 with h1 | h1 | h1
        · exact absurd (h1 a2) (Finset.notMem_erase x B)
        · refine hAB.antisymm fun z hz => ?_
          by_cases hzx : z = x
          · rw [hzx]; exact a2
          · exact h1 (Finset.mem_erase.2 ⟨hzx, hz⟩)
        · exact absurd (Finset.mem_erase.2 ⟨hyx, hAB hyA⟩) (Finset.disjoint_left.1 h1 hyA)
      intro A hA B hB
      have a1 := Finset.mem_filter.1 hA
      have b1 := Finset.mem_filter.1 hB
      rcases hL A a1.1 B b1.1 with h1 | h1 | h1
      · exact key A hA B hB h1
      · exact (key B hB A hA h1).symm
      · exact absurd b1.2.1 (Finset.disjoint_left.1 h1 a1.2.1)
    -- the first two kinds give a family for `S`
    have hinj : Set.InjOn (fun A : Finset ι => A.erase x) (𝓑 : Set (Finset ι)) := fun A hA B hB e => by
      have a1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hA)).2.1
      have b1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hB)).2.1
      rw [← Finset.insert_erase a1, ← Finset.insert_erase b1]
      exact congrArg _ e
    have hdis : Disjoint 𝓐 (𝓑.image fun A => A.erase x) := by
      rw [Finset.disjoint_left]
      intro A hA hA'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hA'
      exact (Finset.mem_filter.1 hB).2.2.2 (Finset.mem_filter.1 hA).1
    have hsub : ∀ A ∈ 𝓐 ∪ 𝓑.image (fun A => A.erase x), ∃ B ∈ 𝓛, A = B.erase x ∧ A.Nonempty := by
      intro A hA
      rcases Finset.mem_union.1 hA with hA | hA
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hA
        exact ⟨A, h1, (Finset.erase_eq_of_notMem h2).symm, (h A h1).1⟩
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hA
        obtain ⟨h1, h2, h3, -⟩ := Finset.mem_filter.1 hB
        refine ⟨B, h1, rfl, ?_⟩
        rw [Finset.nonempty_iff_ne_empty]
        intro e
        rcases Finset.erase_eq_empty_iff _ _ |>.1 e with e | e
        · rw [e] at h2; exact absurd h2 (Finset.notMem_empty _)
        · exact h3 e
    have h1 := ih (𝓐 ∪ 𝓑.image fun A => A.erase x) (fun A hA B hB => by
      obtain ⟨A', hA', rfl, -⟩ := hsub A hA
      obtain ⟨B', hB', rfl, -⟩ := hsub B hB
      rcases hL A' hA' B' hB' with h1 | h1 | h1
      · exact .inl (Finset.erase_subset_erase _ h1)
      · exact .inr (.inl (Finset.erase_subset_erase _ h1))
      · exact .inr (.inr (h1.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)))) fun A hA => by
        obtain ⟨A', hA', rfl, hne⟩ := hsub A hA
        exact ⟨hne, fun z hz => (Finset.mem_insert.1 ((h A' hA').2 (Finset.mem_of_mem_erase hz))).resolve_left (Finset.ne_of_mem_erase hz)⟩
    rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injOn hinj] at h1
    have h2 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_union_le (𝓐 ∪ 𝓑) 𝓒
    have h4 := Finset.card_union_le 𝓐 𝓑
    rw [Finset.card_singleton] at h2
    rw [Finset.card_insert_of_notMem hx]
    omega

end MLC.Graph
