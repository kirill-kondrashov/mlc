import Mathlib

/-!
# Planarity of arc systems: non-crossing chords and the Euler count

Kahn's bookkeeping (arXiv:math/0609045) and the Quasi-Additivity Law (Kahn–Lyubich, Ann. of Math.
169 (2009)) count arcs on the surface `V ∖ 𝕂`, a disk with the `p` holes `K_0, …, K_{p-1}`: a
system of pairwise disjoint, pairwise non-homotopic proper arcs has at most `-3 χ(S)` elements
(`3p` for the disk with `p` holes), and this count is what turns an error of `O(1)` per arc into an
error of `O(p)` in total.

This module proves the combinatorial content of that count in two models.

* **Chord model** (`card_diagonals_le`): a set of pairwise non-crossing diagonals of a convex
  `n`-gon has at most `n - 3` elements, and the bound is attained by the fan
  (`exists_fan_card_eq`). The vertices are the natural numbers `0, …, n-1`; two chords cross when
  their endpoints interleave strictly. This is the planarity count for arcs whose endpoints lie on
  one boundary circle. Together with the `n` sides it gives at most `2 n - 3` chords
  (`card_noncrossing_le`).
* **Euler arithmetic** (`arcs_le_of_euler`, `arcs_le_three_mul_holes`): if a cell decomposition
  of a surface has `V - E + F = χ` and every face has at least three sides, then
  `E ≤ 3 (V - χ)`; for the sphere with `p + 1` punctures (the disk with `p` holes) this is
  `E ≤ 3 p - 3`. The invariance of `χ` under change of the cell decomposition and the identification
  `χ(disk with p holes) = 1 - p` are topology and are taken as the hypothesis `V - E + F = χ`.

What is not proved: that a system of disjoint, non-homotopic proper arcs on `V ∖ 𝕂` completes to
a cell decomposition with faces of at least three sides (this is the surface topology of the
published proof, Kahn–Lyubich, Lemma `number of par classes`), and the straight-line planar bound
`E ≤ 3 V - 6` for geometric graphs.
-/

namespace MLC.Research.WD1

open Finset

/-- Two chords `(i, j)` and `(k, l)` (with `i < j`, `k < l`) of a polygon whose vertices lie in
the natural order cross when their endpoints interleave strictly. -/
def Crosses (c d : ℕ × ℕ) : Prop :=
  (c.1 < d.1 ∧ d.1 < c.2 ∧ c.2 < d.2) ∨ (d.1 < c.1 ∧ c.1 < d.2 ∧ d.2 < c.2)

/-- A set of chords is non-crossing when no two of its chords cross. -/
def NonCrossing (S : Finset (ℕ × ℕ)) : Prop := ∀ c ∈ S, ∀ d ∈ S, ¬ Crosses c d

theorem NonCrossing.mono {S S' : Finset (ℕ × ℕ)} (h : S' ⊆ S) (hS : NonCrossing S) :
    NonCrossing S' := fun c hc d hd => hS c (h hc) d (h hd)

/-- The chords of the polygon with the vertices `a, …, b` that are not sides of it: `a ≤ i`,
`i + 2 ≤ j`, `j ≤ b`. The pair `(a, b)` is allowed; it is the side closing the polygon, which the
induction below needs as a chord of the sub-polygons. -/
def ChordsIn (a b : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ c ∈ S, a ≤ c.1 ∧ c.1 + 2 ≤ c.2 ∧ c.2 ≤ b

theorem ChordsIn.mono {a b : ℕ} {S S' : Finset (ℕ × ℕ)} (h : S' ⊆ S) (hS : ChordsIn a b S) :
    ChordsIn a b S' := fun c hc => hS c (h hc)

/-- **The count of non-crossing chords, by strong induction on the length `d = b - a`.** Every
non-crossing set of chords of the polygon `a, …, a + d` has at most `d - 1` elements, and at most
`d - 2` if the side `(a, a + d)` is not among them (natural subtraction: the sets are empty for
`d ≤ 2`). -/
theorem card_chords_le (d : ℕ) : ∀ (a : ℕ) (S : Finset (ℕ × ℕ)), ChordsIn a (a + d) S →
    NonCrossing S → S.card ≤ d - 1 ∧ ((a, a + d) ∉ S → S.card ≤ d - 2) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro a
    have key : ∀ S : Finset (ℕ × ℕ), ChordsIn a (a + d) S → NonCrossing S →
        (a, a + d) ∉ S → S.card ≤ d - 2 := by
      intro S hS hnc hab
      rcases S.eq_empty_or_nonempty with rfl | ⟨c₁, hc₁⟩
      · simp
      have hd2 : 2 ≤ d := by have := hS c₁ hc₁; omega
      by_cases hT : ∃ c ∈ S, c.1 = a
      · -- some chord ends at the vertex `a`; take the longest one, `(a, j)`
        obtain ⟨c₂, hc₂, hc₂a⟩ := hT
        have hTne : (S.filter fun c => c.1 = a).Nonempty := ⟨c₂, by simp [hc₂, hc₂a]⟩
        obtain ⟨c₀, hc₀T, hc₀j⟩ := Finset.exists_mem_eq_sup' hTne (fun c => c.2)
        have hc₀S : c₀ ∈ S := (Finset.mem_filter.1 hc₀T).1
        have hc₀a : c₀.1 = a := (Finset.mem_filter.1 hc₀T).2
        set j := (S.filter fun c => c.1 = a).sup' hTne (fun c => c.2) with hjdef
        have hmax : ∀ c ∈ S, c.1 = a → c.2 ≤ j := fun c hc hca =>
          Finset.le_sup' (fun c => c.2) (Finset.mem_filter.2 ⟨hc, hca⟩)
        have hc₀ : c₀ = (a, j) := Prod.ext hc₀a hc₀j.symm
        rw [hc₀] at hc₀S
        have hj1 := hS _ hc₀S
        have hjb : j < a + d := by
          have hle := (hS _ hc₀S).2.2
          rcases Nat.lt_or_ge j (a + d) with h | h
          · exact h
          · exfalso
            have : j = a + d := le_antisymm hle h
            exact hab (this ▸ hc₀S)
        -- every chord lies in `[a, j]` or in `[j, a + d]`
        have hsplit : S ⊆ (S.filter fun c => c.2 ≤ j) ∪ (S.filter fun c => j ≤ c.1) := by
          intro c hc
          rw [Finset.mem_union]
          by_cases h2 : c.2 ≤ j
          · exact Or.inl (Finset.mem_filter.2 ⟨hc, h2⟩)
          · right
            refine Finset.mem_filter.2 ⟨hc, ?_⟩
            by_contra h1
            push_neg at h1
            have hca := (hS c hc).1
            have hne : c.1 ≠ a := fun h => h2 (hmax c hc h)
            exact hnc (a, j) hc₀S c hc (Or.inl ⟨lt_of_le_of_ne hca (Ne.symm hne), h1, by omega⟩)
        have hL : ChordsIn a (a + (j - a)) (S.filter fun c => c.2 ≤ j) := by
          intro c hc
          obtain ⟨hcS, hc2⟩ := Finset.mem_filter.1 hc
          have := hS c hcS
          omega
        have hR : ChordsIn j (j + (a + d - j)) (S.filter fun c => j ≤ c.1) := by
          intro c hc
          obtain ⟨hcS, hc1⟩ := Finset.mem_filter.1 hc
          have := hS c hcS
          omega
        have hLc := (ih (j - a) (by omega) a _ hL
          (hnc.mono (Finset.filter_subset _ _))).1
        have hRc := (ih (a + d - j) (by omega) j _ hR
          (hnc.mono (Finset.filter_subset _ _))).1
        calc S.card ≤ ((S.filter fun c => c.2 ≤ j) ∪ (S.filter fun c => j ≤ c.1)).card :=
              Finset.card_le_card hsplit
          _ ≤ (S.filter fun c => c.2 ≤ j).card + (S.filter fun c => j ≤ c.1).card :=
              Finset.card_union_le _ _
          _ ≤ d - 2 := by omega
      · -- no chord ends at `a`: all chords live in the polygon `a + 1, …, a + d`
        push_neg at hT
        have hS' : ChordsIn (a + 1) (a + 1 + (d - 1)) S := by
          intro c hc
          have := hS c hc
          have hne := hT c hc
          omega
        have := (ih (d - 1) (by omega) (a + 1) S hS' hnc).1
        omega
    intro S hS hnc
    refine ⟨?_, fun hab => key S hS hnc hab⟩
    by_cases hab : (a, a + d) ∈ S
    · have hd2 : 2 ≤ d := by have := hS _ hab; simp at this; omega
      have hS'' : ChordsIn a (a + d) (S.erase (a, a + d)) := hS.mono (Finset.erase_subset _ _)
      have := key _ hS'' (hnc.mono (Finset.erase_subset _ _)) (Finset.notMem_erase _ _)
      rw [Finset.card_erase_of_mem hab] at this
      have hpos : 0 < S.card := Finset.card_pos.2 ⟨_, hab⟩
      omega
    · have := key S hS hnc hab
      omega

/-- **Planarity count for non-crossing diagonals.** A set of pairwise non-crossing diagonals of a
convex `n`-gon with the vertices `0, …, n - 1` (the pairs `(i, j)` with `i + 2 ≤ j ≤ n - 1` and
`(i, j) ≠ (0, n - 1)`) has at most `n - 3` elements. -/
theorem card_diagonals_le {n : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ∀ c ∈ S, c.1 + 2 ≤ c.2 ∧ c.2 + 1 ≤ n) (hne : (0, n - 1) ∉ S)
    (hnc : NonCrossing S) : S.card ≤ n - 3 := by
  have hS' : ChordsIn 0 (0 + (n - 1)) S := fun c hc => by
    have := hS c hc
    omega
  have := (card_chords_le (n - 1) 0 S hS' hnc).2 (by simpa using hne)
  omega

/-- The fan from the vertex `0`: the diagonals `(0, j)`, `2 ≤ j ≤ n - 2`. -/
def fan (n : ℕ) : Finset (ℕ × ℕ) := (Finset.Ico 2 (n - 1)).image fun j => (0, j)

theorem nonCrossing_fan (n : ℕ) : NonCrossing (fan n) := by
  intro c hc d hd hcd
  simp only [fan, Finset.mem_image] at hc hd
  obtain ⟨j, -, rfl⟩ := hc
  obtain ⟨k, -, rfl⟩ := hd
  rcases hcd with h | h <;> simp at h

theorem fan_diagonals (n : ℕ) :
    (∀ c ∈ fan n, c.1 + 2 ≤ c.2 ∧ c.2 + 1 ≤ n) ∧ (0, n - 1) ∉ fan n := by
  refine ⟨fun c hc => ?_, fun h => ?_⟩
  · simp only [fan, Finset.mem_image, Finset.mem_Ico] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    simp only
    omega
  · simp only [fan, Finset.mem_image, Finset.mem_Ico] at h
    obtain ⟨j, hj, hjj⟩ := h
    have : j = n - 1 := (Prod.mk.inj hjj).2
    omega

theorem card_fan (n : ℕ) : (fan n).card = n - 3 := by
  unfold fan
  rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Nat.card_Ico]
  omega

/-- **The bound `n - 3` is attained**: the fan is a non-crossing set of diagonals with exactly
`n - 3` elements, so `card_diagonals_le` cannot be improved. -/
theorem exists_fan_card_eq (n : ℕ) :
    ∃ S : Finset (ℕ × ℕ), (∀ c ∈ S, c.1 + 2 ≤ c.2 ∧ c.2 + 1 ≤ n) ∧ (0, n - 1) ∉ S ∧
      NonCrossing S ∧ S.card = n - 3 :=
  ⟨fan n, (fan_diagonals n).1, (fan_diagonals n).2, nonCrossing_fan n, card_fan n⟩

/-- The sides of the `n`-gon: the pairs `(i, i + 1)` and the closing side `(0, n - 1)`. -/
def sides (n : ℕ) : Finset (ℕ × ℕ) :=
  insert (0, n - 1) ((Finset.range (n - 1)).image fun i => (i, i + 1))

theorem card_sides_le {n : ℕ} (hn : 1 ≤ n) : (sides n).card ≤ n := by
  unfold sides
  calc (insert (0, n - 1) ((Finset.range (n - 1)).image fun i => (i, i + 1))).card
      ≤ ((Finset.range (n - 1)).image fun i => (i, i + 1)).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.range (n - 1)).card + 1 := Nat.succ_le_succ Finset.card_image_le
    _ ≤ n := by
        rw [Finset.card_range]
        omega

/-- **All non-crossing chords.** A non-crossing set of pairs `i < j < n` (sides and diagonals) of a
polygon with `3 ≤ n` vertices has at most `2 n - 3` elements: the `n` sides and at most `n - 3`
diagonals. -/
theorem card_noncrossing_le {n : ℕ} (hn : 3 ≤ n) {S : Finset (ℕ × ℕ)}
    (hS : ∀ c ∈ S, c.1 < c.2 ∧ c.2 < n) (hnc : NonCrossing S) : S.card ≤ 2 * n - 3 := by
  have hsplit : S = S.filter (fun c => c ∈ sides n) ∪ S.filter (fun c => c ∉ sides n) :=
    (Finset.filter_union_filter_not_eq _ _).symm
  have h1 : (S.filter fun c => c ∈ sides n).card ≤ n :=
    (Finset.card_le_card (fun c hc => (Finset.mem_filter.1 hc).2)).trans (card_sides_le (by omega))
  have h2 : (S.filter fun c => c ∉ sides n).card ≤ n - 3 := by
    refine card_diagonals_le (fun c hc => ?_) (fun h => ?_) (hnc.mono (Finset.filter_subset _ _))
    · obtain ⟨hcS, hcn⟩ := Finset.mem_filter.1 hc
      have hc12 := hS c hcS
      refine ⟨?_, by omega⟩
      by_contra hlt
      apply hcn
      have hc2 : c.2 = c.1 + 1 := by omega
      unfold sides
      refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨c.1, Finset.mem_range.2 (by omega), ?_⟩)
      exact Prod.ext rfl hc2.symm
    · exact (Finset.mem_filter.1 h).2 (by unfold sides; exact Finset.mem_insert_self _ _)
  calc S.card ≤ (S.filter fun c => c ∈ sides n).card + (S.filter fun c => c ∉ sides n).card := by
        conv_lhs => rw [hsplit]
        exact Finset.card_union_le _ _
    _ ≤ 2 * n - 3 := by omega

/-! ### The Euler count -/

/-- **The Euler step of the arc count.** If a cell decomposition of a closed surface of Euler
characteristic `χ` has `V` vertices, `E` edges and `F` faces, `V - E + F = χ`, and every face has
at least three sides (`3 F ≤ 2 E`, each edge borders two faces), then `E ≤ 3 (V - χ)`. -/
theorem arcs_le_of_euler {V E F χ : ℤ} (h : V - E + F = χ) (hf : 3 * F ≤ 2 * E) :
    E ≤ 3 * (V - χ) := by omega

/-- A disk with `p` holes, with the outside of the disk as one more puncture, is a sphere with
`p + 1` punctures: a system of arcs between the holes and the outside, with faces of at least
three sides, has at most `3 p - 3` arcs. -/
theorem arcs_le_three_mul_holes {p E F : ℤ} (h : (p + 1) - E + F = 2) (hf : 3 * F ≤ 2 * E) :
    E ≤ 3 * p - 3 := by omega

/-- In the triangulated `n`-gon (a disk, `χ = 1`, `n` vertices, `n` sides, all inner faces
triangles) the Euler count gives `2 n - 3` edges, that is `n - 3` diagonals, as in
`card_diagonals_le`. -/
theorem triangulated_polygon_edges {n E F : ℤ} (h : n - E + F = 1) (hf : 3 * F + n = 2 * E) :
    E = 2 * n - 3 := by omega

/-- Errors of size at most `c` per arc add up to at most `3 p c` over a system of at most `3 p`
arcs: the summation behind "`O(1)` per arc, `O(p)` in total". -/
theorem sum_error_le {ι : Type*} (A : Finset ι) (e : ι → ℝ) {c : ℝ} (p : ℕ)
    (hcard : A.card ≤ 3 * p) (he : ∀ α ∈ A, e α ≤ c) (hc : 0 ≤ c) :
    ∑ α ∈ A, e α ≤ 3 * p * c := by
  calc ∑ α ∈ A, e α ≤ ∑ _α ∈ A, c := Finset.sum_le_sum he
    _ = A.card * c := by simp
    _ ≤ (3 * p : ℕ) * c := by gcongr
    _ = 3 * p * c := by push_cast; ring

end MLC.Research.WD1
