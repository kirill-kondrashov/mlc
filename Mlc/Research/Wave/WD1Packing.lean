import Mathlib

/-!
# Bounded degree of a first-landing pull-back: the packing count

Route B (the neutral model, Dudko–Lyubich, arXiv:2210.09280, §§ on the Covering Lemma) applies the
Covering Lemma not to the iterate `f^{q_{m+1}}` on the whole plane, whose degree `2^{q_{m+1}}` grows
with the relative period, but to the branch `f^{i_s} : U_{-s} → V` of the first landing of a
combinatorial interval `I ⊂ ∂Z`, and shows that its degree is at most `4^{λ+2}`, independent of the
landing time `i_s < q_{m+1}`. The proof is a count: the branch is a composition of `i_s` quadratic
steps, and a step has degree `2` only at a moment `t` when the interval `f^t(L)` (of combinatorial
length at most `(λ + 2) |I|`) contains the critical point; the intervals `f^t(I)` of the first
landing are pairwise disjoint and have the same length (the dynamics on `∂Z` is a rotation), so at
most `2 (λ + 2)` of them lie within distance `(λ + 2) |I|` of the critical point.

This module proves the packing count and the degree bound that follows from it.

* `packing_count`: if `ℓ > 0` and `S` is a finite set of reals with `|s - s'| ≥ ℓ` for `s ≠ s'`
  (pairwise disjoint intervals of length `ℓ` starting at `s`) and `|s - c| ≤ Λ ℓ` for all `s ∈ S`,
  then `|S| ≤ 2 Λ + 1`;
* `pow_two_le_of_critical_moments`: a composition of `n` steps of degrees `1` or `2`, at most `m`
  of them of degree `2`, has degree at most `2^m`;
* `first_landing_degree_le`: with `m = ⌊2 Λ + 1⌋` moments the degree is at most `2^{⌊2Λ⌋ + 1}`,
  independent of the number `n` of steps;
* `pullback_degree_le` (Kahn–Kapiamba–Lyubich, Lemma `pullback-degree`): if the steps of degree `2`
  of a composition of `n` steps are injectively attributed to elements of a finite set `M` (the
  components of the cycle of small Julia sets that meet the localized domain `U`, one for each
  moment at which the critical orbit visits `U`), the degree is at most `2^{|M|}`, independent of the
  period `n`.

What is not proved: that the orbit `f^t(I)` of the first landing consists of disjoint intervals of
equal combinatorial length (a statement about the rotation on `∂Z`, and the open question for the
boundary of a pseudo-Siegel hull of a satellite level), and the identification of the degree of the
branched covering with the product of the local degrees. The module is the counting that makes the
bound independent of the landing time.
-/

namespace MLC.Research.WD1

open Finset

/-- **Packing.** Points `s` of a finite set `S ⊂ ℝ` that are pairwise at distance at least `ℓ > 0`
and lie within distance `Λ ℓ` of a point `c` number at most `2 Λ + 1`. -/
theorem packing_count {ℓ Λ c : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 ≤ Λ) (S : Finset ℝ)
    (hsep : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → ℓ ≤ |s - s'|) (hnear : ∀ s ∈ S, |s - c| ≤ Λ * ℓ) :
    (S.card : ℝ) ≤ 2 * Λ + 1 := by
  -- the map `s ↦ ⌊(s - (c - Λ ℓ)) / ℓ⌋₊` is injective into `{0, …, ⌊2Λ⌋₊}`
  let f : ℝ → ℕ := fun s => ⌊(s - (c - Λ * ℓ)) / ℓ⌋₊
  have hmaps : ∀ s ∈ S, f s ∈ Finset.range (⌊2 * Λ⌋₊ + 1) := by
    intro s hs
    have h1 := hnear s hs
    have h2 : s - (c - Λ * ℓ) ≤ 2 * Λ * ℓ := by
      have := (abs_le.1 h1).2
      linarith
    have h3 : (s - (c - Λ * ℓ)) / ℓ ≤ 2 * Λ := by
      rw [div_le_iff₀ hℓ]
      linarith
    refine Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
    exact Nat.floor_le_floor h3
  have hinj : Set.InjOn f S := by
    intro s hs s' hs' hss
    by_contra hne
    have hsep' := hsep s hs s' hs' hne
    have hs0 : 0 ≤ (s - (c - Λ * ℓ)) / ℓ := by
      have := (abs_le.1 (hnear s hs)).1
      apply div_nonneg _ hℓ.le
      nlinarith
    have hs0' : 0 ≤ (s' - (c - Λ * ℓ)) / ℓ := by
      have := (abs_le.1 (hnear s' hs')).1
      apply div_nonneg _ hℓ.le
      nlinarith
    -- equal floors: the two quotients differ by less than one
    have hfl := hss
    simp only [f] at hfl
    have hlt1 := Nat.lt_floor_add_one ((s - (c - Λ * ℓ)) / ℓ)
    have hlt2 := Nat.lt_floor_add_one ((s' - (c - Λ * ℓ)) / ℓ)
    have hle1 := Nat.floor_le hs0
    have hle2 := Nat.floor_le hs0'
    rw [hfl] at hlt1 hle1
    have hdiff : |(s - (c - Λ * ℓ)) / ℓ - (s' - (c - Λ * ℓ)) / ℓ| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have : |s - s'| < ℓ := by
      have e : (s - (c - Λ * ℓ)) / ℓ - (s' - (c - Λ * ℓ)) / ℓ = (s - s') / ℓ := by
        field_simp
        ring
      rw [e, abs_div, abs_of_pos hℓ, div_lt_one hℓ] at hdiff
      exact hdiff
    linarith
  have hcard : S.card ≤ ⌊2 * Λ⌋₊ + 1 := by
    calc S.card ≤ (Finset.range (⌊2 * Λ⌋₊ + 1)).card :=
          Finset.card_le_card_of_injOn f hmaps hinj
      _ = ⌊2 * Λ⌋₊ + 1 := Finset.card_range _
  have h2 : (⌊2 * Λ⌋₊ : ℝ) ≤ 2 * Λ := Nat.floor_le (by linarith)
  have : (S.card : ℝ) ≤ ⌊2 * Λ⌋₊ + 1 := by exact_mod_cast hcard
  linarith

/-- **Degrees multiply along a composition.** A composition of `n` steps whose degrees are `1` or `2`,
with the degree `2` at most `m` times, has degree at most `2^m`. -/
theorem pow_two_le_of_critical_moments {n m : ℕ} (d : ℕ → ℕ) (hd : ∀ t, d t = 1 ∨ d t = 2)
    (hm : ((Finset.range n).filter fun t => d t = 2).card ≤ m) : ∏ t ∈ Finset.range n, d t ≤ 2 ^ m := by
  have h1 : ∏ t ∈ Finset.range n, d t = ∏ t ∈ (Finset.range n).filter (fun t => d t = 2), d t := by
    rw [Finset.prod_filter_of_ne]
    intro t _ ht
    rcases hd t with h | h
    · simp [h] at ht
    · simp [h]
  rw [h1]
  calc ∏ t ∈ (Finset.range n).filter (fun t => d t = 2), d t
      = ∏ _t ∈ (Finset.range n).filter (fun t => d t = 2), 2 :=
        Finset.prod_congr rfl fun t ht => (Finset.mem_filter.1 ht).2
    _ = 2 ^ ((Finset.range n).filter fun t => d t = 2).card := by simp
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm

/-- **Degree of the `n`-th iterate on a localized domain** (Kahn–Kapiamba–Lyubich, Lemma
`pullback-degree`). Let `f^n : V → U` be a composition of `n` steps of degree `1` or `2`; the step
at time `t` has degree `2` only if the critical value orbit puts a point of the cycle of small Julia
sets in `U` at the time `n - t`, and distinct such moments give points in distinct components of
the cycle in `U` (the small Julia sets are pairwise disjoint). If `φ` attributes each moment of
degree `2` injectively to an element of the finite set `M` of components of the cycle inside `U`,
then the degree is at most `2^{|M|}`, whatever `n` is. -/
theorem pullback_degree_le {n : ℕ} (d : ℕ → ℕ) (hd : ∀ t, d t = 1 ∨ d t = 2) {ι : Type*}
    (M : Finset ι) (φ : ℕ → ι)
    (hmem : ∀ t ∈ (Finset.range n).filter (fun t => d t = 2), φ t ∈ M)
    (hinj : Set.InjOn φ ((Finset.range n).filter (fun t => d t = 2))) :
    ∏ t ∈ Finset.range n, d t ≤ 2 ^ M.card := by
  have hcard : ((Finset.range n).filter fun t => d t = 2).card ≤ M.card :=
    Finset.card_le_card_of_injOn φ (fun t ht => hmem t ht) hinj
  exact pow_two_le_of_critical_moments d hd hcard

/-- **The degree of the first-landing pull-back does not depend on the landing time.** Let the steps
`t < n` of the branch have degree `1` or `2`, and let the steps of degree `2` be the moments at which
the interval `f^t(L)`, of length at most `Λ ℓ + ℓ`, contains the critical point, so that the starting
points `x_t` of the pairwise disjoint intervals `f^t(I)` (of equal length `ℓ`) of those moments lie
within `Λ ℓ` of the critical point. Then the degree of the branch is at most `2^{⌊2Λ⌋ + 1}`, a bound
independent of `n`. -/
theorem first_landing_degree_le {ℓ Λ c : ℝ} (hℓ : 0 < ℓ) (hΛ : 0 ≤ Λ) {n : ℕ} (d : ℕ → ℕ)
    (hd : ∀ t, d t = 1 ∨ d t = 2) (x : ℕ → ℝ)
    (hsep : ∀ t ∈ (Finset.range n).filter (fun t => d t = 2),
      ∀ t' ∈ (Finset.range n).filter (fun t => d t = 2), t ≠ t' → ℓ ≤ |x t - x t'|)
    (hnear : ∀ t ∈ (Finset.range n).filter (fun t => d t = 2), |x t - c| ≤ Λ * ℓ) :
    ∏ t ∈ Finset.range n, d t ≤ 2 ^ (⌊2 * Λ⌋₊ + 1) := by
  set M := (Finset.range n).filter (fun t => d t = 2) with hM
  -- the moments are determined by their starting points, which are separated
  have hinj : Set.InjOn x M := by
    intro t ht t' ht' hxx
    by_contra hne
    have := hsep t ht t' ht' hne
    rw [hxx, sub_self, abs_zero] at this
    linarith
  have hS := packing_count hℓ hΛ (M.image x)
    (fun s hs s' hs' hne => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 hs'
      exact hsep t ht t' ht' (fun h => hne (h ▸ rfl)))
    (fun s hs => by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
      exact hnear t ht)
  rw [Finset.card_image_of_injOn hinj] at hS
  have hMcard : M.card ≤ ⌊2 * Λ⌋₊ + 1 := by
    have h2 : (⌊2 * Λ⌋₊ : ℝ) ≤ 2 * Λ := Nat.floor_le (by linarith)
    have h3 : (M.card : ℝ) < ⌊2 * Λ⌋₊ + 1 + 1 := by
      have := Nat.lt_floor_add_one (2 * Λ)
      linarith
    have : M.card < ⌊2 * Λ⌋₊ + 1 + 1 := by exact_mod_cast h3
    omega
  exact pow_two_le_of_critical_moments d hd hMcard

end MLC.Research.WD1
