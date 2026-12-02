import Mathlib

/-!
# Stabilization of the arc diagrams within `3 p_n` pullbacks (V.3.3)

Dudko–Lyubich (arXiv:2309.02107, §3.1, §4, proof of Theorem 4.1) argue that the horizontal arc
diagrams `A^hor_k` of `U_k ∖ 𝔹^{[n]}` decrease with `k` (`𝒜^hor_{k+1} ≤ 𝒜^hor_k`, §3.5.6, estimate
(3.27)), that the maximal number of horizontal arcs on `V ∖ 𝔹^{[n]}` is at most `3 p_n`, and that
`A^hor_k` is therefore invariant for `k ≥ 3 p_n` (the index `𝐭 ≤ 3 p_n` of (4.3)). For a return map
that is defined only up to the escape time this is a statement about the number of pullbacks that
are available. The finite-combinatorics core is proved here for an arbitrary operator:

* `exists_fixed_iterate`: if `Φ` shrinks finite sets (`Φ A ⊆ A`) then the iterates `Φ^k A₀` reach a
  fixed point at some index `K ≤ |A₀|`;
* `exists_stable_iterate`: from `K` on the iterates are constant. So `|A₀| ≤ 3 p_n` pullbacks
  suffice, and no more than this many returns have to be defined for the alignment of the arc
  diagram with the Hubbard tree.

The module also records the arithmetic of the spiraling numbers of §6.1.1 (property (B): the number
halves under each lift), which fixes the number of lifts that the periodic-rectangle argument
needs: `3` lifts make the spiraling number of a curve with `t ≤ 4` vanish.

What is not proved: that the arc diagrams of the pullbacks form the orbit of a shrinking operator
(the content of §3.5.6 and Lemma 3.3 of the paper), and the definition of the diagrams.
-/

namespace MLC.Research.WV2

noncomputable section

section Stabilization

variable {α : Type*} [DecidableEq α]

/-- **A shrinking operator on finite sets has a fixed iterate within `|A₀|` steps.** -/
theorem exists_fixed_iterate (Φ : Finset α → Finset α) (hΦ : ∀ A, Φ A ⊆ A) (A₀ : Finset α) :
    ∃ K ≤ A₀.card, Φ (Φ^[K] A₀) = Φ^[K] A₀ := by
  by_contra h
  push_neg at h
  have key : ∀ k ≤ A₀.card + 1, (Φ^[k] A₀).card + k ≤ A₀.card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hk' : k ≤ A₀.card := by omega
      have hne : Φ (Φ^[k] A₀) ≠ Φ^[k] A₀ := h k hk'
      have hlt : (Φ (Φ^[k] A₀)).card < (Φ^[k] A₀).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hΦ _, hne⟩)
      have := ih (by omega)
      rw [Function.iterate_succ_apply']
      omega
  have := key (A₀.card + 1) le_rfl
  omega

/-- **From a fixed iterate on, the iterates are constant.** -/
theorem exists_stable_iterate (Φ : Finset α → Finset α) (hΦ : ∀ A, Φ A ⊆ A) (A₀ : Finset α) :
    ∃ K ≤ A₀.card, ∀ m, Φ^[K + m] A₀ = Φ^[K] A₀ := by
  obtain ⟨K, hK, hfix⟩ := exists_fixed_iterate Φ hΦ A₀
  refine ⟨K, hK, fun m => ?_⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Function.iterate_succ_apply', ih, hfix]

end Stabilization

section Spiraling

/-- **The spiraling number halves under each lift.** Property (B) of §6.1.1: `t(γ_s) ≤ t(γ)/2^s`,
because the `s`-th iterate of the return map on the bush has degree `2^s`. With `t ≤ 4` the number
is below `1`, hence `0`, after `3` lifts. -/
theorem spiral_vanishes {t : ℕ} (ht : t ≤ 4) {s : ℕ} (hs : 3 ≤ s) {t' : ℝ}
    (h : t' ≤ (t : ℝ) / 2 ^ s) : t' < 1 := by
  have h8 : (8 : ℝ) ≤ 2 ^ s := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs
  have ht' : (t : ℝ) ≤ 4 := by exact_mod_cast ht
  have : (t : ℝ) / 2 ^ s ≤ 4 / 8 := by
    apply div_le_div₀ (by norm_num) ht' (by norm_num) h8
  linarith

/-- **A spiraling number that exceeds the bound strictly decreases after one lift.** If `t ≥ 4` and
`t' ≤ t / 2`, then `t' < t` for `t > 0`: the curve of `𝒢₁` spirals strictly less than a curve of the
lift, which is the key of the spiraling case. -/
theorem spiral_strict {t : ℕ} (ht : 0 < t) {t' : ℝ} (h : t' ≤ (t : ℝ) / 2) : t' < t := by
  have : (0 : ℝ) < t := by exact_mod_cast ht
  linarith

end Spiraling

end

end MLC.Research.WV2
