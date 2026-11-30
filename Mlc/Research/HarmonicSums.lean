import Mathlib

/-!
# An inequality on harmonic sums

The arithmetic of a quasi-additivity estimate: a chain of widths `a_0, a_1, …` in which each step
is dominated by the harmonic sum of the previous width and a fresh width `b_{i+1}`, that is
`1/a_i + 1/b_{i+1} ≤ 1/a_{i+1}`, satisfies `(∑ a_i)² ≤ (4/3) b_0 ∑ b_i` when `a_0 = b_0`. The
statement is of the kind that closes the proof of the Quasi-Additivity Law of Kahn–Lyubich
(Ann. of Math. 169 (2009)); the module proves the inequality only, with no extremal length.
-/

namespace MLC.Research

open Finset

noncomputable section

/-- **An inequality on harmonic sums.** If `1/a_i + 1/b_{i+1} ≤ 1/a_{i+1}` for `i < n`, all terms
are positive and `a_0 = b_0`, then `(∑_{i ≤ n} a_i)² ≤ (4/3) b_0 ∑_{i ≤ n} b_i`. -/
theorem harmonic_sums_sq_le (n : ℕ) (a b : ℕ → ℝ) (ha : ∀ i ≤ n, 0 < a i) (hb : ∀ i ≤ n, 0 < b i)
    (h0 : a 0 = b 0) (hstep : ∀ i < n, 1 / a i + 1 / b (i + 1) ≤ 1 / a (i + 1)) :
    (∑ i ∈ range (n + 1), a i) ^ 2 ≤ 4 / 3 * b 0 * ∑ i ∈ range (n + 1), b i := by
  have hs : 0 < a 0 := ha 0 (Nat.zero_le _)
  have key : ∀ i < n, a (i + 1) < a i ∧
      a (i + 1) + a (i + 1) ^ 2 / (a i - a (i + 1)) ≤ b (i + 1) := by
    intro i hi
    have hu := ha i hi.le
    have hv := ha (i + 1) hi
    have hw := hb (i + 1) hi
    have h := hstep i hi
    rw [div_add_div _ _ hu.ne' hw.ne', div_le_div_iff₀ (by positivity) hv] at h
    have hge : a i * a (i + 1) ≤ b (i + 1) * (a i - a (i + 1)) := by nlinarith [h]
    have hlt : a (i + 1) < a i := by
      by_contra hcon
      push_neg at hcon
      nlinarith [mul_pos hu hv, mul_nonneg hw.le (sub_nonneg.2 hcon)]
    refine ⟨hlt, ?_⟩
    have hd : 0 < a i - a (i + 1) := sub_pos.2 hlt
    have e : a (i + 1) + a (i + 1) ^ 2 / (a i - a (i + 1)) =
        a i * a (i + 1) / (a i - a (i + 1)) := by
      field_simp
      ring
    rw [e, div_le_iff₀ hd]
    exact hge
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_add, range_one, sum_singleton, h0]
    nlinarith [sq_nonneg (b 0)]
  · set x : ℕ → ℝ := fun i => a (i + 1) with hx
    set d : ℕ → ℝ := fun i => a i - a (i + 1) with hd
    have hdpos : ∀ i ∈ range n, 0 < d i := fun i hi => sub_pos.2 (key i (mem_range.1 hi)).1
    have hsumd : ∑ i ∈ range n, d i = a 0 - a n := Finset.sum_range_sub' a n
    have hne : (range n).Nonempty := ⟨0, mem_range.2 hn⟩
    have hsumd_pos : 0 < ∑ i ∈ range n, d i := Finset.sum_pos hdpos hne
    have htitu := Finset.sq_sum_div_le_sum_sq_div (range n) x hdpos
    have hstepsum : ∑ i ∈ range n, (x i + x i ^ 2 / d i) ≤ ∑ i ∈ range n, b (i + 1) :=
      Finset.sum_le_sum fun i hi => (key i (mem_range.1 hi)).2
    rw [Finset.sum_add_distrib] at hstepsum
    have hS : ∑ i ∈ range (n + 1), a i = ∑ i ∈ range n, x i + a 0 := Finset.sum_range_succ' a n
    have hB : ∑ i ∈ range (n + 1), b i = ∑ i ∈ range n, b (i + 1) + b 0 :=
      Finset.sum_range_succ' b n
    have han : 0 < a n := ha n le_rfl
    have hdle : ∑ i ∈ range n, d i ≤ a 0 := by rw [hsumd]; linarith
    set X := ∑ i ∈ range n, x i with hX
    have h1 : X ^ 2 / a 0 ≤ X ^ 2 / ∑ i ∈ range n, d i :=
      div_le_div_of_nonneg_left (sq_nonneg X) hsumd_pos hdle
    have h2 : X ^ 2 / a 0 ≤ ∑ i ∈ range n, x i ^ 2 / d i := h1.trans htitu
    have hq : X ^ 2 / a 0 * a 0 = X ^ 2 := div_mul_cancel₀ _ hs.ne'
    set q := X ^ 2 / a 0 with hqdef
    have hBs : X + q + a 0 ≤ ∑ i ∈ range n, b (i + 1) + b 0 := by
      have : X + q ≤ ∑ i ∈ range n, b (i + 1) := by linarith
      linarith [h0]
    rw [hS, hB, ← h0]
    have hq0 : 0 ≤ q := by positivity
    nlinarith [sq_nonneg (X - a 0), mul_le_mul_of_nonneg_left hBs hs.le]

end

end MLC.Research
