import Mathlib

/-!
# The arithmetic of an escape-rate recursion along the virtual chain

Let `k_s ≥ 0` be the exit time of the critical value from the quadratic-like domain of the virtual
level `s` (the number of first returns that the virtual hull retains, `V.1.3.1.3`), counted in
iterates of the return map of that level. The Green-function bookkeeping
`G(z) = 2^{-n} G(f^n z)` (`MLC.Quadratic.green_function_iterate`) suggests that one satellite step of
relative period `q ≥ 2` divides the exit time by `q` up to a bounded error:
`k_{s+1} ≤ k_s / q_{s+1} + A` (`V.2.3.3.5.2.4.2.1`, a heuristic, not proved). This module proves the
arithmetic consequences of such a recursion; the recursion itself is an open statement.

* **`exitTime_le_of_recursion`**: `k_{s_0 + j} ≤ 2A + k_{s_0} / 2^j`: the exit time is bounded by
  `2A` after `log₂ k_{s_0}` levels, whatever the exit time at the first virtual level was.
* **`sum_exitTime_le`**: the sum of the exit times over a stretch of `n` levels is at most
  `2 A n + 2 k_{s_0}`: linear in the length, with a constant that depends on the first exit time
  only. So a one-step dilatation of the form `2^{k_s}` composes to `2^{2 k_{s_0}} (2^{2A})^n`, a
  relative exponential bound whose prefactor depends on the starting level.
-/

namespace MLC.Research.WV1

open Finset

noncomputable section

/-- **Bounded exit time after logarithmically many levels.** If `k_{s+1} ≤ k_s / 2 + A` for `s ≥ s₀`
with `A ≥ 0`, then `k_{s₀ + j} ≤ 2 A + k_{s₀} / 2^j`. -/
theorem exitTime_le_of_recursion {k : ℕ → ℝ} {A : ℝ} {s₀ : ℕ} (hA : 0 ≤ A)
    (h : ∀ s, s₀ ≤ s → k (s + 1) ≤ k s / 2 + A) :
    ∀ j : ℕ, k (s₀ + j) ≤ 2 * A + k s₀ / 2 ^ j := by
  intro j
  induction j with
  | zero => simp; linarith
  | succ j ih =>
    have h1 := h (s₀ + j) (Nat.le_add_right _ _)
    have e : s₀ + (j + 1) = s₀ + j + 1 := by ring
    rw [e]
    calc k (s₀ + j + 1) ≤ k (s₀ + j) / 2 + A := h1
      _ ≤ (2 * A + k s₀ / 2 ^ j) / 2 + A := by linarith
      _ = 2 * A + k s₀ / 2 ^ (j + 1) := by
        rw [pow_succ]
        field_simp
        ring

/-- **The same, with the relative periods.** For a tower `T` of relative periods at least `2`, the
recursion `k_{s+1} ≤ k_s / q_{s+1} + A` with `k_s ≥ 0` gives the previous one. -/
theorem exitTime_rec_of_rel {k : ℕ → ℝ} {q : ℕ → ℕ} {A : ℝ} {s₀ : ℕ} (hq : ∀ s, 2 ≤ q s)
    (hk : ∀ s, 0 ≤ k s) (h : ∀ s, s₀ ≤ s → k (s + 1) ≤ k s / q s + A) :
    ∀ s, s₀ ≤ s → k (s + 1) ≤ k s / 2 + A := by
  intro s hs
  have h2 : (2 : ℝ) ≤ q s := by exact_mod_cast hq s
  have h3 : k s / q s ≤ k s / 2 :=
    div_le_div_of_nonneg_left (hk s) (by norm_num) h2
  linarith [h s hs]

/-- **The exit times of a stretch add up to a linear function of its length.** -/
theorem sum_exitTime_le {k : ℕ → ℝ} {A : ℝ} {s₀ : ℕ} (hA : 0 ≤ A) (hk : 0 ≤ k s₀)
    (h : ∀ s, s₀ ≤ s → k (s + 1) ≤ k s / 2 + A) (n : ℕ) :
    ∑ j ∈ range n, k (s₀ + j) ≤ 2 * A * n + 2 * k s₀ := by
  have hb := exitTime_le_of_recursion hA h
  calc ∑ j ∈ range n, k (s₀ + j) ≤ ∑ j ∈ range n, (2 * A + k s₀ * (1 / 2) ^ j) := by
        apply Finset.sum_le_sum
        intro j _
        have := hb j
        have e : k s₀ / 2 ^ j = k s₀ * (1 / 2) ^ j := by
          rw [one_div, inv_pow]
          ring
        linarith
    _ = 2 * A * n + k s₀ * ∑ j ∈ range n, (1 / 2 : ℝ) ^ j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        ring
    _ ≤ 2 * A * n + k s₀ * 2 := by
        have := sum_geometric_two_le n
        nlinarith
    _ = 2 * A * n + 2 * k s₀ := by ring

end

end MLC.Research.WV1
