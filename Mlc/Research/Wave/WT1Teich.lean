import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# The arithmetic of the Main Lemma (cluster T: node T.2.1.2, Teichmüller distance of the puzzle)

Lyubich (Acta 178, §11.7) bounds the Teichmüller distance `T_m` between the configurations of puzzle
pieces of two combinatorially equivalent maps *uniformly in the level `m`*. The proof is an
induction: one step along a non-central return costs `T_{n+1} ≤ T_n + C e^{-c μ_n}` (Lemma 11.8, in
the range `μ_n ≥ β`, `T_n ≤ ℓ`), the principal moduli grow linearly along the non-central levels
(Theorem III, `μ_{i(k)+1} ≥ B k`), so the errors form a convergent geometric series and
`T_m ≤ log K_* + C(μ_1)`. This module proves the arithmetic of that induction, including the
bootstrapping that the one-step estimate is available only while `T_n ≤ ℓ`.

* **`bootstrap_bound`**: if the one-step estimate holds whenever `T n ≤ ℓ`, and the total error stays
  below `ℓ - T 0`, then `T n ≤ T 0 + ∑_{k<n} e k` for every `n`.
* **`sum_exp_linear_le`**: for `μ k ≥ B k` the errors `C e^{-c μ k}` sum to at most
  `C / (1 - e^{-c B})`.
* **`teichmuller_diameter_bounded`**: the two together, the uniform bound
  `T n ≤ T 0 + C / (1 - e^{-c B})` for all `n` (when `T 0 + C / (1 - e^{-c B}) ≤ ℓ`).

The geometric content (the one-step estimate and the linear growth of the moduli) is not proved: it
is Lemma 11.8 and Theorem III of Lyubich's paper.
-/

namespace MLC.Research.WT1

open Finset Real

/-- **Bootstrapping of the one-step estimate.** -/
theorem bootstrap_bound {T e : ℕ → ℝ} {ℓ : ℝ}
    (hstep : ∀ n, T n ≤ ℓ → T (n + 1) ≤ T n + e n)
    (hsum : ∀ n, T 0 + ∑ k ∈ range n, e k ≤ ℓ) :
    ∀ n, T n ≤ T 0 + ∑ k ∈ range n, e k := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : T n ≤ ℓ := ih.trans (hsum n)
    calc T (n + 1) ≤ T n + e n := hstep n h1
      _ ≤ T 0 + ∑ k ∈ range n, e k + e n := by linarith
      _ = T 0 + ∑ k ∈ range (n + 1), e k := by rw [sum_range_succ]; ring

/-- **Linear growth of the moduli makes the errors summable.** -/
theorem sum_exp_linear_le {μ : ℕ → ℝ} {B c C : ℝ} (hB : 0 < B) (hc : 0 < c) (hC : 0 ≤ C)
    (hμ : ∀ k, B * k ≤ μ k) (n : ℕ) :
    ∑ k ∈ range n, C * exp (-c * μ k) ≤ C / (1 - exp (-c * B)) := by
  set q := exp (-c * B) with hq
  have hq0 : 0 ≤ q := (exp_pos _).le
  have hq1 : q < 1 := by
    rw [hq, Real.exp_lt_one_iff]
    nlinarith
  have hterm : ∀ k, C * exp (-c * μ k) ≤ C * q ^ k := fun k => by
    have : exp (-c * μ k) ≤ q ^ k := by
      rw [hq, ← exp_nat_mul]
      refine exp_le_exp.2 ?_
      nlinarith [hμ k]
    exact mul_le_mul_of_nonneg_left this hC
  calc ∑ k ∈ range n, C * exp (-c * μ k) ≤ ∑ k ∈ range n, C * q ^ k := sum_le_sum fun k _ => hterm k
    _ = C * ∑ k ∈ range n, q ^ k := by rw [mul_sum]
    _ ≤ C * (1 - q)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        rw [← tsum_geometric_of_lt_one hq0 hq1]
        exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum (range n)
          fun k _ => pow_nonneg hq0 k
    _ = C / (1 - q) := by rw [div_eq_mul_inv]

/-- **The Teichmüller distance stays bounded along the levels.** If the one-step estimate
`T (n+1) ≤ T n + C e^{-c μ n}` holds while `T n ≤ ℓ`, the moduli grow at least linearly
(`μ k ≥ B k`) and `T 0 + C / (1 - e^{-c B}) ≤ ℓ`, then `T n ≤ T 0 + C / (1 - e^{-c B})` for all `n`. -/
theorem teichmuller_diameter_bounded {T μ : ℕ → ℝ} {B c C ℓ : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hC : 0 ≤ C) (hμ : ∀ k, B * k ≤ μ k)
    (hstep : ∀ n, T n ≤ ℓ → T (n + 1) ≤ T n + C * exp (-c * μ n))
    (hstart : T 0 + C / (1 - exp (-c * B)) ≤ ℓ) :
    ∀ n, T n ≤ T 0 + C / (1 - exp (-c * B)) := by
  intro n
  have hsum : ∀ n, T 0 + ∑ k ∈ range n, C * exp (-c * μ k) ≤ ℓ := fun n =>
    (add_le_add_right (sum_exp_linear_le hB hc hC hμ n) _).trans hstart
  exact (bootstrap_bound hstep hsum n).trans
    (add_le_add_right (sum_exp_linear_le hB hc hC hμ n) _)

end MLC.Research.WT1
