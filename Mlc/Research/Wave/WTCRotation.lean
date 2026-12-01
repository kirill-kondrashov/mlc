import Mathlib

/-!
# Rotation number away from `0` against relative period at most `P₀`

The survey (§4.4, Figure 14) says that a level whose rotation number is away from `0` needs no
regularization, `Ẑ^0 = Ẑ^{-1}`, while near `0` the disc `Ẑ^{-1}` is `Ẑ^0` with a parabolic fjord.
The two conditions "rotation number `p/q` away from `0`" and "relative period `q ≤ P₀`" are not the
same, and the node `TC.2.2.2` is about which direction holds. This module proves the arithmetic.

* `inv_le_rotation_of_period_le`: relative period `q ≤ P₀` gives rotation number `p/q ≥ 1/P₀`, so a
  level of bounded period is unregularized once the regularization threshold is at most `1/P₀`.
* `period_gt_of_rotation_lt`: equivalently, a rotation number below `1/P₀` forces a relative period
  above `P₀`: the regularized levels are among the levels of large relative period, where the cap on
  the jumps (and not the contraction) is used.
* `exists_rotation_lt_half_large_period`: the converse fails: for every `P₀` there is a rotation
  number `p/q` in lowest terms with `1/3 ≤ p/q < 1/2` (away from `0`) and `q > P₀`.
-/

namespace MLC.Research.WTC

/-- A level of relative period `q ≤ P₀` has rotation number `p/q ≥ 1/P₀`. -/
theorem inv_le_rotation_of_period_le {p q P₀ : ℕ} (hp : 1 ≤ p) (hq : 0 < q) (hqP : q ≤ P₀) :
    (1 : ℝ) / P₀ ≤ (p : ℝ) / q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hP : (0 : ℝ) < P₀ := by exact_mod_cast lt_of_lt_of_le hq hqP
  rw [div_le_div_iff₀ hP hq']
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h2 : (q : ℝ) ≤ P₀ := by exact_mod_cast hqP
  nlinarith

/-- A rotation number below `1/P₀` forces a relative period above `P₀`. -/
theorem period_gt_of_rotation_lt {p q P₀ : ℕ} (hp : 1 ≤ p) (hq : 0 < q)
    (h : (p : ℝ) / q < 1 / P₀) : P₀ < q := by
  by_contra hle
  push_neg at hle
  exact absurd (inv_le_rotation_of_period_le hp hq hle) (not_le.mpr h)

/-- Rotation numbers away from `0` occur at arbitrarily large relative periods: `p/q` with
`q = 2p + 1` is in lowest terms and lies in `[1/3, 1/2)`. -/
theorem exists_rotation_lt_half_large_period (P₀ : ℕ) :
    ∃ p q : ℕ, Nat.Coprime p q ∧ P₀ < q ∧ (1 : ℝ) / 3 ≤ (p : ℝ) / q ∧ (p : ℝ) / q < 1 / 2 := by
  refine ⟨P₀ + 1, 2 * (P₀ + 1) + 1, ?_, by omega, ?_, ?_⟩
  · simp
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    push_cast
    nlinarith
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    nlinarith

end MLC.Research.WTC
