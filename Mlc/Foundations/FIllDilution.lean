import Mlc.Research.Wave.WG1Dilution

/-!
# Dilution and the linear dichotomy (register entry R212, node `G.3.1.4.4.6.3`)

The one-step dilution `Dilutes a b P₀` of `WG1Dilution.lean` says
`W_{m+1} ≤ a · W_m / rel_m + b` at the levels `m` of relative period `rel_m > P₀`.
The register entry R212 claims that the linear dichotomy `LinearDichotomy` (Lemma D) does not follow
from it, and that iterating the dilution at all levels gives
`W_{k+n} ≤ aⁿ W_k / period(k,n) + b / (1 − a/2)` for `a < 2`.

This module proves:

* **`width_le_of_dilutes_all`**: the iterated bound
  `W_{k+n} ≤ aⁿ W_k / period(k,n) + b / (1 − a/2)` when the dilution holds at all levels
  (`P₀ < rel m` for every `m`), `0 ≤ a < 2`, `0 ≤ b`.
* **`amplifies_of_dilutes_all`**: the amplification `Amplifies (a⁻ⁿ) (p ↦ a⁻ⁿ B p) k n` of the
  entry, with `B = b / (1 − a/2)`.
* **`aPrioriBounds_of_dilutes_all`** and **`linearDichotomy_of_dilutes_all`**: the dilution at all
  levels with `a < 2` already gives a priori bounds `W_k ≤ W_0 + B`, hence the linear dichotomy
  with the *uniform* constant `c = 1`. So the sentence of the entry "a uniform `c` needs `a ≤ 1`"
  is wrong for the definitions of the repository: the additive error `A p` of `Amplifies` absorbs
  bounded widths.
* **`exists_dilutes_not_linearDichotomy`** (the refutation of "D follows from the one-step
  dilution"): the tower of relative period `2` and widths `k + 1` satisfies `Dilutes a b 2` for
  every `a, b` (vacuously: no level has relative period above `2`) and violates the linear
  dichotomy. The dilution says nothing at the levels of small relative period, and there the
  dichotomy can fail.
-/

namespace MLC.Foundations.Ill

open Finset MLC.Research MLC.Research.WG1

noncomputable section

/-- The period over `n + 1` steps is the period over `n` steps times the next relative period. -/
lemma period_succ (T : WidthTower) (k n : ℕ) :
    T.period k (n + 1) = T.period k n * T.rel (k + n) := by
  unfold WidthTower.period
  rw [prod_range_succ]

lemma period_pos (T : WidthTower) (k n : ℕ) : (0 : ℝ) < T.period k n := by
  have h := T.two_pow_le_period k n
  have : 0 < T.period k n := lt_of_lt_of_le (by positivity) h
  exact_mod_cast this

/-- **The iterated dilution.** If `W_{m+1} ≤ a W_m / rel_m + b` at every level, with `0 ≤ a < 2`
and `0 ≤ b`, then `W_{k+n} ≤ aⁿ W_k / period(k,n) + b / (1 − a/2)`. -/
theorem width_le_of_dilutes_all (T : WidthTower) {a b : ℝ} {P₀ : ℕ} (ha : 0 ≤ a) (ha2 : a < 2)
    (hb : 0 ≤ b) (h : Dilutes T a b P₀) (hall : ∀ m, P₀ < T.rel m) (k n : ℕ) :
    T.width (k + n) ≤ a ^ n * T.width k / T.period k n + b / (1 - a / 2) := by
  have hden : 0 < 1 - a / 2 := by linarith
  set B := b / (1 - a / 2) with hB
  have hB0 : 0 ≤ B := div_nonneg hb hden.le
  have hBfix : a * B / 2 + b = B := by
    have : B * (1 - a / 2) = b := div_mul_cancel₀ _ hden.ne'
    linarith
  induction n with
  | zero =>
    simp [WidthTower.period]
    exact hB0
  | succ n ih =>
    have hstep := h (k + n) (hall (k + n))
    have hrel : (2 : ℝ) ≤ T.rel (k + n) := by exact_mod_cast T.two_le (k + n)
    have hrelpos : (0 : ℝ) < T.rel (k + n) := by linarith
    have hp := period_pos T k n
    have hW := T.width_pos k
    rw [period_succ, Nat.cast_mul, ← add_assoc]
    calc T.width (k + n + 1) ≤ a * (T.width (k + n) / T.rel (k + n)) + b := hstep
      _ ≤ a * ((a ^ n * T.width k / T.period k n + B) / T.rel (k + n)) + b := by
          gcongr
      _ = a ^ (n + 1) * T.width k / (T.period k n * T.rel (k + n)) + a * B / T.rel (k + n) + b := by
          field_simp; ring
      _ ≤ a ^ (n + 1) * T.width k / (T.period k n * T.rel (k + n)) + a * B / 2 + b := by
          gcongr
      _ = a ^ (n + 1) * T.width k / (T.period k n * T.rel (k + n)) + B := by
          rw [add_assoc, hBfix]

/-- **The amplification of the entry**, with the constant `c = a⁻ⁿ` that depends on `n`. -/
theorem amplifies_of_dilutes_all (T : WidthTower) {a b : ℝ} {P₀ : ℕ} (ha : 0 < a) (ha2 : a < 2)
    (hb : 0 ≤ b) (h : Dilutes T a b P₀) (hall : ∀ m, P₀ < T.rel m) (k n : ℕ) :
    T.Amplifies (a ^ n)⁻¹ (fun p => (a ^ n)⁻¹ * (b / (1 - a / 2)) * p) k n := by
  have hbd := width_le_of_dilutes_all T ha.le ha2 hb h hall k n
  have hp := period_pos T k n
  have han : 0 < a ^ n := pow_pos ha n
  unfold WidthTower.Amplifies
  simp only
  have : (T.period k n : ℝ) * T.width (k + n) ≤ a ^ n * T.width k +
      (T.period k n : ℝ) * (b / (1 - a / 2)) := by
    have := mul_le_mul_of_nonneg_left hbd hp.le
    rw [mul_add, mul_div_cancel₀ _ hp.ne'] at this
    exact this
  have h2 : (a ^ n)⁻¹ * ((T.period k n : ℝ) * T.width (k + n)) ≤
      T.width k + (a ^ n)⁻¹ * ((T.period k n : ℝ) * (b / (1 - a / 2))) := by
    have h3 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 han.le)
    have e : (a ^ n)⁻¹ * (a ^ n * T.width k) = T.width k := by field_simp
    rw [mul_add, e] at h3
    exact h3
  nlinarith

/-- **Dilution at all levels gives a priori bounds**: `W_k ≤ W_0 + b / (1 − a/2)`. -/
theorem aPrioriBounds_of_dilutes_all (T : WidthTower) {a b : ℝ} {P₀ : ℕ} (ha : 0 ≤ a)
    (ha2 : a < 2) (hb : 0 ≤ b) (h : Dilutes T a b P₀) (hall : ∀ m, P₀ < T.rel m) (k : ℕ) :
    T.width k ≤ T.width 0 + b / (1 - a / 2) := by
  have hbd := width_le_of_dilutes_all T ha ha2 hb h hall 0 k
  rw [zero_add] at hbd
  have hp := period_pos T 0 k
  have h2 : (2 : ℝ) ^ k ≤ T.period 0 k := by exact_mod_cast T.two_pow_le_period 0 k
  have hW := T.width_pos 0
  have hak : a ^ k ≤ 2 ^ k := pow_le_pow_left₀ ha ha2.le k
  have : a ^ k * T.width 0 / T.period 0 k ≤ T.width 0 := by
    rw [div_le_iff₀ hp]
    nlinarith [pow_nonneg ha k]
  linarith

/-- **Dilution at all levels gives the linear dichotomy with the uniform constant `c = 1`**, for
every `a < 2`: the widths are bounded, and the error `A p` with `A = W_0 + b/(1 − a/2)` absorbs
them. -/
theorem linearDichotomy_of_dilutes_all (T : WidthTower) {a b : ℝ} {P₀ : ℕ} (ha : 0 ≤ a)
    (ha2 : a < 2) (hb : 0 ≤ b) (h : Dilutes T a b P₀) (hall : ∀ m, P₀ < T.rel m) :
    T.LinearDichotomy := by
  intro C _
  have hden : 0 < 1 - a / 2 := by linarith
  refine ⟨1, one_pos, T.width 0 + b / (1 - a / 2),
    add_nonneg (T.width_pos 0).le (div_nonneg hb hden.le), fun k n => Or.inl ?_⟩
  unfold WidthTower.Amplifies
  have hbd := aPrioriBounds_of_dilutes_all T ha ha2 hb h hall (k + n)
  have hp := period_pos T k n
  have hW := T.width_pos k
  simp only [one_mul]
  nlinarith

/-- The tower of relative period `2` and widths `k + 1`. -/
def linearTower : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.primitive
  width := fun k => (k : ℝ) + 1
  width_pos := fun k => by positivity

lemma linearTower_period (k n : ℕ) : linearTower.period k n = 2 ^ n := by
  simp [WidthTower.period, linearTower]

/-- **The linear dichotomy does not follow from the one-step dilution.** The tower of relative
period `2` and widths `k + 1` satisfies `Dilutes a b 2` for all `a`, `b`, and the linear dichotomy
fails for it: with the jump factor `C = 3` neither the amplification nor the jump holds at the
levels `0`, `n` for `n` large. -/
theorem exists_dilutes_not_linearDichotomy :
    ∃ T : WidthTower, (∀ a b : ℝ, Dilutes T a b 2) ∧ ¬ T.LinearDichotomy := by
  refine ⟨linearTower, fun a b m hm => absurd hm (by simp [linearTower]), fun hD => ?_⟩
  obtain ⟨c, hc, A, hA, h⟩ := hD 3 (by norm_num)
  set n : ℕ := ⌈(A + 1) / c⌉₊ + 1 with hn
  have hn1 : (A + 1) / c ≤ (n : ℝ) - 1 := by
    rw [hn]; push_cast
    linarith [Nat.le_ceil ((A + 1) / c)]
  have hcn : A + 1 ≤ c * ((n : ℝ) + 1) := by
    rw [div_le_iff₀ hc] at hn1
    nlinarith
  have h2n : (2 : ℝ) ≤ 2 ^ n := by
    have : 1 ≤ n := by omega
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) this
  rcases h 0 n with hamp | hjump
  · unfold WidthTower.Amplifies at hamp
    rw [linearTower_period] at hamp
    simp only [linearTower, zero_add, Nat.cast_pow, Nat.cast_ofNat, CharP.cast_eq_zero] at hamp
    nlinarith
  · unfold WidthTower.Jumps at hjump
    simp only [linearTower, Nat.cast_add, Nat.cast_one] at hjump
    have : (0 : ℝ) ≤ n := by positivity
    nlinarith

end

end MLC.Foundations.Ill
