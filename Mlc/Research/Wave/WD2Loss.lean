import Mlc.Research.Wave.WD2Harmonic
/-!
# The price of the Wave Lemma loss in the choice of `δ`

The estimate (4.6) gives a jump by `C_δ = (1 − δ)/δ`, and the Wave Lemma and the push-forwards
that convert the estimate to the deeper level lose factors `2^{-n}/3` (`waveLoss`). This module
makes explicit what a loss does to the almost-periodicity parameter `δ`.

* **`le_cDelta_mul_waveLoss_iff`**: after one loss `2^{-n}/3` the jump factor `C_δ 2^{-n}/3` is at
  least `C` exactly when `δ ≤ 1/(1 + 3 · 2^n · C)` (`deltaOfLoss`). So a loss with exponent `n`
  forces `δ` to be exponentially small in `n`, and `exists_deltaOfLoss_lt` records that it tends to
  `0`. If the exponent grows with the relative period (`n ≤ M³` with `M` of the order of `p` in the
  Wave Lemma), the parameter `δ` that gives a fixed jump factor depends on `p`: this is the
  arithmetic reason why the constant `C_δ` of the bounded case is not uniform in `p`.
* **`waveLoss_mul`**: losses compose multiplicatively, `waveLoss a · waveLoss b = waveLoss (a+b)/3`.
* **`log_le_of_pow_le`**: `2^t ≤ m + 1` gives `t ≤ log₂(m + 1)`, the count behind the `O(ln m)` of
  the buffer lemma (`t` classes of fundamental intervals of size `2^t − 1 ≤ m`).

These are statements about real numbers and natural numbers; the dependence of the actual
constants of the sources on `p` is read from the proofs, not proved here.
-/

namespace MLC.Research.WD2

noncomputable section

/-- The largest almost-periodicity parameter that gives the jump factor `C` after the loss
`2^{-n}/3`. -/
def deltaOfLoss (C : ℝ) (n : ℕ) : ℝ := 1 / (1 + 3 * 2 ^ n * C)

lemma deltaOfLoss_pos {C : ℝ} (hC : 0 < C) (n : ℕ) : 0 < deltaOfLoss C n := by
  unfold deltaOfLoss
  positivity

lemma deltaOfLoss_lt_one {C : ℝ} (hC : 0 < C) (n : ℕ) : deltaOfLoss C n < 1 := by
  unfold deltaOfLoss
  rw [div_lt_one (by positivity)]
  have : (0 : ℝ) < 3 * 2 ^ n * C := by positivity
  linarith

/-- **A loss `2^{-n}/3` forces `δ ≤ 1/(1 + 3 · 2^n C)`.** The jump factor `C_δ · 2^{-n}/3` is at
least `C` exactly for such `δ`. -/
theorem le_cDelta_mul_waveLoss_iff {C δ : ℝ} (hC : 0 < C) (hδ0 : 0 < δ) (n : ℕ) :
    C ≤ cDelta δ * waveLoss n ↔ δ ≤ deltaOfLoss C n := by
  unfold cDelta waveLoss deltaOfLoss
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : (0 : ℝ) < 1 + 3 * 2 ^ n * C := by positivity
  rw [le_div_iff₀ h1, div_mul_div_comm, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

/-- The parameter `δ` needed for a fixed jump factor tends to `0` with the exponent of the loss. -/
theorem exists_deltaOfLoss_lt {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ n : ℕ, deltaOfLoss C n < ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (3 * C * ε)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  unfold deltaOfLoss
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hn
  nlinarith

/-- **Losses compose multiplicatively.** -/
theorem waveLoss_mul (a b : ℕ) : waveLoss a * waveLoss b = waveLoss (a + b) / 3 := by
  unfold waveLoss
  rw [pow_add]
  field_simp

/-- The count behind the `O(ln m)` of the buffer lemma: `2^t ≤ m + 1` gives `t ≤ log₂ (m + 1)`. -/
theorem log_le_of_pow_le {t m : ℕ} (h : 2 ^ t ≤ m + 1) : t ≤ Nat.log 2 (m + 1) :=
  Nat.le_log_of_pow_le (by norm_num) h

/-- **The circularity between the loss and the amplification threshold.** Suppose the
amplification needs `p ≥ p₀(δ)` with `p₀(δ) ≤ δ^{-κ}`, and `δ = deltaOfLoss C e` is the parameter
forced by a loss `2^{-e}/3`. Then `p ≥ p₀(δ)` forces `(1 + 3 · 2^e · C)^κ ≤ p`, hence
`2^{eκ} ≤ p` and `e κ ≤ log₂ p`: the exponent of the loss may grow at most logarithmically in `p`. -/
theorem two_pow_le_of_circularity {C : ℝ} (hC : 1 / 3 ≤ C) {e κ : ℕ} {p : ℝ}
    (h : (1 + 3 * 2 ^ e * C) ^ κ ≤ p) : (2 : ℝ) ^ (e * κ) ≤ p := by
  have h1 : (2 : ℝ) ^ e ≤ 1 + 3 * 2 ^ e * C := by
    have h2 : (0 : ℝ) < 2 ^ e := by positivity
    have h3 := mul_le_mul_of_nonneg_left hC h2.le
    nlinarith
  calc (2 : ℝ) ^ (e * κ) = ((2 : ℝ) ^ e) ^ κ := pow_mul _ _ _
    _ ≤ (1 + 3 * 2 ^ e * C) ^ κ := pow_le_pow_left₀ (by positivity) h1 κ
    _ ≤ p := h

/-- The natural-number form: `2^{e κ} ≤ p` gives `e κ ≤ log₂ p`. -/
theorem exponent_le_log_of_circularity {e κ p : ℕ} (h : 2 ^ (e * κ) ≤ p) :
    e * κ ≤ Nat.log 2 p :=
  Nat.le_log_of_pow_le (by norm_num) h

/-- **The exponent `M³` of the Wave Lemma violates the logarithmic bound.** If `M ≥ p ≥ 2` (the
number of sides is at least the relative period) and `κ ≥ 1`, then `M³ κ ≤ log₂ p` is false: the
loss exponent of the Wave Lemma grows like a power of `p`, not like `log p`. -/
theorem cube_mul_not_le_log {M p κ : ℕ} (hp : 2 ≤ p) (hpM : p ≤ M) (hκ : 1 ≤ κ) :
    ¬ (M ^ 3 * κ ≤ Nat.log 2 p) := by
  intro h
  have h1 : Nat.log 2 p ≤ p := Nat.log_le_self 2 p
  have h2 : M ^ 1 < M ^ 3 := Nat.pow_lt_pow_right (by omega) (by norm_num)
  have h3 : M ^ 3 ≤ M ^ 3 * κ := Nat.le_mul_of_pos_right _ (by omega)
  rw [pow_one] at h2
  omega

/-- **Summation over the intervals of one period.** If the local width of each of `M` intervals is
at most `l_j / H + c` and the lengths add up to `L`, the total width is at most `L / H + M c`
(the strip model of a marked annulus: the sum of the local widths is the width of the annulus up to
an error linear in the number of intervals). -/
theorem sum_local_width_le {M : ℕ} {w l : ℕ → ℝ} {H c L : ℝ}
    (h : ∀ j ∈ Finset.range M, w j ≤ l j / H + c) (hL : ∑ j ∈ Finset.range M, l j = L) :
    ∑ j ∈ Finset.range M, w j ≤ L / H + M * c := by
  calc ∑ j ∈ Finset.range M, w j ≤ ∑ j ∈ Finset.range M, (l j / H + c) := Finset.sum_le_sum h
    _ = (∑ j ∈ Finset.range M, l j) / H + M * c := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
    _ = L / H + M * c := by rw [hL]

/-- **The petals together.** If each of the `p` petals has width at most `C₁ (W / p + A₁)`, the
petals together have width at most `C₁ W + C₁ A₁ p`: an error linear in `p`. -/
theorem sum_petals_le {p : ℕ} (hp : 0 < p) {w : ℕ → ℝ} {C₁ A₁ W : ℝ}
    (h : ∀ j ∈ Finset.range p, w j ≤ C₁ * (W / p + A₁)) :
    ∑ j ∈ Finset.range p, w j ≤ C₁ * W + C₁ * A₁ * p := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  calc ∑ j ∈ Finset.range p, w j ≤ ∑ j ∈ Finset.range p, C₁ * (W / p + A₁) :=
        Finset.sum_le_sum h
    _ = p * (C₁ * (W / p + A₁)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = C₁ * W + C₁ * A₁ * p := by field_simp

end

end MLC.Research.WD2
