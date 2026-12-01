import Mathlib

/-!
# Welding and snake iterations: the arithmetic of the scale inductions

Two inductions over scales in Dudko–Lyubich (arXiv:2210.09280) are pure arithmetic once their
geometric steps are granted.

* **The Welding Lemma** (§7, proof of Lemma 7.1, Claim `cl5:I_n`): intervals `I_1, ..., I_k` of
  lengths `ν L / 3^t` (`ν = |I| / L`, `L` the unit length of the level) with families of widths
  `W_t ≥ 0.49 · 1.9^t K`. The induction stops at the scale `|I_k| ≍ L`, that is after
  `k = log_3 ν + O(1)` steps, and the width has grown by `1.9^k`, a power of `ν` with exponent
  `log_3 1.9 > 1/2`. `exists_scale_count` counts the steps, `welding_polynomial_gain` turns the
  per-step growth into the polynomial gain `√ν`.
* **The Snake Corollary** (§6, `cor:SnakeLmm`): widths `W_n ≥ (3/2)^n K` while the alternative
  `W⁺ ≥ K / 3` has not occurred; the process stops because the width in a (non-uniformly)
  quasiconformal disk is bounded. `snake_iteration_stops` is this stopping argument with the bound `B`
  a parameter; the conclusion `r^n K ≤ B` is the bound on the number of steps, and the conclusion of
  the geometric statement (`W⁺ ≥ K / 3`) does not involve `B`.

Not proved here: that the dynamical families satisfy the hypotheses (the growth step of both
inductions), and the origin of the factors `1.9` and `3/2`.
-/

namespace MLC.Research.WG1

noncomputable section

/-- **Geometric growth along a finite chain.** If each of the first `n` steps multiplies the width by
at least `r ≥ 0`, then `w n ≥ r^n w 0`. -/
theorem growth_lower {r : ℝ} (hr : 0 ≤ r) (w : ℕ → ℝ) {n : ℕ}
    (h : ∀ i < n, r * w i ≤ w (i + 1)) : r ^ n * w 0 ≤ w n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ih' := ih (fun i hi => h i (by omega))
    calc r ^ (n + 1) * w 0 = r * (r ^ n * w 0) := by ring
      _ ≤ r * w n := mul_le_mul_of_nonneg_left ih' hr
      _ ≤ w (n + 1) := h n (by omega)

/-- **The iteration with an exit stops.** Let `stop n` mean that the alternative of the iteration
occurs at the step `n` (in the Snake Corollary: `W⁺ ≥ K / 3`). While it has not occurred the width
grows by the factor `r > 1`, and the widths of the steps that exist are bounded by `B` (a qualitative
bound: the quasidisk constant of the pseudo-Siegel disk). Then the alternative occurs at some step
`n` with `r ^ n K ≤ B`. -/
theorem snake_iteration_stops {stop : ℕ → Prop} {w : ℕ → ℝ} {r K B : ℝ} (hr : 1 < r) (hK : 0 < K)
    (h0 : K ≤ w 0)
    (hstep : ∀ n, (∀ k < n, ¬ stop k) → ¬ stop n → r * w n ≤ w (n + 1))
    (hbdd : ∀ n, (∀ k < n, ¬ stop k) → w n ≤ B) :
    ∃ n, stop n ∧ r ^ n * K ≤ B := by
  classical
  have key : ∀ n, (∀ k < n, ¬ stop k) → r ^ n * K ≤ w n := by
    intro n
    induction n with
    | zero => intro _; simpa using h0
    | succ n ih =>
      intro hn
      have hn' : ∀ k < n, ¬ stop k := fun k hk => hn k (by omega)
      have hsn : ¬ stop n := hn n (by omega)
      calc r ^ (n + 1) * K = r * (r ^ n * K) := by ring
        _ ≤ r * w n := mul_le_mul_of_nonneg_left (ih hn') (by linarith)
        _ ≤ w (n + 1) := hstep n hn' hsn
  by_cases hex : ∃ n, stop n
  · have hn0 : stop (Nat.find hex) := Nat.find_spec hex
    have hlt : ∀ k < Nat.find hex, ¬ stop k := fun k hk => Nat.find_min hex hk
    exact ⟨Nat.find hex, hn0, (key _ hlt).trans (hbdd _ hlt)⟩
  · push_neg at hex
    exfalso
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / K) hr
    have h1 := key j (fun k _ => hex k)
    have h2 := hbdd j (fun k _ => hex k)
    rw [div_lt_iff₀ hK] at hj
    linarith

/-- **`√(3^k) ≤ 1.9^k`**: a factor `1.9` per scale `3` beats the square root of the scale ratio. -/
theorem sqrt_three_pow_le (k : ℕ) : Real.sqrt ((3 : ℝ) ^ k) ≤ (19 / 10 : ℝ) ^ k := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

/-- **The Welding induction gains a power of `ν`.** Let `ν = 3^k` be the ratio of the scale of `I` to
the unit length, `k ≥ 1`. If the width of the initial family is at least `K ≥ 0` and each of the `k - 1`
steps multiplies it by at least `1.9`, then the width after the last step is at least `√ν K / 1.9`.
In the source the conclusion is only used in the form `log W⁺ ≳ log ν`. -/
theorem welding_polynomial_gain {K ν : ℝ} {k : ℕ} (hk : 1 ≤ k) (hν : ν = 3 ^ k) (hK : 0 ≤ K)
    (w : ℕ → ℝ) (h0 : K ≤ w 0) (hstep : ∀ i < k - 1, (19 / 10 : ℝ) * w i ≤ w (i + 1)) :
    Real.sqrt ν * K / (19 / 10) ≤ w (k - 1) := by
  have h1 : (19 / 10 : ℝ) ^ (k - 1) * K ≤ w (k - 1) :=
    (mul_le_mul_of_nonneg_left h0 (by positivity)).trans (growth_lower (by norm_num) w hstep)
  have h2 : Real.sqrt ν ≤ (19 / 10 : ℝ) * (19 / 10 : ℝ) ^ (k - 1) := by
    have : (19 / 10 : ℝ) * (19 / 10 : ℝ) ^ (k - 1) = (19 / 10 : ℝ) ^ k := by
      rw [← pow_succ']
      congr 1
      omega
    rw [this, hν]
    exact sqrt_three_pow_le k
  have h3 : Real.sqrt ν * K / (19 / 10) ≤ (19 / 10 : ℝ) ^ (k - 1) * K := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right h2 hK]
  exact h3.trans h1

/-- **The number of scales of the Welding induction.** If `ν > 20` there is `k ≥ 1` with
`ν / 3^k ≤ 20` and `ν / 3^(k-1) > 20`: the intervals of lengths `ν L / 3^t` reach the scale `20 L`
after `k = log_3 ν + O(1)` steps, and `k ≥ 1`. -/
theorem exists_scale_count {ν : ℝ} (hν : 20 < ν) :
    ∃ k : ℕ, 1 ≤ k ∧ ν / 3 ^ k ≤ 20 ∧ 20 < ν / 3 ^ (k - 1) := by
  classical
  have hex : ∃ k : ℕ, ν / 3 ^ k ≤ 20 := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (ν / 20) (by norm_num : (1 : ℝ) < 3)
    refine ⟨k, ?_⟩
    rw [div_lt_iff₀ (by norm_num)] at hk
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hk0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h] at this
    simp at this
    linarith
  refine ⟨Nat.find hex, Nat.one_le_iff_ne_zero.2 hk0, Nat.find_spec hex, ?_⟩
  have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
  exact not_le.1 this

end

end MLC.Research.WG1
