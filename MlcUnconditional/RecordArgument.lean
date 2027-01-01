import Mathlib

/-!
# The record argument

The last step of the a priori bounds of Dudko and Lyubich (*MLC at Feigenbaum points*, arXiv:2309.02107, Theorem 7.1), as a statement on sequences. `w n` is the width at the level `n` of the renormalization.

* **`bounded_of_records`**: let `w n ≤ A Δ^n`, and let every large value `w n > K`, `n ≥ N`, force a value at least twice as large at the level `n - N`, or one at least `C` times as large at the level `n - 1` or `n + 1`, with `C > Δ`. Then `w` is bounded by `K` and its first `N` values.
* **`eventually_le_of_records`**: then `w n ≤ K + ε` from some level on. So the bound does not depend on the sequence ("beau").

The case of two alternatives was in this repository before (`Mlc/Research/RecordArgument.lean`, `aPrioriBounds_of_expGrowth`; `Mlc/Research/Wave/WG1PullOff.lean`, `aPrioriBounds_of_pullOff_expGrowth`). New here are the alternative at the level `n - 1` and the bound that does not depend on the sequence.

The three alternatives are Theorem 4.1, case (P), and Theorem 6.1 of the paper; the growth is its Proposition 2.7. They are not proved here. In the proof a maximum of `w n / λ^n`, `Δ < λ < C`, has the place of the choice of record levels. Only Mathlib is used.
-/

open Filter Topology

namespace MLC.Records

variable {w : ℕ → ℝ} {A Δ C K : ℝ} {N : ℕ}

/-- **Bounded widths.** -/
theorem bounded_of_records (hN : 1 ≤ N) (hΔ : 1 ≤ Δ) (hC : Δ < C) (hK : 0 ≤ K) (hgrow : ∀ n, w n ≤ A * Δ ^ n)
    (h : ∀ n, N ≤ n → K < w n → 2 * w n ≤ w (n - N) ∨ C * w n ≤ w (n - 1) ∨ C * w n ≤ w (n + 1)) {B : ℝ} (hKB : K ≤ B) (hB : ∀ n < N, w n ≤ B) (n : ℕ) : w n ≤ B := by
  by_contra hcon
  push Not at hcon
  obtain ⟨l, hl1, hl2⟩ := exists_between hC
  have hl0 : 0 < l := by linarith
  have hB0 : 0 ≤ B := hK.trans hKB
  -- `w n / l^n` tends to `0` from above, so it has a maximum over the large values
  have hlim : Tendsto (fun n => A * (Δ / l) ^ n) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) hl0.le) ((div_lt_one hl0).2 hl1)).const_mul A
    rwa [mul_zero] at this
  have hφ : ∀ k, w k / l ^ k ≤ A * (Δ / l) ^ k := fun k => by rw [div_pow, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (hgrow k) (by positivity)
  have hpos : 0 < w n / l ^ n := div_pos (hB0.trans_lt hcon) (by positivity)
  obtain ⟨M, hM⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists_forall_of_atTop
  obtain ⟨k, hk, hmax⟩ := ((Finset.range (M + n + 1)).filter fun k => B < w k).exists_max_image (fun k => w k / l ^ k) ⟨n, by simp [hcon]⟩
  simp only [Finset.mem_filter, Finset.mem_range, and_imp] at hk hmax
  have hall : ∀ j, B < w j → w j / l ^ j ≤ w k / l ^ k := fun j hj => by
    rcases lt_or_ge j (M + n + 1) with h1 | h1
    · exact hmax j h1 hj
    · exact ((hφ j).trans (hM j (by omega)).le).trans (hmax n (by omega) hcon)
  have hkN : N ≤ k := not_lt.1 fun h' => absurd hk.2 (not_lt.2 (hB k h'))
  have hwk : 0 < w k := hB0.trans_lt hk.2
  -- a larger value at a smaller level, or a much larger one at the next level, beats the maximum
  have back : ∀ d, d ≤ k → ∀ a, 1 < a → a * w k ≤ w (k - d) → False := fun d hd a ha hw => by
    have h1 : w k < w (k - d) := by nlinarith
    have h2 := hall (k - d) (hk.2.trans h1)
    have h3 : w k / l ^ k < w (k - d) / l ^ (k - d) := div_lt_div₀ h1 (pow_le_pow_right₀ (by linarith) (Nat.sub_le k d)) (by linarith) (by positivity)
    linarith
  rcases h k hkN (hKB.trans_lt hk.2) with h1 | h1 | h1
  · exact back N hkN 2 (by norm_num) h1
  · exact back 1 (hN.trans hkN) C (by linarith) h1
  · have h2 : B < w (k + 1) := by nlinarith [hk.2]
    have h3 := hall (k + 1) h2
    rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)] at h3
    have h4 : 0 < l ^ k := by positivity
    have h5 : C * w k * l ^ k ≤ w (k + 1) * l ^ k := mul_le_mul_of_nonneg_right h1 h4.le
    have h6 : l * (w k * l ^ k) < C * (w k * l ^ k) := mul_lt_mul_of_pos_right hl2 (by positivity)
    nlinarith

/-- **The bound does not depend on the sequence**, from some level on. -/
theorem eventually_le_of_records (hN : 1 ≤ N) (hΔ : 1 ≤ Δ) (hC : Δ < C) (hK : 0 ≤ K) (hgrow : ∀ n, w n ≤ A * Δ ^ n)
    (h : ∀ n, N ≤ n → K < w n → 2 * w n ≤ w (n - N) ∨ C * w n ≤ w (n - 1) ∨ C * w n ≤ w (n + 1)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n in atTop, w n ≤ K + ε := by
  obtain ⟨B, hKB, hB⟩ : ∃ B, K ≤ B ∧ ∀ n < N, w n ≤ B := by
    obtain ⟨B, hB⟩ := ((Finset.range N).image w).bddAbove
    exact ⟨max K B, le_max_left _ _, fun n hn => (hB (Finset.mem_coe.2 (Finset.mem_image_of_mem w (Finset.mem_range.2 hn)))).trans (le_max_right _ _)⟩
  have hbd := bounded_of_records hN hΔ hC hK hgrow h hKB hB
  -- the factor of the growth of a large value
  obtain ⟨a, ha, ha2, haC⟩ : ∃ a : ℝ, 1 < a ∧ a ≤ 2 ∧ a ≤ C := ⟨min 2 C, lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩
  -- a large value at a late level gives a value `a` times as large at a level that is almost as late
  have step : ∀ n, N ≤ n → K < w n → ∃ m, n ≤ m + N ∧ a * w n ≤ w m := fun n hn hw => by
    have hw0 : 0 ≤ w n := hK.trans hw.le
    rcases h n hn hw with h1 | h1 | h1
    · exact ⟨n - N, by omega, (mul_le_mul_of_nonneg_right ha2 hw0).trans h1⟩
    · exact ⟨n - 1, by omega, (mul_le_mul_of_nonneg_right haC hw0).trans h1⟩
    · exact ⟨n + 1, by omega, (mul_le_mul_of_nonneg_right haC hw0).trans h1⟩
  have many : ∀ i n, N * (i + 1) ≤ n → K + ε < w n → ∃ m, a ^ i * (K + ε) < w m := fun i => by
    induction i with
    | zero => exact fun n _ hw => ⟨n, by simpa using hw⟩
    | succ i ih =>
      intro n hn hw
      have hr : ∀ i n, N * (i + 1) ≤ n → K + ε < w n → ∃ m, a ^ i * w n ≤ w m := fun i => by
        induction i with
        | zero => exact fun n _ _ => ⟨n, by simp⟩
        | succ i ih =>
          intro n hn hw
          have e : N * (i + 1 + 1) = N * (i + 1) + N := by ring
          obtain ⟨m, hm, h1⟩ := step n (by omega) (by linarith)
          have hw0 : 0 < w n := by linarith
          have h2 : w n ≤ w m := by nlinarith
          obtain ⟨m', h3⟩ := ih m (by omega) (hw.trans_le h2)
          exact ⟨m', by rw [pow_succ, mul_assoc]; exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans h3⟩
      obtain ⟨m, hm⟩ := hr (i + 1) n hn hw
      exact ⟨m, (mul_lt_mul_of_pos_left hw (by positivity)).trans_le hm⟩
  -- so late levels have no large values, since `w` is bounded
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (B / (K + ε)) ha
  filter_upwards [eventually_ge_atTop (N * (i + 1))] with n hn
  by_contra hcon
  obtain ⟨m, hm⟩ := many i n hn (not_le.1 hcon)
  rw [div_lt_iff₀ (by linarith)] at hi
  linarith [hbd m]

end MLC.Records
