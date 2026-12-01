import Mathlib

/-!
# Deep doubling along a finite chain

The neutral argument of Dudko–Lyubich (arXiv:2210.09280, §1.6, Remark 1.8) runs in the direction
opposite to the record argument of Kahn: a high degeneration at a level forces a *higher*
degeneration at a *deeper* level, and the contradiction is with a qualitative finite bound of the
quasidisk (`K_θ`, not uniform in `θ`). This gives a *uniform* threshold: the doubling constants are
absolute, the qualitative bound is not.

For a virtual chain of Problem 4.4, which is finite, the same mechanism reads as follows.

* **`finite_deep_doubling_bottom`**: the same with a *uniform bottom*. If the last `N` levels are
  bounded by `B₀` and every level `m` with `m + N ≤ L` and `w_m ≥ K` has a deeper level within `N`
  with at least twice the value, then `w_s ≤ max K B₀` for all `s ≤ L`: no qualitative bound of the
  chain and no `j₀` are needed, and the bound does not depend on the length `L`. This is the form in
  which the doubling protects a finite chain; it moves the content to the bottom of the chain
  (`V.4.2.2.3`).
* **`finite_deep_doubling`**: let `w_0, …, w_L` be bounded by `B` (the qualitative bound), and suppose
  that every level `m` with `m + N ≤ L` and `w_m ≥ K` has a deeper level `n ∈ (m, m + N]` with
  `w_n ≥ 2 w_m`. Then `w_m < K` for every `m` with `m + N j₀ ≤ L`, where `2^{j₀} K > B`. The
  threshold `K` does not depend on `B`; only the length of the unprotected end of the chain, `N j₀`,
  does. For a chain whose qualitative bound `B` is not uniform in the length this protects nothing.
* **`deep_doubling`**: the infinite form: a bounded sequence in which every term at least `K` has a
  later term at least twice as large, within a window `N`, is below `K` everywhere.

The doubling hypothesis, with absolute constants, is the open content of the pseudo-Siegel
regularization at the virtual near-neutral step (`V.4.2.3`); the qualitative bound is the finiteness
of the widths of one parameter (`V.4.2.4.3`), the uniform bottom is `V.4.2.4.4`.
-/

namespace MLC.Research.WV1

noncomputable section

/-- **Deep doubling along a finite chain.** -/
theorem finite_deep_doubling (w : ℕ → ℝ) {N L j₀ : ℕ} {K B : ℝ} (hK : 0 < K)
    (hB : ∀ s, s ≤ L → w s ≤ B) (hj : B < 2 ^ j₀ * K)
    (hdbl : ∀ m, m + N ≤ L → K ≤ w m → ∃ n, m < n ∧ n ≤ m + N ∧ 2 * w m ≤ w n) :
    ∀ m, m + N * j₀ ≤ L → w m < K := by
  intro m hm
  by_contra hge
  push_neg at hge
  have key : ∀ i, i ≤ j₀ → ∃ n, n ≤ m + N * i ∧ 2 ^ i * w m ≤ w n ∧ K ≤ w n := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨m, by simp, by simp, hge⟩
    | succ i ih =>
      intro hi
      obtain ⟨n, hnm, hw, hKn⟩ := ih (by omega)
      have hmul : N * (i + 1) ≤ N * j₀ := Nat.mul_le_mul_left N hi
      have hnL : n + N ≤ L := by
        calc n + N ≤ m + N * i + N := Nat.add_le_add_right hnm N
          _ = m + N * (i + 1) := by ring
          _ ≤ m + N * j₀ := Nat.add_le_add_left hmul m
          _ ≤ L := hm
      obtain ⟨n', -, hn'N, hdb⟩ := hdbl n hnL hKn
      refine ⟨n', ?_, ?_, ?_⟩
      · calc n' ≤ n + N := hn'N
          _ ≤ m + N * i + N := Nat.add_le_add_right hnm N
          _ = m + N * (i + 1) := by ring
      · calc 2 ^ (i + 1) * w m = 2 * (2 ^ i * w m) := by ring
          _ ≤ 2 * w n := by linarith
          _ ≤ w n' := hdb
      · have hwn : 0 < w n := lt_of_lt_of_le hK hKn
        linarith
  obtain ⟨n, hnm, hw, -⟩ := key j₀ le_rfl
  have hnL : n ≤ L := le_trans hnm hm
  have h1 := hB n hnL
  have h2 : 2 ^ j₀ * K ≤ 2 ^ j₀ * w m := mul_le_mul_of_nonneg_left hge (by positivity)
  linarith

/-- **Deep doubling along a finite chain with a uniform bottom.** Let `w_0, …, w_L` be positive, and
suppose that the last `N` levels are bounded by `B₀` and that every level `m` with `m + N ≤ L` and
`w_m ≥ K` has a deeper level `n ∈ (m, m + N]` with `w_n ≥ 2 w_m`. Then `w_s ≤ max K B₀` for every
`s ≤ L`: the bound depends on the bottom `B₀` and on the threshold `K`, and not on the length `L`
nor on any qualitative bound of the chain. -/
theorem finite_deep_doubling_bottom (w : ℕ → ℝ) {N L : ℕ} {K B₀ : ℝ} (hK : 0 < K)
    (hbot : ∀ s, L < s + N → s ≤ L → w s ≤ B₀)
    (hdbl : ∀ m, m + N ≤ L → K ≤ w m → ∃ n, m < n ∧ n ≤ m + N ∧ 2 * w m ≤ w n) :
    ∀ s, s ≤ L → w s ≤ max K B₀ := by
  have hmax : 0 < max K B₀ := lt_of_lt_of_le hK (le_max_left _ _)
  have key : ∀ d, ∀ s, s ≤ L → L - s = d → w s ≤ max K B₀ := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro s hs hd
      by_cases hb : L < s + N
      · exact le_trans (hbot s hb hs) (le_max_right _ _)
      · push_neg at hb
        by_cases hKs : K ≤ w s
        · obtain ⟨n, hn1, hn2, hn3⟩ := hdbl s hb hKs
          have hnL : n ≤ L := by omega
          have h1 := ih (L - n) (by omega) n hnL rfl
          linarith
        · exact le_trans (not_le.mp hKs).le (le_max_left _ _)
  exact fun s hs => key (L - s) s hs rfl

/-- **Deep doubling.** A bounded sequence in which every term `≥ K` has a later term at least twice
as large, within a window `N`, is below `K` everywhere. -/
theorem deep_doubling (w : ℕ → ℝ) {N : ℕ} {K B : ℝ} (hK : 0 < K)
    (hB : ∀ s, w s ≤ B)
    (hdbl : ∀ m, K ≤ w m → ∃ n, m < n ∧ n ≤ m + N ∧ 2 * w m ≤ w n) : ∀ m, w m < K := by
  obtain ⟨j₀, hj⟩ := pow_unbounded_of_one_lt (B / K) (by norm_num : (1 : ℝ) < 2)
  have hj' : B < 2 ^ j₀ * K := by
    rw [div_lt_iff₀ hK] at hj
    exact hj
  intro m
  exact finite_deep_doubling w (L := m + N * j₀) (j₀ := j₀) hK (fun s _ => hB s) hj'
    (fun m' _ h => hdbl m' h) m le_rfl

end

end MLC.Research.WV1
