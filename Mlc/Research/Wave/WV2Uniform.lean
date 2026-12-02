import Mlc.Research.Wave.WV2Rigid
/-!
# Uniform constants of the record argument give beau bounds (V.6.4)

The a priori bounds of the programme (`WidthTower.APrioriBounds`) are bounds for the tower of one
parameter. Theorem B of Kahn–Kapiamba–Lyubich needs beau bounds: a bound `K` that depends only on
the family of towers, valid from a level that depends on the tower (`BeauBounds`, `WV2Rigid`).
The proof of `WidthTower.aPrioriBounds_of_jumpCap` is explicit: the bound is
`max (2A/c, 2B₀/C₀)` up to the first `n₀` widths, where `(c, A)` are the constants of the linear
dichotomy at the threshold `C₀` and `B₀` the ceiling of the jump cap. This module makes the
uniformity explicit.

* `eventually_le_of_half`: a real sequence with `2 w(k + n₀) ≤ w(k) + E` is at most `E + 1` from a
  level on that depends only on the first `n₀` terms.
* `beauBounds_of_uniform_constants`: if every tower of a family satisfies the jump cap
  `(C₀, B₀)` and the linear dichotomy with the same constants `(c, A)` at the same distance `n₀`,
  then the family has beau bounds `K = max (2A/c, 2B₀/C₀) + 1`.

What this says about Problem 4.4: beau bounds of a family of virtual towers follow from the abstract
recursion exactly when the constants of VG2 (the cap `(C₀, B₀)`) and VD2 (the dichotomy
`(c, A)`) are uniform in the family. The constants are not tracked in the statements of the
programme (`VirtualJumpCap`, `VirtualLinearDichotomy` have existential constants per parameter), so
what they give is `APrioriBounds` per tower only (`not_beau_of_perTower`).
-/

namespace MLC.Research.WV2

open MLC.Research Finset

noncomputable section

/-- **A sequence that halves up to `E` is eventually at most `E + 1`.** From `2 w(k + n₀) ≤ w(k) + E`
with `n₀ > 0`, the sequence satisfies `w n ≤ E + 1` for all `n ≥ N`, where `N` depends only on `E`
and on the first `n₀` terms. -/
theorem eventually_le_of_half (w : ℕ → ℝ) {n₀ : ℕ} (hn₀ : 0 < n₀) (E : ℝ)
    (h : ∀ k, 2 * w (k + n₀) ≤ w k + E) : ∃ N : ℕ, ∀ n, N ≤ n → w n ≤ E + 1 := by
  have key : ∀ j k, w (k + j * n₀) - E ≤ max (w k - E) 0 / 2 ^ j := by
    intro j
    induction j with
    | zero => intro k; simp
    | succ j ih =>
      intro k
      have h1 := h (k + j * n₀)
      have h2 := ih k
      have e : k + (j + 1) * n₀ = k + j * n₀ + n₀ := by ring
      rw [e]
      have h3 : w (k + j * n₀ + n₀) - E ≤ (w (k + j * n₀) - E) / 2 := by linarith
      have h4 : (w (k + j * n₀) - E) / 2 ≤ (max (w k - E) 0 / 2 ^ j) / 2 := by linarith
      calc w (k + j * n₀ + n₀) - E ≤ (max (w k - E) 0 / 2 ^ j) / 2 := h3.trans h4
        _ = max (w k - E) 0 / 2 ^ (j + 1) := by rw [pow_succ]; ring
  set M : ℝ := ∑ k ∈ range n₀, max (w k - E) 0 with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun k _ => le_max_right _ _
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 2)
  refine ⟨J * n₀, fun n hn => ?_⟩
  have hk : n % n₀ < n₀ := Nat.mod_lt _ hn₀
  have hn' : n = n % n₀ + (n / n₀) * n₀ := by
    have := Nat.mod_add_div n n₀
    rw [mul_comm] at this
    omega
  have hjJ : J ≤ n / n₀ := (Nat.le_div_iff_mul_le hn₀).2 hn
  have hk1 := key (n / n₀) (n % n₀)
  rw [← hn'] at hk1
  have hkM : max (w (n % n₀) - E) 0 ≤ M :=
    Finset.single_le_sum (f := fun k => max (w k - E) 0) (fun k _ => le_max_right _ _)
      (mem_range.2 hk)
  have h2J : (0 : ℝ) < 2 ^ J := by positivity
  have h2j : (2 : ℝ) ^ J ≤ 2 ^ (n / n₀) := pow_le_pow_right₀ (by norm_num) hjJ
  have h5 : max (w (n % n₀) - E) 0 / 2 ^ (n / n₀) ≤ M / 2 ^ J :=
    calc max (w (n % n₀) - E) 0 / 2 ^ (n / n₀) ≤ M / 2 ^ (n / n₀) := by
          gcongr
      _ ≤ M / 2 ^ J := div_le_div_of_nonneg_left hM0 h2J h2j
  have h6 : M / 2 ^ J < 1 := (div_lt_one h2J).2 hJ
  linarith

/-- **Uniform constants of the record argument give beau bounds.** Let `𝒯` be a family of towers,
`C₀ > 0`, `B₀`, `c`, `A` and `n₀ > 0` with `2 ≤ c 2^{n₀}`, such that every tower of `𝒯` has the jump
cap `(C₀, B₀)` and the dichotomy "amplification `c · p · W_{k+n₀} - A p ≤ W_k`, or a jump by `C₀` at
`k + n₀`" for all `k`. Then `𝒯` has beau bounds `K = max (2A/c, 2B₀/C₀) + 1`, valid from a level
that depends on the tower. -/
theorem beauBounds_of_uniform_constants {𝒯 : Set WidthTower} {C₀ B₀ c A : ℝ} {n₀ : ℕ}
    (hC : 0 < C₀) (hn₀ : 0 < n₀) (hc : 2 ≤ c * 2 ^ n₀)
    (hJ : ∀ T ∈ 𝒯, T.JumpCap C₀ B₀)
    (hD : ∀ T ∈ 𝒯, ∀ k, T.Amplifies c (fun p => A * p) k n₀ ∨ T.Jumps C₀ (k + n₀)) :
    BeauBounds 𝒯 (max (2 * A / c) (2 * B₀ / C₀) + 1) := by
  intro T hT
  have hrec : ∀ k, 2 * T.width (k + n₀) ≤ T.width k + max (2 * A / c) (2 * B₀ / C₀) := by
    intro k
    have hwk := T.width_pos k
    rcases hD T hT k with h | h
    · have h1 := T.two_mul_le_of_amplifies hc h
      have h2 : 2 * A / c ≤ max (2 * A / c) (2 * B₀ / C₀) := le_max_left _ _
      linarith
    · have h1 : T.width (k + n₀ + 1) ≤ B₀ := hJ T hT (k + n₀) h
      unfold WidthTower.Jumps at h
      have h2 : C₀ * T.width (k + n₀) ≤ B₀ := le_trans h h1
      have h3 : T.width (k + n₀) ≤ B₀ / C₀ := by
        rw [le_div_iff₀ hC, mul_comm]
        exact h2
      have h4 : 2 * B₀ / C₀ ≤ max (2 * A / c) (2 * B₀ / C₀) := le_max_right _ _
      have h5 : 2 * B₀ / C₀ = 2 * (B₀ / C₀) := by ring
      linarith
  obtain ⟨N, hN⟩ := eventually_le_of_half T.width hn₀ _ hrec
  exact ⟨N, hN⟩

end

end MLC.Research.WV2
