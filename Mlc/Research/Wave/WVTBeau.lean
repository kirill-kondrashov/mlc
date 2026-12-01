import Mlc.Research.RecordArgument

/-!
# The a priori bound of the record argument is uniform over a family

`WidthTower.aPrioriBounds_of_expGrowth` (`Mlc/Research/RecordArgument.lean`) proves that a tower of
bounded relative periods with the dichotomy and an exponential bound has bounded degeneration, but
its statement only asserts that a bound exists.  Its proof gives more, and this module states it:
the bound `M = max (∑_{p ≤ P^{n₀}} |E p|) (∑_{j < n₀} W_j)` depends on the bound `P` of the relative
periods, on the base `Δ` of the exponential bound (through the threshold `max 2 (Δ + 1)` of the
dichotomy), on the constants `c, E` of the dichotomy at that threshold, on `n₀` (which depends on `c`
only) and on the first `n₀` widths, and does not depend on the prefactor `A` of the exponential
bound.

* **`width_le_of_expGrowth_explicit`**: every width of such a tower is at most `M`.
* **`uniform_bound_family`**: a family of towers with the same `P`, `Δ`, `c`, `E`, `n₀` and first `n₀`
  widths at most `w` has one bound `max (∑ |E p|) (n₀ w)` for all towers and all levels: the uniformity
  over the family that beau bounds ask of the genuine levels (Kahn–Kapiamba–Lyubich, arXiv:2606.27272,
  §1.1), up to the first `n₀` widths.

What is not proved: that the constants `Δ`, `c`, `E` of the virtual towers of a family are uniform
(that is Lemma VT1 and Lemma VD1 with constants depending on the family only, nodes `VT.2.2.1.3` and
`TC.3.2.2.5`), and the passage from the widths to the quadratic-like levels of a family.  The proof is
the proof of `WidthTower.aPrioriBounds_of_expGrowth` with the bound made explicit.
-/

namespace MLC.Research.WVT

open Finset

noncomputable section

/-- **The record argument with an explicit bound.** For a tower of relative periods at most `P` with
`W_k ≤ A Δ^k`, and the dichotomy at the threshold `max 2 (Δ + 1)` with constants `c, E` and `n₀` with
`2 ≤ c 2^{n₀}`, every width is at most `max (∑_{p ≤ P^{n₀}} |E p|) (∑_{j < n₀} W_j)`; the bound does
not depend on `A`. -/
theorem width_le_of_expGrowth_explicit (T : WidthTower) {P : ℕ} (hP : ∀ k, T.rel k ≤ P)
    {Δ A : ℝ} (hΔ : 0 < Δ) (hexp : ∀ k, T.width k ≤ A * Δ ^ k) {c : ℝ} (hc : 0 < c)
    {E : ℕ → ℝ} (hE : ∀ k n, T.Amplifies c E k n ∨ T.Jumps (max 2 (Δ + 1)) (k + n))
    {n₀ : ℕ} (hn₀pos : 0 < n₀) (hn₀ : 2 ≤ c * 2 ^ n₀) (k : ℕ) :
    T.width k ≤ max (∑ p ∈ range (P ^ n₀ + 1), |E p|) (∑ j ∈ range n₀, |T.width j|) := by
  set C : ℝ := max 2 (Δ + 1) with hCdef
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCΔ : Δ + 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := by linarith
  set E' : ℝ := ∑ p ∈ range (P ^ n₀ + 1), |E p| with hE'
  set M : ℝ := max E' (∑ j ∈ range n₀, |T.width j|) with hM
  by_contra hnot
  push_neg at hnot
  have hex : ∃ m, M < T.width m := ⟨k, hnot⟩
  classical
  set m := Nat.find hex with hmdef
  have hm : M < T.width m := Nat.find_spec hex
  have hbelow : ∀ i < m, T.width i ≤ M := by
    intro i hi
    have := Nat.find_min hex hi
    push_neg at this
    exact this
  have hmn : n₀ ≤ m := by
    by_contra hlt
    push_neg at hlt
    have h1 : |T.width m| ≤ ∑ j ∈ range n₀, |T.width j| :=
      Finset.single_le_sum (f := fun j => |T.width j|) (fun j _ => abs_nonneg _)
        (mem_range.mpr hlt)
    have h2 : ∑ j ∈ range n₀, |T.width j| ≤ M := le_max_right _ _
    have h3 : T.width m ≤ |T.width m| := le_abs_self _
    linarith
  have step : ∀ m' : ℕ, n₀ ≤ m' → M < T.width m' → (∀ i < m', T.width i < T.width m') →
      C * T.width m' ≤ T.width (m' + 1) ∧ T.width m' < T.width (m' + 1) ∧
        M < T.width (m' + 1) := by
    intro m' hn hMm hrec
    have hwpos : 0 < T.width m' := T.width_pos m'
    have hk : m' - n₀ + n₀ = m' := Nat.sub_add_cancel hn
    have hlt : m' - n₀ < m' := by omega
    rcases hE (m' - n₀) n₀ with hA | hJ
    · exfalso
      unfold WidthTower.Amplifies at hA
      rw [hk] at hA
      have hp : (2 : ℝ) ^ n₀ ≤ (T.period (m' - n₀) n₀ : ℝ) := by
        exact_mod_cast T.two_pow_le_period (m' - n₀) n₀
      have hle : T.period (m' - n₀) n₀ ≤ P ^ n₀ := T.period_le_pow hP _ _
      have hEle : E (T.period (m' - n₀) n₀) ≤ E' := by
        have h1 : |E (T.period (m' - n₀) n₀)| ≤ E' :=
          Finset.single_le_sum (f := fun p => |E p|) (fun p _ => abs_nonneg _)
            (mem_range.mpr (Nat.lt_succ_of_le hle))
        exact (le_abs_self _).trans h1
      have h1 : 2 ≤ c * (T.period (m' - n₀) n₀ : ℝ) :=
        hn₀.trans (mul_le_mul_of_nonneg_left hp hc.le)
      have h2 := hrec (m' - n₀) hlt
      have h3 := mul_le_mul_of_nonneg_right h1 hwpos.le
      have h4 : E' ≤ M := le_max_left _ _
      linarith
    · rw [hk] at hJ
      unfold WidthTower.Jumps at hJ
      have h7 : 2 * T.width m' ≤ T.width (m' + 1) := by
        have := mul_le_mul_of_nonneg_right hC2 hwpos.le
        linarith
      exact ⟨hJ, by linarith, by linarith⟩
  have key : ∀ j : ℕ, n₀ ≤ m + j ∧ M < T.width (m + j) ∧
      (∀ i < m + j, T.width i < T.width (m + j)) ∧ C ^ j * T.width m ≤ T.width (m + j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hmn, by simpa using hm, fun i hi => ?_, by simp⟩
      have := hbelow i (by simpa using hi)
      simpa using lt_of_le_of_lt this hm
    | succ j ih =>
      obtain ⟨h1, h2, h3, h6⟩ := ih
      obtain ⟨h7, h4, h5⟩ := step (m + j) h1 h2 h3
      have e : m + (j + 1) = m + j + 1 := by omega
      rw [e]
      refine ⟨by omega, h5, fun i hi => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact lt_trans (h3 i hlt) h4
        · rw [heq]; exact h4
      · calc C ^ (j + 1) * T.width m = C * (C ^ j * T.width m) := by ring
          _ ≤ C * T.width (m + j) := mul_le_mul_of_nonneg_left h6 hCpos.le
          _ ≤ T.width (m + j + 1) := h7
  have hr : 1 < C / Δ := by
    rw [one_lt_div hΔ]
    linarith
  have hWm : 0 < T.width m := T.width_pos m
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A * Δ ^ m / T.width m) hr
  obtain ⟨-, -, -, h6⟩ := key j
  have h8 := hexp (m + j)
  have hΔj : 0 < Δ ^ j := pow_pos hΔ j
  rw [div_pow, div_lt_div_iff₀ hWm hΔj] at hj
  have e : Δ ^ (m + j) = Δ ^ m * Δ ^ j := pow_add _ _ _
  rw [e] at h8
  have e2 : A * (Δ ^ m * Δ ^ j) = A * Δ ^ m * Δ ^ j := by ring
  linarith

/-- **Uniform bound over a family of towers (beau form of the recursion).** Towers `T i` with relative
periods at most `P`, an exponential bound with the same base `Δ` (the prefactors `A i` are arbitrary),
the dichotomy at the threshold `max 2 (Δ + 1)` with the same constants `c, E`, and first `n₀` widths
at most `w`, have one bound for all widths of all towers. -/
theorem uniform_bound_family {ι : Type*} (T : ι → WidthTower) {P : ℕ}
    (hP : ∀ i k, (T i).rel k ≤ P) {Δ : ℝ} (hΔ : 0 < Δ) {A : ι → ℝ}
    (hexp : ∀ i k, (T i).width k ≤ A i * Δ ^ k) {c : ℝ} (hc : 0 < c) {E : ℕ → ℝ}
    (hE : ∀ i k n, (T i).Amplifies c E k n ∨ (T i).Jumps (max 2 (Δ + 1)) (k + n)) {n₀ : ℕ}
    (hn₀pos : 0 < n₀) (hn₀ : 2 ≤ c * 2 ^ n₀) {w : ℝ} (hw : ∀ i, ∀ j < n₀, (T i).width j ≤ w) :
    ∃ B : ℝ, ∀ i k, (T i).width k ≤ B := by
  refine ⟨max (∑ p ∈ range (P ^ n₀ + 1), |E p|) (n₀ * w), fun i k => ?_⟩
  have h1 := width_le_of_expGrowth_explicit (T i) (hP i) hΔ (hexp i) hc (hE i) hn₀pos hn₀ k
  refine h1.trans (max_le_max le_rfl ?_)
  calc ∑ j ∈ range n₀, |(T i).width j| = ∑ j ∈ range n₀, (T i).width j :=
        Finset.sum_congr rfl fun j _ => abs_of_pos ((T i).width_pos j)
    _ ≤ ∑ _j ∈ range n₀, w :=
        Finset.sum_le_sum fun j hj => hw i j (Finset.mem_range.1 hj)
    _ = n₀ * w := by simp

end

end MLC.Research.WVT
