import Mlc.Research.Wave.WD1Complexity

/-!
# The abstract threshold calculus: the converse directions

`Mlc/Research/Wave/WD1Complexity.lean` proves that a jump cap and, at one depth `n₀` with
`c 2^{n₀} ≥ 2`, the alternative "`W_{k+n₀} ≤ Θ(p(k, n₀))`, or amplification, or a jump" give a
priori bounds when `Θ` is bounded along the periods `p(k, n₀)` (`aPrioriBounds_of_fixedDepth`), and
that an amplification with error `E(p)` is the threshold `2E(p)/(cp)` (`width_le_or_amplifies`).
This file proves the converse directions in the model of width towers:

* `threshold_bounded_iff_linear`: the threshold `2E(p)/(cp)` is bounded in `p` iff `E(p) = O(p)`;
* `exists_unbounded_of_threshold_tendsto`: if the threshold tends to infinity along the periods
  (`Θ(p(k, n₀)) → ∞` as `k → ∞`), then for the same relative periods there is a width tower that
  satisfies the alternative at every level, never jumps by a factor `C₀ > 2` (so it has every jump
  cap), and has **no** a priori bounds. So the hypothesis "Θ bounded along the periods" of
  `aPrioriBounds_of_fixedDepth` cannot be dropped for divergent thresholds such as Kahn's
  `M(p) = 36 p q_{8p}` when the periods tend to infinity.

The identification of `Θ` with Kahn's threshold `M(p)` (arXiv:math/0609045) is a statement about
Kahn's maps and is outside this model.
-/

namespace MLC.Foundations.Form

open Finset MLC.Research

noncomputable section

/-- **A threshold is bounded in the period exactly when the error is linear.** -/
theorem threshold_bounded_iff_linear {c : ℝ} (hc : 0 < c) (E : ℕ → ℝ) :
    (∃ B : ℝ, ∀ p : ℕ, 1 ≤ p → 2 * E p / (c * p) ≤ B) ↔
      ∃ A : ℝ, ∀ p : ℕ, 1 ≤ p → E p ≤ A * p := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨c * B / 2, fun p hp => ?_⟩
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    have := hB p hp
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  · rintro ⟨A, hA⟩
    refine ⟨2 * A / c, fun p hp => ?_⟩
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    rw [div_le_iff₀ (by positivity)]
    have := hA p hp
    have e : 2 * A / c * (c * p) = 2 * (A * p) := by field_simp
    rw [e]
    linarith

/-- The widths of the counterexample: `r^m` on the first `N` levels, then
`w_{m+1} = min (2 w_m, Θ_{m+1})`. -/
def thresholdWidths (r : ℝ) (N : ℕ) (Θ' : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | (m + 1) => if m + 1 < N then r ^ (m + 1) else min (2 * thresholdWidths r N Θ' m) (Θ' (m + 1))

lemma thresholdWidths_succ (r : ℝ) (N : ℕ) (Θ' : ℕ → ℝ) (m : ℕ) :
    thresholdWidths r N Θ' (m + 1) =
      if m + 1 < N then r ^ (m + 1) else min (2 * thresholdWidths r N Θ' m) (Θ' (m + 1)) := rfl

lemma thresholdWidths_lt (r : ℝ) (N : ℕ) (Θ' : ℕ → ℝ) {m : ℕ} (hm : m < N) :
    thresholdWidths r N Θ' m = r ^ m := by
  cases m with
  | zero => simp [thresholdWidths]
  | succ m => rw [thresholdWidths_succ, ite_eq_left hm]

/-- **Divergent thresholds do not give a priori bounds.** Let `T₀` be a width tower, `n₀ ≥ 1`,
`c > 0`, and let the threshold tend to infinity along the periods `p(k, n₀)` of `T₀`. Then there is a
width tower with the relative periods and kinds of `T₀` that satisfies, for every `k`, the
alternative `W_{k+n₀} ≤ Θ(p(k, n₀))` or `c p W_{k+n₀} ≤ W_k` or a jump by `C₀` at `k + n₀`, has the
jump cap `(C₀, B₀)` for every `C₀ > 2` and `B₀`, and has no a priori bounds. -/
theorem exists_unbounded_of_threshold_tendsto (T₀ : WidthTower) {n₀ : ℕ} (hn₀ : 1 ≤ n₀)
    {c : ℝ} (hc : 0 < c) {Θ : ℕ → ℝ} (hΘ : ∀ B : ℝ, ∃ K, ∀ k, K ≤ k → B < Θ (T₀.period k n₀)) :
    ∃ T : WidthTower, T.rel = T₀.rel ∧ T.kind = T₀.kind ∧
      (∀ C₀ B₀ : ℝ, 2 < C₀ → T.JumpCap C₀ B₀) ∧
      (∀ C₀ : ℝ, ∀ k, T.width (k + n₀) ≤ Θ (T.period k n₀) ∨
        c * (T.period k n₀ : ℝ) * T.width (k + n₀) ≤ T.width k ∨ T.Jumps C₀ (k + n₀)) ∧
      ¬ T.APrioriBounds := by
  obtain ⟨K₀, hK₀⟩ := hΘ 1
  set N := n₀ + K₀
  set P : ℕ := ∑ k ∈ range K₀, T₀.period k n₀
  have hP : ∀ k < K₀, T₀.period k n₀ ≤ P := fun k hk =>
    Finset.single_le_sum (f := fun k => T₀.period k n₀) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 hk)
  set r : ℝ := 1 / (1 + c * P)
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ c * P := by positivity
    linarith
  set Θ' : ℕ → ℝ := fun m => Θ (T₀.period (m - n₀) n₀)
  set w := thresholdWidths r N Θ' with hw
  have hΘ'1 : ∀ m, N ≤ m → 1 < Θ' m := fun m hm => hK₀ (m - n₀) (by omega)
  -- positivity and the absence of jumps by a factor above `2`
  have hpos : ∀ m, 0 < w m := by
    intro m
    induction m with
    | zero => simp [w, thresholdWidths]
    | succ m ih =>
      rw [show w (m + 1) = thresholdWidths r N Θ' (m + 1) from rfl, thresholdWidths_succ]
      split_ifs with h
      · positivity
      · exact lt_min (by linarith) (by linarith [hΘ'1 (m + 1) (by omega)])
  have hstep : ∀ m, w (m + 1) ≤ 2 * w m := by
    intro m
    rw [show w (m + 1) = thresholdWidths r N Θ' (m + 1) from rfl, thresholdWidths_succ]
    split_ifs with h
    · rw [hw, thresholdWidths_lt r N Θ' (by omega : m < N), pow_succ]
      have h0 : 0 < r ^ m := by positivity
      nlinarith
    · exact min_le_left _ _
  let T : WidthTower :=
    { rel := T₀.rel, two_le := T₀.two_le, kind := T₀.kind, width := w, width_pos := hpos }
  have hper : ∀ k n, T.period k n = T₀.period k n := fun _ _ => rfl
  refine ⟨T, rfl, rfl, ?_, ?_, ?_⟩
  · intro C₀ B₀ hC₀ m hJ
    exfalso
    have h1 : C₀ * w m ≤ w (m + 1) := hJ
    have := hstep m
    have := hpos m
    nlinarith
  · intro C₀ k
    rw [hper]
    by_cases hk : K₀ ≤ k
    · left
      show w (k + n₀) ≤ Θ (T₀.period k n₀)
      obtain ⟨j, hj⟩ : ∃ j, k + n₀ = j + 1 := ⟨k + n₀ - 1, by omega⟩
      rw [hj, show w (j + 1) = thresholdWidths r N Θ' (j + 1) from rfl, thresholdWidths_succ,
        ite_eq_right (by omega)]
      refine (min_le_right _ _).trans (le_of_eq ?_)
      simp only [Θ']
      congr 2
      omega
    · right; left
      push Not at hk
      show c * (T₀.period k n₀ : ℝ) * w (k + n₀) ≤ w k
      rw [hw, thresholdWidths_lt r N Θ' (by omega : k + n₀ < N),
        thresholdWidths_lt r N Θ' (by omega : k < N), pow_add]
      have hpk : (T₀.period k n₀ : ℝ) ≤ P := by exact_mod_cast hP k hk
      have hrn : r ^ n₀ ≤ r := by
        calc r ^ n₀ ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1 hn₀
          _ = r := pow_one r
      have hcr : c * P * r ≤ 1 := by
        simp only [r]
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
      have hk0 : 0 < r ^ k := by positivity
      have h1 : c * (T₀.period k n₀ : ℝ) * r ^ n₀ ≤ 1 := by
        calc c * (T₀.period k n₀ : ℝ) * r ^ n₀ ≤ c * P * r := by gcongr
          _ ≤ 1 := hcr
      nlinarith
  · rintro ⟨B, hB⟩
    obtain ⟨K₁, hK₁⟩ := hΘ (2 * B)
    set m₀ := max N (K₁ + n₀)
    have hdouble : ∀ j, w (m₀ + j) = 2 ^ j * w m₀ := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [← add_assoc, show w (m₀ + j + 1) = thresholdWidths r N Θ' (m₀ + j + 1) from rfl,
          thresholdWidths_succ, ite_eq_right (by omega)]
        have hbig : 2 * B < Θ' (m₀ + j + 1) := hK₁ _ (by omega)
        have hle : 2 * thresholdWidths r N Θ' (m₀ + j) ≤ Θ' (m₀ + j + 1) := by
          have := hB (m₀ + j)
          have e : thresholdWidths r N Θ' (m₀ + j) = w (m₀ + j) := rfl
          rw [e]
          linarith
        rw [min_eq_left hle, show thresholdWidths r N Θ' (m₀ + j) = w (m₀ + j) from rfl, ih,
          pow_succ]
        ring
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (B / w m₀) (by norm_num : (1 : ℝ) < 2)
    have h1 : w (m₀ + j) ≤ B := hB (m₀ + j)
    rw [hdouble j] at h1
    have h2 := hpos m₀
    rw [div_lt_iff₀ h2] at hj
    linarith

end

end MLC.Foundations.Form
