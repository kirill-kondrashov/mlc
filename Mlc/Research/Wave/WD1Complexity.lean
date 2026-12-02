import Mlc.Research.RecordArgument
import Mlc.Research.Wave.WD1Bookkeeping
/-!
# What a period-dependent threshold can and cannot give

The published amplification theorems have the form of Kahn's Theorem 1.2: there is a threshold
`M(p)` such that `W(f_{k+n}) > M(p)` implies `W(f_k) ≥ ε p W(f_{k+n})`. Lemma D asks that the
threshold be independent of the relative period `p = p(k, n)`
(`WidthTower.UniformThreshold`, `Mlc/Research/RecordArgument.lean`). This module records, in the
abstract model of the width towers, exactly where the period enters.

* **The recursion uses one depth** (`aPrioriBounds_of_fixedDepth`): a jump cap and an amplification
  `W_{k+n₀} ≤ Θ(p(k, n₀))` or `c p W_{k+n₀} ≤ W_k` or a jump, at a single depth `n₀` with
  `c 2^{n₀} ≥ 2`, give a priori bounds as soon as the threshold is bounded along the periods
  `p(k, n₀)` that occur. For relative periods bounded by `P` these periods are at most `P^{n₀}`, a
  finite set, and any threshold function is bounded along it: this is why the published theorems
  suffice for bounded type.
* **Unbounded type defeats every divergent threshold** (`not_bounded_along_periods`,
  `published_threshold_not_bounded`): if the relative periods are unbounded, the periods
  `p(k, n₀)` are unbounded for every depth `n₀ ≥ 1`, so a threshold function that tends to infinity
  (such as Kahn's `M(p) = 36 p q_{8p}`, `kahnM_superexp`) is unbounded along them: the hypothesis of
  `aPrioriBounds_of_fixedDepth` fails.
* **Bounded complexity removes the period** (`uniformThreshold_of_bounded_complexity`,
  `aPrioriBounds_of_bounded_complexity`): if the threshold depends on a topological complexity
  `cx k n` of the pair of levels (the Euler characteristic of the surface and the number of islands
  of the Quasi-Additivity Law) and `cx` is bounded, the threshold is independent of the period. For
  the cycle of `p` small Julia sets the complexity is `p - 1` (`holes_complexity_unbounded`), so the
  hypothesis fails; it is the content of a pseudo-Siegel hull to make it hold.
* **A threshold is an error per unit of period** (`width_le_or_amplifies`): an amplification
  `c p W_{k+n} - E(p) ≤ W_k` is `W_{k+n} ≤ 2 E(p) / (c p)` or `(c/2) p W_{k+n} ≤ W_k`, so the
  threshold is bounded in `p` exactly when `E` is linear; `exists_unbounded_of_superlinear` of
  `Mlc/Research/Degeneration.lean` shows that this cannot be relaxed.

The widths are abstract real numbers; nothing here defines a conformal modulus.
-/

namespace MLC.Research.WD1

open Finset

noncomputable section

section Tower

variable (T : WidthTower)

theorem one_le_period (k n : ℕ) : 1 ≤ T.period k n :=
  le_trans (Nat.one_le_two_pow) (T.two_pow_le_period k n)

/-- **The recursion needs one depth only.** If the jumps are capped by `(C₀, B₀)` and, for one depth
`n₀` with `c 2^{n₀} ≥ 2` and every `k`, either `W_{k+n₀} ≤ Θ(p(k, n₀))`, or `c p W_{k+n₀} ≤ W_k`,
or the degeneration jumps by `C₀` at the level `k + n₀`, and the threshold `Θ` is bounded along the
periods `p(k, n₀)`, then the tower has a priori bounds. -/
theorem aPrioriBounds_of_fixedDepth {C₀ B₀ c : ℝ} (hC : 0 < C₀) (hJ : T.JumpCap C₀ B₀) {n₀ : ℕ}
    (hc : 2 ≤ c * 2 ^ n₀) {Θ : ℕ → ℝ} (hΘ : ∃ B : ℝ, ∀ k, Θ (T.period k n₀) ≤ B)
    (hD : ∀ k, T.width (k + n₀) ≤ Θ (T.period k n₀) ∨
      c * (T.period k n₀ : ℝ) * T.width (k + n₀) ≤ T.width k ∨ T.Jumps C₀ (k + n₀)) :
    T.APrioriBounds := by
  obtain ⟨BΘ, hBΘ⟩ := hΘ
  have hcpos : 0 < c := by
    by_contra hneg
    have : c * 2 ^ n₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) (by positivity)
    linarith
  set E : ℝ := max 0 (max (2 * BΘ) (2 * B₀ / C₀)) with hE
  have hE0 : 0 ≤ E := le_max_left _ _
  have hE1 : 2 * BΘ ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hE2 : 2 * B₀ / C₀ ≤ E := (le_max_right _ _).trans (le_max_right _ _)
  refine WidthTower.bounded_of_two_mul_le T.width n₀ E fun k => ?_
  have hwk := T.width_pos k
  have hw := T.width_pos (k + n₀)
  rcases hD k with h | h | h
  · have := hBΘ k
    linarith
  · have hp : (2 : ℝ) ^ n₀ ≤ (T.period k n₀ : ℝ) := by exact_mod_cast T.two_pow_le_period k n₀
    have h1 : 2 ≤ c * (T.period k n₀ : ℝ) := hc.trans (mul_le_mul_of_nonneg_left hp hcpos.le)
    have h2 : 2 * T.width (k + n₀) ≤ c * (T.period k n₀ : ℝ) * T.width (k + n₀) :=
      mul_le_mul_of_nonneg_right h1 hw.le
    linarith
  · have h1 : T.width (k + n₀ + 1) ≤ B₀ := hJ (k + n₀) h
    unfold WidthTower.Jumps at h
    have h2 : C₀ * T.width (k + n₀) ≤ B₀ := le_trans h h1
    have h3 : T.width (k + n₀) ≤ B₀ / C₀ := by
      rw [le_div_iff₀ hC, mul_comm]
      exact h2
    have h5 : 2 * B₀ / C₀ = 2 * (B₀ / C₀) := by ring
    linarith

/-- If the relative periods are unbounded, so are the periods `p(k, n₀)` for every depth
`n₀ ≥ 1`: `p(k, n₀) ≥ rel k`. -/
theorem period_unbounded (hrel : ∀ P : ℕ, ∃ k, P < T.rel k) {n₀ : ℕ} (hn : 1 ≤ n₀) :
    ∀ P : ℕ, ∃ k, P < T.period k n₀ := by
  intro P
  obtain ⟨k, hk⟩ := hrel P
  refine ⟨k, lt_of_lt_of_le hk ?_⟩
  unfold WidthTower.period
  have h := Finset.single_le_prod' (s := Finset.range n₀) (f := fun j => T.rel (k + j))
    (fun j _ => le_trans (by norm_num) (T.two_le (k + j))) (a := 0)
    (Finset.mem_range.2 (by omega))
  simpa using h

/-- **Unbounded type defeats every divergent threshold.** If the relative periods are unbounded and
`Θ(p) → ∞`, then `Θ` is unbounded along the periods `p(k, n₀)` of every depth `n₀ ≥ 1`: the
hypothesis of `aPrioriBounds_of_fixedDepth` cannot hold. -/
theorem not_bounded_along_periods (hrel : ∀ P : ℕ, ∃ k, P < T.rel k) {Θ : ℕ → ℝ}
    (hΘ : ∀ B : ℝ, ∃ P : ℕ, ∀ p : ℕ, P ≤ p → B < Θ p) {n₀ : ℕ} (hn : 1 ≤ n₀) :
    ¬ ∃ B : ℝ, ∀ k, Θ (T.period k n₀) ≤ B := by
  rintro ⟨B, hB⟩
  obtain ⟨P, hP⟩ := hΘ B
  obtain ⟨k, hk⟩ := period_unbounded T hrel hn P
  have := hP (T.period k n₀) hk.le
  have := hB k
  linarith

/-- Kahn's threshold `M(p) = 36 p q_{8p}` tends to infinity (`kahnM_superexp`). -/
theorem kahnM_tendsto_top (B : ℝ) : ∃ P : ℕ, ∀ p : ℕ, P ≤ p → B < kahnM p := by
  obtain ⟨p₀, hp₀⟩ := kahnM_superexp 2
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨max p₀ m, fun p hp => ?_⟩
  have h1 := hp₀ p (le_trans (le_max_left _ _) hp)
  have h2 : (2 : ℝ) ^ m ≤ 2 ^ p :=
    pow_le_pow_right₀ (by norm_num) (le_trans (le_max_right _ _) hp)
  linarith

/-- **The published threshold cannot be used at unbounded type.** For a tower with unbounded
relative periods the threshold `M(p) = 36 p q_{8p}` is unbounded along the periods `p(k, n₀)` of
every depth `n₀ ≥ 1`. -/
theorem published_threshold_not_bounded (hrel : ∀ P : ℕ, ∃ k, P < T.rel k) {n₀ : ℕ}
    (hn : 1 ≤ n₀) : ¬ ∃ B : ℝ, ∀ k, kahnM (T.period k n₀) ≤ B :=
  not_bounded_along_periods T hrel kahnM_tendsto_top hn

/-! ### Bounded complexity -/

/-- Amplification with a threshold `Θ` that depends on a complexity `cx k n` of the pair of levels
`(k, k + n)` (the topological complexity `Top` of the surface of the Quasi-Additivity Law) and not
on the period. -/
def ComplexityThreshold (cx : ℕ → ℕ → ℕ) (C c : ℝ) (Θ : ℕ → ℝ) : Prop :=
  ∀ k n, T.width (k + n) ≤ Θ (cx k n) ∨
    c * (T.period k n : ℝ) * T.width (k + n) ≤ T.width k ∨ T.Jumps C (k + n)

/-- **Bounded complexity gives a period-independent threshold.** If the complexity of every pair of
levels is at most `T₀`, a complexity-indexed threshold is bounded by the finite sum
`∑_{t ≤ T₀} |Θ t|`, which does not depend on the period. -/
theorem uniformThreshold_of_bounded_complexity (cx : ℕ → ℕ → ℕ) (T₀ : ℕ)
    (hcx : ∀ k n, cx k n ≤ T₀)
    (h : ∀ C : ℝ, 0 < C → ∃ (c : ℝ) (Θ : ℕ → ℝ), 0 < c ∧ ComplexityThreshold T cx C c Θ) :
    T.UniformThreshold := by
  intro C hC
  obtain ⟨c, Θ, hc, hΘ⟩ := h C hC
  refine ⟨c, ∑ t ∈ range (T₀ + 1), |Θ t|, hc, Finset.sum_nonneg fun t _ => abs_nonneg _,
    fun k n => ?_⟩
  rcases hΘ k n with h1 | h1 | h1
  · left
    have : |Θ (cx k n)| ≤ ∑ t ∈ range (T₀ + 1), |Θ t| :=
      Finset.single_le_sum (f := fun t => |Θ t|) (fun t _ => abs_nonneg _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (hcx k n)))
    exact h1.trans ((le_abs_self _).trans this)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

/-- **A priori bounds from bounded complexity and a jump cap.** -/
theorem aPrioriBounds_of_bounded_complexity {C₀ B₀ : ℝ} (hC : 0 < C₀) (hJ : T.JumpCap C₀ B₀)
    (cx : ℕ → ℕ → ℕ) (T₀ : ℕ) (hcx : ∀ k n, cx k n ≤ T₀)
    (h : ∀ C : ℝ, 0 < C → ∃ (c : ℝ) (Θ : ℕ → ℝ), 0 < c ∧ ComplexityThreshold T cx C c Θ) :
    T.APrioriBounds :=
  T.aPrioriBounds_of_jumpCap hC hJ
    ((T.linearDichotomy_iff_uniformThreshold).2 (uniformThreshold_of_bounded_complexity T cx T₀ hcx h))

/-- **The cycle of `p` small Julia sets has unbounded complexity.** The surface `V ∖ 𝕂` is a disk with
`p = p(k, n)` holes, of Euler characteristic `1 - p`; since `p(k, n) ≥ 2ⁿ`, the complexity
`p - 1` is not bounded along any tower. -/
theorem holes_complexity_unbounded (T₀ : ℕ) : ∃ k n, T₀ < T.period k n - 1 := by
  refine ⟨0, T₀ + 1, ?_⟩
  have h1 := T.two_pow_le_period 0 (T₀ + 1)
  have h2 : T₀ + 1 < 2 ^ (T₀ + 1) := Nat.lt_two_pow_self
  omega

/-! ### A threshold is an error per unit of period -/

/-- An amplification with the error `E(p)` is the alternative: the degeneration of the level
`k + n` is at most `2 E(p) / (c p)`, or `(c/2) p W_{k+n} ≤ W_k`. -/
theorem width_le_or_amplifies {c : ℝ} (hc : 0 < c) {E : ℕ → ℝ} {k n : ℕ}
    (h : T.Amplifies c E k n) :
    T.width (k + n) ≤ 2 * E (T.period k n) / (c * T.period k n) ∨
      c / 2 * (T.period k n : ℝ) * T.width (k + n) ≤ T.width k := by
  have hp : (0 : ℝ) < T.period k n := by exact_mod_cast one_le_period T k n
  by_cases hW : T.width (k + n) ≤ 2 * E (T.period k n) / (c * T.period k n)
  · exact Or.inl hW
  · right
    push_neg at hW
    have h1 : 2 * E (T.period k n) < c * T.period k n * T.width (k + n) := by
      have := (div_lt_iff₀ (by positivity : 0 < c * (T.period k n : ℝ))).1 hW
      linarith
    unfold WidthTower.Amplifies at h
    nlinarith

end Tower

end

end MLC.Research.WD1
