import Mlc.Research.Degeneration

/-!
# The recursion of the a priori bounds without a one-step contraction

`Mlc/Research/Degeneration.lean` proves the a priori bounds of a tower from a jump cap and a
dichotomy (`aPrioriBounds_of_jumpCap`), and from the Teichmüller contraction `Teichmuller`, a
one-step bound `W_{k+1} ≤ Δ_P W_k` at the levels of relative period at most `P`, together with
the cap at the large periods (`aPrioriBounds_of_tails`, `aPrioriBounds_of_bounded`). The sources
(Dudko–Lyubich, arXiv:2309.02107, Proposition 2.7) prove a different and weaker statement: for a
tower of relative periods bounded by `p̄` the degeneration grows at most exponentially in the
index of the level, `W_m = O(Δ_{p̄}^m)`, with no bound from one level to the next. This module
proves the recursion from the published form and shows that the contraction is not needed where the
relative periods are unbounded.

The three arguments are records: let `m` be a level where the degeneration exceeds every earlier
one and a threshold. At the first such level the amplification (with the factor 2 from a
distance `n₀`) would give an earlier level with at least twice the degeneration, which is
absurd, so the level jumps.

* **`WidthTower.aPrioriBounds_of_expGrowth`** (bounded relative periods). A jump at a record by a
  factor `C > Δ` makes the next level a record again, so the degeneration grows like `C^j`, which
  beats the bound `A Δ^k` that the published contraction gives. The dichotomy may have an error
  that depends on the period, as in Theorem 4.1: only the finitely many periods up to `P^{n₀}`
  occur. For a tower of relative periods bounded by `P` the one-step field `Teichmuller` implies
  the exponential bound (`WidthTower.expGrowth_of_teichmuller`), so the field was a stronger
  hypothesis than the sources give.
* **`WidthTower.aPrioriBounds_of_unbounded_cap`** (unbounded relative periods). A cap on the jumps
  at the levels of relative period above `P₀`, the linear dichotomy and infinitely many levels of
  relative period above `P₀` give a priori bounds with no contraction at all. At a record the
  amplification is impossible, so the level jumps, the cap forbids a jump at a large period, so
  the record has period at most `P₀` and the next level is a record again; all later levels then
  have period at most `P₀`, which contradicts the supply of large levels. So Lemma TC′ of the
  programme (the contraction for the pseudo-Siegel degeneration) is not needed. The supply of
  large levels is a property of the class (`Geometry.unboundedSatellite_spec`); a virtual tower
  that is not known to have unbounded periods keeps Lemma VT1 for its bounded case
  (`Geometry.virtual_hasBound`).
* **`bounded_of_exists_double_window`** (the abstract record lemma). A real sequence such that
  every term above a threshold has, in a window of fixed length before it, a term at least twice
  as large, is bounded; this is the form of the argument in Kahn–Kapiamba–Lyubich (arXiv:2606.27272,
  Lemma 3.2) and in the neutral case.

What the linear dichotomy asks is analysed too. `linearDichotomy_iff_uniformThreshold`: Lemma D
asks, in the abstract model, that a threshold can be taken independent of the period; it is the
analogue of the statement that the threshold `M(p)` in Kahn's theorem (arXiv:math/0609045), above
which the length of a curve family is at least `ε p` times that of its part, does not depend on the
period `p` (the module models widths only, not Kahn's maps, geodesics or the uniformity across
maps). `UniformThreshold.superOptimistic` and `aPrioriBounds_of_superOptimistic` give the form
that Kahn–Kapiamba–Lyubich use (amplification by every factor with a threshold independent of the
period). `APrioriBounds.linearDichotomy` and `exists_jumpCap_iff` locate the cap: it is a growth
bound with a ceiling.

The widths are abstract positive numbers (`Degeneration.lean`); nothing here defines a modulus.
-/

namespace MLC.Research

open Finset

noncomputable section

namespace WidthTower

variable (T : WidthTower)

/-- The degeneration of the levels grows at most exponentially in the index of the level: the form
of the Teichmüller contraction that the sources prove for a tower of bounded type
(Dudko–Lyubich, arXiv:2309.02107, Proposition 2.7). -/
def ExpGrowth : Prop := ∃ A Δ : ℝ, 0 < Δ ∧ ∀ k, T.width k ≤ A * Δ ^ k

/-- The one-step contraction at the levels of relative period at most `P` gives the exponential
bound: the published form is the weaker statement. -/
theorem expGrowth_of_teichmuller {P : ℕ} (hP : ∀ k, T.rel k ≤ P) (hT : T.Teichmuller) :
    T.ExpGrowth := by
  obtain ⟨Δ, hΔ⟩ := hT P
  have hΔpos : 0 < Δ := by
    have h := hΔ 0 (hP 0)
    have h0 := T.width_pos 0
    have h1 := T.width_pos 1
    by_contra hneg
    have : Δ * T.width 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) h0.le
    linarith
  refine ⟨T.width 0, Δ, hΔpos, fun k => ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    calc T.width (k + 1) ≤ Δ * T.width k := hΔ k (hP k)
      _ ≤ Δ * (T.width 0 * Δ ^ k) := by
        apply mul_le_mul_of_nonneg_left _ hΔpos.le
        simpa [mul_comm] using ih
      _ = T.width 0 * Δ ^ (k + 1) := by ring

/-- Unbounded relative periods occur at arbitrarily deep levels: the supply of large levels that
`aPrioriBounds_of_unbounded_cap` needs. -/
theorem exists_large_rel_ge (h : ∀ P : ℕ, ∃ k, P < T.rel k) (P₀ N : ℕ) :
    ∃ k, N ≤ k ∧ P₀ < T.rel k := by
  by_contra hno
  push_neg at hno
  obtain ⟨k, hk⟩ := h (max P₀ ((Finset.range N).sup T.rel))
  have hk₀ : P₀ < T.rel k := lt_of_le_of_lt (le_max_left _ _) hk
  by_cases hkN : N ≤ k
  · exact absurd hk₀ (not_lt.mpr (hno k hkN))
  · have hmem : k ∈ Finset.range N := Finset.mem_range.2 (by omega)
    have h1 : T.rel k ≤ (Finset.range N).sup T.rel := Finset.le_sup (f := T.rel) hmem
    have h2 : (Finset.range N).sup T.rel < T.rel k := lt_of_le_of_lt (le_max_right _ _) hk
    omega

/-- **No Teichmüller contraction is needed when the periods are unbounded.** A cap on the jumps at
the levels of relative period above `P₀`, the linear dichotomy, and infinitely many levels of
relative period above `P₀` give a priori bounds. At a record level with large degeneration the
amplification is impossible, so the level jumps; a cap at a large period forbids the jump, so the
level has period at most `P₀`, and the next level is a record again; hence all later levels have
period at most `P₀`, which contradicts the supply of large levels. -/
theorem aPrioriBounds_of_unbounded_cap {P₀ : ℕ} {C₀ B₀ : ℝ}
    (hL : T.LargePeriodJumpCap P₀ C₀ B₀) (hD : T.LinearDichotomy)
    (hU : ∀ N : ℕ, ∃ k, N ≤ k ∧ P₀ < T.rel k) : T.APrioriBounds := by
  set C : ℝ := max C₀ 2 with hCdef
  have hC2 : 2 ≤ C := le_max_right _ _
  have hCC₀ : C₀ ≤ C := le_max_left _ _
  have hCpos : 0 < C := by linarith
  obtain ⟨c, hc, A, -, hE⟩ := hD C hCpos
  obtain ⟨n₀, hn₀pos, hn₀⟩ := exists_two_le_mul_two_pow hc
  set M : ℝ := max (max (2 * A / c) (B₀ / C)) (∑ j ∈ range n₀, |T.width j|) with hM
  by_contra hunb
  have hunb' : ∀ B : ℝ, ∃ k, B < T.width k := by
    intro B
    by_contra hB
    push_neg at hB
    exact hunb ⟨B, hB⟩
  have hex : ∃ m, M < T.width m := hunb' M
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
      T.rel m' ≤ P₀ ∧ T.width m' < T.width (m' + 1) ∧ M < T.width (m' + 1) := by
    intro m' hn hMm hrec
    have hwpos : 0 < T.width m' := T.width_pos m'
    have hk : m' - n₀ + n₀ = m' := Nat.sub_add_cancel hn
    have hlt : m' - n₀ < m' := by omega
    rcases hE (m' - n₀) n₀ with hA | hJ
    · exfalso
      have h1 := T.two_mul_le_of_amplifies hn₀ hA
      rw [hk] at h1
      have h2 := hrec (m' - n₀) hlt
      have h3 : 2 * A / c ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    · rw [hk] at hJ
      unfold Jumps at hJ
      have hrel : T.rel m' ≤ P₀ := by
        by_contra hnot
        push_neg at hnot
        have hJ₀ : T.Jumps C₀ m' := by
          unfold Jumps
          have := mul_le_mul_of_nonneg_right hCC₀ hwpos.le
          linarith
        have hcap := hL m' hnot hJ₀
        have h4 : C * T.width m' ≤ B₀ := le_trans hJ hcap
        have h5 : T.width m' ≤ B₀ / C := by
          rw [le_div_iff₀ hCpos, mul_comm]
          exact h4
        have h6 : B₀ / C ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      have h7 : 2 * T.width m' ≤ T.width (m' + 1) := by
        have := mul_le_mul_of_nonneg_right hC2 hwpos.le
        linarith
      exact ⟨hrel, by linarith, by linarith⟩
  have key : ∀ j : ℕ, n₀ ≤ m + j ∧ M < T.width (m + j) ∧
      ∀ i < m + j, T.width i < T.width (m + j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hmn, by simpa using hm, fun i hi => ?_⟩
      have := hbelow i (by simpa using hi)
      simpa using lt_of_le_of_lt this hm
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨-, h4, h5⟩ := step (m + j) h1 h2 h3
      have e : m + (j + 1) = m + j + 1 := by omega
      rw [e]
      refine ⟨by omega, h5, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact lt_trans (h3 i hlt) h4
      · rw [heq]; exact h4
  obtain ⟨k, hk, hkP⟩ := hU m
  have hjk : m + (k - m) = k := by omega
  obtain ⟨h1, h2, h3⟩ := key (k - m)
  have := (step (m + (k - m)) h1 h2 h3).1
  rw [hjk] at this
  omega

/-- **A priori bounds from the published form of the Teichmüller contraction.** The sources
bound the degeneration of the levels of a tower of bounded type exponentially, `W_k ≤ A Δ^k`,
and not from one level to the next. The dichotomy with a period-dependent error and an exponential
bound give a priori bounds: a record level with large degeneration jumps by `C > Δ`, so the next
level is a record, and the degeneration grows like `C^j`, which beats `Δ^j`. -/
theorem aPrioriBounds_of_expGrowth {P : ℕ} (hP : ∀ k, T.rel k ≤ P) (hD : T.Dichotomy)
    (hexp : T.ExpGrowth) : T.APrioriBounds := by
  obtain ⟨A, Δ, hΔ, hexp⟩ := hexp
  set C : ℝ := max 2 (Δ + 1) with hCdef
  have hC2 : 2 ≤ C := le_max_left _ _
  have hCΔ : Δ + 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := by linarith
  obtain ⟨c, hc, E, hE⟩ := hD C hCpos
  obtain ⟨n₀, hn₀pos, hn₀⟩ := exists_two_le_mul_two_pow hc
  set E' : ℝ := ∑ p ∈ range (P ^ n₀ + 1), |E p| with hE'
  set M : ℝ := max E' (∑ j ∈ range n₀, |T.width j|) with hM
  by_contra hunb
  have hunb' : ∀ B : ℝ, ∃ k, B < T.width k := by
    intro B
    by_contra hB
    push_neg at hB
    exact hunb ⟨B, hB⟩
  have hex : ∃ m, M < T.width m := hunb' M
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
      unfold Amplifies at hA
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
      unfold Jumps at hJ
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

/-- **Period-independent threshold form of Lemma D.** For every `C` there are `c > 0` and a
threshold `Θ` such that for every pair of levels the degeneration is at most `Θ`, or the
amplification `c p W_{k+n} ≤ W_k` holds, or the degeneration jumps by `C`. This is the abstract
analogue of the statement that the threshold `M(p)` of Kahn's theorem on the loss of horizontal
weight does not depend on the relative period `p`; the module models widths only, and not Kahn's
maps, geodesics or the uniformity across maps. -/
def UniformThreshold : Prop :=
  ∀ C : ℝ, 0 < C → ∃ c Θ : ℝ, 0 < c ∧ 0 ≤ Θ ∧ ∀ k n,
    T.width (k + n) ≤ Θ ∨ c * (T.period k n : ℝ) * T.width (k + n) ≤ T.width k ∨
      T.Jumps C (k + n)

/-- **A linear additive error is the same as a period-independent threshold.** Lemma D asks that
the threshold of Kahn's theorem be independent of the period; the multiplicative constant is
already absolute there. -/
theorem linearDichotomy_iff_uniformThreshold : T.LinearDichotomy ↔ T.UniformThreshold := by
  constructor
  · intro h C hC
    obtain ⟨c, hc, A, hA, hamp⟩ := h C hC
    refine ⟨c / 2, 2 * A / c, by positivity, by positivity, fun k n => ?_⟩
    rcases hamp k n with h1 | h1
    · by_cases hW : T.width (k + n) ≤ 2 * A / c
      · exact Or.inl hW
      · right; left
        push_neg at hW
        have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
        have h2 : 2 * A < T.width (k + n) * c := (div_lt_iff₀ hc).1 hW
        unfold WidthTower.Amplifies at h1
        simp only at h1
        nlinarith [mul_nonneg hp (le_of_lt (sub_pos.2 h2))]
    · exact Or.inr (Or.inr h1)
  · intro h C hC
    obtain ⟨c, Θ, hc, hΘ, hth⟩ := h C hC
    refine ⟨c, hc, c * Θ, by positivity, fun k n => ?_⟩
    have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
    have hWk := T.width_pos k
    rcases hth k n with h1 | h1 | h1
    · left
      unfold WidthTower.Amplifies
      simp only
      nlinarith [mul_nonneg hp (mul_nonneg hc.le (sub_nonneg.2 h1))]
    · left
      unfold WidthTower.Amplifies
      simp only
      nlinarith [mul_nonneg hp (mul_nonneg hc.le hΘ)]
    · exact Or.inr h1

/-- **Super-optimism** (Kahn–Kapiamba–Lyubich, arXiv:2606.27272, §3): amplification by every
factor `M`, with a threshold independent of the relative period (only the period must be
large). -/
def SuperOptimistic : Prop :=
  ∀ C M : ℝ, 0 < C → 0 < M → ∃ (Θ : ℝ) (p₀ : ℕ), ∀ k n, p₀ ≤ T.period k n → Θ ≤ T.width (k + n) →
    M * T.width (k + n) ≤ T.width k ∨ T.Jumps C (k + n)

/-- The period-independent threshold form implies super-optimism. -/
theorem UniformThreshold.superOptimistic {T : WidthTower} (h : T.UniformThreshold) :
    T.SuperOptimistic := by
  intro C M hC hM
  obtain ⟨c, Θ, hc, hΘ, hth⟩ := h C hC
  obtain ⟨p₀, hp₀⟩ := exists_nat_ge (M / c)
  refine ⟨Θ + 1, p₀, fun k n hp hW => ?_⟩
  rcases hth k n with h1 | h1 | h1
  · exact absurd h1 (by linarith)
  · left
    have hWpos := T.width_pos (k + n)
    have hpc : M ≤ c * (T.period k n : ℝ) := by
      have : (p₀ : ℝ) ≤ (T.period k n : ℝ) := by exact_mod_cast hp
      have h2 : M / c ≤ (T.period k n : ℝ) := hp₀.trans this
      have := (div_le_iff₀ hc).1 h2
      linarith
    calc M * T.width (k + n) ≤ c * (T.period k n : ℝ) * T.width (k + n) :=
          mul_le_mul_of_nonneg_right hpc hWpos.le
      _ ≤ T.width k := h1
  · exact Or.inr h1

/-- **A priori bounds from super-optimism and a jump cap** (the abstract content of Lemma A of
Kahn–Kapiamba–Lyubich): at the level `m` where the degeneration is maximal on `[0, m₁]`,
amplification by `2` at a distance `n₀` is impossible, and a jump lands below the ceiling. -/
theorem aPrioriBounds_of_superOptimistic {C₀ B₀ : ℝ} (hC : 0 < C₀) (hJ : T.JumpCap C₀ B₀)
    (hS : T.SuperOptimistic) : T.APrioriBounds := by
  obtain ⟨Θ, p₀, hΘ⟩ := hS C₀ 2 hC two_pos
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, p₀ ≤ 2 ^ n₀ := ⟨p₀, (Nat.lt_two_pow_self).le⟩
  set B : ℝ := max (max (∑ j ∈ range n₀, T.width j) Θ) (B₀ / C₀) with hB
  refine ⟨B, fun m₁ => ?_⟩
  by_contra hlt
  push_neg at hlt
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (range (m₁ + 1)) T.width ⟨0, by simp⟩
  have hm1 : m ≤ m₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hWm : B < T.width m := lt_of_lt_of_le hlt (hmax m₁ (by simp))
  have hle : ∀ j ≤ m₁, T.width j ≤ T.width m := fun j hj => hmax j (by simp; omega)
  have hn : n₀ ≤ m := by
    by_contra hcon
    push_neg at hcon
    have : T.width m ≤ ∑ j ∈ range n₀, T.width j :=
      Finset.single_le_sum (fun j _ => (T.width_pos j).le) (Finset.mem_range.2 hcon)
    have : (∑ j ∈ range n₀, T.width j) ≤ B := le_max_of_le_left (le_max_left _ _)
    linarith
  obtain ⟨k, rfl⟩ : ∃ k, m = k + n₀ := ⟨m - n₀, by omega⟩
  have hper : p₀ ≤ T.period k n₀ := hn₀.trans (T.two_pow_le_period k n₀)
  have hΘm : Θ ≤ T.width (k + n₀) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hWm.le
  rcases hΘ k n₀ hper hΘm with h1 | h1
  · have := hle k (by omega)
    have hpos := T.width_pos (k + n₀)
    linarith
  · have h2 := hJ (k + n₀) (by simpa [WidthTower.Jumps] using
      (show T.Jumps C₀ (k + n₀) from h1))
    have h3 : T.width (k + n₀) ≤ B₀ / C₀ := by
      rw [le_div_iff₀ hC]
      unfold WidthTower.Jumps at h1
      linarith
    have : B₀ / C₀ ≤ B := le_max_right _ _
    linarith

/-- A priori bounds give the linear dichotomy: the amplification holds at every pair, with the
constant `1` and the error `A p`, `A` a bound of the degeneration. So Lemma D cannot fail unless
the a priori bounds do. -/
theorem APrioriBounds.linearDichotomy {T : WidthTower} (h : T.APrioriBounds) :
    T.LinearDichotomy := by
  obtain ⟨B, hB⟩ := h
  intro C hC
  refine ⟨1, one_pos, max B 0, le_max_right _ _, fun k n => Or.inl ?_⟩
  unfold Amplifies
  have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
  have h1 : T.width (k + n) ≤ max B 0 := (hB (k + n)).trans (le_max_left _ _)
  have h2 := T.width_pos k
  nlinarith [mul_nonneg hp (sub_nonneg.2 h1)]

/-- The cap on the jumps is a growth bound with a ceiling: the degeneration of the next level is
at most the larger of the ceiling `B` and `Δ` times the degeneration of the level. For `B = 0` it
is a one-step contraction with the factor `Δ`, and the cap is the weakening of it that allows any
value below the ceiling. -/
theorem exists_jumpCap_iff :
    (∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀) ↔
      ∃ Δ B : ℝ, ∀ m, T.width (m + 1) ≤ max B (Δ * T.width m) := by
  constructor
  · rintro ⟨C₀, B₀, hC, hJ⟩
    refine ⟨C₀, B₀, fun m => ?_⟩
    by_cases hj : T.Jumps C₀ m
    · exact (hJ m hj).trans (le_max_left _ _)
    · unfold Jumps at hj
      exact (not_le.1 hj).le.trans (le_max_right _ _)
  · rintro ⟨Δ, B, h⟩
    refine ⟨|Δ| + 1, B, by positivity, fun m hj => ?_⟩
    have hw := T.width_pos m
    unfold Jumps at hj
    have h1 : Δ * T.width m < (|Δ| + 1) * T.width m := by
      have : Δ < |Δ| + 1 := lt_of_le_of_lt (le_abs_self Δ) (by linarith)
      exact mul_lt_mul_of_pos_right this hw
    rcases le_max_iff.1 (h m) with hB | hΔ
    · exact hB
    · exact absurd (hj.trans hΔ) (not_le.2 h1)

end WidthTower

/-- **The abstract record lemma.** If whenever `w n > C` (with `n ≥ N`) some earlier index in the
window `[n - N, n)` has a value at least twice as large, then `w` is bounded. -/
theorem bounded_of_exists_double_window (w : ℕ → ℝ) (N : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n, N ≤ n → C < w n → ∃ m, n - N ≤ m ∧ m < n ∧ 2 * w n ≤ w m) :
    ∃ B : ℝ, ∀ n, w n ≤ B := by
  have key : ∀ n, C < w n → ∃ j, j < N ∧ 2 ^ (n / N) * w n ≤ w j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      by_cases hnN : n < N
      · refine ⟨n, hnN, ?_⟩
        rw [Nat.div_eq_of_lt hnN]
        simp
      · push_neg at hnN
        obtain ⟨m, hm1, hm2, hm3⟩ := h n hnN hn
        have hwn : 0 < w n := lt_of_le_of_lt hC hn
        have hwm : C < w m := by linarith
        obtain ⟨j, hjN, hj⟩ := ih m hm2 hwm
        refine ⟨j, hjN, ?_⟩
        have hN : 0 < N := by
          rcases Nat.eq_zero_or_pos N with h0 | h0
          · subst h0
            simp at hm1
            omega
          · exact h0
        have hdiv : n / N ≤ m / N + 1 := by
          have h1 : n / N ≤ (m + N) / N := Nat.div_le_div_right (by omega)
          rw [Nat.add_div_right m hN] at h1
          exact h1
        have hpow : (2 : ℝ) ^ (n / N) ≤ 2 ^ (m / N) * 2 := by
          calc (2 : ℝ) ^ (n / N) ≤ 2 ^ (m / N + 1) := pow_le_pow_right₀ (by norm_num) hdiv
            _ = 2 ^ (m / N) * 2 := pow_succ _ _
        calc 2 ^ (n / N) * w n ≤ (2 ^ (m / N) * 2) * w n := by
              exact mul_le_mul_of_nonneg_right hpow hwn.le
          _ = 2 ^ (m / N) * (2 * w n) := by ring
          _ ≤ 2 ^ (m / N) * w m := by
              exact mul_le_mul_of_nonneg_left hm3 (by positivity)
          _ ≤ w j := hj
  refine ⟨max C (∑ j ∈ Finset.range N, |w j|), fun n => ?_⟩
  by_cases hn : C < w n
  · obtain ⟨j, hjN, hj⟩ := key n hn
    have hwn : 0 < w n := lt_of_le_of_lt hC hn
    have h1 : w n ≤ 2 ^ (n / N) * w n := by
      have : (1 : ℝ) ≤ 2 ^ (n / N) := one_le_pow₀ (by norm_num)
      nlinarith
    have h2 : w j ≤ ∑ i ∈ Finset.range N, |w i| :=
      (le_abs_self _).trans
        (Finset.single_le_sum (f := fun i => |w i|) (fun i _ => abs_nonneg _)
          (Finset.mem_range.mpr hjN))
    exact le_trans (le_trans h1 hj) (le_trans h2 (le_max_right _ _))
  · exact le_trans (not_lt.mp hn) (le_max_left _ _)

end

end MLC.Research
