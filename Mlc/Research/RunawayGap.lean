import Mlc.Research.RecordArgument
import Mlc.Research.Problem43
import Mlc.Research.Problem44
import Mathlib.Probability.StrongLaw

/-!
# The gap theorem: bounded, or the degeneration runs away

`RecordArgument.lean` shows that under the linear dichotomy (Lemma D) the first level whose
degeneration exceeds a threshold must jump, and so must every level after it. The record argument
there uses this once, against a cap on the jumps at the large periods. Read by itself it is a gap
theorem for towers of arbitrary combinatorics, and the converse is immediate, so it says what
Lemma D is in the model of widths:

> **a tower has the linear dichotomy exactly when it has a priori bounds or
> `W_{k+1} / W_k → ∞`** (`WidthTower.linearDichotomy_iff_bounded_or_runaway`).

Lemma D excludes a moderately unbounded degeneration and says nothing about a runaway. What the
proof uses of the dichotomy is that at a fixed distance `n₀` the degeneration halves or jumps
(`HalvingDichotomy`); the dichotomy with an arbitrary error `E(p)` gives this when the relative
periods are bounded, so for bounded type it is the linear dichotomy
(`dichotomy_iff_linear_of_bounded`).

Given Lemma D,

* a priori bounds hold exactly when infinitely many levels grow by less than some fixed factor
  (`aPrioriBounds_iff_frequently_growth`);
* an exponential bound `W_k ≤ A Δ^k` at infinitely many levels is enough, whatever `Δ` is
  (`aPrioriBounds_of_frequently_le_pow`): the Teichmüller contraction is needed only along a
  subsequence;
* **uniform type can be replaced by type on average** (`aPrioriBounds_of_average_growth`): if the
  degeneration grows from a level to the next by at most `D k`, it is enough that the geometric
  means of the `D k` are bounded along a subsequence. For a bound of the degeneration that is
  polynomial in the period of the level this asks that the geometric means of the relative periods
  be bounded along a subsequence (`aPrioriBounds_of_period_bound`), which allows unbounded type;
* for independent identically distributed levels with `E log D < ∞` a priori bounds hold almost
  surely (`ae_aPrioriBounds_of_integrable_log`), by the strong law of large numbers;
* **sparse thresholds** (`width_le_linear_of_sparse_thresholds`): the error `E(p)` of the dichotomy
  may be any function of the period if along the word it is at most linear in the level, `E (period
  of the window at k) ≤ B (k + 1)` (large periods are sparse compared with the error), and the
  degeneration is exponentially bounded at infinitely many levels. Then `W_k ≤ B' (k + 1)` and
  the moduli have a divergent sum (`not_summable_one_div_width`). `uniformities_necessary` shows
  that a superlinear error does not suffice for every word; the statement is about words whose
  large periods are sparse.

**The lemmas of the programme.** Call a tower free of runaway when infinitely many of its levels
grow by less than a fixed factor.

* Problem 4.3: given Lemma D, the jump cap (Lemma G) is equivalent to the absence of runaway
  (`Geometry.unboundedJumpCap_of_noRunaway`, `Geometry.unboundedNoRunaway_of_jumpCap`).
* Problem 4.4: given the dichotomies VD1 and VD2, the contraction VT1 and the cap VG2 together are
  equivalent to the absence of runaway of the virtual towers
  (`Geometry.virtual_lemmas_iff_noRunaway`).

So a proof of these lemmas may aim at any bound on the growth at infinitely many levels, with any
constant.

**What is not claimed.** The growth bounds `D k` and the bound polynomial in the period are
hypotheses. The sources prove the exponential bound for relative periods bounded by `p̄`, with a
base that depends on `p̄` (Dudko–Lyubich, arXiv:2309.02107, Proposition 2.7); no dependence of
the base on `p̄` is used or known here. Lemma D is open for unbounded periods, and Problems 4.3
and 4.4 stay open. The widths are abstract numbers.

The mechanism, a record that forces all later times, is a relative of the Pliss lemma of
non-uniform hyperbolicity, and the passage from uniform to averaged constants is the passage from
uniform to non-uniform hyperbolicity.
-/

namespace MLC.Research

open Finset Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

namespace WidthTower

variable (T : WidthTower)

/-- Jumps from a level on compound. -/
theorem pow_mul_width_le_of_jumps {C : ℝ} (hC : 0 ≤ C) {N : ℕ} (h : ∀ k, N ≤ k → T.Jumps C k)
    (j : ℕ) : C ^ j * T.width N ≤ T.width (N + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc C ^ (j + 1) * T.width N = C * (C ^ j * T.width N) := by ring
      _ ≤ C * T.width (N + j) := mul_le_mul_of_nonneg_left ih hC
      _ ≤ T.width (N + (j + 1)) := h (N + j) (Nat.le_add_right N j)

/-- At a fixed distance between the levels the degeneration halves, up to a constant, or jumps:
all that the record argument uses of a dichotomy. -/
def HalvingDichotomy : Prop :=
  ∀ C : ℝ, 0 < C → ∃ (n₀ : ℕ) (M : ℝ), ∀ k,
    2 * T.width (k + n₀) ≤ T.width k + M ∨ T.Jumps C (k + n₀)

/-- The linear dichotomy halves or jumps, whatever the periods are. -/
theorem LinearDichotomy.halving {T : WidthTower} (h : T.LinearDichotomy) :
    T.HalvingDichotomy := by
  intro C hC
  obtain ⟨c, hc, A, -, hE⟩ := h C hC
  obtain ⟨n₀, -, hn₀⟩ := exists_two_le_mul_two_pow hc
  exact ⟨n₀, 2 * A / c, fun k => (hE k n₀).imp (T.two_mul_le_of_amplifies hn₀) id⟩

/-- For bounded relative periods the dichotomy with any error halves or jumps: only finitely many
periods occur at a fixed distance. -/
theorem Dichotomy.halving_of_bounded {T : WidthTower} (h : T.Dichotomy) {P : ℕ}
    (hP : ∀ k, T.rel k ≤ P) : T.HalvingDichotomy := by
  intro C hC
  obtain ⟨c, hc, E, hE⟩ := h C hC
  obtain ⟨n₀, -, hn₀⟩ := exists_two_le_mul_two_pow hc
  refine ⟨n₀, ∑ p ∈ range (P ^ n₀ + 1), |E p|, fun k => (hE k n₀).imp (fun hA => ?_) id⟩
  have hp : (2 : ℝ) ^ n₀ ≤ (T.period k n₀ : ℝ) := by exact_mod_cast T.two_pow_le_period k n₀
  have h1 : 2 ≤ c * (T.period k n₀ : ℝ) := hn₀.trans (mul_le_mul_of_nonneg_left hp hc.le)
  have h2 : |E (T.period k n₀)| ≤ ∑ p ∈ range (P ^ n₀ + 1), |E p| :=
    Finset.single_le_sum (f := fun p => |E p|) (fun p _ => abs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le (T.period_le_pow hP _ _)))
  have h3 := mul_le_mul_of_nonneg_right h1 (T.width_pos (k + n₀)).le
  unfold Amplifies at hA
  linarith [le_abs_self (E (T.period k n₀))]

/-- **Runaway.** A tower that halves or jumps and has no a priori bounds jumps, from some level
on, at every level, by every factor. -/
theorem eventually_jumps_of_not_bounded (hD : T.HalvingDichotomy) (hunb : ¬ T.APrioriBounds)
    (C : ℝ) : ∀ᶠ k in atTop, T.Jumps C k := by
  set C' : ℝ := max C 2 with hC'def
  have hC2 : 2 ≤ C' := le_max_right _ _
  obtain ⟨n₀, M₀, hE⟩ := hD C' (by linarith)
  set M : ℝ := max M₀ (∑ j ∈ range n₀, |T.width j|) with hM
  have hex : ∃ m, M < T.width m := by
    by_contra hB
    push_neg at hB
    exact hunb ⟨M, hB⟩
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
      T.Jumps C' m' ∧ T.width m' < T.width (m' + 1) := by
    intro m' hn hMm hrec
    have hwpos : 0 < T.width m' := T.width_pos m'
    have hk : m' - n₀ + n₀ = m' := Nat.sub_add_cancel hn
    have hprev : T.width (m' - n₀) ≤ T.width m' := by
      rcases Nat.eq_zero_or_pos n₀ with h0 | h0
      · simp [h0]
      · exact (hrec _ (by omega)).le
    rcases hE (m' - n₀) with hA | hJ
    · exfalso
      rw [hk] at hA
      have h3 : M₀ ≤ M := le_max_left _ _
      linarith
    · rw [hk] at hJ
      refine ⟨hJ, ?_⟩
      unfold Jumps at hJ
      have := mul_le_mul_of_nonneg_right hC2 hwpos.le
      linarith
  have key : ∀ j : ℕ, M < T.width (m + j) ∧ ∀ i < m + j, T.width i < T.width (m + j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hm, fun i hi => ?_⟩
      have := hbelow i (by simpa using hi)
      simpa using lt_of_le_of_lt this hm
    | succ j ih =>
      obtain ⟨h2, h3⟩ := ih
      obtain ⟨-, h4⟩ := step (m + j) (by omega) h2 h3
      rw [← Nat.add_assoc]
      refine ⟨h2.trans h4, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact lt_trans (h3 i hlt) h4
      · rw [heq]; exact h4
  refine eventually_atTop.2 ⟨m, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hj := (step (m + j) (by omega) (key j).1 (key j).2).1
  unfold Jumps at hj ⊢
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (T.width_pos _).le).trans hj

/-- **The gap theorem.** A tower that halves or jumps has a priori bounds, or the ratio of the
degenerations of consecutive levels tends to infinity. -/
theorem aPrioriBounds_or_tendsto_ratio (hD : T.HalvingDichotomy) :
    T.APrioriBounds ∨ Tendsto (fun k => T.width (k + 1) / T.width k) atTop atTop := by
  by_cases h : T.APrioriBounds
  · exact Or.inl h
  refine Or.inr (tendsto_atTop.2 fun C => ?_)
  exact (T.eventually_jumps_of_not_bounded hD h C).mono fun k hk =>
    (le_div_iff₀ (T.width_pos k)).2 hk

/-- **What Lemma D says in the model of widths:** the tower has a priori bounds, or it runs
away. -/
theorem linearDichotomy_iff_bounded_or_runaway :
    T.LinearDichotomy ↔
      T.APrioriBounds ∨ Tendsto (fun k => T.width (k + 1) / T.width k) atTop atTop := by
  refine ⟨fun h => T.aPrioriBounds_or_tendsto_ratio h.halving, ?_⟩
  rintro (h | h)
  · exact h.linearDichotomy
  intro C _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually_ge_atTop C)
  refine ⟨1, one_pos, ∑ j ∈ range N, T.width j,
    Finset.sum_nonneg fun j _ => (T.width_pos j).le, fun k n => ?_⟩
  by_cases hk : N ≤ k + n
  · exact Or.inr ((le_div_iff₀ (T.width_pos _)).1 (hN _ hk))
  left
  have h1 : T.width (k + n) ≤ ∑ j ∈ range N, T.width j :=
    Finset.single_le_sum (fun j _ => (T.width_pos j).le) (mem_range.mpr (not_le.1 hk))
  unfold Amplifies
  have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
  have h2 := T.width_pos k
  nlinarith [mul_nonneg hp (sub_nonneg.2 h1)]

/-- For bounded relative periods the dichotomy with any error and the linear dichotomy are the
same statement. -/
theorem dichotomy_iff_linear_of_bounded {P : ℕ} (hP : ∀ k, T.rel k ≤ P) :
    T.Dichotomy ↔ T.LinearDichotomy :=
  ⟨fun h => T.linearDichotomy_iff_bounded_or_runaway.2
      (T.aPrioriBounds_or_tendsto_ratio (h.halving_of_bounded hP)),
    fun h => h.toDichotomy⟩

/-- Given Lemma D, a priori bounds hold exactly when infinitely many levels grow by less than a
fixed factor. -/
theorem aPrioriBounds_iff_frequently_growth (hD : T.LinearDichotomy) :
    T.APrioriBounds ↔ ∃ C : ℝ, ∃ᶠ k in atTop, T.width (k + 1) < C * T.width k := by
  constructor
  · rintro ⟨B, hB⟩
    refine ⟨2, fun h => ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 h
    have hj : ∀ k, N ≤ k → T.Jumps 2 k := fun k hk => not_lt.1 (hN k hk)
    obtain ⟨j, hj'⟩ := pow_unbounded_of_one_lt (B / T.width N) (one_lt_two (α := ℝ))
    have h1 := T.pow_mul_width_le_of_jumps (by norm_num : (0:ℝ) ≤ 2) hj j
    rw [div_lt_iff₀ (T.width_pos N)] at hj'
    exact absurd (hB (N + j)) (not_le.2 (hj'.trans_le h1))
  · rintro ⟨C, hC⟩
    by_contra h
    obtain ⟨k, hk, hk'⟩ := (hC.and_eventually (T.eventually_jumps_of_not_bounded hD.halving h C)).exists
    exact absurd hk (not_lt.2 hk')

/-- **An exponential bound at infinitely many levels is enough.** -/
theorem aPrioriBounds_of_frequently_le_pow (hD : T.LinearDichotomy) {A Δ : ℝ}
    (h : ∃ᶠ k in atTop, T.width k ≤ A * Δ ^ k) : T.APrioriBounds := by
  by_contra hunb
  set E : ℝ := |Δ| + 1 with hE
  have hEpos : 0 < E := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 (T.eventually_jumps_of_not_bounded hD.halving hunb (2 * E))
  obtain ⟨J, hJ⟩ :=
    pow_unbounded_of_one_lt (|A| * E ^ N / T.width N) (one_lt_two (α := ℝ))
  obtain ⟨k, hk, hkN⟩ := (h.and_eventually (eventually_ge_atTop (N + J))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N J) hkN)
  have h1 := T.pow_mul_width_le_of_jumps (by positivity : (0:ℝ) ≤ 2 * E) hN j
  have h2 : A * Δ ^ (N + j) ≤ |A| * E ^ (N + j) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith [hE]) _) (abs_nonneg _)
  have h3 : (2 ^ j * T.width N) * E ^ j ≤ (|A| * E ^ N) * E ^ j := by
    calc (2 ^ j * T.width N) * E ^ j = (2 * E) ^ j * T.width N := by rw [mul_pow]; ring
      _ ≤ |A| * E ^ (N + j) := h1.trans (hk.trans h2)
      _ = (|A| * E ^ N) * E ^ j := by rw [pow_add]; ring
  have h4 : 2 ^ j * T.width N ≤ |A| * E ^ N := le_of_mul_le_mul_right h3 (pow_pos hEpos j)
  have h5 : (2 : ℝ) ^ J ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_lt_iff₀ (T.width_pos N)] at hJ
  have h6 := mul_le_mul_of_nonneg_right h5 (T.width_pos N).le
  linarith

/-- **Type on average.** If the degeneration grows from the level `k` to the next by at most the
factor `D k`, and the geometric means of the `D k` are bounded along a subsequence, then the
linear dichotomy gives a priori bounds. -/
theorem aPrioriBounds_of_average_growth (hD : T.LinearDichotomy) {D : ℕ → ℝ} (hDpos : ∀ k, 0 < D k)
    (hg : ∀ k, T.width (k + 1) ≤ D k * T.width k) {L : ℝ}
    (hL : ∃ᶠ n in atTop, ∑ k ∈ range n, Real.log (D k) ≤ L * n) : T.APrioriBounds := by
  have hprod : ∀ n, T.width n ≤ T.width 0 * ∏ k ∈ range n, D k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc T.width (n + 1) ≤ D n * T.width n := hg n
        _ ≤ D n * (T.width 0 * ∏ k ∈ range n, D k) :=
          mul_le_mul_of_nonneg_left ih (hDpos n).le
        _ = T.width 0 * ∏ k ∈ range (n + 1), D k := by rw [prod_range_succ]; ring
  refine T.aPrioriBounds_of_frequently_le_pow hD (A := T.width 0) (Δ := Real.exp L)
    (hL.mono fun n hn => (hprod n).trans (mul_le_mul_of_nonneg_left ?_ (T.width_pos 0).le))
  have : ∏ k ∈ range n, D k = Real.exp (∑ k ∈ range n, Real.log (D k)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun k _ => (Real.exp_log (hDpos k)).symm
  rw [this, ← Real.exp_nat_mul, mul_comm (n : ℝ) L]
  exact Real.exp_le_exp.2 hn

/-- **Relative periods bounded on average.** If the degeneration of a level is at most polynomial
in its period, and the periods are at most `L ^ n` at infinitely many levels `n` (the geometric
means of the relative periods are bounded along a subsequence), the linear dichotomy gives a priori
bounds. Bounded type is the case in which every relative period is at most `L`. -/
theorem aPrioriBounds_of_period_bound (hD : T.LinearDichotomy) {A L : ℝ} {β : ℕ}
    (hW : ∀ k, T.width k ≤ A * (T.period 0 k : ℝ) ^ β)
    (hL : ∃ᶠ n in atTop, (T.period 0 n : ℝ) ≤ L ^ n) : T.APrioriBounds := by
  refine T.aPrioriBounds_of_frequently_le_pow hD (A := |A|) (Δ := L ^ β)
    (hL.mono fun n hn => ?_)
  calc T.width n ≤ A * (T.period 0 n : ℝ) ^ β := hW n
    _ ≤ |A| * (T.period 0 n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |A| * (L ^ n) ^ β :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn β) (abs_nonneg _)
    _ = |A| * (L ^ β) ^ n := by rw [← pow_mul, ← pow_mul, Nat.mul_comm n β]

/-- The amplification with an arbitrary error, at a distance with `2 ≤ c 2^{n₀}`, halves the
degeneration up to the error. -/
theorem two_mul_le_of_amplifies_of_two_le {c : ℝ} {E : ℕ → ℝ} {k n : ℕ}
    (hc : 0 < c) (hn : 2 ≤ c * 2 ^ n) (h : T.Amplifies c E k n) :
    2 * T.width (k + n) ≤ T.width k + E (T.period k n) := by
  have hp : (2 : ℝ) ^ n ≤ (T.period k n : ℝ) := by exact_mod_cast T.two_pow_le_period k n
  have h1 : 2 ≤ c * (T.period k n : ℝ) := hn.trans (mul_le_mul_of_nonneg_left hp hc.le)
  have h2 := mul_le_mul_of_nonneg_right h1 (T.width_pos (k + n)).le
  unfold Amplifies at h
  linarith

/-- **Sparse thresholds: any error of the dichotomy, linear growth of the degeneration.** Let the
dichotomy hold at the factor `C ≥ 2` with constants `c`, `E`, and let `n₀` satisfy
`2 ≤ c 2^{n₀}`. Suppose the error is at most `B (k + 1)` at the period of the window that begins
at the level `k` (the large periods are sparse along the word, whatever the function `E` is), and
that `W_n ≤ A Δ^n` at infinitely many levels `n` with `Δ < C`. Then `W_k ≤ B' (k + 1)` for all
`k`. The moduli `1 / W_k` then have a divergent sum. A uniform error is not needed, only an error
that is linear in the level along the word. -/
theorem width_le_linear_of_sparse_thresholds {C c : ℝ} {E : ℕ → ℝ} {n₀ : ℕ} {B A Δ : ℝ}
    (hc : 0 < c) (hn₀ : 2 ≤ c * 2 ^ n₀) (hC : 2 ≤ C) (hΔ : 0 < Δ) (hΔC : Δ < C)
    (hD : ∀ k n, T.Amplifies c E k n ∨ T.Jumps C (k + n))
    (hB : ∀ k, E (T.period k n₀) ≤ B * ((k : ℝ) + 1))
    (hexp : ∃ᶠ n in atTop, T.width n ≤ A * Δ ^ n) :
    ∃ B' : ℝ, 0 < B' ∧ ∀ k, T.width k ≤ B' * ((k : ℝ) + 1) := by
  set S : ℝ := ∑ j ∈ range n₀, T.width j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => (T.width_pos j).le
  set B' : ℝ := 2 * |B| + S + 1 with hB'
  have hB'pos : 0 < B' := by positivity
  refine ⟨B', hB'pos, ?_⟩
  by_contra hbad
  push_neg at hbad
  have hex : ∃ m : ℕ, B' * ((m : ℝ) + 1) < T.width m := by
    obtain ⟨k, hk⟩ := hbad
    exact ⟨k, hk⟩
  classical
  set m := Nat.find hex with hmdef
  have hm : B' * ((m : ℝ) + 1) < T.width m := Nat.find_spec hex
  have hbelow : ∀ i < m, T.width i ≤ B' * ((i : ℝ) + 1) := by
    intro i hi
    have := Nat.find_min hex hi
    push_neg at this
    exact this
  have hmn : n₀ ≤ m := by
    by_contra hlt
    push_neg at hlt
    have h1 : T.width m ≤ S :=
      Finset.single_le_sum (f := T.width) (fun j _ => (T.width_pos j).le) (mem_range.mpr hlt)
    have h2 : S ≤ B' * ((m : ℝ) + 1) := by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith [abs_nonneg B]
    linarith
  have hcast : ∀ j : ℕ, (0 : ℝ) ≤ j := fun j => Nat.cast_nonneg j
  -- the invariant: a level above the line, below which every level is smaller
  have step : ∀ r : ℕ, B' * ((r : ℝ) + 1) < T.width r → (∀ i ≤ r, T.width i ≤ T.width r) →
      n₀ ≤ r → T.Jumps C r := by
    intro r hr hmax hn
    have hk : r - n₀ + n₀ = r := Nat.sub_add_cancel hn
    rcases hD (r - n₀) n₀ with hA | hJ
    · exfalso
      have h1 := T.two_mul_le_of_amplifies_of_two_le hc hn₀ hA
      rw [hk] at h1
      have h2 := hB (r - n₀)
      have h3 : ((r - n₀ : ℕ) : ℝ) ≤ r := Nat.cast_le.2 (Nat.sub_le r n₀)
      have h4 := hmax (r - n₀) (Nat.sub_le r n₀)
      have h5 : B * (((r - n₀ : ℕ) : ℝ) + 1) ≤ |B| * ((r : ℝ) + 1) := by
        calc B * (((r - n₀ : ℕ) : ℝ) + 1) ≤ |B| * (((r - n₀ : ℕ) : ℝ) + 1) :=
              mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
          _ ≤ |B| * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg B)
      have h6 : 2 * |B| * ((r : ℝ) + 1) ≤ B' * ((r : ℝ) + 1) := by
        nlinarith [hcast r]
      nlinarith [abs_nonneg B]
    · rw [hk] at hJ
      exact hJ
  have key : ∀ j : ℕ, B' * (((m + j : ℕ) : ℝ) + 1) < T.width (m + j) ∧
      (∀ i ≤ m + j, T.width i ≤ T.width (m + j)) ∧ C ^ j * T.width m ≤ T.width (m + j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hm, fun i hi => ?_, by simp⟩
      rcases Nat.lt_or_ge i m with hlt | hge
      · have := hbelow i hlt
        have h2 : B' * ((i : ℝ) + 1) ≤ B' * ((m : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by have : (i : ℝ) ≤ m := Nat.cast_le.2 hlt.le; linarith)
            hB'pos.le
        simpa using this.trans (h2.trans hm.le)
      · have : i = m := le_antisymm (by simpa using hi) hge
        simp [this]
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hjump := step (m + j) h1 h2 (by omega)
      unfold Jumps at hjump
      have hpos := T.width_pos (m + j)
      have e : m + (j + 1) = m + j + 1 := by omega
      rw [e]
      have hC1 : T.width (m + j) ≤ T.width (m + j + 1) := by
        have := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ C) hpos.le
        linarith
      refine ⟨?_, fun i hi => ?_, ?_⟩
      · have h4 : 2 * T.width (m + j) ≤ C * T.width (m + j) :=
          mul_le_mul_of_nonneg_right hC hpos.le
        have h5 : B' * (((m + j : ℕ) : ℝ) + 2) ≤ 2 * (B' * (((m + j : ℕ) : ℝ) + 1)) := by
          nlinarith [mul_nonneg hB'pos.le (hcast (m + j))]
        have h6 : ((m + j + 1 : ℕ) : ℝ) = ((m + j : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [h6]
        have h7 : B' * (((m + j : ℕ) : ℝ) + 1 + 1) = B' * (((m + j : ℕ) : ℝ) + 2) := by ring
        rw [h7]
        linarith
      · rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with hlt | heq
        · exact (h2 i (by omega)).trans hC1
        · rw [heq]
      · calc C ^ (j + 1) * T.width m = C * (C ^ j * T.width m) := by ring
          _ ≤ C * T.width (m + j) := mul_le_mul_of_nonneg_left h3 (by linarith)
          _ ≤ T.width (m + j + 1) := hjump
  have hWm : 0 < T.width m := T.width_pos m
  have hr : 1 < C / Δ := by rw [one_lt_div hΔ]; exact hΔC
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (A * Δ ^ m / T.width m) hr
  obtain ⟨n, hn, hnJ⟩ := (hexp.and_eventually (eventually_ge_atTop (m + J))).exists
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right m J) hnJ)
  have hΔj : 0 < Δ ^ j := pow_pos hΔ j
  have hΔJ : 0 < Δ ^ J := pow_pos hΔ J
  have h1 : C ^ j * T.width m ≤ T.width (m + j) := (key j).2.2
  have hJ' : A * Δ ^ m * Δ ^ J < C ^ J * T.width m := by
    rw [div_pow, div_lt_div_iff₀ hWm hΔJ] at hJ
    exact hJ
  have h5 : C ^ J * Δ ^ j ≤ C ^ j * Δ ^ J := by
    have h := pow_le_pow_right₀ hr.le (show J ≤ j by omega)
    rw [div_pow, div_pow, div_le_div_iff₀ hΔJ hΔj] at h
    exact h
  have h8 : C ^ j * T.width m ≤ A * Δ ^ m * Δ ^ j := by
    have h7 : A * Δ ^ (m + j) = A * Δ ^ m * Δ ^ j := by rw [pow_add]; ring
    rw [← h7]
    exact h1.trans hn
  have hcontra : A * Δ ^ m * Δ ^ J * Δ ^ j < A * Δ ^ m * Δ ^ J * Δ ^ j :=
    calc A * Δ ^ m * Δ ^ J * Δ ^ j < C ^ J * T.width m * Δ ^ j :=
          mul_lt_mul_of_pos_right hJ' hΔj
      _ = (C ^ J * Δ ^ j) * T.width m := by ring
      _ ≤ (C ^ j * Δ ^ J) * T.width m := mul_le_mul_of_nonneg_right h5 hWm.le
      _ = Δ ^ J * (C ^ j * T.width m) := by ring
      _ ≤ Δ ^ J * (A * Δ ^ m * Δ ^ j) := mul_le_mul_of_nonneg_left h8 hΔJ.le
      _ = A * Δ ^ m * Δ ^ J * Δ ^ j := by ring
  exact lt_irrefl _ hcontra

/-- **The sum of the moduli diverges** when the degeneration grows at most linearly. -/
theorem not_summable_one_div_width {B' : ℝ} (hB' : 0 < B')
    (h : ∀ k, T.width k ≤ B' * ((k : ℝ) + 1)) : ¬ Summable fun k => 1 / T.width k := by
  intro hs
  have hs' : Summable fun k : ℕ => 1 / (B' * ((k : ℝ) + 1)) :=
    hs.of_nonneg_of_le (fun k => by positivity) fun k =>
      one_div_le_one_div_of_le (T.width_pos k) (h k)
  have h2 : Summable fun k : ℕ => 1 / ((k : ℝ) + 1) := by
    have := hs'.mul_left B'
    refine this.congr fun k => ?_
    field_simp
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 (by simpa using h2))

end WidthTower

/-- **Almost sure a priori bounds for independent levels.** Let the logarithms `X k` of the growth
bounds be pairwise independent, identically distributed and integrable (`E log D < ∞`; no bound on
the type). Then almost surely every tower that grows by at most `exp (X k)` from the level `k` to
the next and satisfies the linear dichotomy has a priori bounds. -/
theorem ae_aPrioriBounds_of_integrable_log {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    (X : ℕ → Ω → ℝ) (hint : Integrable (X 0) μ)
    (hindep : Pairwise fun i j => IndepFun (X i) (X j) μ)
    (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, ∀ T : WidthTower, (∀ k, T.width (k + 1) ≤ Real.exp (X k ω) * T.width k) →
      T.LinearDichotomy → T.APrioriBounds := by
  filter_upwards [strong_law_ae_real X hint hindep hident] with ω hω T hg hD
  refine T.aPrioriBounds_of_average_growth hD (D := fun k => Real.exp (X k ω))
    (fun k => Real.exp_pos _) hg (L := (∫ a, X 0 a ∂μ) + 1) (Eventually.frequently ?_)
  filter_upwards [hω.eventually_lt_const (lt_add_one _), eventually_gt_atTop 0] with n hn hn0
  simp only [Real.log_exp]
  exact ((div_lt_iff₀ (Nat.cast_pos.2 hn0)).1 hn).le

namespace Geometry

variable (G : Geometry)

/-- **No runaway.** At a parameter of the class of unbounded satellite type infinitely many levels
grow by less than a fixed factor. -/
def UnboundedNoRunaway : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet →
    G.cls c = .unboundedSatellite →
      ∃ T, G.tower c = some T ∧ ∃ C : ℝ, ∃ᶠ k in atTop, T.width (k + 1) < C * T.width k

/-- The jump cap excludes the runaway: this half needs no dichotomy. -/
theorem unboundedNoRunaway_of_jumpCap (hG : G.UnboundedJumpCap) : G.UnboundedNoRunaway := by
  intro c hc hi hcls
  obtain ⟨T, hT, P₀, C₀, B₀, -, hL⟩ := hG c hc hi hcls
  obtain ⟨T', hT', hunb⟩ := G.unboundedSatellite_spec c hcls
  rw [Option.some.inj (hT'.symm.trans hT)] at hunb
  refine ⟨T, hT, max C₀ 2, fun h => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hj : ∀ k, N ≤ k → T.Jumps (max C₀ 2) k := fun k hk => not_lt.1 (hN k hk)
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (B₀ / T.width N) (one_lt_two (α := ℝ))
  obtain ⟨k, hk, hkP⟩ := T.exists_large_rel_ge hunb P₀ (N + J)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N J) hk)
  have hjump : T.Jumps C₀ (N + j) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (T.width_pos _).le).trans
      (hj _ (Nat.le_add_right N j))
  have hcap := hL (N + j) hkP hjump
  have h1 := T.pow_mul_width_le_of_jumps (le_trans zero_le_two (le_max_right C₀ 2)) hj (j + 1)
  have h2 : (2 : ℝ) ^ J ≤ max C₀ 2 ^ (j + 1) :=
    (pow_le_pow_right₀ (by norm_num) (by omega : J ≤ j + 1)).trans
      (pow_le_pow_left₀ zero_le_two (le_max_right _ _) _)
  rw [div_lt_iff₀ (T.width_pos N)] at hJ
  have h3 := mul_le_mul_of_nonneg_right h2 (T.width_pos N).le
  have e : N + j + 1 = N + (j + 1) := by omega
  rw [e] at hcap
  linarith

/-- **Given Lemma D, Lemma G follows from the absence of runaway.** -/
theorem unboundedJumpCap_of_noRunaway (hR : G.UnboundedNoRunaway) (hD : G.UnboundedDichotomy) :
    G.UnboundedJumpCap := by
  intro c hc hi hcls
  obtain ⟨T, hT, hfr⟩ := hR c hc hi hcls
  obtain ⟨T', hT', hDich⟩ := hD c hc hi hcls
  rw [Option.some.inj (hT'.symm.trans hT)] at hDich
  obtain ⟨B, hB⟩ := (T.aPrioriBounds_iff_frequently_growth hDich).2 hfr
  exact ⟨T, hT, 0, 1, B, one_pos, fun m _ _ => hB (m + 1)⟩

/-- **No runaway of the virtual towers.** At a parameter of either virtual subcase infinitely many
virtual levels grow by less than a fixed factor. -/
def VirtualNoRunaway : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet → G.IsVirtual c →
    ∃ T, G.vtower c = some T ∧ ∃ C : ℝ, ∃ᶠ k in atTop, T.width (k + 1) < C * T.width k

/-- Given VD1 and VD2, a virtual tower without runaway has a priori bounds. -/
theorem virtual_aPrioriBounds_of_noRunaway (hR : G.VirtualNoRunaway) (hD1 : G.VirtualDichotomy)
    (hD2 : G.VirtualLinearDichotomy) {c : ℂ} (hc : c ∈ MLC.Quadratic.MandelbrotSet)
    (hi : c ∉ interior MLC.Quadratic.MandelbrotSet) (hv : G.IsVirtual c) :
    ∃ T, G.vtower c = some T ∧ T.APrioriBounds := by
  obtain ⟨T, hT, hfr⟩ := hR c hc hi hv
  have hlin : T.LinearDichotomy := by
    rcases hv with h1 | h2
    · obtain ⟨T1, hT1, P, hP⟩ := G.virtualBounded_spec c h1
      obtain ⟨T2, hT2, hDich⟩ := hD1 c hc hi h1
      rw [Option.some.inj (hT1.symm.trans hT)] at hP
      rw [Option.some.inj (hT2.symm.trans hT)] at hDich
      exact (T.dichotomy_iff_linear_of_bounded hP).1 hDich
    · obtain ⟨T2, hT2, hDich⟩ := hD2 c hc hi h2
      rw [Option.some.inj (hT2.symm.trans hT)] at hDich
      exact hDich
  exact ⟨T, hT, (T.aPrioriBounds_iff_frequently_growth hlin).2 hfr⟩

/-- **Given the dichotomies, the contraction and the cap of Problem 4.4 are one statement:** the
virtual towers do not run away. -/
theorem virtual_lemmas_iff_noRunaway (hD1 : G.VirtualDichotomy)
    (hD2 : G.VirtualLinearDichotomy) :
    G.VirtualTeichmuller ∧ G.VirtualJumpCap ↔ G.VirtualNoRunaway := by
  constructor
  · rintro ⟨hT1, hG2⟩ c hc hi hv
    obtain ⟨B, -, T, hT, hB⟩ := G.virtual_hasBound hT1 hD1 hG2 hD2 hc hi hv
    have hlin := (show T.APrioriBounds from ⟨B, hB⟩).linearDichotomy
    exact ⟨T, hT, (T.aPrioriBounds_iff_frequently_growth hlin).1 ⟨B, hB⟩⟩
  · intro hR
    constructor
    · intro c hc hi hv T hT _
      obtain ⟨T', hT', B, hB⟩ := G.virtual_aPrioriBounds_of_noRunaway hR hD1 hD2 hc hi hv
      rw [Option.some.inj (hT'.symm.trans hT)] at hB
      exact ⟨B, 1, one_pos, fun k => by simpa using hB k⟩
    · intro c hc hi hcls
      obtain ⟨T, hT, B, hB⟩ :=
        G.virtual_aPrioriBounds_of_noRunaway hR hD1 hD2 hc hi (Or.inr hcls)
      exact ⟨T, hT, 0, 1, B, one_pos, fun m _ _ => hB (m + 1)⟩

end Geometry

end

end MLC.Research
