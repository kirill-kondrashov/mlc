import Mlc.Research.RunawayGap
import Mlc.Research.FastSatellite
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.IdentDistrib

/-!
# Bounded windows: a priori bounds for almost every and for generic satellite words

The proof of Proposition 2.7 of Dudko–Lyubich (arXiv:2309.02107) builds the hybrid conjugacy
level by level: one compactness constant for the step from the level `k` to `k + 1`, and the
constant depends only on a *finite window* of the combinatorics around that step, because it is
the dilatation of a quasiconformal conjugacy on a compact piece of the Mandelbrot set that stays
away from the cusp of the maximal copy (for a satellite copy the next letter decides how close to
the cusp the parameter lies). The statement is stated for a bound `p̄` of all the periods only
because a bound makes the set of windows finite.

**The hypothesis.** `WindowGrowth m`: for every `P` the growth `W_{k+1} ≤ C·W_k` holds, with a
constant `C = C_P`, at every level `k` whose `m` relative periods `rel k, …, rel (k+m-1)` are all at
most `P`. This is the window-local form of the published exponential bound. For `m = 1` it is the
growth by a function of the single period, for `m = 2` of two adjacent periods (the period at the
level and the next one, which controls the distance to the cusp).

**What follows, given Lemma D (the linear dichotomy).**

* A tower with infinitely many levels whose window is bounded has a priori bounds
  (`aPrioriBounds_of_frequently_bounded_window`). Equivalently (`eventually_unbounded_window_…`):
  a tower without a priori bounds has, for every `P`, from some level on only windows with a
  period above `P`. Combined with the gap theorem (`RunawayGap.lean`), the degeneration of such a
  tower runs away and every window contains a large period.
* If the relative periods are independent random variables that are not concentrated at infinity
  (some `P` carries a probability at least `δ > 0` at every level; this holds for every law on the
  periods if they are identically distributed), then almost surely a priori bounds hold
  (`ae_aPrioriBounds_of_independent_periods`, the second Borel–Cantelli lemma on disjoint blocks
  of two levels). No moment of the law is needed. This replaces the moment condition
  `E log D < ∞` of the strong-law version (`ae_aPrioriBounds_of_integrable_log`) by the
  window-local growth.
* In the Baire space of words over a discrete set `S` of windows with a period function `ρ`, the
  words with infinitely many bounded windows form a residual set
  (`boundedWindows_mem_residual`), and so do the words whose nest of copies shrinks, so a generic
  word has both properties (`generic_shrinking_and_bounded_windows`).

**What it does not give.** The two hypotheses are exactly the unproved dynamical input: Lemma D
for towers of unbounded relative periods and the window-local Teichmüller growth for a window of
*unbounded* periods (the published theorems fix the bound `p̄`). The remaining words are those in
which every window contains a large period: these are the words of the (measure zero, meagre)
set that this file isolates, and the pseudo-Siegel bounds of Problem 4.3 are needed there.
-/

namespace MLC.Research

open Set Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

namespace WidthTower

variable (T : WidthTower)

/-- **Window-local growth.** For every bound `P` there is a constant `C` such that the degeneration
grows by at most the factor `C` from the level `k` to the next whenever the `m` relative periods
from the level `k` on are at most `P` (the compactness constant of the published proof, for a
finite set of windows). -/
def WindowGrowth (m : ℕ) : Prop :=
  ∀ P : ℕ, ∃ C : ℝ, ∀ k, (∀ j < m, T.rel (k + j) ≤ P) → T.width (k + 1) ≤ C * T.width k

variable {T}

/-- **Infinitely many bounded windows give a priori bounds.** Given the linear dichotomy and the
window-local growth, a tower with infinitely many levels whose window of `m` periods is bounded
has a priori bounds. -/
theorem aPrioriBounds_of_frequently_bounded_window {m : ℕ} (hD : T.LinearDichotomy)
    (hG : T.WindowGrowth m) (h : ∃ P : ℕ, ∃ᶠ k in atTop, ∀ j < m, T.rel (k + j) ≤ P) :
    T.APrioriBounds := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨C, hC⟩ := hG P
  refine (T.aPrioriBounds_iff_frequently_growth hD).2 ⟨|C| + 1, hP.mono fun k hk => ?_⟩
  have hw := T.width_pos k
  calc T.width (k + 1) ≤ C * T.width k := hC k hk
    _ ≤ |C| * T.width k := mul_le_mul_of_nonneg_right (le_abs_self C) hw.le
    _ < (|C| + 1) * T.width k := by nlinarith

/-- **Without a priori bounds every window is large from some level on.** -/
theorem eventually_large_window_of_not_aPrioriBounds {m : ℕ} (hD : T.LinearDichotomy)
    (hG : T.WindowGrowth m) (hunb : ¬ T.APrioriBounds) (P : ℕ) :
    ∀ᶠ k in atTop, ∃ j < m, P < T.rel (k + j) := by
  by_contra h
  refine hunb (aPrioriBounds_of_frequently_bounded_window hD hG ⟨P, ?_⟩)
  simpa only [Filter.not_eventually, not_exists, not_and, not_lt] using h

end WidthTower

section Probability

variable {Ω ι ι' : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The preimage events of independent variables with values in `ℕ` have the product measure. -/
theorem measure_biInter_preimage_of_iIndepFun {r : ι → Ω → ℕ}
    (hind : iIndepFun r μ) (s : Finset ι) (A : Set ℕ) :
    μ (⋂ i ∈ s, r i ⁻¹' A) = ∏ i ∈ s, μ (r i ⁻¹' A) :=
  (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hind) s (sets := fun _ => A)
    (fun _ _ => (MeasurableSet.of_discrete : MeasurableSet A))

/-- Rectangle events over disjoint blocks of an independent family are independent. -/
theorem iIndepSet_blocks {r : ι → Ω → ℕ} (hm : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (φ : ι' → Finset ι) (hφ : Pairwise (Function.onFun Disjoint φ)) (A : Set ℕ) :
    iIndepSet (fun k => ⋂ i ∈ φ k, r i ⁻¹' A) μ := by
  classical
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  rw [iIndepSet_iff_meas_biInter fun k =>
    Finset.measurableSet_biInter _ fun i _ => hm i hA]
  intro S
  have hS : μ (⋂ k ∈ S, ⋂ i ∈ φ k, r i ⁻¹' A) = ∏ k ∈ S, ∏ i ∈ φ k, μ (r i ⁻¹' A) := by
    rw [← Finset.set_biInter_biUnion, measure_biInter_preimage_of_iIndepFun hind]
    exact Finset.prod_biUnion (hφ.set_pairwise _)
  rw [hS]
  exact Finset.prod_congr rfl fun k _ => (measure_biInter_preimage_of_iIndepFun hind _ A).symm

/-- **Two adjacent small periods, infinitely often.** Independent random relative periods `r k`
such that `r k ≤ P` has probability at least `δ > 0` at every level have, almost surely,
infinitely many levels at which two adjacent periods are at most `P` (the second Borel–Cantelli
lemma on the disjoint blocks `{2k, 2k + 1}`). -/
theorem ae_frequently_bounded_window [IsProbabilityMeasure μ] {r : ℕ → Ω → ℕ}
    (hm : ∀ i, Measurable (r i)) (hind : iIndepFun r μ) {P : ℕ} {δ : ENNReal} (hδ0 : δ ≠ 0)
    (hδ : ∀ i, δ ≤ μ (r i ⁻¹' {x | x ≤ P})) :
    ∀ᵐ ω ∂μ, ∃ᶠ k in atTop, r k ω ≤ P ∧ r (k + 1) ω ≤ P := by
  set A : Set ℕ := {x | x ≤ P} with hAdef
  set φ : ℕ → Finset ℕ := fun k => {2 * k, 2 * k + 1} with hφdef
  have hφ : Pairwise (Function.onFun Disjoint φ) := by
    intro k l hkl
    simp only [Function.onFun, hφdef, Finset.disjoint_left, Finset.mem_insert,
      Finset.mem_singleton]
    omega
  set E : ℕ → Set Ω := fun k => ⋂ i ∈ φ k, r i ⁻¹' A with hE
  have hEmeas : ∀ k, MeasurableSet (E k) := fun k =>
    Finset.measurableSet_biInter _ fun i _ => hm i (MeasurableSet.of_discrete : MeasurableSet A)
  have hμE : ∀ k, δ * δ ≤ μ (E k) := by
    intro k
    rw [hE]
    show δ * δ ≤ μ (⋂ i ∈ φ k, r i ⁻¹' A)
    rw [measure_biInter_preimage_of_iIndepFun hind, hφdef]
    simp only
    rw [Finset.prod_pair (by omega)]
    exact mul_le_mul' (hδ _) (hδ _)
  have hsum : ∑' k, μ (E k) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (mul_ne_zero hδ0 hδ0)]
    exact ENNReal.tsum_le_tsum hμE
  have hlim := measure_limsup_eq_one hEmeas (iIndepSet_blocks hm hind φ hφ A) hsum
  have hae : ∀ᵐ ω ∂μ, ω ∈ limsup E atTop := by
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hEmeas)).2 hlim
  filter_upwards [hae] with ω hω
  rw [mem_limsup_iff_frequently_mem, frequently_atTop] at hω
  rw [frequently_atTop]
  intro N
  obtain ⟨k, hk, hkE⟩ := hω N
  refine ⟨2 * k, by omega, ?_⟩
  simpa [hE, hφdef, hAdef] using hkE

/-- Independent and identically distributed random variables with values in `ℕ` are not
concentrated at infinity: for some `P` the probability of `r k ≤ P` is the same positive number at
every level. -/
theorem exists_uniform_lower_bound_of_identDistrib [IsProbabilityMeasure μ] {r : ℕ → Ω → ℕ}
    (hid : ∀ i, IdentDistrib (r i) (r 0) μ μ) :
    ∃ P : ℕ, ∃ δ : ENNReal, δ ≠ 0 ∧ ∀ i, δ ≤ μ (r i ⁻¹' {x | x ≤ P}) := by
  by_contra hcon
  push_neg at hcon
  have hnull : ∀ P : ℕ, μ (r 0 ⁻¹' {x | x ≤ P}) = 0 := fun P => by
    by_contra hne
    obtain ⟨i, hi⟩ := hcon P _ hne
    rw [(hid i).measure_mem_eq (MeasurableSet.of_discrete)] at hi
    exact lt_irrefl _ hi
  have hU : (⋃ P : ℕ, r 0 ⁻¹' {x | x ≤ P}) = univ := by
    ext ω
    simp only [mem_iUnion, mem_preimage, mem_setOf_eq, mem_univ, iff_true]
    exact ⟨r 0 ω, le_rfl⟩
  have := measure_iUnion_null hnull
  rw [hU, measure_univ] at this
  exact one_ne_zero this

/-- **Almost sure a priori bounds for independent relative periods.** Let the relative periods of
a random tower be independent, not concentrated at infinity (a lower bound `δ` for the probability
of `rel k ≤ P`, which holds for any law if they are identically distributed,
`exists_uniform_lower_bound_of_identDistrib`). If every realization has the linear dichotomy and
the window-local growth of two adjacent periods, then almost every realization has a priori
bounds. No moment of the law of the periods is assumed. -/
theorem ae_aPrioriBounds_of_independent_periods [IsProbabilityMeasure μ] {r : ℕ → Ω → ℕ}
    (hm : ∀ i, Measurable (r i)) (hind : iIndepFun r μ) {P : ℕ} {δ : ENNReal} (hδ0 : δ ≠ 0)
    (hδ : ∀ i, δ ≤ μ (r i ⁻¹' {x | x ≤ P})) {T : Ω → WidthTower}
    (hrel : ∀ ω k, (T ω).rel k = r k ω) (hD : ∀ ω, (T ω).LinearDichotomy)
    (hG : ∀ ω, (T ω).WindowGrowth 2) : ∀ᵐ ω ∂μ, (T ω).APrioriBounds := by
  filter_upwards [ae_frequently_bounded_window hm hind hδ0 hδ] with ω hω
  refine WidthTower.aPrioriBounds_of_frequently_bounded_window (hD ω) (hG ω) ⟨P, hω.mono ?_⟩
  intro k hk j hj
  interval_cases j
  · simpa [hrel] using hk.1
  · simpa [hrel] using hk.2

end Probability

namespace FastChain

section Words

variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S] (ρ : S → ℕ)

/-- The words over `S` with infinitely many levels at which two adjacent windows have period at
most `P`. -/
def BoundedWindows (P : ℕ) : Set (ℕ → S) :=
  {a | ∃ᶠ k in atTop, ρ (a k) ≤ P ∧ ρ (a (k + 1)) ≤ P}

theorem isOpen_window (P k : ℕ) :
    IsOpen {a : ℕ → S | ρ (a k) ≤ P ∧ ρ (a (k + 1)) ≤ P} := by
  have h1 : IsOpen ((fun a : ℕ → S => a k) ⁻¹' {s : S | ρ s ≤ P}) :=
    (isOpen_discrete _).preimage (continuous_apply k)
  have h2 : IsOpen ((fun a : ℕ → S => a (k + 1)) ⁻¹' {s : S | ρ s ≤ P}) :=
    (isOpen_discrete _).preimage (continuous_apply (k + 1))
  exact h1.inter h2

omit [DiscreteTopology S] in
/-- With a window of period at most `P`, every finite word extends to one with a bounded window at
a level beyond any given one. -/
theorem dense_window_union {P : ℕ} (hP : ∃ s : S, ρ s ≤ P) (N : ℕ) :
    Dense (⋃ k ≥ N, {a : ℕ → S | ρ (a k) ≤ P ∧ ρ (a (k + 1)) ≤ P}) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨a, ha⟩
  obtain ⟨I, u, hu, hIU⟩ := isOpen_pi_iff.1 hU a ha
  obtain ⟨s₀, hs₀⟩ := hP
  set M := max N (I.sup id + 1) with hM
  have hIM : ∀ i ∈ I, i < M := fun i hi =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_right _ _)
  set b : ℕ → S := fun i => if i < M then a i else s₀ with hb
  have h1 : b M = s₀ := if_neg (lt_irrefl M)
  have h2 : b (M + 1) = s₀ := if_neg (by omega)
  refine ⟨b, hIU fun i hi => ?_, ?_⟩
  · have : b i = a i := if_pos (hIM i hi)
    rw [this]
    exact (hu i hi).2
  · simp only [mem_iUnion, mem_setOf_eq, exists_prop]
    exact ⟨M, le_max_left _ _, by rw [h1, h2]; exact ⟨hs₀, hs₀⟩⟩

/-- **Words with infinitely many bounded windows are generic.** -/
theorem boundedWindows_mem_residual {P : ℕ} (hP : ∃ s : S, ρ s ≤ P) :
    BoundedWindows ρ P ∈ residual (ℕ → S) := by
  have hEq : BoundedWindows ρ P =
      ⋂ N : ℕ, ⋃ k ≥ N, {a : ℕ → S | ρ (a k) ≤ P ∧ ρ (a (k + 1)) ≤ P} := by
    ext a
    simp only [BoundedWindows, mem_setOf_eq, frequently_atTop, mem_iInter, mem_iUnion,
      exists_prop, ge_iff_le]
  rw [hEq]
  exact countable_iInter_mem.2 fun N =>
    residual_of_dense_open (isOpen_biUnion fun k _ => isOpen_window ρ P k)
      (dense_window_union ρ hP N)

variable {W X : Type*} [Monoid W] [MulAction W X] [MetricSpace X] [CompactSpace X]
  [ContinuousConstSMul W X] (ι : S → W)

/-- **A generic word shrinks and has a priori bounds.** If the windows contain copies of
arbitrarily small diameter and a window of period at most `P`, the words whose nest of copies
shrinks and which have infinitely many bounded windows (the words that have a priori bounds under
Lemma D and the window-local growth, `aPrioriBounds_of_frequently_bounded_window`) form a residual
set of words. -/
theorem generic_shrinking_and_bounded_windows
    (hsmall : ∀ δ > 0, ∃ s : S, Metric.diam (copyOf (X := X) (ι s)) < δ) {P : ℕ}
    (hP : ∃ s : S, ρ s ≤ P) :
    {a : ℕ → S | a ∈ Shrinking (S := S) ι X ∧ a ∈ BoundedWindows ρ P} ∈ residual (ℕ → S) :=
  inter_mem (shrinking_mem_residual ι hsmall) (boundedWindows_mem_residual ρ hP)

end Words

end FastChain

end

end MLC.Research
