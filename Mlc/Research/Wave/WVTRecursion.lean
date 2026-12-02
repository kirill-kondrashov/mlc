import Mlc.Research.RecordArgument
import Mlc.Research.Problem44
import Mlc.Research.Wave.WVTChain
/-!
# The recursion for the virtual tower: what Lemma VT1 is for

`WidthTower.aPrioriBounds_of_expGrowth` and `WidthTower.aPrioriBounds_of_unbounded_cap`
(`Mlc/Research/RecordArgument.lean`) turn the lemmas of Problem 4.4 into a priori bounds of the
virtual tower.  This module records three facts about that recursion.

* **The two cases, stated for a virtual tower.**  `virtual_aPriori_bounded` (virtual bounded
  type, node `TC.3.2.3`) and `virtual_aPriori_unbounded` (virtual near-neutral type with unbounded
  periods, node `TC.3.1`) are the two halves of `Geometry.virtual_hasBound`, stated for a
  `WidthTower`.  The second needs no contraction: Lemma VT1 is redundant there.
* **Lemma VT1 cannot be dropped for bounded periods.**  `exists_bounded_period_tower_without_bounds`
  gives a tower with relative periods `2`, the linear dichotomy (Lemma VD2, hence VD1), the cap
  on the jumps at the levels of large period (Lemma VG2, which is vacuous because there are none),
  and unbounded degeneration; its widths grow too fast for an exponential bound
  (`not_expGrowth_factBoundedTower`).  So in the bounded case the exponential bound is a logically
  independent input: no combination of VD1, VD2, VG2 gives it, and the dichotomy is satisfiable at
  every level by the jump alternative (`linearDichotomy_of_eventual_jumps`: a tower whose widths
  eventually jump by every factor satisfies the linear dichotomy).
* **Lemma VT1 is an asymptotic statement.**  `expGrowth_iff_eventually`: the exponential bound
  holds for all levels if and only if it holds for the levels beyond some index, with some
  constants.  Compactness arguments give such statements only beyond a level that depends on the
  tower, so Lemma VT1 may be proved in this weaker form.

The widths are the abstract widths of `WidthTower`; nothing here defines a modulus.
-/

namespace MLC.Research.WVT

open Finset

noncomputable section

/-- **Virtual bounded type** (node `TC.3.2.3`): the exponential bound (Lemma VT1) and the dichotomy
with a period-dependent error (Lemma VD1) give a priori bounds for a virtual tower of bounded
relative periods. -/
theorem virtual_aPriori_bounded (T : WidthTower) {P : ℕ} (hP : ∀ k, T.rel k ≤ P)
    (hD : T.Dichotomy) (hexp : T.ExpGrowth) : T.APrioriBounds :=
  T.aPrioriBounds_of_expGrowth hP hD hexp

/-- **Virtual near-neutral type with unbounded periods** (node `TC.3.1`): the cap on the jumps at
the levels of large relative period (Lemma VG2), the linear dichotomy (Lemma VD2) and unbounded
relative periods give a priori bounds, with no contraction (Lemma VT1 is not used). -/
theorem virtual_aPriori_unbounded (T : WidthTower) {P₀ : ℕ} {C₀ B₀ : ℝ}
    (hL : T.LargePeriodJumpCap P₀ C₀ B₀) (hD : T.LinearDichotomy)
    (hU : ∀ P : ℕ, ∃ k, P < T.rel k) : T.APrioriBounds :=
  T.aPrioriBounds_of_unbounded_cap hL hD (fun N => T.exists_large_rel_ge hU P₀ N)

/-- **The virtual tower of a boundary parameter, case by case.** For a tower, bounded relative
periods need Lemma VT1 and the dichotomy, and unbounded relative periods need the cap and the linear
dichotomy: the statement of `Geometry.virtual_hasBound` for one tower. -/
theorem virtual_aPriori (T : WidthTower) (hD : T.LinearDichotomy)
    (hexp : (∃ P : ℕ, ∀ k, T.rel k ≤ P) → T.ExpGrowth)
    (hcap : (¬ ∃ P : ℕ, ∀ k, T.rel k ≤ P) →
      ∃ (P₀ : ℕ) (C₀ B₀ : ℝ), 0 < C₀ ∧ T.LargePeriodJumpCap P₀ C₀ B₀) :
    T.APrioriBounds := by
  by_cases hb : ∃ P : ℕ, ∀ k, T.rel k ≤ P
  · obtain ⟨P, hP⟩ := hb
    exact virtual_aPriori_bounded T hP hD.toDichotomy (hexp ⟨P, hP⟩)
  · push_neg at hb
    obtain ⟨P₀, C₀, B₀, -, hL⟩ := hcap (by push_neg; exact hb)
    exact virtual_aPriori_unbounded T hL hD hb

/-! ### A tower whose widths jump by every factor satisfies the linear dichotomy -/

/-- **The linear dichotomy is satisfied by eventual jumps.** If for every threshold `C` the
degeneration jumps by the factor `C` at every level beyond some index, the amplification alternative
is needed at finitely many levels only, and a small constant gives it there: the dichotomy of §4.3
does not exclude the jump alternative by itself. -/
theorem linearDichotomy_of_eventual_jumps (T : WidthTower)
    (h : ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ m, N ≤ m → T.Jumps C m) : T.LinearDichotomy := by
  intro C hC
  obtain ⟨N, hN⟩ := h C hC
  set W : ℝ := ∑ m ∈ range N, T.width m with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun m _ => (T.width_pos m).le
  refine ⟨1 / (W + 1), by positivity, 1, zero_le_one, fun k n => ?_⟩
  by_cases hkn : k + n < N
  · left
    have hw : T.width (k + n) ≤ W :=
      Finset.single_le_sum (f := fun m => T.width m) (fun m _ => (T.width_pos m).le)
        (Finset.mem_range.mpr hkn)
    have hc : 1 / (W + 1) * T.width (k + n) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
    have hwk := T.width_pos k
    unfold WidthTower.Amplifies
    nlinarith [mul_le_mul_of_nonneg_left hc hp]
  · right
    exact hN (k + n) (not_lt.1 hkn)

/-- The tower with constant relative period `2` and widths `(k + 1)!`. -/
def factBoundedTower : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun k => ((k + 1).factorial : ℝ)
  width_pos := fun k => by exact_mod_cast Nat.factorial_pos (k + 1)

/-- The degeneration of `factBoundedTower` jumps by every factor at all levels beyond a threshold. -/
theorem factBoundedTower_eventual_jumps :
    ∀ C : ℝ, 0 < C → ∃ N : ℕ, ∀ m, N ≤ m → factBoundedTower.Jumps C m := by
  intro C _
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, fun m hm => ?_⟩
  unfold WidthTower.Jumps
  show C * (((m + 1).factorial : ℕ) : ℝ) ≤ (((m + 1 + 1).factorial : ℕ) : ℝ)
  have e : (m + 1 + 1).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
  rw [e]
  push_cast
  have hpos : (0 : ℝ) < (((m + 1).factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hm' : C ≤ (m : ℝ) + 2 := by
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact mul_le_mul_of_nonneg_right hm' hpos.le

theorem factBoundedTower_linearDichotomy : factBoundedTower.LinearDichotomy :=
  linearDichotomy_of_eventual_jumps _ factBoundedTower_eventual_jumps

theorem factBoundedTower_not_bounded : ¬ factBoundedTower.APrioriBounds :=
  WidthTower.factTower_not_bounded

/-- **The exponential bound fails for `factBoundedTower`**, because it would give a priori bounds. -/
theorem not_expGrowth_factBoundedTower : ¬ factBoundedTower.ExpGrowth := fun hexp =>
  factBoundedTower_not_bounded
    (factBoundedTower.aPrioriBounds_of_expGrowth (P := 2) (fun _ => le_rfl)
      factBoundedTower_linearDichotomy.toDichotomy hexp)

/-- **Lemma VT1 cannot be dropped for bounded periods.** There is a tower with relative periods `2`
that satisfies the linear dichotomy (Lemmas VD1 and VD2), the cap on the jumps at the levels of
relative period above `2` (Lemma VG2: vacuous, there are no such levels), and has unbounded
degeneration and no exponential bound. -/
theorem exists_bounded_period_tower_without_bounds :
    ∃ T : WidthTower, (∀ k, T.rel k ≤ 2) ∧ T.LinearDichotomy ∧
      (∀ C₀ B₀ : ℝ, T.LargePeriodJumpCap 2 C₀ B₀) ∧ ¬ T.APrioriBounds ∧ ¬ T.ExpGrowth :=
  ⟨factBoundedTower, fun _ => le_rfl, factBoundedTower_linearDichotomy,
    fun _ _ _ hm _ => absurd hm (lt_irrefl 2), factBoundedTower_not_bounded,
    not_expGrowth_factBoundedTower⟩

/-- **The reduction of a priori bounds to the four lemmas, and its sharpness.** For a virtual tower
that is the concatenation of the chains of a family, the linear dichotomy, the exponential bound (when
the relative periods are bounded) and the cap at the large periods (when they are unbounded) give a
priori bounds; and in the bounded case the exponential bound cannot be replaced by the dichotomy and
the cap. -/
theorem virtual_reduction_sharp :
    (∀ (T : WidthTower) (F : Family) (_ : Blocks T F), T.LinearDichotomy →
        (F.BoundedRel → T.ExpGrowth) →
        (¬ F.BoundedRel → ∃ (P₀ : ℕ) (C₀ B₀ : ℝ), 0 < C₀ ∧ T.LargePeriodJumpCap P₀ C₀ B₀) →
        T.APrioriBounds) ∧
    ∃ T : WidthTower, (∀ k, T.rel k ≤ 2) ∧ T.LinearDichotomy ∧
      (∀ C₀ B₀ : ℝ, T.LargePeriodJumpCap 2 C₀ B₀) ∧ ¬ T.APrioriBounds ∧ ¬ T.ExpGrowth :=
  ⟨fun _ _ B hD hexp hcap => aPrioriBounds_of_blocks B hD hexp hcap,
    exists_bounded_period_tower_without_bounds⟩

/-! ### Lemma VT1 is an asymptotic statement -/

/-- **The exponential bound for the deep levels is the exponential bound.** The bound
`W_k ≤ A Δ^k` for all `k ≥ K`, with some constants, gives the bound for all `k`, with a larger
prefactor. -/
theorem expGrowth_iff_eventually (T : WidthTower) :
    T.ExpGrowth ↔ ∃ (A Δ : ℝ) (K : ℕ), 0 < Δ ∧ ∀ k, K ≤ k → T.width k ≤ A * Δ ^ k := by
  constructor
  · rintro ⟨A, Δ, hΔ, h⟩
    exact ⟨A, Δ, 0, hΔ, fun k _ => h k⟩
  · rintro ⟨A, Δ, K, hΔ, h⟩
    have hA : 0 ≤ A := by
      by_contra hneg
      push_neg at hneg
      have h1 := h K le_rfl
      have h2 := T.width_pos K
      have h3 := pow_pos hΔ K
      nlinarith
    set s : ℝ := ∑ j ∈ range K, T.width j / Δ ^ j with hs
    have hs0 : 0 ≤ s :=
      Finset.sum_nonneg fun j _ => by have := T.width_pos j; positivity
    refine ⟨A + s, Δ, hΔ, fun k => ?_⟩
    have hpos := pow_pos hΔ k
    by_cases hk : K ≤ k
    · nlinarith [h k hk]
    · push_neg at hk
      have h1 : T.width k / Δ ^ k ≤ s :=
        Finset.single_le_sum (f := fun j => T.width j / Δ ^ j)
          (fun j _ => by have := T.width_pos j; positivity) (Finset.mem_range.2 hk)
      calc T.width k = T.width k / Δ ^ k * Δ ^ k := by field_simp
        _ ≤ s * Δ ^ k := mul_le_mul_of_nonneg_right h1 hpos.le
        _ ≤ (A + s) * Δ ^ k := by nlinarith

/-- **A priori bounds from the exponential bound for the deep levels.** -/
theorem aPrioriBounds_of_eventual_expGrowth (T : WidthTower) {P : ℕ} (hP : ∀ k, T.rel k ≤ P)
    (hD : T.Dichotomy) {A Δ : ℝ} {K : ℕ} (hΔ : 0 < Δ)
    (h : ∀ k, K ≤ k → T.width k ≤ A * Δ ^ k) : T.APrioriBounds :=
  T.aPrioriBounds_of_expGrowth hP hD ((expGrowth_iff_eventually T).2 ⟨A, Δ, K, hΔ, h⟩)

/-! ### The dichotomy of the survey with the constants `C_δ` -/

/-- A jump by a larger factor is a jump by a smaller one. -/
theorem jumps_mono (T : WidthTower) {C C' : ℝ} (h : C ≤ C') {m : ℕ} (hj : T.Jumps C' m) :
    T.Jumps C m := by
  unfold WidthTower.Jumps at hj ⊢
  have := T.width_pos m
  nlinarith

/-- **The dichotomy as the survey states it (§4.3).** For every `δ ∈ (0, 1)` there are constants
such that for every pair of levels either the amplification holds (alternative (i)) or the
degeneration jumps by the factor `C_δ` (alternative (ii)), where `C_δ → ∞` as `δ → 0`. -/
def DeltaDichotomy (T : WidthTower) : Prop :=
  ∃ Cδ : ℝ → ℝ, (∀ C : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ C ≤ Cδ δ) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c : ℝ, 0 < c ∧ ∃ E : ℕ → ℝ,
      ∀ k n, T.Amplifies c E k n ∨ T.Jumps (Cδ δ) (k + n)

/-- **The survey's dichotomy gives `WidthTower.Dichotomy`.** Given a threshold `C`, take `δ` with
`C_δ ≥ C`: a jump by `C_δ` is a jump by `C`. -/
theorem dichotomy_of_delta_form {T : WidthTower} (h : DeltaDichotomy T) : T.Dichotomy := by
  obtain ⟨Cδ, hC, hδ⟩ := h
  intro C _
  obtain ⟨δ, hδ0, hδ1, hle⟩ := hC C
  obtain ⟨c, hc, E, hE⟩ := hδ δ hδ0 hδ1
  refine ⟨c, hc, E, fun k n => ?_⟩
  rcases hE k n with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (jumps_mono T hle h1)

/-- The dichotomy of the survey with an error linear in the period: the form of Lemma VD2. -/
def LinearDeltaDichotomy (T : WidthTower) : Prop :=
  ∃ Cδ : ℝ → ℝ, (∀ C : ℝ, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ C ≤ Cδ δ) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c : ℝ, 0 < c ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ k n, T.Amplifies c (fun p => A * p) k n ∨ T.Jumps (Cδ δ) (k + n)

theorem linearDichotomy_of_delta_form {T : WidthTower} (h : LinearDeltaDichotomy T) :
    T.LinearDichotomy := by
  obtain ⟨Cδ, hC, hδ⟩ := h
  intro C _
  obtain ⟨δ, hδ0, hδ1, hle⟩ := hC C
  obtain ⟨c, hc, A, hA, hE⟩ := hδ δ hδ0 hδ1
  refine ⟨c, hc, A, hA, fun k n => ?_⟩
  rcases hE k n with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (jumps_mono T hle h1)

end

end MLC.Research.WVT
