import Mlc.Research.RecordArgument

/-!
# The jump chain: the record argument of Lemma TC in one lemma

`Mlc/Research/Degeneration.lean` and `Mlc/Research/RecordArgument.lean` prove the a priori bounds of
a tower from a dichotomy together with a contraction, a cap, or an exponential bound, by three
separate arguments that repeat the same record construction. This module isolates the construction
and derives every route from it.

* **`HalvingDichotomy T C`** is the form of the dichotomy (4.6) that the record construction uses:
  at one distance `n₀` between levels, either the degeneration of the deeper level is at most half
  of that of the shallower level up to an additive error `E`, or it jumps by the factor `C`.
  The linear dichotomy gives it at every `C` (`halving_of_linearDichotomy`), a dichotomy with a
  period-dependent error gives it for towers of bounded relative period
  (`halving_of_dichotomy_of_bounded`), and a priori bounds give it trivially
  (`halving_of_aPrioriBounds`).
* **`exists_jump_chain`** (the core). If `C ≥ 2`, the halving dichotomy holds at `C`, and the
  widths are unbounded, then for every threshold `M₀` there is a level `m` such that every level
  `m + j` is a record (its degeneration exceeds that of all earlier levels), exceeds `M₀`, and
  jumps by `C`. So `W(m + j) ≥ C^j W(m)` (`pow_mul_le_of_jump_chain`).
* **Routes.** Each hypothesis that the programme proposes for excluding the chain gives a priori
  bounds at once: a one-step growth bound (`aPrioriBounds_of_growth_halving`), a uniform
  exponential bound for a tower of arbitrary relative periods
  (`aPrioriBounds_of_expGrowth_halving`: the form of Proposition 2.7 of Dudko–Lyubich, with a base
  independent of the period, makes the cap unnecessary), a cap at the records of large relative
  period together with unbounded periods (`aPrioriBounds_of_recordCap_unbounded`), and a cap at
  the records of large relative period together with an exponential bound on the tails of
  bounded type (`aPrioriBounds_of_recordCap_tailExp`, in the sharp form
  `aPrioriBounds_of_recordCap_tailExp_at`, where the only coupling of the constants is `Δ < C`).
  The tail form needs the exponential bound only with a constant that depends on the level where
  the tail starts, which is what the sources prove (Dudko–Lyubich, Proposition 2.7 for
  quadratic-like maps with the constant `O_F`).
* The one-step form `Teichmuller` of `Degeneration.lean` implies the tail form
  (`tailExp_of_teichmuller`), and the tail form does not imply the one-step form
  (`tailExp_not_oneStep`).

The widths are abstract positive numbers; nothing here defines a modulus. What is proved is the
logic of the recursion: which statements about the degeneration are enough, and in which form.
-/

namespace MLC.Research.WTC

open Finset MLC.Research

noncomputable section

/-- A level `m` is a record: its degeneration exceeds that of every earlier level. -/
def IsRecord (T : WidthTower) (m : ℕ) : Prop := ∀ i < m, T.width i < T.width m

/-- **The halving dichotomy at the factor `C`.** There are a distance `n₀` and an error `E` such
that for every level `k`, either the degeneration of the level `k + n₀` is at most half of that of
the level `k` up to `E`, or it jumps by the factor `C` at the level `k + n₀` (alternative (ii) of
§4.3). This is what the amplification (4.3) with `c · 2^{n₀} ≥ 2` gives. -/
def HalvingDichotomy (T : WidthTower) (C : ℝ) : Prop :=
  ∃ (n₀ : ℕ) (E : ℝ), ∀ k, 2 * T.width (k + n₀) ≤ T.width k + E ∨ T.Jumps C (k + n₀)

/-- The cap on the jumps at the levels of relative period above `P₀` that are records. It is
implied by the cap at all such levels (`LargePeriodJumpCap`). -/
def LargePeriodRecordCap (T : WidthTower) (P₀ : ℕ) (C₀ B₀ : ℝ) : Prop :=
  ∀ m, P₀ < T.rel m → IsRecord T m → T.Jumps C₀ m → T.width (m + 1) ≤ B₀

/-- The exponential bound on every tail of bounded type: for relative periods bounded by `P₀` from
the level `m` on, the degeneration of the level `m + j` is at most `A Δ^j`, with `Δ` independent of
`m` and a constant `A` that may depend on `m`. -/
def TailExpGrowth (T : WidthTower) (P₀ : ℕ) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧ ∀ m, (∀ k, m ≤ k → T.rel k ≤ P₀) → ∃ A : ℝ, ∀ j, T.width (m + j) ≤ A * Δ ^ j

theorem largePeriodRecordCap_of_jumpCap {T : WidthTower} {P₀ : ℕ} {C₀ B₀ : ℝ}
    (h : T.LargePeriodJumpCap P₀ C₀ B₀) : LargePeriodRecordCap T P₀ C₀ B₀ :=
  fun m hm _ hj => h m hm hj

/-! ### The dichotomy in the halving form -/

/-- The linear dichotomy is a halving dichotomy at every factor `C > 0`. -/
theorem halving_of_linearDichotomy {T : WidthTower} (h : T.LinearDichotomy) {C : ℝ} (hC : 0 < C) :
    HalvingDichotomy T C := by
  obtain ⟨c, hc, A, -, hA⟩ := h C hC
  obtain ⟨n₀, -, hn₀⟩ := WidthTower.exists_two_le_mul_two_pow hc
  refine ⟨n₀, 2 * A / c, fun k => ?_⟩
  rcases hA k n₀ with hk | hk
  · exact Or.inl (T.two_mul_le_of_amplifies hn₀ hk)
  · exact Or.inr hk

/-- A dichotomy with a period-dependent error is a halving dichotomy for a tower of bounded
relative period: only the finitely many periods up to `P^{n₀}` occur at the distance `n₀`. -/
theorem halving_of_dichotomy_of_bounded {T : WidthTower} {P : ℕ} (hP : ∀ k, T.rel k ≤ P)
    (hD : T.Dichotomy) {C : ℝ} (hC : 0 < C) : HalvingDichotomy T C := by
  obtain ⟨c, hc, E, hE⟩ := hD C hC
  obtain ⟨n₀, -, hn₀⟩ := WidthTower.exists_two_le_mul_two_pow hc
  refine ⟨n₀, ∑ p ∈ range (P ^ n₀ + 1), |E p|, fun k => ?_⟩
  rcases hE k n₀ with h | h
  · left
    unfold WidthTower.Amplifies at h
    have hp : (2 : ℝ) ^ n₀ ≤ (T.period k n₀ : ℝ) := by
      exact_mod_cast T.two_pow_le_period k n₀
    have hle : T.period k n₀ ≤ P ^ n₀ := T.period_le_pow hP k n₀
    have h1 : |E (T.period k n₀)| ≤ ∑ p ∈ range (P ^ n₀ + 1), |E p| :=
      Finset.single_le_sum (f := fun p => |E p|) (fun p _ => abs_nonneg _)
        (mem_range.mpr (Nat.lt_succ_of_le hle))
    have h2 : E (T.period k n₀) ≤ ∑ p ∈ range (P ^ n₀ + 1), |E p| := (le_abs_self _).trans h1
    have h3 : 2 ≤ c * (T.period k n₀ : ℝ) := hn₀.trans (mul_le_mul_of_nonneg_left hp hc.le)
    have h4 : 0 < T.width (k + n₀) := T.width_pos _
    nlinarith
  · exact Or.inr h

/-- A priori bounds give the halving dichotomy at every factor. -/
theorem halving_of_aPrioriBounds {T : WidthTower} (h : T.APrioriBounds) (C : ℝ) :
    HalvingDichotomy T C := by
  obtain ⟨B, hB⟩ := h
  refine ⟨0, 2 * max B 0, fun k => Or.inl ?_⟩
  have h1 : T.width (k + 0) ≤ max B 0 := (hB (k + 0)).trans (le_max_left _ _)
  have h2 : 0 < T.width k := T.width_pos k
  simp only [add_zero] at h1 ⊢
  linarith

/-! ### The jump chain -/

/-- **The first level above a threshold.** If the widths are unbounded there is a level above `M`
all of whose predecessors are at most `M`. -/
theorem exists_first_above {T : WidthTower} (hunb : ¬ T.APrioriBounds) (M : ℝ) :
    ∃ m : ℕ, M < T.width m ∧ ∀ i < m, T.width i ≤ M := by
  have hunb' : ∀ B : ℝ, ∃ k, B < T.width k := by
    intro B
    by_contra hB
    push Not at hB
    exact hunb ⟨B, hB⟩
  have hex : ∃ m, M < T.width m := hunb' M
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi => ?_⟩
  have := Nat.find_min hex hi
  push Not at this
  exact this

/-- **At a record above the error the halving alternative is impossible, so the level jumps.**
The amplification would give `2 W_{m'} ≤ W_{m'-n₀} + E < W_{m'} + E`, that is `W_{m'} < E`. -/
theorem jumps_of_record {T : WidthTower} {C E : ℝ} {n₀ : ℕ}
    (hE : ∀ k, 2 * T.width (k + n₀) ≤ T.width k + E ∨ T.Jumps C (k + n₀)) {m' : ℕ}
    (hn : n₀ ≤ m') (hEm : E < T.width m') (hrec : IsRecord T m') : T.Jumps C m' := by
  have hk : m' - n₀ + n₀ = m' := Nat.sub_add_cancel hn
  have hle : T.width (m' - n₀) ≤ T.width m' := by
    rcases Nat.eq_zero_or_pos n₀ with h0 | h0
    · subst h0
      simp
    · exact (hrec (m' - n₀) (by omega)).le
  rcases hE (m' - n₀) with h | h
  · exfalso
    rw [hk] at h
    linarith
  · rw [hk] at h
    exact h

/-- **After a jump by `C ≥ 2` at a record, the next level is a record again.** -/
theorem isRecord_succ_of_jump {T : WidthTower} {C : ℝ} (hC : 2 ≤ C) {m : ℕ}
    (hrec : IsRecord T m) (hj : T.Jumps C m) : IsRecord T (m + 1) := by
  have hpos := T.width_pos m
  have hj' : C * T.width m ≤ T.width (m + 1) := hj
  have hW : T.width m < T.width (m + 1) := by nlinarith
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
  · exact lt_trans (hrec i hlt) hW
  · rw [heq]
    exact hW

/-- **The jump chain.** If the widths are unbounded and the halving dichotomy holds at some
`C ≥ 2`, then for every threshold `M₀` there is a level `m` from which on every level is a record,
lies above `M₀`, and jumps by the factor `C`. The first level above a threshold is a record; at a
record the halving alternative is impossible, so the level jumps, and the next level is a record
again. -/
theorem exists_jump_chain (T : WidthTower) {C : ℝ} (hC : 2 ≤ C) (hH : HalvingDichotomy T C)
    (hunb : ¬ T.APrioriBounds) (M₀ : ℝ) :
    ∃ m : ℕ, ∀ j : ℕ, IsRecord T (m + j) ∧ M₀ < T.width (m + j) ∧ T.Jumps C (m + j) := by
  obtain ⟨n₀, E, hE⟩ := hH
  set M : ℝ := max M₀ (max E (∑ j ∈ range n₀, |T.width j|)) with hM
  have hM₀ : M₀ ≤ M := le_max_left _ _
  have hME : E ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMs : (∑ j ∈ range n₀, |T.width j|) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨m, hm, hbelow⟩ := exists_first_above hunb M
  have hmn : n₀ ≤ m := by
    by_contra hlt
    push Not at hlt
    have h1 : |T.width m| ≤ ∑ j ∈ range n₀, |T.width j| :=
      Finset.single_le_sum (f := fun j => |T.width j|) (fun j _ => abs_nonneg _)
        (mem_range.mpr hlt)
    have h3 : T.width m ≤ |T.width m| := le_abs_self _
    linarith
  have step : ∀ m' : ℕ, n₀ ≤ m' → M < T.width m' → IsRecord T m' → T.Jumps C m' :=
    fun m' hn hMm hrec => jumps_of_record hE hn (lt_of_le_of_lt hME hMm) hrec
  have key : ∀ j : ℕ, n₀ ≤ m + j ∧ M < T.width (m + j) ∧ IsRecord T (m + j) := by
    intro j
    induction j with
    | zero =>
      refine ⟨by simpa using hmn, by simpa using hm, fun i hi => ?_⟩
      have := hbelow i (by simpa using hi)
      simpa using lt_of_le_of_lt this hm
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hj : C * T.width (m + j) ≤ T.width (m + j + 1) := step (m + j) h1 h2 h3
      have hpos := T.width_pos (m + j)
      have hW : T.width (m + j) < T.width (m + j + 1) := by nlinarith
      have e : m + (j + 1) = m + j + 1 := by omega
      rw [e]
      exact ⟨by omega, by linarith, isRecord_succ_of_jump hC h3 hj⟩
  refine ⟨m, fun j => ⟨(key j).2.2, lt_of_le_of_lt hM₀ (key j).2.1, ?_⟩⟩
  exact step (m + j) (key j).1 (key j).2.1 (key j).2.2

/-- Along a jump chain the degeneration grows at least like `C^j`. -/
theorem pow_mul_le_of_jump_chain (T : WidthTower) {C : ℝ} (hC : 0 < C) {m : ℕ}
    (h : ∀ j, T.Jumps C (m + j)) (j : ℕ) : C ^ j * T.width m ≤ T.width (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc C ^ (j + 1) * T.width m = C * (C ^ j * T.width m) := by ring
      _ ≤ C * T.width (m + j) := mul_le_mul_of_nonneg_left ih hC.le
      _ ≤ T.width (m + j + 1) := h j

/-- A base `Δ` below `C` loses to `C^j` for large `j`, whatever the constant is. -/
theorem exists_pow_lt_mul_pow {Δ C w A : ℝ} (hΔ : 0 < Δ) (hΔC : Δ < C) (hw : 0 < w) :
    ∃ j : ℕ, A * Δ ^ j < C ^ j * w := by
  have hr : 1 < C / Δ := by
    rw [one_lt_div hΔ]
    exact hΔC
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (A / w) hr
  refine ⟨j, ?_⟩
  rw [div_pow, div_lt_div_iff₀ hw (pow_pos hΔ j)] at hj
  exact hj

/-! ### The routes -/

/-- **A one-step growth bound excludes the chain** (Route U). A uniform growth bound `Δ` and the
halving dichotomy at every factor give a priori bounds, whatever the relative periods are. -/
theorem aPrioriBounds_of_growth_halving {T : WidthTower} {Δ : ℝ} (hG : T.GrowthBound Δ)
    (hD : ∀ C : ℝ, 0 < C → HalvingDichotomy T C) : T.APrioriBounds := by
  by_contra hunb
  have hpos := T.growth_pos hG
  obtain ⟨m, hm⟩ := exists_jump_chain T (C := max 2 (Δ + 1)) (le_max_left _ _)
    (hD _ (by positivity)) hunb 0
  obtain ⟨-, -, hj⟩ := hm 0
  have h1 : max 2 (Δ + 1) * T.width (m + 0) ≤ T.width (m + 0 + 1) := hj
  have h2 : T.width (m + 0 + 1) ≤ Δ * T.width (m + 0) := hG (m + 0)
  have h3 : Δ + 1 ≤ max 2 (Δ + 1) := le_max_right _ _
  have h4 := T.width_pos (m + 0)
  nlinarith

/-- **A uniform exponential bound excludes the chain, with no cap and no bound on the periods**
(Route E). If `W_k ≤ A Δ^k` for all `k`, with `Δ` independent of the relative periods, and the
halving dichotomy holds at every factor (in particular under the linear dichotomy), then the
degeneration is bounded. The published bound is of this form for towers of bounded type; this is
the form that would make the cap on the jumps unnecessary for the pseudo-Siegel degeneration. -/
theorem aPrioriBounds_of_expGrowth_halving {T : WidthTower} (hexp : T.ExpGrowth)
    (hD : ∀ C : ℝ, 0 < C → HalvingDichotomy T C) : T.APrioriBounds := by
  obtain ⟨A, Δ, hΔ, hexp⟩ := hexp
  by_contra hunb
  obtain ⟨m, hm⟩ := exists_jump_chain T (C := max 2 (Δ + 1)) (le_max_left _ _)
    (hD _ (by positivity)) hunb 0
  have hCΔ : Δ < max 2 (Δ + 1) := by
    have := le_max_right 2 (Δ + 1)
    linarith
  have hWm := T.width_pos m
  obtain ⟨j, hj⟩ := exists_pow_lt_mul_pow (A := A * Δ ^ m) hΔ hCΔ hWm
  have h1 := pow_mul_le_of_jump_chain T (C := max 2 (Δ + 1)) (by positivity) (fun j => (hm j).2.2) j
  have h2 := hexp (m + j)
  have e : A * Δ ^ (m + j) = A * Δ ^ m * Δ ^ j := by ring
  linarith

/-- **The statement of `WidthTower.aPrioriBounds_of_expGrowth` from the jump chain**: bounded
periods, a dichotomy with a period-dependent error, and the exponential bound give a priori
bounds. -/
theorem aPrioriBounds_of_expGrowth_again {T : WidthTower} {P : ℕ} (hP : ∀ k, T.rel k ≤ P)
    (hD : T.Dichotomy) (hexp : T.ExpGrowth) : T.APrioriBounds :=
  aPrioriBounds_of_expGrowth_halving hexp fun _ hC => halving_of_dichotomy_of_bounded hP hD hC

/-- **The small-period chain.** If the cap holds at the records of relative period above `P₀`
for jumps by `C₀`, the halving dichotomy holds at some `C ≥ max C₀ 2`, and the widths are unbounded,
then there is a level `m` from which on every relative period is at most `P₀` and every level jumps
by `C`: a record of large relative period cannot jump, since the cap bounds the deeper degeneration
by `B₀`, below the threshold `B₀ / C`. -/
theorem exists_small_period_chain {T : WidthTower} {P₀ : ℕ} {C₀ B₀ C : ℝ} (hC₀ : C₀ ≤ C)
    (hC : 2 ≤ C) (hL : LargePeriodRecordCap T P₀ C₀ B₀) (hH : HalvingDichotomy T C)
    (hunb : ¬ T.APrioriBounds) :
    ∃ m : ℕ, (∀ k, m ≤ k → T.rel k ≤ P₀) ∧ ∀ j, T.Jumps C (m + j) := by
  have hCpos : 0 < C := by linarith
  obtain ⟨m, hm⟩ := exists_jump_chain T hC hH hunb (B₀ / C)
  refine ⟨m, fun k hk => ?_, fun j => (hm j).2.2⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = m + j := ⟨k - m, by omega⟩
  by_contra hrel
  push Not at hrel
  obtain ⟨hrec, hM, hj⟩ := hm j
  have hwpos := T.width_pos (m + j)
  have hj₀ : T.Jumps C₀ (m + j) := by
    have := mul_le_mul_of_nonneg_right hC₀ hwpos.le
    exact le_trans this hj
  have hcap := hL (m + j) hrel hrec hj₀
  have h1 : C * T.width (m + j) ≤ B₀ := le_trans hj hcap
  have h2 : T.width (m + j) ≤ B₀ / C := by
    rw [le_div_iff₀ hCpos, mul_comm]
    exact h1
  linarith

/-- **A cap at the records of large period and unbounded periods** (Route G, with the cap needed
at records only). This is `WidthTower.aPrioriBounds_of_unbounded_cap` with the cap required only at
the levels that are records. -/
theorem aPrioriBounds_of_recordCap_unbounded {T : WidthTower} {P₀ : ℕ} {C₀ B₀ : ℝ}
    (hL : LargePeriodRecordCap T P₀ C₀ B₀) (hD : T.LinearDichotomy)
    (hU : ∀ N : ℕ, ∃ k, N ≤ k ∧ P₀ < T.rel k) : T.APrioriBounds := by
  by_contra hunb
  obtain ⟨m, hsmall, -⟩ := exists_small_period_chain (T := T) (C := max C₀ 2) (le_max_left _ _)
    (le_max_right _ _) hL (halving_of_linearDichotomy hD (by positivity)) hunb
  obtain ⟨k, hk, hkP⟩ := hU m
  exact absurd (hsmall k hk) (not_le.mpr hkP)

/-- **The statement of `WidthTower.aPrioriBounds_of_unbounded_cap` from the record form.** A cap at
all levels of relative period above `P₀`, the linear dichotomy and a supply of large levels give a
priori bounds, as a consequence of the cap at the records only. -/
theorem aPrioriBounds_of_unbounded_cap_again {T : WidthTower} {P₀ : ℕ} {C₀ B₀ : ℝ}
    (hL : T.LargePeriodJumpCap P₀ C₀ B₀) (hD : T.LinearDichotomy)
    (hU : ∀ N : ℕ, ∃ k, N ≤ k ∧ P₀ < T.rel k) : T.APrioriBounds :=
  aPrioriBounds_of_recordCap_unbounded (largePeriodRecordCap_of_jumpCap hL) hD hU

/-- Unbounded relative periods give a supply of large levels at every depth. -/
theorem exists_large_rel_ge_again {T : WidthTower} (h : ∀ P : ℕ, ∃ k, P < T.rel k) (P₀ N : ℕ) :
    ∃ k, N ≤ k ∧ P₀ < T.rel k :=
  T.exists_large_rel_ge h P₀ N

/-- **The sharp tail form** (Route M). The cap at the records of relative period above `P₀` for
jumps by `C`, the halving dichotomy at `C`, and an exponential bound with base `Δ < C` on every
tail of bounded type give a priori bounds. The only coupling between the constants is `Δ < C`:
`P₀` and `B₀` come from the cap, `Δ` from the tail bound at the period `P₀`, and the dichotomy is
used at `C`. There is no hypothesis on the periods of the tower. -/
theorem aPrioriBounds_of_recordCap_tailExp_at {T : WidthTower} {P₀ : ℕ} {B₀ C Δ : ℝ}
    (hC : 2 ≤ C) (hΔ : 0 < Δ) (hΔC : Δ < C) (hL : LargePeriodRecordCap T P₀ C B₀)
    (hH : HalvingDichotomy T C)
    (hT : ∀ m, (∀ k, m ≤ k → T.rel k ≤ P₀) → ∃ A : ℝ, ∀ j, T.width (m + j) ≤ A * Δ ^ j) :
    T.APrioriBounds := by
  by_contra hunb
  obtain ⟨m, hsmall, hjump⟩ := exists_small_period_chain (T := T) le_rfl hC hL hH hunb
  obtain ⟨A, hA⟩ := hT m hsmall
  have hWm := T.width_pos m
  obtain ⟨j, hj⟩ := exists_pow_lt_mul_pow (A := A) hΔ hΔC hWm
  have h1 := pow_mul_le_of_jump_chain T (by linarith) hjump j
  have h2 := hA j
  linarith

/-- **Cap at the records of large period plus exponential bounds on the tails of bounded type**
(Route M). With a cap `(P₀, C₀, B₀)`, the tail bound `TailExpGrowth T P₀` with base `Δ`, and the
linear dichotomy, the degeneration is bounded; no hypothesis on the periods of the tower is made,
and no contraction at the levels of small relative period is used. -/
theorem aPrioriBounds_of_recordCap_tailExp {T : WidthTower} {P₀ : ℕ} {C₀ B₀ : ℝ}
    (hL : LargePeriodRecordCap T P₀ C₀ B₀) (hD : T.LinearDichotomy)
    (hT : (∀ N : ℕ, ∃ k, N ≤ k ∧ P₀ < T.rel k) ∨ TailExpGrowth T P₀) : T.APrioriBounds := by
  rcases hT with hU | ⟨Δ, hΔ, hT⟩
  · exact aPrioriBounds_of_recordCap_unbounded hL hD hU
  · by_contra hunb
    set C : ℝ := max (max C₀ 2) (Δ + 1) with hCdef
    have hC₀ : C₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
    have hC2 : 2 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
    have hΔC : Δ < C := by
      have := le_max_right (max C₀ 2) (Δ + 1)
      linarith
    obtain ⟨m, hsmall, hjump⟩ := exists_small_period_chain (T := T) hC₀ hC2 hL
      (halving_of_linearDichotomy hD (by linarith)) hunb
    obtain ⟨A, hA⟩ := hT m hsmall
    have hWm := T.width_pos m
    obtain ⟨j, hj⟩ := exists_pow_lt_mul_pow (A := A) hΔ hΔC hWm
    have h1 := pow_mul_le_of_jump_chain T (by linarith) hjump j
    have h2 := hA j
    linarith

/-- A priori bounds give the exponential bound with base `1`: the true exponential rate of a
tower of bounded type is `0`, and `Δ_p̄` measures the method of proof, not the tower. -/
theorem expGrowth_of_aPrioriBounds {T : WidthTower} (h : T.APrioriBounds) : T.ExpGrowth := by
  obtain ⟨B, hB⟩ := h
  exact ⟨max B 1, 1, one_pos, fun k => by simpa using (hB k).trans (le_max_left _ _)⟩

/-! ### The tail form against the one-step form -/

/-- A uniform exponential bound is a tail bound at every period. -/
theorem tailExp_of_expGrowth {T : WidthTower} (h : T.ExpGrowth) (P₀ : ℕ) :
    TailExpGrowth T P₀ := by
  obtain ⟨A, Δ, hΔ, h⟩ := h
  refine ⟨Δ, hΔ, fun m _ => ⟨A * Δ ^ m, fun j => ?_⟩⟩
  have e : A * Δ ^ (m + j) = A * Δ ^ m * Δ ^ j := by ring
  rw [← e]
  exact h (m + j)

/-- **The one-step form implies the tail form**: a bound `W_{k+1} ≤ Δ W_k` at the levels of
relative period at most `P₀` gives `W_{m+j} ≤ W_m Δ^j` along every tail of bounded type, with the
constant `W_m` of the starting level. -/
theorem tailExp_of_oneStep {T : WidthTower} {P₀ : ℕ} {Δ : ℝ}
    (h : ∀ k, T.rel k ≤ P₀ → T.width (k + 1) ≤ Δ * T.width k) (hS : ∃ k, T.rel k ≤ P₀) :
    TailExpGrowth T P₀ := by
  obtain ⟨k₀, hk₀⟩ := hS
  have hΔ : 0 < Δ := by
    have h1 := h k₀ hk₀
    have h2 := T.width_pos k₀
    have h3 := T.width_pos (k₀ + 1)
    by_contra hneg
    have : Δ * T.width k₀ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hneg) h2.le
    linarith
  refine ⟨Δ, hΔ, fun m hm => ⟨T.width m, fun j => ?_⟩⟩
  induction j with
  | zero => simp
  | succ j ih =>
    calc T.width (m + (j + 1)) = T.width (m + j + 1) := by rw [add_assoc]
      _ ≤ Δ * T.width (m + j) := h (m + j) (hm _ (by omega))
      _ ≤ Δ * (T.width m * Δ ^ j) := by
          apply mul_le_mul_of_nonneg_left _ hΔ.le
          simpa [mul_comm] using ih
      _ = T.width m * Δ ^ (j + 1) := by ring

/-- The one-step contraction `Teichmuller` of `Degeneration.lean` gives the tail form at every
period. -/
theorem tailExp_of_teichmuller {T : WidthTower} (hT : T.Teichmuller) (P₀ : ℕ)
    (hS : ∃ k, T.rel k ≤ P₀) : TailExpGrowth T P₀ := by
  obtain ⟨Δ, hΔ⟩ := hT P₀
  exact tailExp_of_oneStep hΔ hS

/-- **The repository's `aPrioriBounds_of_tails` follows from the sharp form.** The one-step
contraction at the small periods, the cap at the large periods, and the linear dichotomy give a
priori bounds; the proof here uses the cap at records only and the tail bound, which is weaker than
the one-step contraction. -/
theorem aPrioriBounds_of_tails_again {T : WidthTower} {P₀ : ℕ} {C₀ B₀ : ℝ}
    (hT : T.Teichmuller) (hL : T.LargePeriodJumpCap P₀ C₀ B₀) (hD : T.LinearDichotomy) :
    T.APrioriBounds := by
  by_cases hS : ∃ k, T.rel k ≤ P₀
  · exact aPrioriBounds_of_recordCap_tailExp (largePeriodRecordCap_of_jumpCap hL) hD
      (Or.inr (tailExp_of_teichmuller hT P₀ hS))
  · push Not at hS
    exact aPrioriBounds_of_recordCap_unbounded (largePeriodRecordCap_of_jumpCap hL) hD
      (fun N => ⟨N, le_rfl, hS N⟩)

/-- **The tail form is strictly weaker than the one-step form.** There is a tower of relative
period `2` at every level, with a bound `W_k ≤ 2^k` (so a tail bound), that has no bound
`W_{k+1} ≤ Δ W_k` at all, for any `Δ`. -/
def alternatingTower : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun k => if Even k then 1 else 2 ^ k
  width_pos := fun k => by
    by_cases h : Even k
    · simp [h]
    · simp [h]

theorem alternatingTower_expGrowth : alternatingTower.ExpGrowth := by
  refine ⟨1, 2, by norm_num, fun k => ?_⟩
  show (if Even k then (1 : ℝ) else 2 ^ k) ≤ 1 * 2 ^ k
  by_cases h : Even k
  · simp only [h, ite_true, one_mul]
    exact one_le_pow₀ (by norm_num)
  · simp [h]

theorem alternatingTower_not_oneStep :
    ¬ ∃ Δ : ℝ, ∀ k, alternatingTower.rel k ≤ 2 →
      alternatingTower.width (k + 1) ≤ Δ * alternatingTower.width k := by
  rintro ⟨Δ, hΔ⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt Δ (by norm_num : (1 : ℝ) < 2)
  have hk := hΔ (2 * n) le_rfl
  have hev : Even (2 * n) := ⟨n, by ring⟩
  have hodd : ¬ Even (2 * n + 1) := by simp
  have e1 : alternatingTower.width (2 * n + 1) = (2 : ℝ) ^ (2 * n + 1) := by
    show (if Even (2 * n + 1) then (1 : ℝ) else 2 ^ (2 * n + 1)) = _
    simp [hodd]
  have e2 : alternatingTower.width (2 * n) = 1 := by
    show (if Even (2 * n) then (1 : ℝ) else 2 ^ (2 * n)) = _
    simp [hev]
  rw [e1, e2] at hk
  have h3 : (2 : ℝ) ^ n ≤ 2 ^ (2 * n + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

theorem tailExp_not_oneStep :
    TailExpGrowth alternatingTower 2 ∧
      ¬ ∃ Δ : ℝ, ∀ k, alternatingTower.rel k ≤ 2 →
        alternatingTower.width (k + 1) ≤ Δ * alternatingTower.width k :=
  ⟨tailExp_of_expGrowth alternatingTower_expGrowth 2, alternatingTower_not_oneStep⟩

end

end MLC.Research.WTC
