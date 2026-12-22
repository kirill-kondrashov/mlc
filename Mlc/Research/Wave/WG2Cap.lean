import Mlc.Research.RecordArgument

/-!
# The cap `G` in the recursion: forms, equivalences, sharpness (nodes G.1.1, G.1.2, G.1.3)

This module closes, in the abstract model of `Mlc/Research/Degeneration.lean` (widths are positive
reals of a `WidthTower`; nothing here defines a conformal modulus), the nodes of the layer G.1 of
the problem tree.

* **G.1.1.** The cap `JumpCap C₀ B₀` is a pointwise statement (`jumpCap_iff_forall`) and is the
  one-step contraction with a factor `Δ` and a ceiling `B` (`CeilingContraction`,
  `exists_jumpCap_iff_exists_ceilingContraction`). It gives the exponential growth bound
  `ExpGrowth`, the published form of the Teichmüller contraction, with a base that depends on no
  period bound (`expGrowth_of_jumpCap`). The converse fails (`exists_expGrowth_not_jumpCap`),
  and the one-step form `Teichmuller` is not implied by a priori bounds
  (`exists_bounded_not_teichmuller`), so the cap is the right weakening.
* **G.1.2.** A priori bounds are equivalent to the linear dichotomy together with a cap
  (`aPrioriBounds_iff_linearDichotomy_and_jumpCap`), and, for towers of unbounded relative periods,
  with the cap at the large periods (`aPrioriBounds_iff_linearDichotomy_and_largePeriodJumpCap`).
  The two statements are independent (`jumpCap_not_imp_linearDichotomy`,
  `linearDichotomy_not_imp_jumpCap`).
* **G.1.3.** A ceiling that depends on the relative period `p` suffices exactly when it is bounded:
  for every function `B` of `p` that is unbounded above there is a tower with the Teichmüller
  contraction, the linear dichotomy and `W_{m+1} ≤ B (rel m)`, and unbounded degeneration
  (`exists_unbounded_periodCap`); `periodCap_suffices_iff` states the equivalence.

What is not modelled: the dynamical meaning of the widths and the proofs of `G` and `D` themselves.
These theorems say which logical forms of `G` are equivalent, necessary or too weak.
-/

namespace MLC.Research.WG2

open Finset

noncomputable section

/-! ### G.1.1: the cap as a one-step contraction with a ceiling -/

/-- The cap in pointwise form: at every level the degeneration either grows by less than the
factor `C₀` or lands below the ceiling `B₀`. -/
theorem jumpCap_iff_forall (T : WidthTower) (C₀ B₀ : ℝ) :
    T.JumpCap C₀ B₀ ↔ ∀ m, T.width (m + 1) < C₀ * T.width m ∨ T.width (m + 1) ≤ B₀ := by
  constructor
  · intro h m
    by_cases hj : T.Jumps C₀ m
    · exact Or.inr (h m hj)
    · left
      unfold WidthTower.Jumps at hj
      exact not_le.mp hj
  · intro h m hj
    unfold WidthTower.Jumps at hj
    rcases h m with h1 | h1
    · exact absurd hj (not_le.mpr h1)
    · exact h1

/-- The one-step contraction with the factor `Δ` above the ceiling `B`: each level is at most the
larger of `B` and `Δ` times the previous one. -/
def CeilingContraction (T : WidthTower) (Δ B : ℝ) : Prop :=
  ∀ m, T.width (m + 1) ≤ max B (Δ * T.width m)

theorem CeilingContraction.of_jumpCap {T : WidthTower} {C₀ B₀ : ℝ} (h : T.JumpCap C₀ B₀) :
    CeilingContraction T C₀ B₀ := fun m => by
  rcases (jumpCap_iff_forall T C₀ B₀).1 h m with h1 | h1
  · exact h1.le.trans (le_max_right _ _)
  · exact h1.trans (le_max_left _ _)

/-- A ceiling contraction with a positive factor `Δ` is a cap with the factor `2 Δ`: a jump by
`2 Δ` cannot come from the contraction branch, so it lands below the ceiling. -/
theorem CeilingContraction.jumpCap {T : WidthTower} {Δ B : ℝ} (hΔ : 0 < Δ)
    (h : CeilingContraction T Δ B) : T.JumpCap (2 * Δ) B := fun m hj => by
  unfold WidthTower.Jumps at hj
  have hw := T.width_pos m
  rcases le_max_iff.1 (h m) with h1 | h1
  · exact h1
  · exfalso
    nlinarith

/-- **G.1.1.** The cap is the one-step contraction with a positive factor above a ceiling. -/
theorem exists_jumpCap_iff_exists_ceilingContraction (T : WidthTower) :
    (∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀) ↔ ∃ Δ B : ℝ, 0 < Δ ∧ CeilingContraction T Δ B := by
  constructor
  · rintro ⟨C₀, B₀, hC, h⟩
    exact ⟨C₀, B₀, hC, CeilingContraction.of_jumpCap h⟩
  · rintro ⟨Δ, B, hΔ, h⟩
    exact ⟨2 * Δ, B, by positivity, h.jumpCap hΔ⟩

/-- **The cap gives the exponential growth bound, whatever the relative periods are.** The base is
`max 1 C₀` and the constant is the larger of `B₀`, `0` and the first degeneration. This is the
published form of the Teichmüller contraction (`WidthTower.ExpGrowth`), now with a base that
depends on no bound of the relative periods. -/
theorem expGrowth_of_jumpCap (T : WidthTower) {C₀ B₀ : ℝ} (hC : 0 < C₀)
    (h : T.JumpCap C₀ B₀) : T.ExpGrowth := by
  set Δ : ℝ := max 1 C₀ with hΔdef
  have hΔ1 : 1 ≤ Δ := le_max_left _ _
  have hΔC : C₀ ≤ Δ := le_max_right _ _
  have hΔ : 0 < Δ := by linarith
  set A : ℝ := max (max B₀ 0) (T.width 0) with hAdef
  have hAB : B₀ ≤ A := (le_max_left _ _).trans (le_max_left _ _)
  have hA0 : 0 ≤ A := (le_max_right _ _).trans (le_max_left _ _)
  have hAW : T.width 0 ≤ A := le_max_right _ _
  refine ⟨A, Δ, hΔ, fun k => ?_⟩
  induction k with
  | zero => simpa using hAW
  | succ k ih =>
    have hpow : 1 ≤ Δ ^ (k + 1) := one_le_pow₀ hΔ1
    have hcm := CeilingContraction.of_jumpCap h k
    rcases le_max_iff.1 hcm with h1 | h1
    · calc T.width (k + 1) ≤ B₀ := h1
        _ ≤ A := hAB
        _ ≤ A * Δ ^ (k + 1) := by nlinarith
    · calc T.width (k + 1) ≤ C₀ * T.width k := h1
        _ ≤ C₀ * (A * Δ ^ k) := mul_le_mul_of_nonneg_left ih hC.le
        _ ≤ Δ * (A * Δ ^ k) := mul_le_mul_of_nonneg_right hΔC (by positivity)
        _ = A * Δ ^ (k + 1) := by ring

/-- The tower with relative periods `2` whose degeneration is `1` at the even levels and `2 ^ k`
at the odd levels `k`. -/
def spikeTower : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun k => if Even k then 1 else 2 ^ k
  width_pos := fun k => by
    split_ifs
    · exact one_pos
    · positivity

/-- The exponential growth bound does not give the cap: `spikeTower` grows at most like `2 ^ k`,
and it jumps from `1` to `2 ^ {k+1}` at every even level `k`. -/
theorem exists_expGrowth_not_jumpCap :
    ∃ T : WidthTower, T.ExpGrowth ∧ ¬ ∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀ := by
  refine ⟨spikeTower, ⟨1, 2, by norm_num, fun k => ?_⟩, ?_⟩
  · show (if Even k then (1 : ℝ) else 2 ^ k) ≤ 1 * 2 ^ k
    split_ifs
    · rw [one_mul]
      exact one_le_pow₀ (by norm_num)
    · rw [one_mul]
  · rintro ⟨C₀, B₀, -, h⟩
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (max C₀ B₀) (by norm_num : (1 : ℝ) < 2)
    set k := 2 * j with hk
    have hev : Even k := ⟨j, by omega⟩
    have hodd : ¬ Even (k + 1) := by
      rw [Nat.not_even_iff_odd]
      exact hev.add_one
    have hw0 : spikeTower.width k = 1 := by
      show (if Even k then (1 : ℝ) else 2 ^ k) = 1
      rw [ite_eq_left hev]
    have hw1 : spikeTower.width (k + 1) = 2 ^ (k + 1) := by
      show (if Even (k + 1) then (1 : ℝ) else 2 ^ (k + 1)) = 2 ^ (k + 1)
      rw [ite_eq_right hodd]
    have hjk : (2 : ℝ) ^ j ≤ 2 ^ (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hlt : max C₀ B₀ < 2 ^ (k + 1) := lt_of_lt_of_le hj hjk
    have hJ : spikeTower.Jumps C₀ k := by
      unfold WidthTower.Jumps
      rw [hw0, hw1, mul_one]
      exact ((le_max_left _ _).trans hlt.le)
    have := h k hJ
    rw [hw1] at this
    have h2 : B₀ ≤ max C₀ B₀ := le_max_right _ _
    linarith

/-- The tower with relative periods `2` whose degeneration is `1` at the even levels and `1 / (k+1)`
at the odd levels `k`. -/
def dipTower : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun k => if Even k then 1 else 1 / ((k : ℝ) + 1)
  width_pos := fun k => by
    split_ifs
    · exact one_pos
    · positivity

/-- A priori bounds do not give the one-step Teichmüller contraction: `dipTower` is bounded by `1`
with all relative periods `2`, and the ratio `W_{k+1} / W_k = k + 1` at the odd levels `k` is not
bounded. So the cap, which a priori bounds do give, is the right weakening of the one-step form. -/
theorem exists_bounded_not_teichmuller :
    ∃ T : WidthTower, T.APrioriBounds ∧ ¬ T.Teichmuller := by
  refine ⟨dipTower, ⟨1, fun k => ?_⟩, ?_⟩
  · show (if Even k then (1 : ℝ) else 1 / ((k : ℝ) + 1)) ≤ 1
    split_ifs
    · exact le_rfl
    · rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  · intro hT
    obtain ⟨Δ, hΔ⟩ := hT 2
    obtain ⟨j, hj⟩ := exists_nat_gt Δ
    set k := 2 * j + 1 with hk
    have hodd : ¬ Even k := by
      rw [Nat.not_even_iff_odd]
      exact ⟨j, rfl⟩
    have hev : Even (k + 1) := ⟨j + 1, by omega⟩
    have h1 := hΔ k le_rfl
    have hw1 : dipTower.width (k + 1) = 1 := by
      show (if Even (k + 1) then (1 : ℝ) else 1 / (((k + 1 : ℕ) : ℝ) + 1)) = 1
      rw [ite_eq_left hev]
    have hw0 : dipTower.width k = 1 / ((k : ℝ) + 1) := by
      show (if Even k then (1 : ℝ) else 1 / ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1)
      rw [ite_eq_right hodd]
    rw [hw1, hw0] at h1
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h2 : (k : ℝ) + 1 ≤ Δ := by
      have := h1
      rw [mul_one_div, le_div_iff₀ hk1] at this
      linarith
    have h3 : (j : ℝ) ≤ k := by
      have : j ≤ k := by omega
      exact_mod_cast this
    linarith

/-! ### G.1.2: the cap and the linear dichotomy are equivalent to the a priori bounds -/

/-- **G.1.2.** A priori bounds hold if and only if the linear dichotomy holds and the jumps are
capped. Each factor is implied by the bounds, and the two together give them. -/
theorem aPrioriBounds_iff_linearDichotomy_and_jumpCap (T : WidthTower) :
    T.APrioriBounds ↔ T.LinearDichotomy ∧ ∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀ := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := h
    exact ⟨WidthTower.APrioriBounds.linearDichotomy ⟨B, hB⟩, 1, B, one_pos,
      fun m _ => hB (m + 1)⟩
  · rintro ⟨hD, C₀, B₀, hC, hJ⟩
    exact T.aPrioriBounds_of_jumpCap hC hJ hD

/-- For a tower of unbounded relative periods the same equivalence holds with the cap at the levels
of large relative period only, and no contraction is needed. -/
theorem aPrioriBounds_iff_linearDichotomy_and_largePeriodJumpCap (T : WidthTower)
    (hU : ∀ P : ℕ, ∃ k, P < T.rel k) :
    T.APrioriBounds ↔ T.LinearDichotomy ∧ ∃ (P₀ : ℕ) (C₀ B₀ : ℝ), T.LargePeriodJumpCap P₀ C₀ B₀ := by
  constructor
  · intro h
    obtain ⟨B, hB⟩ := h
    exact ⟨WidthTower.APrioriBounds.linearDichotomy ⟨B, hB⟩, 0, 1, B,
      fun m _ _ => hB (m + 1)⟩
  · rintro ⟨hD, P₀, C₀, B₀, hL⟩
    exact T.aPrioriBounds_of_unbounded_cap hL hD (T.exists_large_rel_ge hU P₀)

/-- The cap does not give the linear dichotomy: a tower with a uniform growth bound and the
dichotomy with a superlinear error has a cap and unbounded degeneration, hence no linear
dichotomy. -/
theorem jumpCap_not_imp_linearDichotomy :
    ∃ T : WidthTower, (∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀) ∧ ¬ T.LinearDichotomy := by
  obtain ⟨T, hG, -, hB⟩ := WidthTower.exists_unbounded_of_growth_dichotomy
  have hcap : T.JumpCap (2 + 1) 0 := T.jumpCap_of_growth hG 0
  refine ⟨T, ⟨2 + 1, 0, by norm_num, hcap⟩, fun hD => hB ?_⟩
  exact T.aPrioriBounds_of_jumpCap (by norm_num) hcap hD

/-- The linear dichotomy does not give the cap: the tower of widths `(k+1)!`. -/
theorem linearDichotomy_not_imp_jumpCap :
    ∃ T : WidthTower, T.LinearDichotomy ∧ ¬ ∃ C₀ B₀ : ℝ, 0 < C₀ ∧ T.JumpCap C₀ B₀ :=
  ⟨WidthTower.factTower, WidthTower.factTower_linearDichotomy, WidthTower.factTower_not_jumpCap⟩

/-! ### G.1.3: a ceiling that depends on the relative period -/

/-- A cap whose ceiling is a function `B` of the relative period of the level. -/
def PeriodCap (T : WidthTower) (C₀ : ℝ) (B : ℕ → ℝ) : Prop :=
  ∀ m, T.Jumps C₀ m → T.width (m + 1) ≤ B (T.rel m)

/-- Towers of widths `(k+1)!` with relative periods `rel k ≥ k + 2`. -/
def factLike (rel : ℕ → ℕ) (hrel : ∀ k, k + 2 ≤ rel k) : WidthTower where
  rel := rel
  two_le := fun k => by have := hrel k; omega
  kind := fun _ => LevelKind.satellite
  width := fun k => ((k + 1).factorial : ℝ)
  width_pos := fun k => by exact_mod_cast Nat.factorial_pos (k + 1)

theorem factLike_width_succ (rel : ℕ → ℕ) (hrel : ∀ k, k + 2 ≤ rel k) (k : ℕ) :
    (factLike rel hrel).width (k + 1) = ((k : ℝ) + 2) * (factLike rel hrel).width k := by
  show (((k + 1 + 1).factorial : ℕ) : ℝ) = ((k : ℝ) + 2) * (((k + 1).factorial : ℕ) : ℝ)
  have e : (k + 1 + 1).factorial = (k + 2) * (k + 1).factorial := Nat.factorial_succ (k + 1)
  rw [e]
  push_cast
  ring

theorem factLike_teichmuller (rel : ℕ → ℕ) (hrel : ∀ k, k + 2 ≤ rel k) :
    (factLike rel hrel).Teichmuller := by
  intro P
  refine ⟨P, fun k hk => ?_⟩
  have hk' : k + 2 ≤ P := (hrel k).trans hk
  rw [factLike_width_succ]
  have hk'' : ((k : ℝ) + 2) ≤ (P : ℝ) := by exact_mod_cast hk'
  exact mul_le_mul_of_nonneg_right hk'' ((factLike rel hrel).width_pos k).le

theorem factLike_not_bounded (rel : ℕ → ℕ) (hrel : ∀ k, k + 2 ≤ rel k) :
    ¬ (factLike rel hrel).APrioriBounds := by
  rintro ⟨B, hB⟩
  have h1 : (((⌈B⌉₊ + 1).factorial : ℕ) : ℝ) ≤ B := hB ⌈B⌉₊
  have h2 : (⌈B⌉₊ : ℝ) + 1 ≤ (((⌈B⌉₊ + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.self_le_factorial (⌈B⌉₊ + 1)
  have h3 := Nat.le_ceil B
  linarith

/-- A tower whose degeneration is eventually multiplied by more than any fixed factor at every
level satisfies the linear dichotomy: the jump alternative covers all levels above a threshold, and
the finitely many levels below it need a small constant `c` only. -/
theorem linearDichotomy_of_ratio (T : WidthTower)
    (h : ∀ C : ℝ, ∃ N : ℕ, ∀ m, N ≤ m → C * T.width m ≤ T.width (m + 1)) :
    T.LinearDichotomy := by
  intro C _
  obtain ⟨N, hN⟩ := h C
  set W : ℝ := ∑ m ∈ range N, T.width m with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun m _ => (T.width_pos m).le
  refine ⟨1 / (W + 1), by positivity, 1, zero_le_one, fun k n => ?_⟩
  by_cases hkn : k + n < N
  · left
    have hw : T.width (k + n) ≤ W :=
      Finset.single_le_sum (f := fun m => T.width m)
        (fun m _ => (T.width_pos m).le) (Finset.mem_range.mpr hkn)
    have hc : 1 / (W + 1) * T.width (k + n) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hp : (0 : ℝ) ≤ (T.period k n : ℝ) := Nat.cast_nonneg _
    have hwk := T.width_pos k
    unfold WidthTower.Amplifies
    nlinarith [mul_le_mul_of_nonneg_left hc hp]
  · right
    exact hN (k + n) (not_lt.mp hkn)

theorem factLike_linearDichotomy (rel : ℕ → ℕ) (hrel : ∀ k, k + 2 ≤ rel k) :
    (factLike rel hrel).LinearDichotomy := by
  apply linearDichotomy_of_ratio
  intro C
  obtain ⟨N, hN⟩ := exists_nat_ge C
  refine ⟨N, fun m hm => ?_⟩
  rw [factLike_width_succ]
  have hm' : C ≤ (m : ℝ) + 2 := by
    have : (N : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  exact mul_le_mul_of_nonneg_right hm' ((factLike rel hrel).width_pos m).le

/-- **G.1.3 (the example of the node).** With relative periods `k + 2` and widths `(k+1)!` the
degeneration at the next level is `(rel m)!`: the cap with the ceiling `B p = p!` holds, so does
the Teichmüller contraction and the linear dichotomy, and the tower is unbounded. -/
theorem factTower_periodCap (C₀ : ℝ) :
    PeriodCap WidthTower.factTower C₀ (fun p => (p.factorial : ℝ)) := fun m _ => by
  show (((m + 1 + 1).factorial : ℕ) : ℝ) ≤ (((m + 2).factorial : ℕ) : ℝ)
  exact le_rfl

/-- If the ceiling is unbounded above, then in every window `[N, ∞)` of periods it exceeds every
bound. -/
theorem exists_ge_lt_of_unbounded (B : ℕ → ℝ) (hB : ∀ x : ℝ, ∃ p, x < B p) (x : ℝ) (N : ℕ) :
    ∃ p, N ≤ p ∧ x < B p := by
  obtain ⟨p, hp⟩ := hB (|x| + ∑ q ∈ range N, |B q|)
  refine ⟨p, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have h1 : |B p| ≤ ∑ q ∈ range N, |B q| :=
      Finset.single_le_sum (f := fun q => |B q|) (fun q _ => abs_nonneg _)
        (Finset.mem_range.mpr hlt)
    have h2 : B p ≤ |B p| := le_abs_self _
    have h3 : 0 ≤ |x| := abs_nonneg x
    linarith
  · have h1 : x ≤ |x| := le_abs_self x
    have h2 : 0 ≤ ∑ q ∈ range N, |B q| := Finset.sum_nonneg fun q _ => abs_nonneg _
    linarith

/-- **A ceiling that depends on the period does not help unless it is bounded.** For every
function `B` of the relative period that is unbounded above there is a tower with the Teichmüller
contraction, the linear dichotomy and `W_{m+1} ≤ B (rel m)` at every level, with unbounded
degeneration. -/
theorem exists_unbounded_periodCap (B : ℕ → ℝ) (hB : ∀ x : ℝ, ∃ p, x < B p) :
    ∃ T : WidthTower, T.Teichmuller ∧ T.LinearDichotomy ∧
      (∀ m, T.width (m + 1) ≤ B (T.rel m)) ∧ ¬ T.APrioriBounds := by
  have hex : ∀ m : ℕ, ∃ p, m + 2 ≤ p ∧ (((m + 2).factorial : ℕ) : ℝ) < B p :=
    fun m => exists_ge_lt_of_unbounded B hB _ _
  choose rel hrel1 hrel2 using hex
  refine ⟨factLike rel hrel1, factLike_teichmuller rel hrel1, factLike_linearDichotomy rel hrel1,
    fun m => ?_, factLike_not_bounded rel hrel1⟩
  show (((m + 1 + 1).factorial : ℕ) : ℝ) ≤ B (rel m)
  exact (hrel2 m).le

/-- **G.1.3.** A ceiling `B` that is a function of the relative period suffices for the a priori
bounds (with the Teichmüller contraction and the linear dichotomy) if and only if `B` is bounded:
the cap must be uniform in the relative period. -/
theorem periodCap_suffices_iff (B : ℕ → ℝ) :
    (∀ T : WidthTower, T.Teichmuller → T.LinearDichotomy →
        (∀ m, T.width (m + 1) ≤ B (T.rel m)) → T.APrioriBounds) ↔ ∃ B₀ : ℝ, ∀ p, B p ≤ B₀ := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨T, hT, hD, hcap, hnb⟩ := exists_unbounded_periodCap B hne
    exact hnb (h T hT hD hcap)
  · rintro ⟨B₀, hB₀⟩ T _ hD hcap
    have hJ : T.JumpCap 1 B₀ := fun m _ => (hcap m).trans (hB₀ _)
    exact T.aPrioriBounds_of_jumpCap one_pos hJ hD

end

end MLC.Research.WG2
