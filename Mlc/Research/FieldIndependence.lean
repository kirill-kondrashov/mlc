import Mlc.Research.RecordArgument

/-!
# The open lemmas of the programme are pairwise independent

A field of `ProgrammeInput` is closed when the other fields imply it; this happened to the one-step
Teichmüller contraction of an earlier programme (`WidthTower.aPrioriBounds_of_unbounded_cap`). This
module proves that no such closure is available among the lemmas that act on one tower: in each
pair that the root combines, neither member implies the other, and neither alone gives a priori
bounds.

* `boundedPair_independent` (Lemmas VT1 and VD1, the virtual levels of bounded relative periods):
  the tower `rel = 2`, `W_k = (k + 1)!` has the linear dichotomy and no exponential bound, and the
  tower `rel = 2`, `W_k = 2^k` has the exponential bound and no dichotomy. Neither has a priori
  bounds, and together the two properties give them (`aPrioriBounds_of_expGrowth`).
* `unboundedPair_independent` (Lemmas G and D, and VG2 and VD2, unbounded relative periods): the tower
  `rel k = k + 2`, `W_k = (k + 1)!` (`factTower`) has the linear dichotomy and no cap on the jumps at
  any threshold of the period, and the tower `rel k = k + 2`, `W_k = k + 2` has a cap at every
  threshold (it never jumps by `3`) and no linear dichotomy. Neither has a priori bounds, and together
  the two properties give them (`aPrioriBounds_of_unbounded_cap`).

The towers are abstract width towers; the statements say that the logical structure of the programme
leaves nothing to deduce, so a lemma closes only by new analysis.
-/

namespace MLC.Research

open Finset

noncomputable section

namespace WidthTower

/-- The tower of constant relative period `2` with widths `w`. -/
def periodTwo (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := w
  width_pos := hw

/-- The tower `rel = 2`, `W_k = (k + 1)!`. -/
def factTwo : WidthTower :=
  periodTwo (fun k => ((k + 1).factorial : ℝ)) fun k => by exact_mod_cast Nat.factorial_pos _

/-- The tower `rel = 2`, `W_k = 2^k`. -/
def powTwo : WidthTower := periodTwo (fun k => (2 : ℝ) ^ k) fun _ => by positivity

theorem factTwo_not_bounded : ¬ factTwo.APrioriBounds := by
  rintro ⟨B, hB⟩
  have h1 : (((⌈B⌉₊ + 1).factorial : ℕ) : ℝ) ≤ B := hB ⌈B⌉₊
  have h2 : (⌈B⌉₊ : ℝ) + 1 ≤ (((⌈B⌉₊ + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.self_le_factorial (⌈B⌉₊ + 1)
  have h3 := Nat.le_ceil B
  linarith

/-- The jump alternative holds above a threshold that depends on `C`, and a small `c` gives the
amplification at the finitely many pairs below it. -/
theorem factTwo_linearDichotomy : factTwo.LinearDichotomy := by
  intro C _
  obtain ⟨N, hN⟩ := exists_nat_ge C
  set W : ℝ := ∑ m ∈ range N, factTwo.width m with hW
  have hW0 : 0 ≤ W := Finset.sum_nonneg fun m _ => (factTwo.width_pos m).le
  refine ⟨1 / (W + 1), by positivity, 1, zero_le_one, fun k n => ?_⟩
  by_cases hkn : k + n < N
  · left
    have hw : factTwo.width (k + n) ≤ W :=
      Finset.single_le_sum (f := fun m => factTwo.width m)
        (fun m _ => (factTwo.width_pos m).le) (Finset.mem_range.mpr hkn)
    have hc : 1 / (W + 1) * factTwo.width (k + n) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      linarith
    have hp : (0 : ℝ) ≤ (factTwo.period k n : ℝ) := Nat.cast_nonneg _
    have hwk := factTwo.width_pos k
    unfold Amplifies
    nlinarith [mul_le_mul_of_nonneg_left hc hp]
  · right
    have hm : C ≤ ((k + n : ℕ) : ℝ) + 2 := by
      have : (N : ℝ) ≤ ((k + n : ℕ) : ℝ) := by exact_mod_cast not_lt.mp hkn
      linarith
    unfold Jumps
    show C * (((k + n + 1).factorial : ℕ) : ℝ) ≤ (((k + n + 1 + 1).factorial : ℕ) : ℝ)
    have e : (k + n + 1 + 1).factorial = (k + n + 2) * (k + n + 1).factorial :=
      Nat.factorial_succ (k + n + 1)
    rw [e]
    push_cast
    have hpos : (0 : ℝ) < (((k + n + 1).factorial : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorial_pos _
    have hm' : C ≤ (k : ℝ) + n + 2 := by push_cast at hm; linarith
    exact mul_le_mul_of_nonneg_right hm' hpos.le

theorem factTwo_not_expGrowth : ¬ factTwo.ExpGrowth := fun h =>
  factTwo_not_bounded (factTwo.aPrioriBounds_of_expGrowth (P := 2) (fun _ => le_rfl)
    factTwo_linearDichotomy.toDichotomy h)

theorem powTwo_expGrowth : powTwo.ExpGrowth :=
  ⟨1, 2, two_pos, fun k => by show (2 : ℝ) ^ k ≤ 1 * 2 ^ k; rw [one_mul]⟩

theorem powTwo_not_bounded : ¬ powTwo.APrioriBounds := by
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  have : (2 : ℝ) ^ n ≤ B := hB n
  linarith

theorem powTwo_not_dichotomy : ¬ powTwo.Dichotomy := fun h =>
  powTwo_not_bounded (powTwo.aPrioriBounds_of_expGrowth (P := 2) (fun _ => le_rfl) h powTwo_expGrowth)

/-- **Lemmas VT1 and VD1 are independent.** For towers of bounded relative periods, the linear
dichotomy does not give the exponential bound, the exponential bound does not give the dichotomy,
and neither gives a priori bounds; the two together give them (`aPrioriBounds_of_expGrowth`). -/
theorem boundedPair_independent :
    (∃ T : WidthTower, (∀ k, T.rel k ≤ 2) ∧ T.LinearDichotomy ∧ ¬ T.ExpGrowth ∧
      ¬ T.APrioriBounds) ∧
    (∃ T : WidthTower, (∀ k, T.rel k ≤ 2) ∧ T.ExpGrowth ∧ ¬ T.Dichotomy ∧ ¬ T.APrioriBounds) :=
  ⟨⟨factTwo, fun _ => le_rfl, factTwo_linearDichotomy, factTwo_not_expGrowth,
      factTwo_not_bounded⟩,
    ⟨powTwo, fun _ => le_rfl, powTwo_expGrowth, powTwo_not_dichotomy, powTwo_not_bounded⟩⟩

/-- The tower `rel k = k + 2`, `W_k = k + 2`: it grows by less than the factor `3` at every level. -/
def slowTower : WidthTower where
  rel := fun k => k + 2
  two_le := fun _ => by omega
  kind := fun _ => LevelKind.satellite
  width := fun k => (k : ℝ) + 2
  width_pos := fun k => by positivity

theorem slowTower_unbounded_rel : ∀ P : ℕ, ∃ k, P < slowTower.rel k :=
  fun P => ⟨P, show P < P + 2 by omega⟩

theorem slowTower_jumpCap (P₀ : ℕ) (B₀ : ℝ) : slowTower.LargePeriodJumpCap P₀ 3 B₀ := by
  intro m _ hj
  exfalso
  have h : 3 * ((m : ℝ) + 2) ≤ ((m + 1 : ℕ) : ℝ) + 2 := hj
  push_cast at h
  have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  linarith

theorem slowTower_not_bounded : ¬ slowTower.APrioriBounds := by
  rintro ⟨B, hB⟩
  have h1 : ((⌈B⌉₊ : ℕ) : ℝ) + 2 ≤ B := hB ⌈B⌉₊
  have h2 := Nat.le_ceil B
  linarith

theorem slowTower_not_linearDichotomy : ¬ slowTower.LinearDichotomy := fun h =>
  slowTower_not_bounded (slowTower.aPrioriBounds_of_unbounded_cap (slowTower_jumpCap 0 0) h
    (slowTower.exists_large_rel_ge slowTower_unbounded_rel 0))

theorem factTower_unbounded_rel : ∀ P : ℕ, ∃ k, P < factTower.rel k :=
  fun P => ⟨P, show P < P + 2 by omega⟩

theorem factTower_not_largePeriodJumpCap (P₀ : ℕ) (C₀ B₀ : ℝ) :
    ¬ factTower.LargePeriodJumpCap P₀ C₀ B₀ := fun h =>
  factTower_not_bounded (factTower.aPrioriBounds_of_unbounded_cap h factTower_linearDichotomy
    (factTower.exists_large_rel_ge factTower_unbounded_rel P₀))

/-- **Lemmas G and D (and VG2 and VD2) are independent.** For towers of unbounded relative periods,
the linear dichotomy does not give a cap on the jumps at any threshold of the period, a cap at every
threshold does not give the linear dichotomy, and neither gives a priori bounds; the two together give
them (`aPrioriBounds_of_unbounded_cap`). -/
theorem unboundedPair_independent :
    (∃ T : WidthTower, (∀ P : ℕ, ∃ k, P < T.rel k) ∧ T.LinearDichotomy ∧
      (∀ (P₀ : ℕ) (C₀ B₀ : ℝ), ¬ T.LargePeriodJumpCap P₀ C₀ B₀) ∧ ¬ T.APrioriBounds) ∧
    (∃ T : WidthTower, (∀ P : ℕ, ∃ k, P < T.rel k) ∧
      (∀ (P₀ : ℕ) (B₀ : ℝ), T.LargePeriodJumpCap P₀ 3 B₀) ∧ ¬ T.LinearDichotomy ∧
      ¬ T.APrioriBounds) :=
  ⟨⟨factTower, factTower_unbounded_rel, factTower_linearDichotomy,
      factTower_not_largePeriodJumpCap, factTower_not_bounded⟩,
    ⟨slowTower, slowTower_unbounded_rel, slowTower_jumpCap, slowTower_not_linearDichotomy,
      slowTower_not_bounded⟩⟩

end WidthTower

end

end MLC.Research
