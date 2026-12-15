import Mlc.Foundations.FNewWielandt
import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Wielandt's exponent theorem for primitive nonnegative matrices

For a nonnegative square matrix `A` over a linearly ordered ring (Mathlib's `Matrix.IsPrimitive`:
nonnegative entries, and some positive power is entrywise positive) we prove:

* `pow_pos_iff_reach`: `0 < (A ^ k) i j` iff there is a walk of length `k` from `i` to `j` in the
  digraph of the positive entries;
* `isPrimitive_pow_pos_of_le` (**Wielandt 1950**): `A ^ n > 0` entrywise for every
  `n ≥ (M - 1)^2 + 1`, `M` the size of `A`;
* `two_le_pow_of_isPrimitive` (the "covering twice" variant used in the Wave Lemma of
  Dudko–Lyubich): an integer primitive matrix with one entry `≥ 2` has `A ^ n ≥ 2` entrywise for
  every `n ≥ 2 ((M - 1)^2 + 1) + 1`, and this threshold is at most `M ^ 3` for `M ≥ 2`;
* `not_isPrimitive_of_functional`: a matrix with exactly one positive entry in every row (for
  example the matrix of a rotation of the sides) is imprimitive as soon as `M ≥ 2`.
-/

namespace MLC.Foundations.New

open Matrix Finset

variable {n R : Type*} [Fintype n] [DecidableEq n] [Ring R] [LinearOrder R] [IsOrderedRing R]
  [PosMulStrictMono R] [Nontrivial R]

/-- Positive entries of the powers of a nonnegative matrix are the walks of its digraph. -/
theorem pow_pos_iff_reach {A : Matrix n n R} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : n) :
    0 < (A ^ k) i j ↔ Reach (fun a b => 0 < A a b) k i j := by
  induction k generalizing j with
  | zero =>
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, Matrix.one_apply_ne h]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, reach_succ]
    rw [Finset.sum_pos_iff_of_nonneg
      (fun l _ => mul_nonneg (pow_apply_nonneg hA k i l) (hA l j))]
    constructor
    · rintro ⟨l, -, hl⟩
      have h1 : 0 < (A ^ k) i l := by
        rcases (pow_apply_nonneg hA k i l).lt_or_eq with h | h
        · exact h
        · rw [← h, zero_mul] at hl; exact absurd hl (lt_irrefl 0)
      have h2 : 0 < A l j := by
        rcases (hA l j).lt_or_eq with h | h
        · exact h
        · rw [← h, mul_zero] at hl; exact absurd hl (lt_irrefl 0)
      exact ⟨l, (ih l).1 h1, h2⟩
    · rintro ⟨l, hl, hlj⟩
      exact ⟨l, Finset.mem_univ l, mul_pos ((ih l).2 hl) hlj⟩

/-- A nonnegative matrix is primitive iff the digraph of its positive entries is primitive. -/
theorem isPrimitive_iff_isPrimitiveRel {A : Matrix n n R} (hA : ∀ i j, 0 ≤ A i j) :
    A.IsPrimitive ↔ IsPrimitiveRel (fun a b => 0 < A a b) := by
  rw [Matrix.isPrimitive_iff]
  simp only [IsPrimitiveRel, ← pow_pos_iff_reach hA]
  exact ⟨fun h => h.2, fun h => ⟨hA, h⟩⟩

/-- **Wielandt's theorem** (Wielandt 1950; Horn–Johnson, *Matrix analysis*, Cor. 8.5.9):
if `A` is a primitive `M × M` matrix, then `A ^ k` is entrywise positive for every
`k ≥ (M - 1)^2 + 1`. -/
theorem isPrimitive_pow_pos_of_le {A : Matrix n n R} (hA : A.IsPrimitive) {k : ℕ}
    (hk : (Fintype.card n - 1) ^ 2 + 1 ≤ k) (i j : n) : 0 < (A ^ k) i j :=
  (pow_pos_iff_reach hA.nonneg k i j).2
    (wielandt ((isPrimitive_iff_isPrimitiveRel hA.nonneg).1 hA) hk i j)

/-- A matrix whose digraph is functional (in every row exactly the entry `σ i` is positive) is
imprimitive on two or more indices; this applies to the matrix of a rotation of the sides. -/
theorem not_isPrimitive_of_functional {A : Matrix n n R} (σ : n → n)
    (hσ : ∀ i j, 0 < A i j ↔ j = σ i) {a b : n} (hab : a ≠ b) : ¬ A.IsPrimitive := by
  intro hA
  have := (isPrimitive_iff_isPrimitiveRel hA.nonneg).1 hA
  have e : (fun i j => 0 < A i j) = (fun i j => j = σ i) := by
    funext i j; exact propext (hσ i j)
  rw [e] at this
  exact not_isPrimitiveRel_of_functional σ hab this

omit [Fintype n] in
/-- Non-vacuity of the hypothesis of the rotation lemma: the permutation matrix of `σ` over `ℤ`. -/
theorem permMatrix_pos_iff (σ : Equiv.Perm n) (i j : n) :
    0 < (fun a b => if b = σ a then (1 : ℤ) else 0) i j ↔ j = σ i := by
  by_cases h : j = σ i <;> simp [h]

omit [PosMulStrictMono R] [Nontrivial R] in
/-- The entrywise lower bound `(A ^ (a + 1 + b)) x y ≥ (A ^ a) x i * A i j * (A ^ b) j y` for a
nonnegative matrix. -/
theorem pow_apply_ge_mul {A : Matrix n n R} (hA : ∀ i j, 0 ≤ A i j) (a b : ℕ) (x i j y : n) :
    (A ^ a) x i * A i j * (A ^ b) j y ≤ (A ^ (a + 1 + b)) x y := by
  rw [pow_add, pow_succ, Matrix.mul_apply]
  have hA1 : ∀ m, 0 ≤ (A ^ a * A) x m := fun m => by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg fun l _ => mul_nonneg (pow_apply_nonneg hA a x l) (hA l m)
  refine le_trans ?_ (Finset.single_le_sum (f := fun m => (A ^ a * A) x m * (A ^ b) m y)
    (fun m _ => mul_nonneg (hA1 m) (pow_apply_nonneg hA b m y)) (Finset.mem_univ j))
  refine mul_le_mul_of_nonneg_right ?_ (pow_apply_nonneg hA b j y)
  rw [Matrix.mul_apply]
  exact Finset.single_le_sum (f := fun l => (A ^ a) x l * A l j)
    (fun l _ => mul_nonneg (pow_apply_nonneg hA a x l) (hA l j)) (Finset.mem_univ i)

/-- **Covering twice.** An integer primitive `M × M` matrix with an entry `≥ 2` has every entry of
`A ^ k` at least `2` for every `k ≥ 2 ((M - 1)^2 + 1) + 1`. -/
theorem two_le_pow_of_isPrimitive {A : Matrix n n ℤ} (hA : A.IsPrimitive) {i₀ j₀ : n}
    (h2 : 2 ≤ A i₀ j₀) {k : ℕ} (hk : 2 * ((Fintype.card n - 1) ^ 2 + 1) + 1 ≤ k) (x y : n) :
    2 ≤ (A ^ k) x y := by
  set N := (Fintype.card n - 1) ^ 2 + 1
  have hsplit : k = N + 1 + (k - N - 1) := by omega
  have h1 : 1 ≤ (A ^ N) x i₀ := isPrimitive_pow_pos_of_le hA le_rfl x i₀
  have h3 : 1 ≤ (A ^ (k - N - 1)) j₀ y := isPrimitive_pow_pos_of_le hA (by omega) j₀ y
  have key := pow_apply_ge_mul hA.nonneg N (k - N - 1) x i₀ j₀ y
  rw [← hsplit] at key
  have : 2 ≤ (A ^ N) x i₀ * A i₀ j₀ * (A ^ (k - N - 1)) j₀ y := by
    have h12 : 2 ≤ (A ^ N) x i₀ * A i₀ j₀ := by nlinarith
    nlinarith
  exact le_trans this key

/-- The threshold of the covering-twice theorem is at most `M ^ 3` once `M ≥ 2`. -/
theorem covering_threshold_le_cube {M : ℕ} (hM : 2 ≤ M) : 2 * ((M - 1) ^ 2 + 1) + 1 ≤ M ^ 3 := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 2 := ⟨M - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega]
  nlinarith [sq_nonneg m]

/-- **The covering time of the Wave Lemma** (register entry R30, part (d)). For an integer
primitive `M × M` matrix (`M ≥ 2`) with an entry `≥ 2`, the power `n = M ^ 3` (and every
`n ≥ 2 (M - 1)^2 + 3`) has all entries `≥ 2`. -/
theorem exists_pow_two_le_of_isPrimitive {A : Matrix n n ℤ} (hA : A.IsPrimitive) {i₀ j₀ : n}
    (h2 : 2 ≤ A i₀ j₀) (hM : 2 ≤ Fintype.card n) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card n ^ 3 ∧ ∀ x y, 2 ≤ (A ^ k) x y :=
  ⟨2 * ((Fintype.card n - 1) ^ 2 + 1) + 1, by omega, covering_threshold_le_cube hM,
    two_le_pow_of_isPrimitive hA h2 le_rfl⟩

/-- Non-vacuity: the all-ones `2 × 2` integer matrix plus a `2` is primitive with an entry `≥ 2`. -/
example : (Matrix.of fun i j : Fin 2 => if i = 0 ∧ j = 0 then (2 : ℤ) else 1).IsPrimitive :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp,
   1, one_pos, fun i j => by fin_cases i <;> fin_cases j <;> simp⟩

end MLC.Foundations.New
