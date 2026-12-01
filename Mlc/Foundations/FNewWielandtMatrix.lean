import Mlc.Foundations.FNewPrimitiveMatrix
import Mlc.Foundations.FNewWielandtSharp
/-!
# The Wielandt matrix: the exponent bound `(M - 1)^2 + 1` is attained

The `0/1` integer matrix of the Wielandt relation (`wielandtRel`) is primitive, and the
`(0, 0)` entry of its `(M - 1)^2`-th power vanishes, `M = m + 2`. Together with
`isPrimitive_pow_pos_of_le` this is Wielandt's theorem with its sharpness: the largest
exponent of a primitive `M × M` matrix is exactly `(M - 1)^2 + 1`.
-/

namespace MLC.Foundations.New

open Matrix

/-- The Wielandt matrix over `ℤ`. -/
noncomputable def wielandtMatrix (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ :=
  Matrix.of fun i j => by classical exact if wielandtRel m i j then 1 else 0

theorem wielandtMatrix_nonneg (m : ℕ) (i j : Fin (m + 2)) : 0 ≤ wielandtMatrix m i j := by
  classical
  unfold wielandtMatrix
  simp only [of_apply]
  split_ifs <;> norm_num

theorem wielandtMatrix_pos_iff (m : ℕ) (i j : Fin (m + 2)) :
    0 < wielandtMatrix m i j ↔ wielandtRel m i j := by
  classical
  unfold wielandtMatrix
  simp only [of_apply]
  split_ifs with h <;> simp [h]

theorem wielandtMatrix_rel (m : ℕ) :
    (fun i j => 0 < wielandtMatrix m i j) = wielandtRel m := by
  funext i j; exact propext (wielandtMatrix_pos_iff m i j)

/-- The Wielandt matrix is primitive. -/
theorem isPrimitive_wielandtMatrix (m : ℕ) : (wielandtMatrix m).IsPrimitive := by
  rw [isPrimitive_iff_isPrimitiveRel (wielandtMatrix_nonneg m), wielandtMatrix_rel]
  exact isPrimitiveRel_wielandtRel m

/-- **Sharpness of Wielandt's theorem**: `(W ^ (M - 1)^2) 0 0 = 0` for the Wielandt matrix. -/
theorem wielandtMatrix_pow_apply_zero (m : ℕ) :
    (wielandtMatrix m ^ ((m + 1) ^ 2)) 0 0 = 0 := by
  have h := pow_pos_iff_reach (wielandtMatrix_nonneg m) ((m + 1) ^ 2) 0 0
  rw [wielandtMatrix_rel] at h
  have hn := not_reach_wielandtRel m
  have h0 := pow_apply_nonneg (wielandtMatrix_nonneg m) ((m + 1) ^ 2) 0 0
  rcases h0.lt_or_eq with hl | he
  · exact absurd (h.1 hl) hn
  · exact he.symm

end MLC.Foundations.New
