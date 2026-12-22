import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image

/-!
# Critical values of the iterates of `z ↦ z² + c`

For `f_c(z) = z² + c` the chain rule gives `(f_c^n)'(z) = ∏_{i < n} 2 f_c^i(z)`, so the critical
points of `f_c^n` are the points `z` with `f_c^i(z) = 0` for some `i < n`, and every critical
value of `f_c^n` is a point `f_c^m(0)` of the critical orbit with `1 ≤ m ≤ n`
(Milnor, *Dynamics in one complex variable*, §9; Douady–Hubbard, *Orsay notes*, Exposé III).

Consequently, for any target set `U`, the number of critical values of `f_c^n` lying in `U` is at
most the number of times `m ∈ [1, n]` at which the critical orbit visits `U`
(`card_critValues_le`). This is the counting half of register entry R115: the singular values of a
return map built from restrictions of `f_c^n` to components of preimages (which are proper, hence
branched coverings over the complement of their critical values) lie in the visits of the critical
orbit to the target; the retained returns of the virtual flower bound this number by `k + 1`.
-/

namespace MLC.Foundations.New

open Finset

/-- The quadratic family `f_c(z) = z² + c`. -/
def quad (c : ℂ) (z : ℂ) : ℂ := z ^ 2 + c

theorem hasDerivAt_quad (c z : ℂ) : HasDerivAt (quad c) (2 * z) z := by
  have h := (hasDerivAt_pow 2 z).add_const c
  unfold quad
  convert h using 1
  norm_num

/-- The chain rule for the iterates of `f_c`. -/
theorem hasDerivAt_quad_iterate (c z : ℂ) (n : ℕ) :
    HasDerivAt (quad c)^[n] (∏ i ∈ range n, 2 * (quad c)^[i] z) z := by
  induction n with
  | zero => simpa using hasDerivAt_id z
  | succ n ih =>
    rw [Function.iterate_succ', prod_range_succ, mul_comm]
    exact (hasDerivAt_quad c _).comp z ih

theorem deriv_quad_iterate (c z : ℂ) (n : ℕ) :
    deriv (quad c)^[n] z = ∏ i ∈ range n, 2 * (quad c)^[i] z :=
  (hasDerivAt_quad_iterate c z n).deriv

/-- Critical points of `f_c^n`: some earlier iterate hits the critical point `0`. -/
theorem deriv_quad_iterate_eq_zero_iff (c z : ℂ) (n : ℕ) :
    deriv (quad c)^[n] z = 0 ↔ ∃ i < n, (quad c)^[i] z = 0 := by
  rw [deriv_quad_iterate, prod_eq_zero_iff]
  simp

/-- **Critical values of `f_c^n` lie on the critical orbit**: if `z` is a critical point of `f_c^n`
then `f_c^n(z) = f_c^m(0)` for some `1 ≤ m ≤ n`. -/
theorem critValue_mem_orbit {c z : ℂ} {n : ℕ} (hz : deriv (quad c)^[n] z = 0) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ (quad c)^[n] z = (quad c)^[m] 0 := by
  obtain ⟨i, hi, h0⟩ := (deriv_quad_iterate_eq_zero_iff c z n).1 hz
  refine ⟨n - i, by omega, by omega, ?_⟩
  rw [← h0, ← Function.iterate_add_apply, Nat.sub_add_cancel hi.le]

/-- The critical values of `f_c^n` in a set `U` are among the visits `f_c^m(0) ∈ U`,
`1 ≤ m ≤ n`, of the critical orbit. -/
theorem critValues_subset (c : ℂ) (n : ℕ) (U : Set ℂ) [DecidablePred (· ∈ U)] :
    {w | w ∈ U ∧ ∃ z, deriv (quad c)^[n] z = 0 ∧ (quad c)^[n] z = w} ⊆
      ((Icc 1 n).filter (fun m => (quad c)^[m] 0 ∈ U)).image (fun m => (quad c)^[m] 0) := by
  rintro w ⟨hwU, z, hz, rfl⟩
  obtain ⟨m, h1, h2, heq⟩ := critValue_mem_orbit hz
  simp only [coe_image, coe_filter, mem_Icc, Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨m, ⟨⟨h1, h2⟩, heq ▸ hwU⟩, heq.symm⟩

/-- **Counting the critical values in the target.** The set of critical values of `f_c^n` in `U`
is finite, of cardinality at most the number of visits of the critical orbit to `U` at the times
`1 ≤ m ≤ n`. -/
theorem card_critValues_le (c : ℂ) (n : ℕ) (U : Set ℂ) [DecidablePred (· ∈ U)] :
    {w | w ∈ U ∧ ∃ z, deriv (quad c)^[n] z = 0 ∧ (quad c)^[n] z = w}.ncard ≤
      ((Icc 1 n).filter (fun m => (quad c)^[m] 0 ∈ U)).card := by
  calc _ ≤ (((Icc 1 n).filter (fun m => (quad c)^[m] 0 ∈ U)).image
          (fun m => (quad c)^[m] 0) : Set ℂ).ncard :=
        Set.ncard_le_ncard (critValues_subset c n U) (Finset.finite_toSet _)
    _ = (((Icc 1 n).filter (fun m => (quad c)^[m] 0 ∈ U)).image
          (fun m => (quad c)^[m] 0)).card := Set.ncard_coe_finset _
    _ ≤ _ := card_image_le

/-- Non-vacuity: `0` is a critical point of `f_c^n` for `n ≥ 1`, with critical value `f_c^n(0)`. -/
theorem deriv_quad_iterate_zero (c : ℂ) {n : ℕ} (hn : 1 ≤ n) : deriv (quad c)^[n] 0 = 0 :=
  (deriv_quad_iterate_eq_zero_iff c 0 n).2 ⟨0, hn, rfl⟩

end MLC.Foundations.New
