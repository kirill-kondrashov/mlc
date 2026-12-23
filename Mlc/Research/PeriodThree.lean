import Mlc.Research.CyclePortrait

/-!
# The two cycles of period `3`

For `f_c(x) = x² + c` let `S(y) = y + f(y) + f²(y)` (`cycSum`). If `f³(y) = y` and `f(y) ≠ y`, then `S = S(y)` satisfies `S² + S + c + 2 = 0`
(`cycSum_sq`), the multiplier of the cycle is `8(1 + c + cS)` (`deriv_three`), and two such points with the same `S` are on one cycle
(`exists_iterate_of_cycSum_eq`). So there are at most two cycles of period `3`, one for each root `S`; if `16c² + 4c + 7 ≠ 0`, both exist
(`exists_of_cycSum`). The multipliers are the roots of `μ² - (16 + 8c)μ + 64(c³ + 2c² + c + 1)` (`deriv_three_quadratic`), so `μ = 1` only for
`(4c + 7)(16c² + 4c + 7) = 0`, and every value of `μ` belongs to finitely many `c`.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

variable {c y y' s : ℂ}

/-- The sum of three points of an orbit. -/
def cycSum (c y : ℂ) : ℂ := y + fc c y + (fc c)^[2] y

/-- The polynomial `(f³(y) - y)/(f(y) - y)`. -/
def dynThree (c y : ℂ) : ℂ :=
  y ^ 6 + y ^ 5 + (3 * c + 1) * y ^ 4 + (2 * c + 1) * y ^ 3 + (3 * c ^ 2 + 3 * c + 1) * y ^ 2 + (c ^ 2 + 2 * c + 1) * y + (c ^ 3 + 2 * c ^ 2 + c + 1)

lemma iterate_two_eq (c y : ℂ) : (fc c)^[2] y = (y ^ 2 + c) ^ 2 + c := by
  show fc c (fc c y) = _
  rw [fc_eq, fc_eq]

lemma iterate_three_eq (c y : ℂ) : (fc c)^[3] y = ((y ^ 2 + c) ^ 2 + c) ^ 2 + c := by
  show fc c (fc c (fc c y)) = _
  rw [fc_eq, fc_eq, fc_eq]

lemma cycSum_eq (c y : ℂ) : cycSum c y = y + (y ^ 2 + c) + ((y ^ 2 + c) ^ 2 + c) := by rw [cycSum, iterate_two_eq, fc_eq]

lemma iterate_three_sub (c y : ℂ) : (fc c)^[3] y - y = (fc c y - y) * dynThree c y := by
  rw [iterate_three_eq, fc_eq, dynThree]; ring

lemma dynThree_eq_zero (h : (fc c)^[3] y = y) (hne : fc c y ≠ y) : dynThree c y = 0 := by
  have h1 := iterate_three_sub c y
  rw [h, sub_self] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (sub_ne_zero.2 hne)

/-- The sum is the same on the cycle. -/
lemma cycSum_iterate (h : (fc c)^[3] y = y) (i : ℕ) : cycSum c ((fc c)^[i] y) = cycSum c y := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih, Function.iterate_succ_apply' (fc c) i y]
    have h1 : (fc c)^[3] ((fc c)^[i] y) = (fc c)^[i] y := iterate_cycle h i
    set x := (fc c)^[i] y
    have h2 : (fc c)^[2] (fc c x) = x := h1
    rw [cycSum, cycSum, h2, show (fc c)^[2] x = fc c (fc c x) from rfl]; ring

lemma cycSum_sq (h : dynThree c y = 0) : cycSum c y ^ 2 + cycSum c y + c + 2 = 0 := by
  have : cycSum c y ^ 2 + cycSum c y + c + 2 = (y ^ 2 - y + c + 2) * dynThree c y := by rw [cycSum_eq, dynThree]; ring
  rw [this, h, mul_zero]

/-- **Two points of period `3` with the same sum are on one cycle.** -/
theorem exists_iterate_of_cycSum_eq (h : dynThree c y = 0) (h' : dynThree c y' = 0) (e : cycSum c y = cycSum c y') : ∃ i : ℕ, (fc c)^[i] y = y' := by
  have key : (y' - y) * (y' - fc c y) * (y' - (fc c)^[2] y) = 0 := by
    have : (y' - y) * (y' - fc c y) * (y' - (fc c)^[2] y) =
        -(y' ^ 2 + y' + c) * (cycSum c y - cycSum c y') + (y' - y + 1) * dynThree c y - dynThree c y' := by
      rw [cycSum_eq, cycSum_eq, dynThree, dynThree, iterate_two_eq, fc_eq]; ring
    rw [this, e, h, h']; ring
  rcases mul_eq_zero.1 key with h1 | h1
  · rcases mul_eq_zero.1 h1 with h1 | h1
    · exact ⟨0, (sub_eq_zero.1 h1).symm⟩
    · exact ⟨1, (sub_eq_zero.1 h1).symm⟩
  · exact ⟨2, (sub_eq_zero.1 h1).symm⟩

/-- Every root of the equation of the sums is the sum of a cycle of period `3`. -/
theorem exists_of_cycSum (hs : s ^ 2 + s + c + 2 = 0) (hc : 16 * c ^ 2 + 4 * c + 7 ≠ 0) :
    ∃ y, (fc c)^[3] y = y ∧ fc c y ≠ y ∧ cycSum c y = s := by
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ 3 - s * y ^ 2 + (c - 1 - s) * y - (1 + c + c * s) = 0 := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 3 + Polynomial.C (-s) * Polynomial.X ^ 2 + Polynomial.C (c - 1 - s) * Polynomial.X +
      Polynomial.C (-(1 + c + c * s)) : Polynomial ℂ) (by
        have : (Polynomial.X ^ 3 + Polynomial.C (-s) * Polynomial.X ^ 2 + Polynomial.C (c - 1 - s) * Polynomial.X +
          Polynomial.C (-(1 + c + c * s)) : Polynomial ℂ).degree = 3 := by compute_degree!
        rw [this]; norm_num)
    refine ⟨y, ?_⟩
    simp only [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C] at hy
    linear_combination hy
  have hS : cycSum c y = s := by
    rw [cycSum_eq]; linear_combination (s + y) * hy + (y ^ 2 + y + c) * hs
  have hP : dynThree c y = 0 := by
    rw [dynThree]
    linear_combination (2 * c * s + 2 * c * y + 2 * c + s ^ 3 + s ^ 2 * y + 3 * s ^ 2 + s * y ^ 2 + 2 * s * y + 4 * s + y ^ 3 + y ^ 2 + 2 * y + 3) * hy +
      (c ^ 2 + c * s ^ 2 + 3 * c * s + c * y ^ 2 + c * y + 2 * c + s ^ 2 * y ^ 2 + s ^ 2 * y + 3 * s * y ^ 2 + 3 * s * y + s + 2 * y ^ 2 + 3 * y + 2) * hs
  refine ⟨y, ?_, fun h => hc ?_, hS⟩
  · have := iterate_three_sub c y
    rw [hP, mul_zero] at this; exact sub_eq_zero.1 this
  · have h1 : c = y - y ^ 2 := by rw [fc_eq] at h; linear_combination h
    have h2 : 4 * y ^ 2 + 2 * y + 1 = 0 := by
      have h3 : s = 3 * y := by rw [← hS, cycSum_eq, h1]; ring
      rw [h3, h1] at hs; linear_combination hs / 2
    rw [h1]; linear_combination (4 * y ^ 2 - 10 * y + 7) * h2

/-- **The multiplier of a cycle of period `3`.** -/
theorem deriv_three (h : dynThree c y = 0) : deriv ((fc c)^[3]) y = 8 * (1 + c + c * cycSum c y) := by
  rw [MLC.Foundations.Form.deriv_iterate_fc]
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Function.iterate_zero, id, Function.iterate_one]
  have : 2 * y * (2 * fc c y) * (2 * (fc c)^[2] y) = 8 * (1 + c + c * cycSum c y) + 8 * (y - 1) * dynThree c y := by
    rw [cycSum_eq, dynThree, iterate_two_eq, fc_eq]; ring
  rw [this, h]; ring

lemma deriv_three_quadratic (h : dynThree c y = 0) :
    deriv ((fc c)^[3]) y ^ 2 - (16 + 8 * c) * deriv ((fc c)^[3]) y + 64 * (c ^ 3 + 2 * c ^ 2 + c + 1) = 0 := by
  rw [deriv_three h]; linear_combination 64 * c ^ 2 * cycSum_sq h

lemma deriv_three_eq_one (h : dynThree c y = 0) (h1 : deriv ((fc c)^[3]) y = 1) : (4 * c + 7) * (16 * c ^ 2 + 4 * c + 7) = 0 := by
  have := deriv_three_quadratic h
  rw [h1] at this; linear_combination this

/-- A value of the multiplier belongs to finitely many parameters. -/
lemma finite_deriv_three (w : ℂ) : {c : ℂ | ∃ y, dynThree c y = 0 ∧ deriv ((fc c)^[3]) y = w}.Finite := by
  set P : Polynomial ℂ := Polynomial.C 64 * Polynomial.X ^ 3 + Polynomial.C 128 * Polynomial.X ^ 2 + Polynomial.C (64 - 8 * w) * Polynomial.X +
    Polynomial.C (w ^ 2 - 16 * w + 64) with hP
  have hd : P.degree = 3 := by rw [hP]; compute_degree!
  have h0 : P ≠ 0 := by rintro h; rw [h] at hd; simp at hd
  refine (P.roots.toFinset.finite_toSet).subset ?_
  rintro c ⟨y, hy, h⟩
  have h1 := deriv_three_quadratic hy
  rw [h] at h1
  refine Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots h0).2 ?_))
  simp only [Polynomial.IsRoot.def, hP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  linear_combination h1

lemma minimalPeriod_three (h : (fc c)^[3] y = y) (hne : fc c y ≠ y) : Function.minimalPeriod (fc c) y = 3 :=
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  Function.minimalPeriod_eq_prime h hne

end

end MLC.Quadratic
