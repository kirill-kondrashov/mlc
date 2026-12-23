import Mlc.Research.DyadicTips

/-!
# Rational rays of a Misiurewicz polynomial land at repelling points

If the critical value of `f_c` is preperiodic, `c` is an algebraic integer, and so is every periodic point `z`. The multiplier
`∏ 2 f^j(z)` is twice an algebraic integer, so it is not `1` (`deriv_iterate_ne_one`): `f_c` has no parabolic cycle, and
**every periodic ray lands at a repelling point** (`exists_landing_repelling_of_preperiodic`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- A periodic point of `f_c` is an algebraic integer if `c` is. -/
lemma isIntegral_of_periodic (hc : IsIntegral ℤ c) {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : (fc c)^[p] z = z) : IsIntegral ℤ z := by
  set O := integralClosure ℤ ℂ with hO
  let c' : O := ⟨c, hc⟩
  let Q : ℕ → Polynomial O := fun n => n.rec Polynomial.X fun _ P => P ^ 2 + Polynomial.C c'
  have hQ : ∀ n, (Q n).Monic ∧ (Q n).natDegree = 2 ^ n ∧ Polynomial.eval₂ (algebraMap O ℂ) z (Q n) = (fc c)^[n] z := by
    intro n
    induction n with
    | zero => exact ⟨Polynomial.monic_X, by simp [Q], by simp [Q]⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hd : (Q n ^ 2).natDegree = 2 ^ (n + 1) := by rw [h1.natDegree_pow, h2]; ring
      have hlt : (Polynomial.C c').degree < (Q n ^ 2).degree := by
        rw [Polynomial.degree_eq_natDegree (h1.pow 2).ne_zero, hd]
        exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast Nat.pos_of_ne_zero (by positivity))
      refine ⟨(h1.pow 2).add_of_left hlt, ?_, ?_⟩
      · show (Q n ^ 2 + Polynomial.C c').natDegree = _
        rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hd]
      · show Polynomial.eval₂ _ z (Q n ^ 2 + Polynomial.C c') = _
        rw [Polynomial.eval₂_add, Polynomial.eval₂_pow, h3, Polynomial.eval₂_C, Function.iterate_succ_apply', fc_eq]
        rfl
  obtain ⟨h1, h2, h3⟩ := hQ p
  have hlt : (Polynomial.X : Polynomial O).degree < (Q p).degree := by
    rw [Polynomial.degree_X, Polynomial.degree_eq_natDegree h1.ne_zero, h2]
    exact_mod_cast Nat.one_lt_two_pow (by omega)
  have hzO : IsIntegral O z := ⟨Q p - Polynomial.X, h1.sub_of_left hlt, by
    rw [Polynomial.eval₂_sub, h3, Polynomial.eval₂_X, hz, sub_self]⟩
  exact isIntegral_trans z hzO

/-- **No parabolic cycles**: if `c` is an algebraic integer, no cycle has multiplier `1`. -/
theorem deriv_iterate_ne_one (hc : IsIntegral ℤ c) {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : (fc c)^[p] z = z) :
    deriv ((fc c)^[p]) z ≠ 1 := by
  intro h
  have hz' := isIntegral_of_periodic hc hp hz
  have hit : ∀ n, IsIntegral ℤ ((fc c)^[n] z) := by
    intro n
    induction n with
    | zero => exact hz'
    | succ n ih => rw [Function.iterate_succ_apply', fc_eq]; exact (ih.pow 2).add hc
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [MLC.Foundations.Form.deriv_iterate_fc, Finset.prod_range_succ] at h
  set A := (∏ j ∈ Finset.range q, 2 * (fc c)^[j] z) * (fc c)^[q] z with hA
  have hAi : IsIntegral ℤ A :=
    (IsIntegral.prod _ fun j _ => ((isIntegral_algebraMap (R := ℤ) (x := 2)).mul (hit j))).mul (hit q)
  have h2 : A = algebraMap ℚ ℂ (1 / 2) := by
    have : 2 * A = 1 := by rw [← h, hA]; ring
    rw [show (algebraMap ℚ ℂ (1 / 2)) = 1 / 2 by simp]
    linear_combination this / 2
  rw [h2] at hAi
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 hAi)
  have h5 : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    have : (n : ℚ) = 1 / 2 := hn
    push_cast; rw [this]; norm_num
  have : 2 * n = 1 := by exact_mod_cast h5
  omega

/-- **Every periodic ray lands at a repelling point** if the critical value is preperiodic. -/
theorem exists_landing_repelling_of_preperiodic (hM : c ∈ MandelbrotSet) {k q : ℕ} (hq : 1 ≤ q)
    (hc : (fc c)^[k + q] c = (fc c)^[k] c) {ϑ : ℝ} {p : ℕ} (hp : 1 ≤ p) {m : ℤ} (hm : (2 : ℝ) ^ p * ϑ = ϑ + m) :
    ∃ z, Lands c ϑ z ∧ (fc c)^[p] z = z ∧ 1 < ‖deriv ((fc c)^[p]) z‖ :=
  landing_repelling_of_not_parabolic hM hp hm fun ⟨_, h1, h2⟩ =>
    deriv_iterate_ne_one (isIntegral_of_iterate_eq hq hc) hp h1 h2

end

end MLC.Quadratic
