import Mathlib
import Mlc.Foundations.FDynRayIndiff
import Mlc.Foundations.FDynMisiurewicz

/-!
# Parabolic parameters of a given period are finitely many; landing of preperiodic parameter rays

`G_p(Y) = f_c^p(Y) − Y` is a monic polynomial of degree `2^p` in `Y` with coefficients in `ℂ[c]`
(`parIter`). A fixed point `z` of `f_c^p` has multiplier `1` iff it is a multiple root of `G_p`.
The resultant of `G_p` and `(f_c^p)' − w` is a polynomial in `c` (`paraR`) which vanishes exactly at the
parameters where `f_c^p` has a fixed point of multiplier `w`, and is not identically zero if `w ≠ 0` and
`|w| ≠ 2^p` (at `c = 0` the multipliers are `0` or have the modulus `2^p`). Hence the set of parameters with a
fixed point of multiplier `w` of `f_c^p` is finite (`finite_multiplier`; `finite_parabolic` for `w = 1`).

Combined with `iterate_eq_or_parabolic` (Misiurewicz or parabolic landing) and the finiteness of
Misiurewicz parameters, the accumulation set of a preperiodic parameter ray is a connected subset of
a finite set, so a point: `rayAccum_subsingleton_preperiodic`. The Leau–Fatou flower is not needed.
-/

open Complex Filter Topology Set Polynomial

namespace MLC.Quadratic

noncomputable section

/-- The iterates of `f_c`, as polynomials in `Y` over `ℂ[X]` (`X` plays the role of `c`). -/
def parIter : ℕ → (ℂ[X])[X]
  | 0 => X
  | n + 1 => parIter n ^ 2 + C X

lemma parIter_monic (n : ℕ) : (parIter n).Monic ∧ (parIter n).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [parIter]
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih
    have hpow : ((parIter n) ^ 2).natDegree = 2 ^ (n + 1) := by
      rw [natDegree_pow, hd]; ring
    have hlt : (C X : (ℂ[X])[X]).degree < ((parIter n) ^ 2).degree := by
      refine lt_of_le_of_lt degree_C_le ?_
      rw [degree_eq_natDegree (hm.pow 2).ne_zero, hpow]
      exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    refine ⟨?_, ?_⟩
    · exact (hm.pow 2).add_of_left hlt
    · rw [parIter, natDegree_add_eq_left_of_degree_lt hlt, hpow]

lemma eval_map_parIter (c y : ℂ) (n : ℕ) :
    ((parIter n).map (evalRingHom c)).eval y = (fc c)^[n] y := by
  induction n with
  | zero => simp [parIter]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp [parIter, fc]

/-- `f_c^p(Y) − Y`. -/
def parG (p : ℕ) : (ℂ[X])[X] := parIter p - X

lemma parG_monic {p : ℕ} (hp : 1 ≤ p) : (parG p).Monic ∧ (parG p).natDegree = 2 ^ p := by
  obtain ⟨hm, hd⟩ := parIter_monic p
  have hlt : (X : (ℂ[X])[X]).degree < (parIter p).degree := by
    rw [degree_X, degree_eq_natDegree hm.ne_zero, hd]
    exact_mod_cast Nat.one_lt_two_pow (by omega)
  refine ⟨hm.sub_of_left hlt, ?_⟩
  rw [parG, natDegree_sub_eq_left_of_natDegree_lt, hd]
  rw [hd, natDegree_X]
  exact Nat.one_lt_two_pow (by omega)

/-- Resultant in `Y` of `G_p` and `G_p' + 1 - w = (f_c^p)' - w`: a polynomial in `c`. -/
def paraR (p : ℕ) (w : ℂ) : ℂ[X] := resultant (parG p) (derivative (parG p) + C (C (1 - w))) (2 ^ p) (2 ^ p - 1)

/-- The specialisation of `G_p` at the parameter `c`. -/
def parGc (p : ℕ) (c : ℂ) : ℂ[X] := (parG p).map (evalRingHom c)

lemma eval_parGc (p : ℕ) (c y : ℂ) : (parGc p c).eval y = (fc c)^[p] y - y := by
  simp [parGc, parG, eval_map_parIter]

lemma eval_derivative_parGc (p : ℕ) (c y : ℂ) :
    (derivative (parGc p c)).eval y = deriv ((fc c)^[p]) y - 1 := by
  have h : parGc p c = (parIter p).map (evalRingHom c) - X := by simp [parGc, parG]
  rw [h, derivative_sub, derivative_X, eval_sub, eval_one]
  congr 1
  have := Polynomial.deriv ((parIter p).map (evalRingHom c)) (x := y)
  rw [← this]
  congr 1
  ext w
  rw [eval_map_parIter]

lemma natDegree_derivative_monic {q : ℂ[X]} {N : ℕ} (hm : q.Monic) (hN : q.natDegree = N)
    (h1 : 1 ≤ N) : (derivative q).natDegree = N - 1 := by
  refine le_antisymm (hN ▸ natDegree_derivative_le q) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_derivative]
  have : q.coeff N = 1 := by rw [← hN]; exact hm
  have h2 : N - 1 + 1 = N := by omega
  rw [h2, this]
  have h3 : ((N - 1 : ℕ) : ℂ) + 1 = N := by
    have := congrArg (Nat.cast : ℕ → ℂ) h2
    push_cast at this
    exact this
  rw [h3, one_mul]
  exact_mod_cast (by omega : N ≠ 0)

lemma parGc_monic {p : ℕ} (hp : 1 ≤ p) (c : ℂ) : (parGc p c).Monic ∧ (parGc p c).natDegree = 2 ^ p := by
  obtain ⟨hm, hd⟩ := parG_monic hp
  exact ⟨hm.map _, by rw [parGc, hm.natDegree_map, hd]⟩

lemma eval_paraR (p : ℕ) (w c : ℂ) :
    (paraR p w).eval c =
      resultant (parGc p c) (derivative (parGc p c) + C (1 - w)) (2 ^ p) (2 ^ p - 1) := by
  have := resultant_map_map (parG p) (derivative (parG p) + C (C (1 - w))) (2 ^ p) (2 ^ p - 1) (evalRingHom c)
  rw [Polynomial.map_add, ← Polynomial.derivative_map, Polynomial.map_C, show evalRingHom c (C (1 - w)) = 1 - w from eval_C] at this
  rw [parGc, paraR]
  simpa using this.symm

lemma eval_paraR_eq_zero_iff {p : ℕ} (hp : 1 ≤ p) (w c : ℂ) :
    (paraR p w).eval c = 0 ↔ ∃ z, (fc c)^[p] z = z ∧ deriv ((fc c)^[p]) z = w := by
  obtain ⟨hm, hd⟩ := parGc_monic hp c
  have hd' : (derivative (parGc p c) + C (1 - w)).natDegree = 2 ^ p - 1 := by
    rw [natDegree_add_C]; exact natDegree_derivative_monic hm hd (Nat.one_le_two_pow)
  have hdef : resultant (parGc p c) (derivative (parGc p c) + C (1 - w)) (2 ^ p) (2 ^ p - 1)
      = resultant (parGc p c) (derivative (parGc p c) + C (1 - w)) := by
    rw [hd, hd']
  rw [eval_paraR, hdef, resultant_eq_zero_iff]
  have hne : parGc p c ≠ 0 := hm.ne_zero
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) ℂ]
  have e : ∀ x y : ℂ, x - 1 + (1 - y) = x - y := fun x y => by ring
  simp only [ne_eq, hne, not_false_eq_true, true_or, true_and, not_forall, not_or, not_not,
    Polynomial.coe_aeval_eq_eval, eval_add, eval_C, eval_parGc, eval_derivative_parGc, e, sub_eq_zero]

lemma iterate_fc_zero (n : ℕ) (y : ℂ) : (fc 0)^[n] y = y ^ (2 ^ n) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    have : fc 0 y = y ^ 2 := by simp [fc]
    rw [this, ← pow_mul, pow_succ, mul_comm]

lemma paraR_ne_zero {p : ℕ} (hp : 1 ≤ p) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≠ 2 ^ p) : paraR p w ≠ 0 := by
  intro h
  have h0 : (paraR p w).eval 0 = 0 := by rw [h]; simp
  obtain ⟨z, hz, hd⟩ := (eval_paraR_eq_zero_iff hp w 0).1 h0
  rw [iterate_fc_zero] at hz
  have hfun : (fc 0)^[p] = fun y => y ^ (2 ^ p) := funext (iterate_fc_zero p)
  rw [hfun] at hd
  have hder : deriv (fun y : ℂ => y ^ (2 ^ p)) z = (2 ^ p : ℕ) * z ^ (2 ^ p - 1) := by
    simp
  rw [hder] at hd
  have h2 : z ≠ 0 := by
    rintro rfl
    have : (2 ^ p - 1 : ℕ) ≠ 0 := by
      have := Nat.one_lt_two_pow (n := p) (by omega)
      omega
    exact hw0 (by simpa [zero_pow this] using hd.symm)
  have h4 : z * z ^ (2 ^ p - 1) = z ^ (2 ^ p) := by
    rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := p); omega
  have h5 : z ^ (2 ^ p - 1) = 1 := mul_left_cancel₀ h2 (by rw [h4, hz, mul_one])
  exact hw (by rw [← hd, h5]; simp)

/-- **The parameters for which `f_c^p` has a fixed point of multiplier `w` form a finite set**, if `w ≠ 0` and `|w| ≠ 2^p`. -/
theorem finite_multiplier {p : ℕ} (hp : 1 ≤ p) {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ ≠ 2 ^ p) :
    {c : ℂ | ∃ z, (fc c)^[p] z = z ∧ deriv ((fc c)^[p]) z = w}.Finite := by
  refine (finite_setOfPred_isRoot (paraR_ne_zero hp hw0 hw)).subset ?_
  intro c hc
  simp only [mem_ofPred_eq, IsRoot]
  exact (eval_paraR_eq_zero_iff hp w c).2 hc

/-- **The parameters for which `f_c^p` has a fixed point of multiplier `1` form a finite set.** -/
theorem finite_parabolic {p : ℕ} (hp : 1 ≤ p) :
    {c : ℂ | ∃ z, (fc c)^[p] z = z ∧ deriv ((fc c)^[p]) z = 1}.Finite :=
  finite_multiplier hp one_ne_zero (by rw [norm_one]; exact (one_lt_pow₀ (by norm_num) (by omega)).ne)

/-- **Preperiodic parameter rays accumulate at a single point.** For `2^{k+p}θ ≡ 2^kθ`, `p ≥ 1`, the
accumulation set of the parameter ray `R_θ` is a point: each accumulation parameter is a Misiurewicz
parameter or has `f^p` with a fixed point of multiplier `1`, and both sets are finite. -/
theorem rayAccum_subsingleton_preperiodic {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ (k + p) * θ = 2 ^ k * θ + m) : (rayAccum θ).Subsingleton := by
  refine subsingleton_of_finite_preconnected (isConnected_rayAccum θ).isPreconnected
    ((finite_misiurewicz k hp).union (finite_parabolic hp) |>.subset fun c0 hc0 => ?_)
  rcases iterate_eq_or_parabolic hp hm hc0 with h | ⟨z, -, hz, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, hz, hd⟩

end

end MLC.Quadratic

namespace MLC.Quadratic

noncomputable section

/-- A rational angle is eventually periodic under doubling: `2^{k+p}θ ≡ 2^kθ` for some `k`, `p ≥ 1`. -/
theorem exists_preperiodic_of_rat (q : ℚ) :
    ∃ (k p : ℕ) (m : ℤ), 1 ≤ p ∧ (2 : ℝ) ^ (k + p) * (q : ℝ) = 2 ^ k * (q : ℝ) + m := by
  have : NeZero q.den := ⟨q.den_nz⟩
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (((2 : ℤ) ^ n * q.num : ℤ) : ZMod q.den))
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm heq.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 heq
  refine ⟨a, b - a, m, by omega, ?_⟩
  have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have hm' : ((2 : ℝ) ^ b * q.num - 2 ^ a * q.num) = q.den * m := by
    exact_mod_cast hm
  have hba : a + (b - a) = b := by omega
  rw [hba, hq]
  field_simp
  linear_combination hm'

/-- **Every rational parameter ray accumulates at a single point.** -/
theorem rayAccum_subsingleton_of_rat (q : ℚ) : (rayAccum (q : ℝ)).Subsingleton := by
  obtain ⟨k, p, m, hp, hm⟩ := exists_preperiodic_of_rat q
  exact rayAccum_subsingleton_preperiodic hp hm

end

end MLC.Quadratic
