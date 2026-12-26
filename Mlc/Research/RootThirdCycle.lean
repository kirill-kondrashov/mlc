import Mlc.Research.MisiurewiczRays

/-!
# The root of the `1/3`-limb has one parabolic cycle of period dividing `6`

Let `16r² + 4r + 7 = 0`. The fixed point `α = ω/2`, `ω = (4r - 1)/3`, of `f_r` has the multiplier `ω`, a primitive cube root of unity.
**`eq_alpha_of_parabolic`**: `α` is the only point with `f_r^6(z) = z` and `(f_r^6)'(z) = 1`.

Fatou's theorem on the critical points in parabolic basins is not used. In the coordinate `h = z - α` the map is `g(h) = h² + ωh`, and
`g^6(h) - h = h⁴ R(h)` with a polynomial `R` of degree `60` over `ℤ[ω]` (`rootR`). A second parabolic point is a common zero `h` of `R`
and `R'`; it is an algebraic integer. Modulo a maximal ideal over `31` the number `ω` becomes `5` or `25`, and for both the reductions of
`R` and `R'` are coprime. The two Bezout identities are checked by computation on lists of natural numbers (`bez_five`, `bez_twentyfive`).
-/

open Complex Polynomial

namespace MLC.Quadratic

noncomputable section

/-! ## Polynomials as lists -/

namespace ModList

/-- The sum of two lists of coefficients. -/
def add : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) % 31 :: add a b

/-- A multiple of a list of coefficients. -/
def smul (k : ℕ) (a : List ℕ) : List ℕ := a.map fun x => k * x % 31

/-- The product of two lists of coefficients. -/
def mul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: a, b => add (smul x b) (0 :: mul a b)

/-- The derivative of a list of coefficients, with the index `i` of its first entry. -/
def der (i : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: a => i * x % 31 :: der (i + 1) a

/-- A list of coefficients that represents the constant `1`. -/
def isOne : List ℕ → Bool
  | [] => false
  | x :: a => x == 1 && a.all (· == 0)

variable {A : Type*} [CommRing A] [CharP A 31]

/-- The polynomial of a list. -/
def poly (A : Type*) [CommRing A] : List ℕ → A[X]
  | [] => 0
  | x :: a => C (x : A) + X * poly A a

lemma cast_mod (n : ℕ) : ((n % 31 : ℕ) : A) = n := (CharP.cast_eq_mod A 31 n).symm

lemma poly_add : ∀ a b : List ℕ, poly A (add a b) = poly A a + poly A b
  | [], b => by simp [add, poly]
  | x :: a, [] => by simp [add, poly]
  | x :: a, y :: b => by simp only [add, poly, poly_add a b, cast_mod, Nat.cast_add, C_add]; ring

lemma poly_smul (k : ℕ) (a : List ℕ) : poly A (smul k a) = C (k : A) * poly A a := by
  induction a with
  | nil => simp [smul, poly]
  | cons x a ih =>
    have e : smul k (x :: a) = (k * x % 31) :: smul k a := rfl
    rw [e]; simp only [poly, ih, cast_mod, Nat.cast_mul, C_mul]; ring

lemma poly_mul (a b : List ℕ) : poly A (mul a b) = poly A a * poly A b := by
  induction a with
  | nil => simp [mul, poly]
  | cons x a ih => simp only [mul, poly_add, poly_smul, poly, ih, Nat.cast_zero, C_0]; ring

lemma poly_der (i : ℕ) (a : List ℕ) : X * poly A (der i a) = C (i : A) * poly A a * X + X ^ 2 * derivative (poly A a) := by
  induction a generalizing i with
  | nil => simp [der, poly]
  | cons x a ih =>
    have h := ih (i + 1)
    simp only [der, poly, cast_mod, Nat.cast_mul, C_mul, derivative_add, derivative_C, derivative_mul, derivative_X]
    rw [mul_add, h]; push_cast; rw [C_add, C_1]; ring

omit [CharP A 31] in
lemma poly_isOne {a : List ℕ} (h : isOne a = true) : poly A a = 1 := by
  cases a with
  | nil => simp [isOne] at h
  | cons x a =>
    simp only [isOne, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    have h0 : poly A a = 0 := by
      have h2 := h.2
      clear h
      induction a with
      | nil => rfl
      | cons y a ih =>
        rw [poly, ih fun z hz => h2 z (List.mem_cons_of_mem _ hz), h2 y (List.mem_cons_self ..)]; simp
    rw [poly, h0, h.1]; simp

end ModList

/-! ## The polynomial `R` -/

/-- `g³(y) = y + y⁴ S(y)` for `g(y) = y² + ωy`, `ω² + ω + 1 = 0`. -/
def rootS {B : Type*} [CommRing B] (ω y : B) : B :=
  (5 + ω) + (2 * ω ^ 2 - 4 * ω) * y + (4 * ω ^ 2 - 2) * y ^ 2 + 4 * ω * y ^ 3 + y ^ 4

/-- `g⁶(y) = y + y⁴ R(y)`. -/
def rootRv {B : Type*} [CommRing B] (ω y : B) : B :=
  rootS ω y + (1 + y ^ 3 * rootS ω y) ^ 4 * rootS ω (y * (1 + y ^ 3 * rootS ω y))

lemma root_iterate_three {B : Type*} [CommRing B] {ω : B} (hω : ω ^ 2 + ω + 1 = 0) (y : B) :
    (fun h => h ^ 2 + ω * h)^[3] y = y + y ^ 4 * rootS ω y := by
  have e : ω ^ 2 = -ω - 1 := by linear_combination hω
  show ((y ^ 2 + ω * y) ^ 2 + ω * (y ^ 2 + ω * y)) ^ 2 + ω * ((y ^ 2 + ω * y) ^ 2 + ω * (y ^ 2 + ω * y)) = _
  unfold rootS
  have e3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have e4 : ω ^ 4 = ω := by linear_combination ω * e3
  ring_nf
  simp only [e3, e4, e]
  ring

lemma root_iterate_six {B : Type*} [CommRing B] {ω : B} (hω : ω ^ 2 + ω + 1 = 0) (y : B) :
    (fun h => h ^ 2 + ω * h)^[6] y = y + y ^ 4 * rootRv ω y := by
  rw [show 6 = 3 + 3 by norm_num, Function.iterate_add_apply, root_iterate_three hω y, root_iterate_three hω]
  unfold rootRv
  rw [show y + y ^ 4 * rootS ω y = y * (1 + y ^ 3 * rootS ω y) by ring]
  ring

lemma map_rootRv {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (ω y : A) : φ (rootRv ω y) = rootRv (φ ω) (φ y) := by
  have h2 : φ 2 = 2 := map_ofNat φ 2
  have h4 : φ 4 = 4 := map_ofNat φ 4
  have h5 : φ 5 = 5 := map_ofNat φ 5
  simp only [rootRv, rootS, map_add, map_mul, map_pow, map_sub, map_one, h2, h4, h5]

/-! ## The certificate -/

namespace ModList

/-- `S` on lists. -/
def listS (ω : ℕ) (y : List ℕ) : List ℕ :=
  add (add (add (add [5 + ω] (smul (2 * ω ^ 2 + 27 * ω) y)) (smul (4 * ω ^ 2 + 29) (mul y y))) (smul (4 * ω) (mul y (mul y y))))
    (mul (mul y y) (mul y y))

/-- `1 + y³ S(y)` on lists. -/
def listT (ω : ℕ) : List ℕ := add [1] (0 :: 0 :: 0 :: listS ω [0, 1])

/-- `R` on lists. -/
def listR (ω : ℕ) : List ℕ :=
  add (listS ω [0, 1]) (mul (mul (mul (listT ω) (listT ω)) (mul (listT ω) (listT ω))) (listS ω (0 :: listT ω)))

/-- The factor of `R` in the Bezout identity for `ω = 5`. -/
def bezU5 : List ℕ := [2, 7, 22, 8, 11, 5, 18, 29, 0, 27, 29, 20, 15, 1, 13, 24, 0, 11, 27, 5, 27, 4, 13, 20, 1, 3, 8, 6, 3, 30, 21, 24, 
28, 12, 29, 8, 26, 4, 3, 29, 0, 28, 2, 4, 20, 1, 22, 22, 24, 15, 10, 15, 3, 14, 28, 14, 20, 5, 6]
/-- The factor of `R'` in the Bezout identity for `ω = 5`. -/
def bezV5 : List ℕ := [4, 15, 6, 24, 28, 8, 13, 3, 27, 23, 19, 4, 5, 6, 22, 17, 6, 3, 10, 9, 14, 27, 16, 0, 4, 9, 5, 9, 14, 27, 13, 10, 12, 
22, 22, 8, 16, 14, 9, 9, 2, 21, 23, 23, 18, 19, 18, 27, 25, 6, 12, 13, 24, 5, 13, 6, 20, 6, 26, 3]
/-- The factor of `R` in the Bezout identity for `ω = 25`. -/
def bezU25 : List ℕ := [12, 14, 13, 3, 17, 5, 25, 7, 17, 20, 10, 26, 7, 28, 4, 16, 15, 15, 8, 26, 28, 13, 3, 26, 13, 9, 5, 29, 17, 2, 27, 
18, 25, 25, 22, 19, 5, 29, 24, 17, 5, 3, 30, 2, 12, 13, 23, 3, 19, 19, 19, 9, 1, 25, 23, 18, 3, 21, 8]
/-- The factor of `R'` in the Bezout identity for `ω = 25`. -/
def bezV25 : List ℕ := [30, 15, 16, 10, 18, 23, 1, 26, 24, 5, 17, 7, 15, 6, 0, 8, 14, 0, 23, 22, 20, 0, 11, 6, 27, 30, 3, 25, 16, 12, 6, 
23, 19, 16, 20, 5, 1, 27, 13, 9, 1, 17, 14, 2, 5, 25, 11, 1, 19, 29, 16, 27, 20, 2, 22, 30, 8, 29, 7, 4]

lemma bez_five : isOne (add (mul bezU5 (listR 5)) (mul bezV5 ((der 0 (listR 5)).tail))) = true := by decide +kernel

lemma bez_twentyfive : isOne (add (mul bezU25 (listR 25)) (mul bezV25 ((der 0 (listR 25)).tail))) = true := by decide +kernel

variable {A : Type*} [CommRing A] [CharP A 31]

lemma c31 : (31 : A) = 0 := by exact_mod_cast CharP.cast_eq_zero A 31

lemma poly_listS (ω : ℕ) (y : List ℕ) : poly A (listS ω y) = rootS (C (ω : A)) (poly A y) := by
  have h : (31 : A[X]) = 0 := by rw [← map_ofNat (C : A →+* A[X]) 31]; rw [show (OfNat.ofNat 31 : A) = 0 from c31, C_0]
  simp only [listS, poly_add, poly_smul, poly_mul, rootS, poly]
  push_cast
  simp only [C_add, C_mul, C_pow, map_ofNat]
  linear_combination (C (ω : A) * poly A y + poly A y ^ 2) * h

lemma poly_listR (ω : ℕ) : poly A (listR ω) = rootRv (C (ω : A)) X := by
  have hT : poly A (listT ω) = 1 + X ^ 3 * rootS (C (ω : A)) X := by
    simp only [listT, poly_add, poly, poly_listS]; simp; ring
  simp only [listR, poly_add, poly_mul, poly_listS, rootRv, hT, poly]
  simp only [Nat.cast_zero, Nat.cast_one, C_0, C_1]
  rw [show (0 : A[X]) + X * (1 + X * 0) = X by ring, show (0 : A[X]) + X * (1 + X ^ 3 * rootS (C (ω : A)) X) = X * (1 + X ^ 3 * rootS (C (ω : A)) X) by ring]
  ring

/-- The derivative of `R` on lists. -/
lemma poly_der_listR [IsDomain A] (ω : ℕ) : poly A (der 0 (listR ω)).tail = derivative (rootRv (C (ω : A)) X) := by
  have h := poly_der (A := A) 0 (listR ω)
  have key : ∀ l : List ℕ, poly A (der 0 l) = X * poly A (der 0 l).tail := by
    intro l
    cases l with
    | nil => simp [der, poly]
    | cons x l => simp [der, poly]
  rw [key, Nat.cast_zero, C_0, zero_mul, zero_mul, zero_add, poly_listR] at h
  have h2 : (X : A[X]) ^ 2 ≠ 0 := pow_ne_zero _ X_ne_zero
  exact mul_left_cancel₀ h2 (by rw [← h]; ring)

/-- **`R` and `R'` have no common zero in characteristic `31`.** -/
theorem no_common_zero {F : Type*} [Field F] [CharP F 31] {ω h : F} (hω : ω ^ 2 + ω + 1 = 0)
    (h0 : (rootRv (C ω) X : F[X]).eval h = 0) (h1 : (derivative (rootRv (C ω) X : F[X])).eval h = 0) : False := by
  have key : ∀ (n : ℕ) (u v : List ℕ), ω = n → isOne (add (mul u (listR n)) (mul v ((der 0 (listR n)).tail))) = true → False := by
    rintro n u v rfl hb
    have e := poly_isOne (A := F) hb
    rw [poly_add, poly_mul, poly_mul, poly_listR, poly_der_listR] at e
    have := congrArg (Polynomial.eval h) e
    rw [eval_add, eval_mul, eval_mul, h0, h1, eval_one] at this
    simp at this
  have h31 : (31 : F) = 0 := c31
  have h2 : (ω - 5) * (ω - 25) = 0 := by linear_combination hω - (ω - 4) * h31
  rcases mul_eq_zero.1 h2 with h2 | h2
  · exact key 5 _ _ (by push_cast; linear_combination h2) bez_five
  · exact key 25 _ _ (by push_cast; linear_combination h2) bez_twentyfive

end ModList

/-! ## The theorem -/

/-- A periodic point of `h² + ωh` is an algebraic integer if `ω` is. -/
lemma isIntegral_of_periodic_linear {ω : ℂ} (hω : IsIntegral ℤ ω) {p : ℕ} (hp : 1 ≤ p) {h : ℂ}
    (hh : (fun h => h ^ 2 + ω * h)^[p] h = h) : IsIntegral ℤ h := by
  set O := integralClosure ℤ ℂ
  let w : O := ⟨ω, hω⟩
  let Q : ℕ → O[X] := fun n => n.rec X fun _ P => P ^ 2 + C w * P
  have hQ : ∀ n, (Q n).Monic ∧ (Q n).natDegree = 2 ^ n ∧ eval₂ (algebraMap O ℂ) h (Q n) = (fun h => h ^ 2 + ω * h)^[n] h := by
    intro n
    induction n with
    | zero => exact ⟨monic_X, by simp [Q], by simp [Q]⟩
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have hd : (Q n ^ 2).natDegree = 2 ^ (n + 1) := by rw [h1.natDegree_pow, h2]; ring
      have hlt : (C w * Q n).degree < (Q n ^ 2).degree := by
        refine degree_lt_degree ((natDegree_C_mul_le _ _).trans_lt ?_)
        rw [hd, h2]
        exact Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
      refine ⟨(h1.pow 2).add_of_left hlt, ?_, ?_⟩
      · show (Q n ^ 2 + C w * Q n).natDegree = _
        rw [natDegree_add_eq_left_of_degree_lt hlt, hd]
      · show eval₂ _ h (Q n ^ 2 + C w * Q n) = _
        rw [eval₂_add, eval₂_pow, eval₂_mul, h3, eval₂_C, Function.iterate_succ_apply']
        rfl
  obtain ⟨h1, h2, h3⟩ := hQ p
  have hlt : (X : O[X]).degree < (Q p).degree := by
    rw [degree_X, degree_eq_natDegree h1.ne_zero, h2]
    exact_mod_cast Nat.one_lt_two_pow (by omega)
  have hO : IsIntegral O h := ⟨Q p - X, h1.sub_of_left hlt, by rw [eval₂_sub, h3, eval₂_X, hh, sub_self]⟩
  exact isIntegral_trans h hO

/-- **One parabolic cycle.** If `16r² + 4r + 7 = 0`, the only point with `f_r^6(z) = z` and `(f_r^6)'(z) = 1` is the fixed point
`(4r - 1)/6`. -/
theorem eq_alpha_of_parabolic {r z : ℂ} (hr : 16 * r ^ 2 + 4 * r + 7 = 0) (hz : (fc r)^[6] z = z) (hd : deriv ((fc r)^[6]) z = 1) :
    z = (4 * r - 1) / 6 := by
  set ω : ℂ := (4 * r - 1) / 3 with hωdef
  have hω : ω ^ 2 + ω + 1 = 0 := by rw [hωdef]; linear_combination hr / 9
  have hωi : IsIntegral ℤ ω := ⟨X ^ 2 + X + 1, by monicity!, by simpa using hω⟩
  by_contra hne
  set h : ℂ := z - ω / 2 with hh
  have hh0 : h ≠ 0 := by rw [hh, sub_ne_zero]; intro e; exact hne (by rw [e, hωdef]; ring)
  -- the conjugation by the translation
  have hconj : ∀ (n : ℕ) (x : ℂ), (fc r)^[n] (x + ω / 2) = (fun h => h ^ 2 + ω * h)^[n] x + ω / 2 := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, fc_eq]
      have : r = ω / 2 - ω ^ 2 / 4 := by rw [hωdef]; linear_combination hr / 36
      show _ = ((fun h => h ^ 2 + ω * h)^[n] x) ^ 2 + ω * ((fun h => h ^ 2 + ω * h)^[n] x) + ω / 2
      linear_combination this
  have hhz : (fun h => h ^ 2 + ω * h)^[6] h = h := by
    have := hconj 6 h
    rw [show h + ω / 2 = z by rw [hh]; ring, hz] at this
    linear_combination -this
  have hR0 : rootRv ω h = 0 := by
    rw [root_iterate_six hω] at hhz
    have : h ^ 4 * rootRv ω h = 0 := by linear_combination hhz
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hh0)
  -- the derivative
  have hev : ∀ x : ℂ, (rootRv (C ω) X : ℂ[X]).eval x = rootRv ω x := fun x => by
    have := map_rootRv (evalRingHom x) (C ω) X
    simpa using this
  have hR1 : (derivative (rootRv (C ω) X : ℂ[X])).eval h = 0 := by
    have e1 : (fc r)^[6] = fun x => (X + C (-(ω / 2)) + (X + C (-(ω / 2))) ^ 4 * (rootRv (C ω) X : ℂ[X]).comp (X + C (-(ω / 2))) + C (ω / 2)).eval x := by
      funext x
      have := hconj 6 (x - ω / 2)
      rw [sub_add_cancel, root_iterate_six hω] at this
      rw [this]
      simp [hev, sub_eq_add_neg]
    rw [e1, Polynomial.deriv] at hd
    have e2 : (X + C (-(ω / 2)) : ℂ[X]).eval z = h := by simp [hh, sub_eq_add_neg]
    simp only [derivative_add, derivative_mul, derivative_pow, derivative_comp, derivative_X, derivative_C, eval_add, eval_mul, eval_pow,
      eval_comp, eval_X, eval_C, eval_one, add_zero, mul_one, one_mul, hev] at hd
    rw [show z + -(ω / 2) = h by rw [hh]; ring, hR0] at hd
    have : h ^ 4 * (derivative (rootRv (C ω) X : ℂ[X])).eval h = 0 := by linear_combination hd
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hh0)
  -- the reduction modulo a maximal ideal over `31`
  have hhi := isIntegral_of_periodic_linear hωi (by norm_num) hhz
  let O := integralClosure ℤ ℂ
  let w : O := ⟨ω, hωi⟩
  let k : O := ⟨h, hhi⟩
  have hinj : Function.Injective (algebraMap O ℂ) := Subtype.val_injective
  have hnu : ¬ IsUnit (31 : O) := by
    rintro ⟨u, hu⟩
    have h1 : (31 : O) * (↑u⁻¹ : O) = 1 := by rw [← hu]; exact u.mul_inv
    have h2 : (31 : ℂ) * ((↑u⁻¹ : O) : ℂ) = 1 := congrArg (algebraMap O ℂ) h1
    have h3 : ((↑u⁻¹ : O) : ℂ) = algebraMap ℚ ℂ (1 / 31) := by
      rw [show algebraMap ℚ ℂ (1 / 31) = 1 / 31 by simp]; linear_combination h2 / 31
    have h4 : IsIntegral ℤ ((↑u⁻¹ : O) : ℂ) := (↑u⁻¹ : O).2
    rw [h3] at h4
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 h4)
    have h5 : ((31 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
      have : (n : ℚ) = 1 / 31 := hn
      push_cast; rw [this]; norm_num
    have : 31 * n = 1 := by exact_mod_cast h5
    omega
  obtain ⟨M, hM, h31⟩ := exists_max_ideal_of_mem_nonunits hnu
  let _ : Field (O ⧸ M) := Ideal.Quotient.field M
  let φ : O →+* O ⧸ M := Ideal.Quotient.mk M
  have hc31 : ((31 : ℕ) : O ⧸ M) = 0 := by
    have : φ 31 = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h31
    rw [← map_natCast φ 31]; exact this
  have : CharP (O ⧸ M) 31 := (CharP.charP_iff_prime_eq_zero (by norm_num)).2 hc31
  have hmap : ∀ {B : Type} [CommRing B] (ψ : O →+* B), (rootRv (C w) X : O[X]).map ψ = rootRv (C (ψ w)) X := by
    intro B _ ψ
    have := map_rootRv (mapRingHom ψ) (C w) X
    simpa using this
  have z0 : (rootRv (C w) X : O[X]).eval k = 0 := hinj (by
    rw [map_zero, ← eval_map_apply, hmap]; exact (hev h).trans hR0)
  have z1 : (derivative (rootRv (C w) X : O[X])).eval k = 0 := hinj (by
    rw [map_zero, ← eval_map_apply, ← derivative_map, hmap]; exact hR1)
  refine ModList.no_common_zero (F := O ⧸ M) (ω := φ w) (h := φ k) ?_ ?_ ?_
  · have : w ^ 2 + w + 1 = 0 := hinj (by simpa using hω)
    have := congrArg φ this
    simpa using this
  · rw [← hmap φ, eval_map_apply, z0, map_zero]
  · rw [← hmap φ, derivative_map, eval_map_apply, z1, map_zero]

end

end MLC.Quadratic
