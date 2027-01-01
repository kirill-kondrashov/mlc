import Mathlib

/-!
# A finite Blaschke product in the half plane, as a quotient of real polynomials

For step 5b of `docs/plans/covering_lemma.md`. No code of Kurik, no result of Jaswal.

Let `α_k` be points of the upper half plane, `|v| = 1`, `M = v ∏ (X - α_k)`, and `M = A + i B` with polynomials `A`, `B` that are real on the line.

* `norm_eval_lt`: `|M| < |M̄|` in the half plane, so `B` has only real zeros (`im_eq_zero_of_root`).
* `phase_pos`: `A B' - A' B > 0` on the line, as the argument of `M` increases there. So the zeros of `B` are simple, and the residues of `A / B` are positive (Hermite and Biehler).
* **`exists_partial_fractions`**: `A / B = q₁ z + q₀ + ∑ A(ξ) / B'(ξ) (z - ξ)⁻¹` with real `q₁`, `q₀` and positive coefficients.
-/

open Polynomial Complex
open scoped ComplexConjugate

namespace MLC.Blaschke

noncomputable section

/-- The polynomial with the zeros `α_k`. -/
def pol (L : List ℂ) : ℂ[X] := (L.map fun a => X - C a).prod

variable {L : List ℂ} {v : ℂ}

lemma pol_cons (a : ℂ) (L : List ℂ) : pol (a :: L) = (X - C a) * pol L := by simp [pol]

lemma eval_conj (P : ℂ[X]) (z : ℂ) : (P.map (starRingEnd ℂ)).eval (conj z) = conj (P.eval z) := by rw [eval_map]; exact eval₂_at_apply _ _

lemma norm_factor_lt {z a : ℂ} (hz : 0 < z.im) (ha : 0 < a.im) : ‖z - a‖ < ‖z - conj a‖ := by
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, conj_re, conj_im]
  nlinarith [mul_pos hz ha]

lemma eval_conj_pol (L : List ℂ) (z : ℂ) : ((pol L).map (starRingEnd ℂ)).eval z = conj ((pol L).eval (conj z)) := by
  have := eval_conj (pol L) (conj z); rwa [conj_conj] at this

lemma norm_eval_le (hL : ∀ a ∈ L, 0 < a.im) {z : ℂ} (hz : 0 < z.im) : ‖(pol L).eval z‖ ≤ ‖(pol L).eval (conj z)‖ ∧ 0 < ‖(pol L).eval (conj z)‖ := by
  induction L with
  | nil => simp [pol]
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have h3 := norm_factor_lt hz (hL a List.mem_cons_self)
    have h4 : ‖conj z - a‖ = ‖z - conj a‖ := by rw [← norm_conj (z - conj a), map_sub, conj_conj]
    rw [pol_cons, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C, norm_mul, norm_mul, h4]
    have h5 := (norm_nonneg _).trans_lt h3
    exact ⟨mul_le_mul h3.le h1 (norm_nonneg _) h5.le, mul_pos h5 h2⟩

lemma norm_eval_lt (hL : ∀ a ∈ L, 0 < a.im) (hne : L ≠ []) {z : ℂ} (hz : 0 < z.im) : ‖(pol L).eval z‖ < ‖(pol L).eval (conj z)‖ := by
  obtain ⟨a, L, rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨h1, h2⟩ := norm_eval_le (fun b hb => hL b (List.mem_cons_of_mem _ hb)) hz
  have h3 := norm_factor_lt hz (hL a List.mem_cons_self)
  have h4 : ‖conj z - a‖ = ‖z - conj a‖ := by rw [← norm_conj (z - conj a), map_sub, conj_conj]
  rw [pol_cons, eval_mul, eval_mul, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C, norm_mul, norm_mul, h4]
  exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h3 h1 (norm_nonneg _) h2

lemma eval_ne_zero_real (hL : ∀ a ∈ L, 0 < a.im) (x : ℝ) : (pol L).eval (x : ℂ) ≠ 0 := by
  induction L with
  | nil => simp [pol]
  | cons a L ih =>
    rw [pol_cons, eval_mul, eval_sub, eval_X, eval_C]
    refine mul_ne_zero (fun h => ?_) (ih fun b hb => hL b (List.mem_cons_of_mem _ hb))
    have h1 := congrArg im h
    simp at h1
    exact (hL a List.mem_cons_self).ne' h1

/-- **The argument increases along the line.** -/
lemma phase_nonneg (hL : ∀ a ∈ L, 0 < a.im) (x : ℝ) : 0 ≤ ((derivative (pol L)).eval (x : ℂ) * conj ((pol L).eval (x : ℂ))).im ∧ (L ≠ [] → 0 < ((derivative (pol L)).eval (x : ℂ) * conj ((pol L).eval (x : ℂ))).im) := by
  induction L with
  | nil => simp [pol]
  | cons a L ih =>
    have hL' := fun b hb => hL b (List.mem_cons_of_mem a hb)
    have h1 := (ih hL').1
    have h2 := eval_ne_zero_real hL' x
    have ha := hL a List.mem_cons_self
    set P := (pol L).eval (x : ℂ) with hP
    set P' := (derivative (pol L)).eval (x : ℂ) with hP'
    have e : ((derivative (pol (a :: L))).eval (x : ℂ) * conj ((pol (a :: L)).eval (x : ℂ))).im = a.im * normSq P + normSq (x - a) * (P' * conj P).im := by
      rw [pol_cons]
      simp only [derivative_mul, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul, eval_sub, eval_X, eval_C, map_mul, map_sub, conj_ofReal, ← hP, ← hP']
      simp only [normSq_apply, mul_im, mul_re, add_im, add_re, sub_im, sub_re, conj_im, conj_re, ofReal_im, ofReal_re]
      ring
    have h3 : 0 < a.im * normSq P := mul_pos ha (normSq_pos.2 h2)
    have h4 : 0 ≤ normSq (x - a) * (P' * conj P).im := mul_nonneg (normSq_nonneg _) h1
    rw [e]
    exact ⟨by linarith, fun _ => by linarith⟩

lemma conj_two : (starRingEnd ℂ) 2 = 2 := by exact_mod_cast conj_ofReal 2

/-- `M = v ∏ (X - α_k)`. -/
def mpol (v : ℂ) (L : List ℂ) : ℂ[X] := C v * pol L

/-- The real part. -/
def apol (v : ℂ) (L : List ℂ) : ℂ[X] := C (1 / 2) * (mpol v L + (mpol v L).map (starRingEnd ℂ))

/-- The imaginary part. -/
def bpol (v : ℂ) (L : List ℂ) : ℂ[X] := C (-I / 2) * (mpol v L - (mpol v L).map (starRingEnd ℂ))

lemma map_map_conj (P : ℂ[X]) : (P.map (starRingEnd ℂ)).map (starRingEnd ℂ) = P := by
  rw [Polynomial.map_map]
  convert Polynomial.map_id using 2
  ext z; simp

lemma map_apol : (apol v L).map (starRingEnd ℂ) = apol v L := by
  simp only [apol, Polynomial.map_mul, Polynomial.map_add, map_C, map_map_conj]
  rw [add_comm]; congr 2; simp [conj_two]

lemma map_bpol : (bpol v L).map (starRingEnd ℂ) = bpol v L := by
  simp only [bpol, Polynomial.map_mul, Polynomial.map_sub, map_C, map_map_conj]
  have : (starRingEnd ℂ) (-I / 2) = -(-I / 2) := by simp [map_div₀, conj_two, neg_div]
  rw [this, C_neg]; ring

/-- A polynomial that is real is real on the line. -/
lemma eval_real {P : ℂ[X]} (hP : P.map (starRingEnd ℂ) = P) (x : ℝ) : ((P.eval (x : ℂ)).re : ℂ) = P.eval (x : ℂ) := by
  have h1 := eval_conj P x
  rw [hP, conj_ofReal] at h1
  exact conj_eq_iff_re.1 h1.symm

lemma im_mpol (hv : ‖v‖ = 1) (x : ℝ) : (derivative (mpol v L)).eval (x : ℂ) * conj ((mpol v L).eval (x : ℂ)) = (derivative (pol L)).eval (x : ℂ) * conj ((pol L).eval (x : ℂ)) := by
  have h1 : v * conj v = 1 := by rw [mul_conj, normSq_eq_norm_sq, hv]; norm_num
  simp only [mpol, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C, map_mul]
  linear_combination ((derivative (pol L)).eval (x : ℂ) * conj ((pol L).eval (x : ℂ))) * h1

/-- `A B' - A' B` on the line. -/
lemma wronskian (hv : ‖v‖ = 1) (x : ℝ) : (apol v L).eval (x : ℂ) * (derivative (bpol v L)).eval (x : ℂ) - (derivative (apol v L)).eval (x : ℂ) * (bpol v L).eval (x : ℂ) = (((derivative (pol L)).eval (x : ℂ) * conj ((pol L).eval (x : ℂ))).im : ℝ) := by
  rw [← im_mpol hv x]
  have h1 := eval_conj (mpol v L) x
  have h2 := eval_conj (derivative (mpol v L)) x
  rw [conj_ofReal] at h1 h2
  rw [← derivative_map] at h2
  simp only [apol, bpol, derivative_mul, derivative_C, zero_mul, zero_add, derivative_add, derivative_sub, eval_mul, eval_C, eval_add, eval_sub, h1, h2]
  set m := (mpol v L).eval (x : ℂ)
  set m' := (derivative (mpol v L)).eval (x : ℂ)
  apply Complex.ext <;> simp
  ring

lemma bpol_ne_zero (hv : ‖v‖ = 1) (hL : ∀ a ∈ L, 0 < a.im) (hne : L ≠ []) {z : ℂ} (hz : 0 < z.im) : (bpol v L).eval z ≠ 0 := by
  intro h
  have h1 : (mpol v L).eval z = ((mpol v L).map (starRingEnd ℂ)).eval z := by
    simp only [bpol, eval_mul, eval_C, eval_sub] at h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by simp))
  have h2 : ((mpol v L).map (starRingEnd ℂ)).eval z = conj ((mpol v L).eval (conj z)) := by
    have := eval_conj (mpol v L) (conj z); rwa [conj_conj] at this
  rw [h2] at h1
  have h3 := congrArg norm h1
  simp only [mpol, eval_mul, eval_C, norm_mul, norm_conj, hv, one_mul] at h3
  exact (norm_eval_lt hL hne hz).ne h3

/-- **The zeros of `B` are real.** -/
lemma im_eq_zero_of_root (hv : ‖v‖ = 1) (hL : ∀ a ∈ L, 0 < a.im) (hne : L ≠ []) {z : ℂ} (h : (bpol v L).eval z = 0) : z.im = 0 := by
  rcases lt_trichotomy z.im 0 with h1 | h1 | h1
  · exfalso
    have h2 := eval_conj (bpol v L) z
    rw [map_bpol, h, map_zero] at h2
    exact bpol_ne_zero hv hL hne (z := conj z) (by simpa using h1) h2
  · exact h1
  · exact absurd h (bpol_ne_zero hv hL hne h1)

/-! ### Partial fractions -/

lemma monic_pol (L : List ℂ) : (pol L).Monic ∧ (pol L).natDegree = L.length := by
  have e : pol L = (Multiset.map (fun a => X - C a) (L : Multiset ℂ)).prod := by simp [pol]
  exact ⟨by rw [e]; exact monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a, by rw [e, natDegree_multiset_prod_X_sub_C_eq_card]; simp⟩

lemma coeff_bpol (k : ℕ) : (bpol v L).coeff k = (((v * (pol L).coeff k).im : ℝ) : ℂ) := by
  simp only [bpol, coeff_C_mul, coeff_sub, coeff_map, mpol]
  apply Complex.ext <;> simp
  ring

lemma sum_im_pos : ∀ L : List ℂ, (∀ a ∈ L, 0 < a.im) → 0 ≤ L.sum.im ∧ (L ≠ [] → 0 < L.sum.im)
  | [], _ => by simp
  | a :: L, h => by
    have h1 := (sum_im_pos L fun b hb => h b (List.mem_cons_of_mem _ hb)).1
    have h2 := h a List.mem_cons_self
    simp only [List.sum_cons, add_im]
    exact ⟨by linarith, fun _ => by linarith⟩

/-- `B` has at least the degree `n - 1`. -/
lemma le_natDegree_bpol (hv : ‖v‖ = 1) (hL : ∀ a ∈ L, 0 < a.im) (hne : L ≠ []) : bpol v L ≠ 0 ∧ L.length ≤ (bpol v L).natDegree + 1 := by
  obtain ⟨h1, h2⟩ := monic_pol L
  have hlen : 0 < L.length := List.length_pos_iff.2 hne
  suffices h : ∃ k, L.length ≤ k + 1 ∧ (bpol v L).coeff k ≠ 0 by
    obtain ⟨k, hk, hc⟩ := h
    exact ⟨fun h0 => hc (by rw [h0, coeff_zero]), hk.trans (Nat.add_le_add_right (le_natDegree_of_ne_zero hc) 1)⟩
  by_cases hvi : v.im = 0
  · refine ⟨L.length - 1, by omega, ?_⟩
    have h3 : (pol L).coeff (L.length - 1) = -L.sum := by
      have e : pol L = (Multiset.map (fun a => X - C a) (L : Multiset ℂ)).prod := by simp [pol]
      have h4 := multiset_prod_X_sub_C_nextCoeff (L : Multiset ℂ)
      rw [← e, nextCoeff_of_natDegree_pos (by rw [h2]; exact hlen), h2] at h4
      rw [h4]; simp
    rw [coeff_bpol, h3]
    have h5 := (sum_im_pos L hL).2 hne
    have hvr : v.re ≠ 0 := fun h => by
      have : v = 0 := Complex.ext h hvi
      rw [this, norm_zero] at hv; exact zero_ne_one hv
    have h6 : (v * -L.sum).im = -(v.re * L.sum.im) := by rw [mul_im, neg_im, neg_re, hvi]; ring
    rw [h6]
    exact_mod_cast neg_ne_zero.2 (mul_ne_zero hvr h5.ne')
  · refine ⟨L.length, by omega, ?_⟩
    have h3 : (pol L).coeff L.length = 1 := by rw [← h2]; exact h1
    rw [coeff_bpol, h3, mul_one]
    exact_mod_cast hvi

lemma natDegree_apol_le : (apol v L).natDegree ≤ L.length := by
  have h1 : (mpol v L).natDegree ≤ L.length := (natDegree_C_mul_le _ _).trans (monic_pol L).2.le
  refine (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (max_le h1 ?_))
  exact (natDegree_map_le).trans h1

/-- **Partial fractions.** -/
theorem exists_partial_fractions (hv : ‖v‖ = 1) (hL : ∀ a ∈ L, 0 < a.im) (hne : L ≠ []) : ∃ (S : Finset ℂ) (q₁ q₀ : ℝ) (c : ℂ → ℝ), S.card ≤ L.length ∧ (∀ ξ ∈ S, ξ.im = 0 ∧ 0 < c ξ) ∧
    ∀ z : ℂ, 0 < z.im → (apol v L).eval z / (bpol v L).eval z = q₁ * z + q₀ + ∑ ξ ∈ S, (c ξ : ℂ) / (z - ξ) := by
  classical
  set A := apol v L with hA
  set B := bpol v L with hB
  obtain ⟨hB0, hdeg⟩ : B ≠ 0 ∧ L.length ≤ B.natDegree + 1 := le_natDegree_bpol hv hL hne
  -- the zeros of `B`
  have hroot : ∀ ξ, B.eval ξ = 0 → ξ.im = 0 ∧ 0 < (A.eval ξ / (derivative B).eval ξ).re ∧ ((A.eval ξ / (derivative B).eval ξ).re : ℂ) = A.eval ξ / (derivative B).eval ξ ∧ (derivative B).eval ξ ≠ 0 := by
    intro ξ hξ
    have h1 := im_eq_zero_of_root hv hL hne hξ
    obtain ⟨x, rfl⟩ : ∃ x : ℝ, ξ = x := ⟨ξ.re, Complex.ext (by simp) (by simpa using h1)⟩
    have h2 := wronskian (L := L) hv x
    rw [← hA, ← hB, hξ, mul_zero, sub_zero] at h2
    have h3 := (phase_nonneg hL x).2 hne
    set w := ((derivative (pol L)).eval (x : ℂ) * conj ((pol L).eval (x : ℂ))).im
    have hAr := eval_real (map_apol (v := v) (L := L)) x
    have hBr := eval_real (P := derivative B) (by rw [← derivative_map, map_bpol]) x
    rw [← hA] at hAr
    set s := (A.eval (x : ℂ)).re
    set t := ((derivative B).eval (x : ℂ)).re
    rw [← hAr, ← hBr] at h2 ⊢
    have h4 : s * t = w := by exact_mod_cast h2
    have ht : t ≠ 0 := fun h => by rw [h, mul_zero] at h4; linarith
    have h5 : ((s : ℂ) / t) = ((s / t : ℝ) : ℂ) := by push_cast; rfl
    refine ⟨h1, ?_, ?_, by exact_mod_cast ht⟩
    · rw [h5, ofReal_re]
      have : s / t = w / t ^ 2 := by rw [← h4]; field_simp
      rw [this]; positivity
    · rw [h5, ofReal_re]
  have hnod : B.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro ξ
    rw [count_roots]
    by_contra h
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hB0).1 (not_le.1 h)
    exact (hroot ξ h1).2.2.2 h2
  set S := B.roots.toFinset with hS
  have hSv : S.val = B.roots := by rw [hS, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnod]
  have hSB : ∀ ξ ∈ S, B.eval ξ = 0 := fun ξ hξ => (mem_roots hB0).1 (Multiset.mem_toFinset.1 hξ)
  have hspl : B.natDegree = B.roots.card := (IsAlgClosed.splits B).natDegree_eq_card_roots
  have hcard : S.card = B.natDegree := by rw [Finset.card_def, hSv, hspl]
  have hBn : B = C B.leadingCoeff * Lagrange.nodal S _root_.id := by
    have h1 := C_leadingCoeff_mul_prod_multiset_X_sub_C hspl.symm
    rw [Lagrange.nodal_eq, Finset.prod, hSv]
    exact h1.symm
  set b₀ := B.leadingCoeff with hb₀
  have hb0 : b₀ ≠ 0 := leadingCoeff_ne_zero.2 hB0
  -- the quotient
  set q := A / B with hq
  have hqr : q.map (starRingEnd ℂ) = q := by rw [hq, Polynomial.map_div, map_apol, map_bpol]
  have hq1 : q.natDegree ≤ 1 := by
    by_cases h : B.degree ≤ A.degree
    · have h1 := degree_add_div hB0 h
      have hA0 : A ≠ 0 := fun h0 => by rw [h0, degree_zero, le_bot_iff, degree_eq_bot] at h; exact hB0 h
      have hq0 : q ≠ 0 := fun h0 => by
        rw [← hq, h0, degree_zero, WithBot.add_bot] at h1
        exact hA0 (degree_eq_bot.1 h1.symm)
      rw [← hq, degree_eq_natDegree hB0, degree_eq_natDegree hq0, degree_eq_natDegree hA0] at h1
      have h2 : B.natDegree + q.natDegree = A.natDegree := by exact_mod_cast h1
      have h3 : A.natDegree ≤ L.length := natDegree_apol_le
      omega
    · rw [hq, (Polynomial.div_eq_zero_iff hB0).2 (not_le.1 h)]; simp
  have hreal : ∀ k, ((q.coeff k).re : ℂ) = q.coeff k := fun k => by
    have := congrArg (fun P => P.coeff k) hqr
    simp only [coeff_map] at this
    exact conj_eq_iff_re.1 this
  -- the remainder
  have hrem : A % B = Lagrange.interpolate S _root_.id fun ξ => (A % B).eval ξ := by
    refine Lagrange.eq_interpolate (Function.injective_id.injOn) ?_
    rw [hcard, ← degree_eq_natDegree hB0]
    exact degree_mod_lt A hB0
  have hdiv := EuclideanDomain.div_add_mod A B
  refine ⟨S, (q.coeff 1).re, (q.coeff 0).re, fun ξ => (A.eval ξ / (derivative B).eval ξ).re, ?_, fun ξ hξ => ⟨(hroot ξ (hSB ξ hξ)).1, (hroot ξ (hSB ξ hξ)).2.1⟩, fun z hz => ?_⟩
  · -- the degree of `B` is at most `n`
    rw [hcard]
    have h1 : (mpol v L).natDegree ≤ L.length := (natDegree_C_mul_le _ _).trans (monic_pol L).2.le
    exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le h1 (natDegree_map_le.trans h1)))
  have hBz : B.eval z ≠ 0 := bpol_ne_zero hv hL hne hz
  have hzS : ∀ ξ ∈ S, z ≠ _root_.id ξ := fun ξ hξ e => hBz (by rw [e]; exact hSB ξ hξ)
  have hnz : (Lagrange.nodal S _root_.id).eval z ≠ 0 := Lagrange.eval_nodal_not_at_node hzS
  have h1 : A.eval z = B.eval z * q.eval z + (A % B).eval z := by rw [← eval_mul, ← eval_add, hdiv]
  have h2 : (A % B).eval z = (Lagrange.nodal S _root_.id).eval z * ∑ ξ ∈ S, Lagrange.nodalWeight S _root_.id ξ * (z - _root_.id ξ)⁻¹ * (A % B).eval ξ := by
    conv_lhs => rw [hrem]
    exact Lagrange.eval_interpolate_not_at_node _ hzS
  have h3 : B.eval z = b₀ * (Lagrange.nodal S _root_.id).eval z := by conv_lhs => rw [hBn, eval_mul, eval_C]
  have h4 : q.eval z = ((q.coeff 1).re : ℂ) * z + ((q.coeff 0).re : ℂ) := by
    rw [hreal, hreal]
    conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hq1]
    simp
  have h5 : A.eval z / B.eval z = q.eval z + (A % B).eval z / B.eval z := by rw [h1]; field_simp
  rw [h5, h4, h2, h3, mul_comm b₀, mul_div_mul_left _ _ hnz, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun ξ hξ => ?_
  obtain ⟨-, -, r1, r2⟩ := hroot ξ (hSB ξ hξ)
  have h6 : (A % B).eval ξ = A.eval ξ := by
    have := congrArg (fun P => P.eval ξ) hdiv
    simp only [eval_add, eval_mul, hSB ξ hξ, zero_mul, zero_add] at this
    exact this
  have h7 : (derivative B).eval ξ = b₀ * (derivative (Lagrange.nodal S _root_.id)).eval ξ := by conv_lhs => rw [hBn, derivative_C_mul, eval_mul, eval_C]
  have h8 := Lagrange.nodalWeight_eq_eval_derivative_nodal (v := _root_.id) hξ
  rw [r1, h6, h8, h7]
  simp only [_root_.id]
  rw [h7] at r2
  have r3 := right_ne_zero_of_mul r2
  have r4 : z - ξ ≠ 0 := sub_ne_zero.2 (hzS ξ hξ)
  field_simp

end

end MLC.Blaschke
