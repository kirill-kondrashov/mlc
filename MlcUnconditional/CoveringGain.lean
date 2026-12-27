import Mathlib

/-!
# The gain of hyperbolic area under a map of finite degree

The third step to the Covering Lemma of Kahn and Lyubich (`docs/plans/covering_lemma.md`). It has the role of Lemmas 2 and 5 of K. Drach (arXiv:2611.17326), where the hyperbolic metric of a disc without finitely many points is used. This file imports only Mathlib.

A proper holomorphic self-map of the upper half plane is `f z = a z + b - ∑ c_j / (z - ξ_j)` with `a, c_j ≥ 0` and real `b, ξ_j` (that every such map has this form is not proved here). Let `g_0 = √a`, `g_j = √c_j / (z - ξ_j)` and `P = ∑ |g_k|²`. Then `Im f = y P` and `f' = ∑ g_k²`, so

  `1 / y² - |f'|² / (Im f)² = ∑_{k, l} 2 Im(g_k · conj g_l)² / (y P)²`,

and the integral of each summand is at most `2 π`.

* `sq_sub_normSq`: the algebraic identity.
* `lintegral_pair`: `∫ 2 S T / (S |z - m|² + T)² = 2 π`, the area of a sphere.
* **`area_gain`**: for every measurable set `E` in the half plane, `∫_E 1/y² ≤ ∫_E |f'|² / (Im f)² + 2 π (n + 1)²`, where `n` is the number of the poles `ξ_j`.
-/

open Set MeasureTheory Complex Filter Topology
open scoped ENNReal Real ComplexConjugate

namespace MLC.Covering

/-! ## The identity -/

lemma normSq_sub_re_sq (w : ℂ) : normSq w - (w ^ 2).re = 2 * w.im ^ 2 := by
  rw [normSq_apply, sq, mul_re]; ring

/-- `(∑ |g_k|²)² - |∑ g_k²|² = ∑_{k, l} 2 Im(g_k · conj g_l)²`. -/
lemma sq_sub_normSq {κ : Type*} (s : Finset κ) (g : κ → ℂ) :
    (∑ k ∈ s, normSq (g k)) ^ 2 - normSq (∑ k ∈ s, g k ^ 2) = ∑ k ∈ s, ∑ l ∈ s, 2 * (g k * conj (g l)).im ^ 2 := by
  have h1 : normSq (∑ k ∈ s, g k ^ 2) = ∑ k ∈ s, ∑ l ∈ s, ((g k * conj (g l)) ^ 2).re := by
    have : ((normSq (∑ k ∈ s, g k ^ 2) : ℝ) : ℂ) = ∑ k ∈ s, ∑ l ∈ s, (g k * conj (g l)) ^ 2 := by
      rw [← mul_conj, map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [map_pow, mul_pow]
    have h2 := congrArg Complex.re this
    rw [ofReal_re] at h2
    rw [h2, re_sum]
    exact Finset.sum_congr rfl fun k _ => re_sum _ _
  rw [h1, sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← normSq_sub_re_sq, map_mul, normSq_conj]

/-! ## The integral of one pair -/

/-- The area of a sphere: `∫ 2 S T / (S |z - m|² + T)² = 2 π`. -/
lemma lintegral_pair {S T : ℝ} (hS : 0 < S) (hT : 0 < T) (m : ℂ) : ∫⁻ z : ℂ, ENNReal.ofReal (2 * (S * T) / (S * normSq (z - m) + T) ^ 2) = ENNReal.ofReal (2 * π) := by
  have e0 := lintegral_sub_right_eq_self (μ := (volume : Measure ℂ)) (fun z : ℂ => ENNReal.ofReal (2 * (S * T) / (S * normSq z + T) ^ 2)) m
  rw [e0, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hq : ∀ r : ℝ, 0 < S * r ^ 2 + T := fun r => by positivity
  have e1 : ∀ p : ℝ × ℝ, normSq (Complex.polarCoord.symm p) = p.1 ^ 2 := fun p => by
    rw [normSq_eq_norm_sq, Complex.norm_polarCoord_symm, sq_abs]
  simp only [e1]
  rw [lintegral_prod _ (by fun_prop)]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo]
  have hd : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r => -(2 * π * T) / (S * r ^ 2 + T)) (2 * π * (r * (2 * (S * T) / (S * r ^ 2 + T) ^ 2))) r := fun r _ => by
    have h1 : HasDerivAt (fun r : ℝ => S * r ^ 2 + T) (S * (2 * r)) r := by simpa using ((hasDerivAt_pow 2 r).const_mul S).add_const T
    have h2 := (hasDerivAt_const r (-(2 * π * T))).fun_div h1 (hq r).ne'
    refine h2.congr_deriv ?_
    have := (hq r).ne'
    field_simp
    ring
  have hlim : Tendsto (fun r : ℝ => -(2 * π * T) / (S * r ^ 2 + T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hS))
  have hnn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ 2 * π * (r * (2 * (S * T) / (S * r ^ 2 + T) ^ 2)) := fun r hr => by
    have : 0 < r := hr
    positivity
  have h3 := integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim
  have h4 := integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim
  have h5 : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (2 * π * (r * (2 * (S * T) / (S * r ^ 2 + T) ^ 2))) = ENNReal.ofReal (2 * π) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h4 ((ae_restrict_mem measurableSet_Ioi).mono hnn), h3]
    congr 1; field_simp; simp
  rw [← h5]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have h0 : (0 : ℝ) ≤ r := le_of_lt hr
  rw [smul_eq_mul, ← ENNReal.ofReal_mul h0, ← ENNReal.ofReal_mul (mul_nonneg h0 (by positivity))]
  congr 1; ring

/-! ## The maps of the half plane -/

variable {ι : Type*} [Fintype ι]

/-- `a z + b - ∑ c_j / (z - ξ_j)`. -/
noncomputable def ratMap (a b : ℝ) (c ξ : ι → ℝ) (z : ℂ) : ℂ := a * z + b - ∑ j, (c j : ℂ) / (z - ξ j)

/-- `g_0 = √a`, `g_j = √c_j / (z - ξ_j)`. -/
noncomputable def gen (a : ℝ) (c ξ : ι → ℝ) : Option ι → ℂ → ℂ
  | none, _ => (√a : ℝ)
  | some j, z => (√(c j) : ℝ) / (z - ξ j)

/-- `P = ∑ |g_k|²`. -/
noncomputable def genSum (a : ℝ) (c ξ : ι → ℝ) (z : ℂ) : ℝ := ∑ k, normSq (gen a c ξ k z)

variable {a b : ℝ} {c ξ : ι → ℝ} {z : ℂ}

lemma sub_real_ne_zero (hz : 0 < z.im) (x : ℝ) : z - x ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp at this; exact hz.ne' this

lemma normSq_sub_pos (hz : 0 < z.im) (x : ℝ) : 0 < normSq (z - x) := normSq_pos.2 (sub_real_ne_zero hz x)

omit [Fintype ι] in
lemma normSq_gen_some (hc : ∀ j, 0 ≤ c j) (j : ι) : normSq (gen a c ξ (some j) z) = c j / normSq (z - ξ j) := by
  simp only [gen, normSq_div, normSq_ofReal, Real.mul_self_sqrt (hc j)]

omit [Fintype ι] in
lemma normSq_gen_none (ha : 0 ≤ a) : normSq (gen a c ξ none z) = a := by
  simp only [gen, normSq_ofReal, Real.mul_self_sqrt ha]

lemma genSum_eq (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) : genSum a c ξ z = a + ∑ j, c j / normSq (z - ξ j) := by
  rw [genSum, Fintype.sum_option, normSq_gen_none ha]
  exact congrArg _ (Finset.sum_congr rfl fun j _ => normSq_gen_some hc j)

/-- `Im f = y P`. -/
lemma im_ratMap (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) : (ratMap a b c ξ z).im = z.im * genSum a c ξ z := by
  have h : ∀ j, ((c j : ℂ) / (z - ξ j)).im = -(z.im * (c j / normSq (z - ξ j))) := fun j => by
    rw [div_im]; simp; ring
  rw [genSum_eq ha hc, ratMap, sub_im, im_sum, Finset.sum_congr rfl fun j _ => h j, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp; ring

/-- `f' = ∑ g_k²`. -/
lemma hasDerivAt_ratMap (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) (hz : 0 < z.im) : HasDerivAt (ratMap a b c ξ) (∑ k, gen a c ξ k z ^ 2) z := by
  have h1 : ∀ j ∈ Finset.univ, HasDerivAt (fun z : ℂ => (c j : ℂ) / (z - ξ j)) (-((c j : ℂ) / (z - ξ j) ^ 2)) z := fun j _ => by
    have h2 := (hasDerivAt_const z (c j : ℂ)).fun_div ((hasDerivAt_id z).sub_const (ξ j : ℂ)) (sub_real_ne_zero hz (ξ j))
    refine h2.congr_deriv ?_
    simp [neg_div]
  have h3 := (((hasDerivAt_id z).const_mul (a : ℂ)).add_const (b : ℂ)).fun_sub (HasDerivAt.fun_sum h1)
  refine h3.congr_deriv ?_
  rw [Fintype.sum_option, Finset.sum_neg_distrib, sub_neg_eq_add, mul_one]
  congr 1
  · simp only [gen]; rw [← ofReal_pow, Real.sq_sqrt ha]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [gen]; rw [div_pow, ← ofReal_pow, Real.sq_sqrt (hc j)]

/-! ## One pair -/

lemma le_genSum_none (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) (j : ι) : a + c j / normSq (z - ξ j) ≤ genSum a c ξ z := by
  rw [genSum_eq ha hc]
  exact add_le_add_right (Finset.single_le_sum (f := fun j => c j / normSq (z - ξ j)) (fun j _ => div_nonneg (hc j) (normSq_nonneg _)) (Finset.mem_univ j)) a

lemma le_genSum_some (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) {i j : ι} (hij : i ≠ j) : c i / normSq (z - ξ i) + c j / normSq (z - ξ j) ≤ genSum a c ξ z := by
  classical
  rw [genSum_eq ha hc]
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => c j / normSq (z - ξ j)) (Finset.subset_univ {i, j}) fun j _ _ => div_nonneg (hc j) (normSq_nonneg _)
  rw [Finset.sum_pair hij] at h1
  linarith

/-- The pair of the pole at `∞` and a pole `ξ_j`. -/
lemma pair_none (ha : 0 < a) (hc : ∀ j, 0 ≤ c j) (j : ι) (hj : 0 < c j) (hz : 0 < z.im) :
    2 * (gen a c ξ none z * conj (gen a c ξ (some j) z)).im ^ 2 / (z.im * genSum a c ξ z) ^ 2 ≤ 2 * (a * c j) / (a * normSq (z - ξ j) + c j) ^ 2 := by
  have hv := normSq_sub_pos hz (ξ j)
  have e : (gen a c ξ none z * conj (gen a c ξ (some j) z)).im ^ 2 = a * c j * z.im ^ 2 / normSq (z - ξ j) ^ 2 := by
    have : (gen a c ξ none z * conj (gen a c ξ (some j) z)).im = √a * √(c j) * z.im / normSq (z - ξ j) := by
      simp only [gen, map_div₀, conj_ofReal, map_sub]
      rw [im_ofReal_mul, div_im]
      have h2 : normSq (conj z - (ξ j : ℂ)) = normSq (z - ξ j) := by rw [← normSq_conj (z - ξ j)]; simp
      rw [h2]; simp; ring
    rw [this, div_pow, mul_pow, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hj.le]
  have hP := le_genSum_none (z := z) (ξ := ξ) ha.le hc j
  have h0 : 0 < a + c j / normSq (z - ξ j) := by positivity
  rw [e]
  calc 2 * (a * c j * z.im ^ 2 / normSq (z - ξ j) ^ 2) / (z.im * genSum a c ξ z) ^ 2 ≤ 2 * (a * c j * z.im ^ 2 / normSq (z - ξ j) ^ 2) / (z.im * (a + c j / normSq (z - ξ j))) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The pair of two poles. -/
lemma pair_some (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) {i j : ι} (hij : i ≠ j) (hi : 0 < c i) (hj : 0 < c j) (hz : 0 < z.im) :
    2 * (gen a c ξ (some i) z * conj (gen a c ξ (some j) z)).im ^ 2 / (z.im * genSum a c ξ z) ^ 2 ≤ 2 * (c i * c j * (ξ i - ξ j) ^ 2) / (c i * normSq (z - ξ j) + c j * normSq (z - ξ i)) ^ 2 := by
  have hu := normSq_sub_pos hz (ξ i)
  have hv := normSq_sub_pos hz (ξ j)
  have e : (gen a c ξ (some i) z * conj (gen a c ξ (some j) z)).im ^ 2 = c i * c j * (z.im * (ξ i - ξ j)) ^ 2 / (normSq (z - ξ i) * normSq (z - ξ j)) ^ 2 := by
    have : (gen a c ξ (some i) z * conj (gen a c ξ (some j) z)).im = √(c i) * √(c j) * (-(z.im * (ξ i - ξ j))) / (normSq (z - ξ i) * normSq (z - ξ j)) := by
      simp only [gen, map_div₀, conj_ofReal, map_sub]
      rw [div_mul_div_comm, ← ofReal_mul, div_im, normSq_mul]
      have h2 : normSq (conj z - (ξ j : ℂ)) = normSq (z - ξ j) := by rw [← normSq_conj (z - ξ j)]; simp
      rw [h2]; simp; ring
    rw [this, div_pow, mul_pow, mul_pow, Real.sq_sqrt hi.le, Real.sq_sqrt hj.le, neg_sq]
  have hP := le_genSum_some (z := z) (ξ := ξ) ha hc hij
  have h0 : 0 < c i / normSq (z - ξ i) + c j / normSq (z - ξ j) := by positivity
  rw [e]
  calc 2 * (c i * c j * (z.im * (ξ i - ξ j)) ^ 2 / (normSq (z - ξ i) * normSq (z - ξ j)) ^ 2) / (z.im * genSum a c ξ z) ^ 2
      ≤ 2 * (c i * c j * (z.im * (ξ i - ξ j)) ^ 2 / (normSq (z - ξ i) * normSq (z - ξ j)) ^ 2) / (z.im * (c i / normSq (z - ξ i) + c j / normSq (z - ξ j))) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The summand of the pair `k, l`. -/
noncomputable def pairTerm (a : ℝ) (c ξ : ι → ℝ) (k l : Option ι) (z : ℂ) : ℝ := 2 * (gen a c ξ k z * conj (gen a c ξ l z)).im ^ 2 / (z.im * genSum a c ξ z) ^ 2

lemma pairTerm_nonneg (k l : Option ι) : 0 ≤ pairTerm a c ξ k l z := by unfold pairTerm; positivity

lemma pairTerm_comm (k l : Option ι) : pairTerm a c ξ k l z = pairTerm a c ξ l k z := by
  have : (gen a c ξ k z * conj (gen a c ξ l z)).im = -(gen a c ξ l z * conj (gen a c ξ k z)).im := by
    rw [← conj_im]; congr 1; simp [mul_comm]
  unfold pairTerm; rw [this, neg_sq]

lemma measurableSet_upper : MeasurableSet {z : ℂ | 0 < z.im} := measurableSet_lt measurable_const Complex.measurable_im

/-- **Each pair adds at most `2 π`.** -/
lemma lintegral_pairTerm_le (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) (k l : Option ι) : ∫⁻ z in {z : ℂ | 0 < z.im}, ENNReal.ofReal (pairTerm a c ξ k l z) ≤ ENNReal.ofReal (2 * π) := by
  -- a pair without a term
  have zero : ∀ k l : Option ι, (∀ z : ℂ, (gen a c ξ k z * conj (gen a c ξ l z)).im = 0) → ∫⁻ z in {z : ℂ | 0 < z.im}, ENNReal.ofReal (pairTerm a c ξ k l z) ≤ ENNReal.ofReal (2 * π) := fun k l h => by
    have : ∀ z, pairTerm a c ξ k l z = 0 := fun z => by unfold pairTerm; rw [h]; simp
    simp [this]
  -- a pair below the density of a sphere
  have sphere : ∀ (k l : Option ι) (S T : ℝ) (m : ℂ), 0 < S → 0 < T → (∀ z : ℂ, 0 < z.im → pairTerm a c ξ k l z ≤ 2 * (S * T) / (S * normSq (z - m) + T) ^ 2) →
      ∫⁻ z in {z : ℂ | 0 < z.im}, ENNReal.ofReal (pairTerm a c ξ k l z) ≤ ENNReal.ofReal (2 * π) := fun k l S T m hS hT h =>
    calc _ ≤ ∫⁻ z in {z : ℂ | 0 < z.im}, ENNReal.ofReal (2 * (S * T) / (S * normSq (z - m) + T) ^ 2) := setLIntegral_mono' measurableSet_upper fun z hz => ENNReal.ofReal_le_ofReal (h z hz)
      _ ≤ _ := setLIntegral_le_lintegral _ _
      _ = _ := lintegral_pair hS hT m
  have none_some : ∀ j, ∫⁻ z in {z : ℂ | 0 < z.im}, ENNReal.ofReal (pairTerm a c ξ none (some j) z) ≤ ENNReal.ofReal (2 * π) := fun j => by
    rcases ha.eq_or_lt with h | h
    · exact zero _ _ fun z => by simp [gen, ← h]
    rcases (hc j).eq_or_lt with h' | h'
    · exact zero _ _ fun z => by simp [gen, ← h']
    · exact sphere _ _ a (c j) (ξ j) h h' fun z hz => pair_none h hc j h' hz
  rcases k with _ | i <;> rcases l with _ | j
  · exact zero _ _ fun z => by simp [gen]
  · exact none_some j
  · simp only [pairTerm_comm (some i) none]; exact none_some i
  · by_cases hij : ξ i = ξ j
    · -- the two generators are proportional with a real factor
      refine zero _ _ fun z => ?_
      have : gen a c ξ (some i) z * conj (gen a c ξ (some j) z) = ((√(c i) * √(c j) / normSq (z - ξ j) : ℝ) : ℂ) := by
        simp only [gen, hij, map_div₀, conj_ofReal]
        rw [div_mul_div_comm, mul_conj]; push_cast; ring
      rw [this, ofReal_im]
    rcases (hc i).eq_or_lt with h | h
    · exact zero _ _ fun z => by simp [gen, ← h]
    rcases (hc j).eq_or_lt with h' | h'
    · exact zero _ _ fun z => by simp [gen, ← h']
    have hd : ξ i - ξ j ≠ 0 := sub_ne_zero.2 hij
    have hS : 0 < c i + c j := by positivity
    refine sphere _ _ (c i + c j) (c i * c j * (ξ i - ξ j) ^ 2 / (c i + c j)) (((c i * ξ j + c j * ξ i) / (c i + c j) : ℝ) : ℂ) hS (by positivity) fun z hz => ?_
    refine (pair_some ha hc (fun e => hij (congrArg ξ e)) h h' hz).trans (le_of_eq ?_)
    have e1 : (c i + c j) * (c i * c j * (ξ i - ξ j) ^ 2 / (c i + c j)) = c i * c j * (ξ i - ξ j) ^ 2 := by field_simp
    have e2 : c i * normSq (z - ξ j) + c j * normSq (z - ξ i) = (c i + c j) * normSq (z - (((c i * ξ j + c j * ξ i) / (c i + c j) : ℝ) : ℂ)) + c i * c j * (ξ i - ξ j) ^ 2 / (c i + c j) := by
      simp only [normSq_apply, sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
      field_simp; ring
    rw [e1, e2]

/-! ## The theorem -/

/-- The two densities at a point. -/
lemma density_eq (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) (hz : 0 < z.im) (hP : 0 < genSum a c ξ z) :
    1 / z.im ^ 2 = ‖deriv (ratMap a b c ξ) z‖ ^ 2 / (ratMap a b c ξ z).im ^ 2 + ∑ k, ∑ l, pairTerm a c ξ k l z := by
  have h := sq_sub_normSq Finset.univ fun k => gen a c ξ k z
  have e : ∑ k, ∑ l, pairTerm a c ξ k l z = (genSum a c ξ z ^ 2 - normSq (∑ k, gen a c ξ k z ^ 2)) / (z.im * genSum a c ξ z) ^ 2 := by
    rw [genSum, h, Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_div]; rfl
  rw [e, (hasDerivAt_ratMap ha hc hz).deriv, im_ratMap ha hc, ← normSq_eq_norm_sq]
  field_simp; ring

lemma genSum_pos (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) (hne : 0 < a + ∑ j, c j) (hz : 0 < z.im) : 0 < genSum a c ξ z := by
  rw [genSum_eq ha hc]
  have hnn : ∀ j, 0 ≤ c j / normSq (z - ξ j) := fun j => div_nonneg (hc j) (normSq_nonneg _)
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_add] at hne ⊢
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne.ne'
    exact Finset.sum_pos' (fun j _ => hnn j) ⟨j, Finset.mem_univ j, div_pos (lt_of_le_of_ne (hc j) hj.symm) (normSq_sub_pos hz _)⟩
  · exact add_pos_of_pos_of_nonneg h (Finset.sum_nonneg fun j _ => hnn j)

omit [Fintype ι] in
lemma measurable_gen (k : Option ι) : Measurable (gen a c ξ k) := by
  rcases k with _ | j
  · show Measurable fun _ : ℂ => ((√a : ℝ) : ℂ)
    exact measurable_const
  · have h : Measurable fun z : ℂ => z - (ξ j : ℂ) := by fun_prop
    show Measurable fun z : ℂ => ((√(c j) : ℝ) : ℂ) / (z - ξ j)
    generalize ((√(c j) : ℝ) : ℂ) = w
    exact h.const_div w

lemma measurable_genSum : Measurable (genSum a c ξ) := by
  have h : ∀ k : Option ι, Measurable fun z => normSq (gen a c ξ k z) := fun k => by
    have h1 := measurable_gen (a := a) (c := c) (ξ := ξ) k
    generalize gen a c ξ k = g at h1 ⊢
    exact Complex.continuous_normSq.measurable.comp h1
  show Measurable fun z => ∑ k, normSq (gen a c ξ k z)
  exact Finset.measurable_fun_sum Finset.univ fun k _ => h k

omit [Fintype ι] in
lemma measurable_im_pair (k l : Option ι) : Measurable fun z => (gen a c ξ k z * conj (gen a c ξ l z)).im := by
  have h1 : Measurable fun z => conj (gen a c ξ l z) := Complex.continuous_conj.measurable.comp (measurable_gen l)
  have h2 : Measurable fun z => gen a c ξ k z * conj (gen a c ξ l z) := (measurable_gen k).mul h1
  exact Complex.measurable_im.comp h2

lemma measurable_pairTerm (k l : Option ι) : Measurable (pairTerm a c ξ k l) := by
  have h1 : Measurable fun z => z.im * genSum a c ξ z := Complex.measurable_im.mul measurable_genSum
  have h2 := ((measurable_im_pair (a := a) (c := c) (ξ := ξ) k l).pow_const 2).const_mul 2
  unfold pairTerm
  exact h2.div (h1.pow_const 2)

/-- The sum over the pairs. -/
lemma lintegral_sum_pairTerm_le (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) {E : Set ℂ} (hsub : E ⊆ {z | 0 < z.im}) :
    ∫⁻ z in E, ENNReal.ofReal (∑ p : Option ι × Option ι, pairTerm a c ξ p.1 p.2 z) ≤ (Fintype.card ι + 1) ^ 2 * ENNReal.ofReal (2 * π) := by
  have h1 : ∀ z, ENNReal.ofReal (∑ p : Option ι × Option ι, pairTerm a c ξ p.1 p.2 z) = ∑ p : Option ι × Option ι, ENNReal.ofReal (pairTerm a c ξ p.1 p.2 z) := fun z =>
    ENNReal.ofReal_sum_of_nonneg fun p _ => pairTerm_nonneg p.1 p.2
  simp only [h1]
  rw [lintegral_finsetSum _ fun p _ => (measurable_pairTerm p.1 p.2).ennreal_ofReal]
  refine (Finset.sum_le_card_nsmul _ _ (ENNReal.ofReal (2 * π)) fun p _ => (lintegral_mono_set hsub).trans (lintegral_pairTerm_le ha hc p.1 p.2)).trans (le_of_eq ?_)
  rw [nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_option]
  push_cast; ring

/-- **The gain of hyperbolic area.** For `f z = a z + b - ∑ c_j / (z - ξ_j)`, not constant, and a measurable set `E` in the upper half plane, `∫_E 1/y² ≤ ∫_E |f'|² / (Im f)² + 2 π (n + 1)²`. -/
theorem area_gain (ha : 0 ≤ a) (hc : ∀ j, 0 ≤ c j) (hne : 0 < a + ∑ j, c j) {E : Set ℂ} (hE : MeasurableSet E) (hsub : E ⊆ {z | 0 < z.im}) :
    ∫⁻ z in E, ENNReal.ofReal (1 / z.im ^ 2) ≤ (∫⁻ z in E, ENNReal.ofReal (‖deriv (ratMap a b c ξ) z‖ ^ 2 / (ratMap a b c ξ z).im ^ 2)) + (Fintype.card ι + 1) ^ 2 * ENNReal.ofReal (2 * π) := by
  have h1 : ∀ z ∈ E, ENNReal.ofReal (1 / z.im ^ 2) = ENNReal.ofReal (‖deriv (ratMap a b c ξ) z‖ ^ 2 / (ratMap a b c ξ z).im ^ 2) + ENNReal.ofReal (∑ p : Option ι × Option ι, pairTerm a c ξ p.1 p.2 z) := fun z hz => by
    have h2 := density_eq (b := b) ha hc (hsub hz) (genSum_pos (ξ := ξ) ha hc hne (hsub hz))
    rw [← Fintype.sum_prod_type' (f := fun k l => pairTerm a c ξ k l z)] at h2
    rw [h2, ENNReal.ofReal_add (div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.sum_nonneg fun p _ => pairTerm_nonneg p.1 p.2)]
  have h3 : Measurable fun z => ENNReal.ofReal (∑ p : Option ι × Option ι, pairTerm a c ξ p.1 p.2 z) := (Finset.measurable_sum _ fun p _ => measurable_pairTerm p.1 p.2).ennreal_ofReal
  rw [setLIntegral_congr_fun hE h1, lintegral_add_right _ h3]
  exact add_le_add le_rfl (lintegral_sum_pairTerm_le ha hc hsub)

end MLC.Covering
