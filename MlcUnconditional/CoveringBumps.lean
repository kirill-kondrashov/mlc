import MlcUnconditional.CoveringDiscs

/-!
# Bump functions on the discs

For the second step to the Covering Lemma of Kahn and Lyubich (`docs/plans/covering_lemma.md`).

* `bump B i`: a bump function `B` about `0`, moved to the disc `i` and scaled to its size; `lintegral_energy_bump`: its energy does not depend on `i`.
* `join N`: `θ (∑_{i ∈ N} bump i)` with a smooth step `θ`. It is `1` where one of the bump functions is `1`.
* **`exists_energy_join_le`**: the energy of `join N` is at most a constant times the number of the discs in `N`.
-/

open Set MeasureTheory Complex Metric Filter Topology
open scoped ENNReal

namespace MLC.Covering

/-- A bump function, moved to the disc `i`. -/
noncomputable def bump (B : ContDiffBump (0 : ℂ)) (i : ℤ × ℤ) (z : ℂ) : ℝ := B ((sz i)⁻¹ • (z - ctr i))

variable (B : ContDiffBump (0 : ℂ)) (i : ℤ × ℤ)

lemma norm_scaled (z : ℂ) : ‖(sz i)⁻¹ • (z - ctr i)‖ = dist z (ctr i) / sz i := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (sz_pos i).le), dist_eq_norm, inv_mul_eq_div]

lemma contDiff_bump : ContDiff ℝ 1 (bump B i) := by
  have h : ContDiff ℝ 1 fun z : ℂ => (sz i)⁻¹ • (z - ctr i) := (contDiff_id.sub contDiff_const).const_smul _
  exact (B.contDiff (n := 1)).comp h

lemma bump_nonneg (z : ℂ) : 0 ≤ bump B i z := B.nonneg

lemma bump_le_one (z : ℂ) : bump B i z ≤ 1 := B.le_one

lemma bump_eq_one {z : ℂ} (h : dist z (ctr i) ≤ B.rIn * sz i) : bump B i z = 1 :=
  B.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff, norm_scaled, div_le_iff₀ (sz_pos i)]; exact h)

lemma dist_lt_of_bump_ne_zero {z : ℂ} (h : bump B i z ≠ 0) : dist z (ctr i) < B.rOut * sz i := by
  by_contra! h1
  exact h (B.zero_of_le_dist (by rw [dist_zero_right, norm_scaled, le_div_iff₀ (sz_pos i)]; exact h1))

lemma tsupport_bump_subset : tsupport (bump B i) ⊆ closedBall (ctr i) (B.rOut * sz i) :=
  closure_minimal (fun _ hz => mem_closedBall.2 (dist_lt_of_bump_ne_zero B i hz).le) isClosed_closedBall

lemma fderiv_bump (z : ℂ) : fderiv ℝ (bump B i) z = (sz i)⁻¹ • fderiv ℝ B ((sz i)⁻¹ • (z - ctr i)) := by
  have h1 : HasFDerivAt (fun z : ℂ => (sz i)⁻¹ • (z - ctr i)) ((sz i)⁻¹ • ContinuousLinearMap.id ℝ ℂ) z := HasFDerivAt.fun_const_smul ((hasFDerivAt_id z).sub_const (ctr i)) (sz i)⁻¹
  have h2 : HasFDerivAt B (fderiv ℝ B ((sz i)⁻¹ • (z - ctr i))) ((sz i)⁻¹ • (z - ctr i)) := ((B.contDiff (n := 1)).differentiable one_ne_zero _).hasFDerivAt
  rw [show bump B i = B ∘ fun z : ℂ => (sz i)⁻¹ • (z - ctr i) from rfl, (h2.comp z h1).fderiv]
  ext <;> simp

/-- The energy of a bump function. -/
noncomputable def bumpEnergy : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ B z‖ ^ 2)

/-- **The energy is the same for all discs.** -/
lemma lintegral_energy_bump : ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ (bump B i) z‖ ^ 2) = bumpEnergy B := by
  have hs := sz_pos i
  let F : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖fderiv ℝ B z‖ ^ 2)
  have hF : Measurable F := (((B.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal
  have h1 : ∀ z, ENNReal.ofReal (‖fderiv ℝ (bump B i) z‖ ^ 2) = ENNReal.ofReal ((sz i)⁻¹ ^ 2) * F ((sz i)⁻¹ • (z - ctr i)) := fun z => by
    rw [fderiv_bump, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), mul_pow, ENNReal.ofReal_mul (by positivity)]
  have h2 : Measurable fun z : ℂ => F ((sz i)⁻¹ • z) := hF.comp (measurable_const_smul _)
  have h2' : Measurable fun z : ℂ => F ((sz i)⁻¹ • (z - ctr i)) := h2.comp (measurable_id.sub_const _)
  simp_rw [h1]
  rw [lintegral_const_mul _ h2', lintegral_sub_right_eq_self (fun z => F ((sz i)⁻¹ • z)) (ctr i)]
  have h3 : ∫⁻ z, F ((sz i)⁻¹ • z) = ENNReal.ofReal (sz i ^ 2) * ∫⁻ z, F z := by
    have h4 := lintegral_map (μ := (volume : Measure ℂ)) hF (measurable_const_smul (sz i)⁻¹)
    rw [← h4, Measure.map_addHaar_smul volume (inv_ne_zero hs.ne'), lintegral_smul_measure, Complex.finrank_real_complex, smul_eq_mul]
    congr 2
    rw [inv_pow, inv_inv, abs_of_nonneg (by positivity)]
  rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← mul_pow, inv_mul_cancel₀ hs.ne', one_pow, ENNReal.ofReal_one, one_mul]
  rfl

lemma bumpEnergy_ne_top : bumpEnergy B ≠ ⊤ := by
  have h1 : HasCompactSupport fun z => ‖fderiv ℝ B z‖ ^ 2 := (B.hasCompactSupport.fderiv ℝ).mono fun z hz h => hz (by show ‖fderiv ℝ B z‖ ^ 2 = 0; rw [h, norm_zero, sq, mul_zero])
  have h2 : Continuous fun z => ‖fderiv ℝ B z‖ ^ 2 := ((B.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm.pow 2
  have h3 := (h2.integrable_of_hasCompactSupport (μ := volume) h1).lintegral_lt_top
  exact h3.ne

/-! ## The join -/

/-- A smooth step of the sum of the bump functions of the discs in `N`. -/
noncomputable def join (N : Finset (ℤ × ℤ)) (z : ℂ) : ℝ := Real.smoothTransition (∑ i ∈ N, bump B i z)

variable {B}

lemma contDiff_join (N : Finset (ℤ × ℤ)) : ContDiff ℝ 1 (join B N) := by
  have h : ContDiff ℝ 1 fun z => ∑ i ∈ N, bump B i z := ContDiff.sum fun i _ => contDiff_bump B i
  exact (Real.smoothTransition.contDiff (n := 1)).comp h

lemma join_eq_one {N : Finset (ℤ × ℤ)} {i : ℤ × ℤ} (hi : i ∈ N) {z : ℂ} (h : dist z (ctr i) ≤ B.rIn * sz i) : join B N z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [← bump_eq_one B i h]
  exact Finset.single_le_sum (f := fun i => bump B i z) (fun i _ => bump_nonneg B i z) hi

lemma exists_of_join_ne_zero {N : Finset (ℤ × ℤ)} {z : ℂ} (h : join B N z ≠ 0) : ∃ i ∈ N, dist z (ctr i) < B.rOut * sz i := by
  by_contra! h1
  refine h ?_
  have h2 : ∑ i ∈ N, bump B i z = 0 := Finset.sum_eq_zero fun i hi => by
    by_contra h3; exact absurd (dist_lt_of_bump_ne_zero B i h3) (not_lt.2 (h1 i hi))
  rw [join, h2, Real.smoothTransition.zero]

/-- The derivative of the smooth step is bounded. -/
lemma exists_deriv_step_le : ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |deriv Real.smoothTransition x| ≤ L := by
  have hc : Continuous (deriv Real.smoothTransition) := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨L, hL⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max L 0, le_max_right _ _, fun x => ?_⟩
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact (hL x hx).trans (le_max_left _ _)
  · have h0 : deriv Real.smoothTransition x = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by filter_upwards [gt_mem_nhds hx] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
        rw [this.deriv_eq]; simp
      · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [lt_mem_nhds hx] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
        rw [this.deriv_eq]; simp
    rw [h0, abs_zero]; exact le_max_right _ _

/-- The derivative of the join at a point. Only `12` of the bump functions matter. -/
lemma norm_fderiv_join_sq_le (hB : B.rOut ≤ 5 / 4) {L : ℝ} (hL : ∀ x, |deriv Real.smoothTransition x| ≤ L) (N : Finset (ℤ × ℤ)) (z : ℂ) :
    ‖fderiv ℝ (join B N) z‖ ^ 2 ≤ L ^ 2 * 12 * ∑ i ∈ N, ‖fderiv ℝ (bump B i) z‖ ^ 2 := by
  classical
  have h1 : HasFDerivAt (fun z => ∑ i ∈ N, bump B i z) (∑ i ∈ N, fderiv ℝ (bump B i) z) z := HasFDerivAt.fun_sum fun i _ => ((contDiff_bump B i).differentiable one_ne_zero z).hasFDerivAt
  have h2 : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (∑ i ∈ N, bump B i z)) (∑ i ∈ N, bump B i z) := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  have h3 : fderiv ℝ (join B N) z = deriv Real.smoothTransition (∑ i ∈ N, bump B i z) • ∑ i ∈ N, fderiv ℝ (bump B i) z := (h2.comp_hasFDerivAt z h1).fderiv
  -- the bump functions that matter
  set N' := N.filter fun i => z ∈ ball (ctr i) (5 / 4 * sz i) with hN'
  have h0 : ∀ i ∈ N, i ∉ N' → fderiv ℝ (bump B i) z = 0 := fun i hi hi' => by
    have hz : z ∉ ball (ctr i) (5 / 4 * sz i) := fun h => hi' (Finset.mem_filter.2 ⟨hi, h⟩)
    by_contra hne
    -- at a point of the ball of radius `rOut` the derivative can be other than `0` only in the closed ball; use the minimum outside the open ball
    have hz0 : bump B i z = 0 := by
      by_contra h
      exact hz (mem_ball.2 ((dist_lt_of_bump_ne_zero B i h).trans_le (mul_le_mul_of_nonneg_right hB (sz_pos i).le)))
    have hmin : IsLocalMin (bump B i) z := Eventually.of_forall fun w => by rw [hz0]; exact bump_nonneg B i w
    exact hne hmin.fderiv_eq_zero
  have hcard : (N'.card : ℝ) ≤ 12 := by
    have h4 : (N' : Set (ℤ × ℤ)) ⊆ {i : ℤ × ℤ | z ∈ ball (ctr i) (5 / 4 * sz i)} := fun i hi => (Finset.mem_filter.1 hi).2
    have h5 := (encard_le_encard h4).trans (encard_discs_le z)
    rw [encard_coe_eq_coe_finsetCard] at h5
    exact_mod_cast h5
  have hsum : ‖∑ i ∈ N, fderiv ℝ (bump B i) z‖ ≤ ∑ i ∈ N', ‖fderiv ℝ (bump B i) z‖ := by
    rw [← Finset.sum_subset (Finset.filter_subset _ N) h0]; exact norm_sum_le _ _
  have hsq : (∑ i ∈ N', ‖fderiv ℝ (bump B i) z‖) ^ 2 ≤ 12 * ∑ i ∈ N, ‖fderiv ℝ (bump B i) z‖ ^ 2 :=
    calc _ ≤ (N'.card : ℝ) * ∑ i ∈ N', ‖fderiv ℝ (bump B i) z‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 12 * ∑ i ∈ N, ‖fderiv ℝ (bump B i) z‖ ^ 2 := mul_le_mul hcard (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ N) fun i _ _ => sq_nonneg _) (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)
  rw [h3, norm_smul, mul_pow, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hL _) 2) ((pow_le_pow_left₀ (norm_nonneg _) hsum 2).trans hsq) (sq_nonneg _) (sq_nonneg _)

/-- The energy of the sum of the derivatives. -/
lemma lintegral_sum_bump_le (L : ℝ) (N : Finset (ℤ × ℤ)) :
    ∫⁻ z, ENNReal.ofReal (L ^ 2 * 12 * ∑ i ∈ N, ‖fderiv ℝ (bump B i) z‖ ^ 2) = ENNReal.ofReal (L ^ 2 * 12) * (N.card * bumpEnergy B) := by
  have hm : ∀ i, Measurable fun z => ENNReal.ofReal (‖fderiv ℝ (bump B i) z‖ ^ 2) := fun i => (((contDiff_bump B i).continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal
  have h1 : ∀ z, ENNReal.ofReal (L ^ 2 * 12 * ∑ i ∈ N, ‖fderiv ℝ (bump B i) z‖ ^ 2) = ENNReal.ofReal (L ^ 2 * 12) * ∑ i ∈ N, ENNReal.ofReal (‖fderiv ℝ (bump B i) z‖ ^ 2) := fun z => by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
  simp_rw [h1]
  rw [lintegral_const_mul _ (Finset.measurable_fun_sum N fun i _ => hm i), lintegral_finsetSum _ fun i _ => hm i]
  simp_rw [lintegral_energy_bump]
  rw [Finset.sum_const, nsmul_eq_mul]

end MLC.Covering
