import MlcUnconditional.BeltramiLocal
import MlcUnconditional.CoveringLemma
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Cut-off functions under quasiconformal maps

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal. Widths of rings are bounded here by the energy of functions that are `1` near the inner set and `0` off the outer one, as in `RayRings.lean`.

* `energy_comp_le`: the energy after a quasiconformal map with coefficient at most `k` grows at most by the factor `(1 + k) / (1 - k)`.
* `exists_approx`: smooth maps near a quasiconformal map, with control of the energy (by the convergence of mollifications in `NoWanderingDomains`).
* `CapLt K O E`: there is a smooth cut-off function for `K ⊆ O` of energy less than `E`.
* **`CapLt.pull`**: under a quasiconformal map of the plane; `CapLt.pull_conformal`: under a conformal map.
-/

open MeasureTheory Set Filter Topology NoWanderingDomains Metric
open scoped ENNReal ComplexConjugate

namespace MLC.Qc

/-- The square of the norm in `L²`. -/
theorem eLpNorm_two_sq {F : Type*} [NormedAddCommGroup F] {f : ℂ → F} {μ : Measure ℂ} (hf : AEStronglyMeasurable f μ) : eLpNorm f 2 μ ^ 2 = ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := 2) two_ne_zero hf
  have e : ((2 : NNReal) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  rw [e, ENNReal.rpow_natCast] at h
  rw [show ((2 : ℝ≥0∞)) = ((2 : NNReal) : ℝ≥0∞) by norm_num, h]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.rpow_natCast, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The norm of a real linear map and its determinant. -/
theorem norm_fderiv_sq_le {W : ℂ → ℂ} {z μ : ℂ} {k : ℝ} (hk1 : k < 1) (hμ : ‖μ‖ ≤ k) (h : dzbar W z = μ * dz W z) : ‖fderiv ℝ W z‖ ^ 2 ≤ (1 + k) / (1 - k) * (fderiv ℝ W z).det := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans hμ
  have h1 : ‖fderiv ℝ W z‖ ≤ (1 + ‖μ‖) * ‖dz W z‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [fderiv_apply_eq, h]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp only [norm_mul, Complex.norm_conj]; ring
  have h2 : (fderiv ℝ W z).det = (1 - ‖μ‖ ^ 2) * ‖dz W z‖ ^ 2 := by
    rw [det_fderiv_eq_wirtinger, h, norm_mul]; ring
  have h3 : ‖fderiv ℝ W z‖ ^ 2 ≤ (1 + ‖μ‖) ^ 2 * ‖dz W z‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  rw [h2, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have h4 : (1 + ‖μ‖) ^ 2 * (1 - k) ≤ (1 + k) * (1 - ‖μ‖ ^ 2) := by
    have := norm_nonneg μ
    nlinarith [mul_nonneg this (sub_nonneg.mpr hμ)]
  calc _ ≤ (1 + ‖μ‖) ^ 2 * ‖dz W z‖ ^ 2 * (1 - k) := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = (1 + ‖μ‖) ^ 2 * (1 - k) * ‖dz W z‖ ^ 2 := by ring
    _ ≤ (1 + k) * (1 - ‖μ‖ ^ 2) * ‖dz W z‖ ^ 2 := by gcongr
    _ = _ := by ring

/-- **The energy after a quasiconformal map**, by the change of variables. -/
theorem energy_comp_le {W : ℂ → ℂ} {b : BeltramiCoeff} (hW : IsQCAnalytic W b) {k : ℝ} (hk1 : k < 1) (hk : ∀ z, ‖b.μ z‖ ≤ k) (v : ℂ → ℝ) :
    ∫⁻ z, ENNReal.ofReal ((‖fderiv ℝ v (W z)‖ * ‖fderiv ℝ W z‖) ^ 2) ≤ ENNReal.ofReal ((1 + k) / (1 - k)) * Covering.energy v := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk 0)
  set S : Set ℂ := {z | DifferentiableAt ℝ W z} with hS
  have hSm : MeasurableSet S := measurableSet_of_differentiableAt ℝ W
  have hSae : ∀ᵐ z, z ∈ S := IsQCAnalytic.ae_differentiableAt hW
  have hcv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hSm (fun z hz => (show DifferentiableAt ℝ W z from hz).hasFDerivAt.hasFDerivWithinAt) hW.1.1.injective.injOn (fun w => ENNReal.ofReal (‖fderiv ℝ v w‖ ^ 2))
  have hr : volume.restrict S = volume := Measure.restrict_eq_self_of_ae_mem hSae
  rw [hr] at hcv
  calc _ ≤ ∫⁻ z, ENNReal.ofReal ((1 + k) / (1 - k)) * (ENNReal.ofReal |(fderiv ℝ W z).det| * ENNReal.ofReal (‖fderiv ℝ v (W z)‖ ^ 2)) := by
        refine lintegral_mono_ae ?_
        filter_upwards [hW.1.2, hW.2.2] with z h1 h2
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith)), abs_of_pos h1]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow, ← mul_assoc, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_fderiv_sq_le hk1 (hk z) h2) (by positivity)
    _ = ENNReal.ofReal ((1 + k) / (1 - k)) * ∫⁻ w in W '' S, ENNReal.ofReal (‖fderiv ℝ v w‖ ^ 2) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcv]
    _ ≤ _ := by gcongr; exact setLIntegral_le_lintegral _ _

/-- The differential of a quasiconformal map is square integrable on discs. -/
theorem lintegral_fderiv_sq_lt_top {W : ℂ → ℂ} {b : BeltramiCoeff} (hW : IsQCAnalytic W b) {k : ℝ} (hk1 : k < 1) (hk : ∀ z, ‖b.μ z‖ ≤ k) (R : ℝ) : ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖fderiv ℝ W z‖ ^ 2) < ⊤ := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk 0)
  -- the Jacobian of `W` has the area of the image as integral
  set S : Set ℂ := {z | DifferentiableAt ℝ W z} with hS
  have hSm : MeasurableSet S := measurableSet_of_differentiableAt ℝ W
  have hSae : ∀ᵐ z, z ∈ S := IsQCAnalytic.ae_differentiableAt hW
  have hcv := lintegral_abs_det_fderiv_eq_addHaar_image volume (hSm.inter measurableSet_ball) (fun z hz => (show DifferentiableAt ℝ W z from hz.1).hasFDerivAt.hasFDerivWithinAt) (hW.1.1.injective.injOn (s := S ∩ ball 0 R))
  have hr : volume.restrict (S ∩ ball (0 : ℂ) R) = volume.restrict (ball 0 R) := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [hSae] with z hz
    exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
  rw [hr] at hcv
  calc _ ≤ ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal ((1 + k) / (1 - k)) * ENNReal.ofReal |(fderiv ℝ W z).det| := by
        refine lintegral_mono_ae (ae_restrict_of_ae ?_)
        filter_upwards [hW.1.2, hW.2.2] with z h1 h2
        rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith)), abs_of_pos h1]
        exact ENNReal.ofReal_le_ofReal (norm_fderiv_sq_le hk1 (hk z) h2)
    _ = ENNReal.ofReal ((1 + k) / (1 - k)) * volume (W '' (S ∩ ball 0 R)) := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hcv]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono (image_mono (inter_subset_right.trans ball_subset_closedBall))).trans_lt ?_)
        exact ((isCompact_closedBall (0 : ℂ) R).image hW.1.1.continuous).measure_lt_top

/-- The estimate at one point. -/
theorem mul_le_of_near {P Q p D d η M : ℝ} (hP : 0 ≤ P) (hD : 0 ≤ D) (hd : 0 ≤ d) (h1 : P ≤ p + η) (h2 : Q ≤ D + d) (h3 : P ≤ M) : P * Q ≤ p * D + (η * D + M * d) := by
  nlinarith [mul_le_mul_of_nonneg_left h2 hP, mul_le_mul_of_nonneg_right h1 hD, mul_le_mul_of_nonneg_right h3 hd]

/-- The estimate in `L²`, on a disc. -/
theorem eLpNorm_fderiv_comp_le {W w : ℂ → ℂ} {v : ℂ → ℝ} {R η M : ℝ} (hW : Continuous W) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w) (hη : 0 ≤ η) (hM0 : 0 ≤ M) (hM : ∀ z, ‖fderiv ℝ v z‖ ≤ M)
    (hn : ∀ z ∈ ball (0 : ℂ) R, ‖fderiv ℝ v (w z) - fderiv ℝ v (W z)‖ ≤ η) :
    eLpNorm (fderiv ℝ (v ∘ w)) 2 (volume.restrict (ball 0 R)) ≤ eLpNorm (fun z => ‖fderiv ℝ v (W z)‖ * ‖fderiv ℝ W z‖) 2 (volume.restrict (ball 0 R)) +
      (ENNReal.ofReal η * eLpNorm (fun z => ‖fderiv ℝ W z‖) 2 (volume.restrict (ball 0 R)) + ENNReal.ofReal M * eLpNorm (fun z => ‖fderiv ℝ w z - fderiv ℝ W z‖) 2 (volume.restrict (ball 0 R))) := by
  have mD : Measurable fun z => ‖fderiv ℝ W z‖ := (measurable_fderiv ℝ W).norm
  have mA : Measurable fun z => ‖fderiv ℝ v (W z)‖ * ‖fderiv ℝ W z‖ := ((hv.continuous_fderiv one_ne_zero).comp hW).norm.measurable.mul mD
  have md : Measurable fun z => ‖fderiv ℝ w z - fderiv ℝ W z‖ := ((measurable_fderiv ℝ w).sub (measurable_fderiv ℝ W)).norm
  have m1 : Measurable fun z => η * ‖fderiv ℝ W z‖ := mD.const_mul η
  have m2 : Measurable fun z => M * ‖fderiv ℝ w z - fderiv ℝ W z‖ := md.const_mul M
  have mv : AEStronglyMeasurable (fderiv ℝ (v ∘ w)) (volume.restrict (ball (0 : ℂ) R)) := ((hv.comp hw).continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hpt : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) R)), ‖fderiv ℝ (v ∘ w) z‖ ≤ ‖‖fderiv ℝ v (W z)‖ * ‖fderiv ℝ W z‖ + (η * ‖fderiv ℝ W z‖ + M * ‖fderiv ℝ w z - fderiv ℝ W z‖)‖ := by
    refine (ae_restrict_iff' measurableSet_ball).mpr (Eventually.of_forall fun z hz => ?_)
    rw [fderiv_comp z (hv.differentiable one_ne_zero _) (hw.differentiable one_ne_zero z)]
    have i1 : ‖fderiv ℝ v (w z)‖ ≤ ‖fderiv ℝ v (W z)‖ + η := by linarith [norm_le_norm_add_norm_sub' (fderiv ℝ v (w z)) (fderiv ℝ v (W z)), hn z hz]
    have i2 : ‖fderiv ℝ w z‖ ≤ ‖fderiv ℝ W z‖ + ‖fderiv ℝ w z - fderiv ℝ W z‖ := norm_le_norm_add_norm_sub' _ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_near (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) i1 i2 (hM _)).trans (le_abs_self _))
  set μ : Measure ℂ := volume.restrict (ball (0 : ℂ) R)
  have a1 : ∀ f g : ℂ → ℝ, eLpNorm (fun z => f z + g z) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := fun f g => eLpNorm_add_le (f := f) (g := g) one_le_two
  refine (eLpNorm_mono_ae mv hpt).trans ((a1 _ _).trans (add_le_add le_rfl ((a1 _ _).trans (le_of_eq ?_))))
  have e : ∀ (r : ℝ) (f : ℂ → ℝ), 0 ≤ r → eLpNorm (fun z => r * f z) 2 μ = ENNReal.ofReal r * eLpNorm f 2 μ := fun r f hr => by
    have := eLpNorm_const_smul r f 2 μ
    rw [← ofReal_norm, Real.norm_of_nonneg hr] at this
    exact this
  rw [e _ _ hη, e _ _ hM0]

/-- **Smooth maps near a quasiconformal map, with control of the energy.** -/
theorem exists_approx {W : ℂ → ℂ} {b : BeltramiCoeff} (hW : IsQCAnalytic W b) {k : ℝ} (hk1 : k < 1) (hk : ∀ z, ‖b.μ z‖ ≤ k) {v : ℂ → ℝ} (hv : ContDiff ℝ 1 v) (hvc : HasCompactSupport v) (R : ℝ) {ε : ℝ} (hε : 0 < ε) {E : ℝ≥0∞} (hE : Covering.energy v < E) :
    ∃ w : ℂ → ℂ, ContDiff ℝ 1 w ∧ (∀ z ∈ ball (0 : ℂ) R, dist (w z) (W z) ≤ ε) ∧ eLpNorm (fderiv ℝ (v ∘ w)) 2 (volume.restrict (ball 0 R)) ^ 2 < ENNReal.ofReal ((1 + k) / (1 - k)) * E := by
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk 0)
  have hWc : Continuous W := hW.1.1.continuous
  -- the mollifications
  set φ : ℕ → ContDiffBump (0 : ℂ) := fun n => ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    have : (0 : ℝ) < n + 1 := by positivity
    exact one_div_lt_one_div_of_lt this (by linarith)⟩ with hφ
  have hφr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Wn : ℕ → ℂ → ℂ := fun n => convolution ((φ n).normed volume) W (ContinuousLinearMap.lsmul ℝ ℝ) volume with hWn
  have hWnC : ∀ n, ContDiff ℝ 1 (Wn n) := fun n => (φ n).hasCompactSupport_normed.contDiff_convolution_left _ (φ n).contDiff_normed hWc.locallyIntegrable
  have hunif : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ ball (0 : ℂ) R, dist (Wn n z) (W z) ≤ ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp ((isCompact_closedBall (0 : ℂ) (R + 1)).uniformContinuousOn_of_continuous hWc.continuousOn) ε hε
    filter_upwards [hφr.eventually (gt_mem_nhds (lt_min hδ one_pos))] with n hn z hz
    refine (φ n).dist_normed_convolution_le hWc.aestronglyMeasurable fun x hx => ?_
    rw [mem_ball] at hx
    rw [mem_ball_zero_iff] at hz
    have h3 := hx.trans hn
    refine (hδ' x ?_ z ?_ (h3.trans_le (min_le_left _ _))).le
    · rw [mem_closedBall_zero_iff]
      have h4 := h3.trans_le (min_le_right _ _)
      rw [dist_eq_norm] at h4
      linarith [norm_le_norm_add_norm_sub' x z]
    · rw [mem_closedBall_zero_iff]; linarith
  -- the energies converge
  have hdvc : Continuous (fderiv ℝ v) := hv.continuous_fderiv one_ne_zero
  have hdvu : UniformContinuous (fderiv ℝ v) := (hvc.fderiv ℝ).uniformContinuous_of_continuous hdvc
  obtain ⟨M, hM⟩ := (hvc.fderiv ℝ).exists_bound_of_continuous hdvc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set μ : Measure ℂ := volume.restrict (ball 0 R) with hμ
  set A : ℂ → ℝ := fun z => ‖fderiv ℝ v (W z)‖ * ‖fderiv ℝ W z‖ with hA
  set D : ℂ → ℝ := fun z => ‖fderiv ℝ W z‖ with hD
  set d : ℕ → ℂ → ℝ := fun n z => ‖fderiv ℝ (Wn n) z - fderiv ℝ W z‖ with hd
  have mD : Measurable D := (measurable_fderiv ℝ W).norm
  have mA : Measurable A := (hdvc.comp hWc).norm.measurable.mul mD
  have md : ∀ n, Measurable (d n) := fun n => ((measurable_fderiv ℝ (Wn n)).sub (measurable_fderiv ℝ W)).norm
  have hdt : Tendsto (fun n => eLpNorm (d n) 2 μ) atTop (𝓝 0) := by
    have h3 := mollified_fderiv_ball_energy_tendsto_zero hW R φ hφr
    have h4 : ∀ n, eLpNorm (d n) 2 μ = (∫⁻ z in ball (0 : ℂ) R, (‖fderiv ℝ (Wn n) z - fderiv ℝ W z‖₊ : ℝ≥0∞) ^ 2) ^ (1 / 2 : ℝ) := fun n => by
      have h5 := eLpNorm_two_sq (md n).aestronglyMeasurable (μ := μ)
      have h6 : ∫⁻ z, ENNReal.ofReal (‖d n z‖ ^ 2) ∂μ = ∫⁻ z in ball (0 : ℂ) R, (‖fderiv ℝ (Wn n) z - fderiv ℝ W z‖₊ : ℝ≥0∞) ^ 2 := lintegral_congr fun z => by
        rw [hd, norm_norm, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]; rfl
      rw [← h6, ← h5, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simp only [h4]
    have := h3.ennrpow_const (1 / 2 : ℝ)
    rwa [ENNReal.zero_rpow_of_pos (by norm_num)] at this
  have hDf : eLpNorm D 2 μ ≠ ⊤ := by
    have h3 := eLpNorm_two_sq mD.aestronglyMeasurable (μ := μ)
    intro h
    rw [h] at h3
    have h4 := lintegral_fderiv_sq_lt_top hW hk1 hk R
    have h5 : ∫⁻ z in ball (0 : ℂ) R, ENNReal.ofReal (‖D z‖ ^ 2) < ⊤ := by simpa only [hD, norm_norm] using h4
    rw [← h3] at h5
    simp at h5
  have hAE : eLpNorm A 2 μ ^ 2 < ENNReal.ofReal ((1 + k) / (1 - k)) * E := by
    rw [eLpNorm_two_sq mA.aestronglyMeasurable]
    have hKp : 0 < (1 + k) / (1 - k) := div_pos (by linarith) (by linarith)
    calc _ ≤ ∫⁻ z, ENNReal.ofReal ((‖fderiv ℝ v (W z)‖ * ‖fderiv ℝ W z‖) ^ 2) := by
          refine (setLIntegral_le_lintegral _ _).trans_eq (lintegral_congr fun z => ?_)
          rw [hA, Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := energy_comp_le hW hk1 hk v
      _ < _ := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hKp).ne' ENNReal.ofReal_ne_top hE
  have hAf : eLpNorm A 2 μ ≠ ⊤ := fun h => by rw [h] at hAE; simp at hAE
  obtain ⟨x₀, hx₀, hx⟩ : ∃ x₀ : ℝ≥0∞, 0 < x₀ ∧ ∀ x < x₀, (eLpNorm A 2 μ + x) ^ 2 < ENNReal.ofReal ((1 + k) / (1 - k)) * E := by
    have h3 : Tendsto (fun x : ℝ≥0∞ => (eLpNorm A 2 μ + x) ^ 2) (𝓝 0) (𝓝 ((eLpNorm A 2 μ + 0) ^ 2)) := by
      have : Continuous fun x : ℝ≥0∞ => (eLpNorm A 2 μ + x) ^ 2 := (ENNReal.continuous_pow 2).comp (continuous_const.add continuous_id)
      exact this.tendsto 0
    rw [add_zero] at h3
    obtain ⟨x₀, h4, h5⟩ := ENNReal.nhds_zero_basis.eventually_iff.mp (h3.eventually (gt_mem_nhds hAE))
    exact ⟨x₀, h4, fun x hx => h5 hx⟩
  have hx2 : 0 < x₀ / 2 := ENNReal.half_pos hx₀.ne'
  obtain ⟨η, hη, hηx⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * eLpNorm D 2 μ < x₀ / 2 := by
    have h3 : Tendsto (fun η : ℝ => ENNReal.ofReal η * eLpNorm D 2 μ) (𝓝[>] 0) (𝓝 (ENNReal.ofReal 0 * eLpNorm D 2 μ)) :=
      (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal tendsto_id) (Or.inr hDf)).mono_left nhdsWithin_le_nhds
    rw [ENNReal.ofReal_zero, zero_mul] at h3
    obtain ⟨η, h4, h5⟩ := ((h3.eventually (gt_mem_nhds hx2)).and self_mem_nhdsWithin).exists
    exact ⟨η, h5, h4⟩
  have hMd : ∀ᶠ n in atTop, ENNReal.ofReal M * eLpNorm (d n) 2 μ < x₀ / 2 := by
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal M) hdt (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h3
    exact h3.eventually (gt_mem_nhds hx2)
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp hdvu η hη
  obtain ⟨n, hn1, hn2⟩ := (hMd.and (hunif (min ε (δ / 2)) (by positivity))).exists
  refine ⟨Wn n, hWnC n, fun z hz => (hn2 z hz).trans (min_le_left _ _), ?_⟩
  have h7 := eLpNorm_fderiv_comp_le (R := R) hWc hv (hWnC n) hη.le hM0 hM (fun z hz => by
    have h3 : dist (Wn n z) (W z) < δ := ((hn2 z hz).trans (min_le_right _ _)).trans_lt (by linarith)
    have := (hδ' h3).le
    rwa [dist_eq_norm] at this)
  exact (pow_le_pow_left₀ zero_le h7 2).trans_lt (hx _ (ENNReal.add_lt_add hηx hn1 |>.trans_eq (ENNReal.add_halves x₀)))

/-- A smooth function on a disc that is `0` off a compact set, continued by `0`. -/
theorem exists_patch {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) {T : Set ℂ} (hT : IsCompact T) {R : ℝ} (hR : T ⊆ ball 0 R) (h0 : ∀ z ∈ ball (0 : ℂ) R, z ∉ T → f z = 0) :
    ∃ v' : ℂ → ℝ, ContDiff ℝ 1 v' ∧ (∀ z ∈ ball (0 : ℂ) R, v' z = f z) ∧ (∀ z ∉ T, v' z = 0) ∧ Covering.energy v' = eLpNorm (fderiv ℝ f) 2 (volume.restrict (ball 0 R)) ^ 2 := by
  classical
  set v' : ℂ → ℝ := fun z => if z ∈ ball (0 : ℂ) R then f z else 0 with hv'
  have hi : ∀ z ∈ ball (0 : ℂ) R, v' z = f z := fun z hz => ite_eq_left hz
  have hv'T : ∀ z ∉ T, v' z = 0 := fun z hz => by
    by_cases h : z ∈ ball (0 : ℂ) R
    · rw [hi z h, h0 z h hz]
    · exact ite_eq_right h
  have hin : ∀ z ∈ ball (0 : ℂ) R, v' =ᶠ[𝓝 z] f := fun z hz => by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy using hi y hy
  have hoff : ∀ z ∉ T, v' =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hT.isClosed.isOpen_compl.mem_nhds hz] with y hy using hv'T y hy
  refine ⟨v', ?_, hi, hv'T, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ T
    · exact hf.contDiffAt.congr_of_eventuallyEq (hin z (hR h))
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff z h)
  · rw [eLpNorm_two_sq (hf.continuous_fderiv one_ne_zero).aestronglyMeasurable, Covering.energy, ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z => ?_
    by_cases h : z ∈ ball (0 : ℂ) R
    · rw [indicator_of_mem h, (hin z h).fderiv_eq]
    · rw [indicator_of_notMem h, (hoff z fun h' => h (hR h')).fderiv_eq]; simp

/-- There is a smooth cut-off function, `1` near `K` and with compact support in `O`, of energy less than `E`. -/
def CapLt (K O : Set ℂ) (E : ℝ≥0∞) : Prop :=
  ∃ v : ℂ → ℝ, ContDiff ℝ 1 v ∧ HasCompactSupport v ∧ (∀ z, 0 ≤ v z ∧ v z ≤ 1) ∧ (∀ᶠ z in 𝓝ˢ K, v z = 1) ∧ tsupport v ⊆ O ∧ Covering.energy v < E

theorem CapLt.mono {K K' O O' : Set ℂ} {E E' : ℝ≥0∞} (h : CapLt K O E) (hK : K' ⊆ K) (hO : O ⊆ O') (hE : E ≤ E') : CapLt K' O' E' := by
  obtain ⟨v, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨v, h1, h2, h3, h4.filter_mono (nhdsSet_mono hK), h5.trans hO, h6.trans_le hE⟩

/-- **Pulling back a cut-off function by a quasiconformal map.** The energy grows at most by the factor `(1 + k) / (1 - k)`. -/
theorem CapLt.pull {W : ℂ → ℂ} {b : BeltramiCoeff} (hW : IsQCAnalytic W b) {k : ℝ} (hk1 : k < 1) (hk : ∀ z, ‖b.μ z‖ ≤ k) {K O : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) {E : ℝ≥0∞} (h : CapLt (W '' K) (W '' O) E) :
    CapLt K O (ENNReal.ofReal ((1 + k) / (1 - k)) * E) := by
  obtain ⟨v, hv, hvc, hv01, hvK, hvO, hE⟩ := h
  have hk0 : 0 ≤ k := (norm_nonneg _).trans (hk 0)
  have hWc : Continuous W := hW.1.1.continuous
  have hWi : Function.Injective W := hW.1.1.injective
  have hWO : IsOpen (W '' O) := hW.1.1.isOpenMap O hO
  -- room around the support and around the image of `K`
  obtain ⟨ε₁, hε₁, h1⟩ := hvc.isCompact.exists_cthickening_subset_open hWO hvO
  obtain ⟨N, hN, hKN, hN1⟩ := eventually_nhdsSet_iff_exists.mp hvK
  obtain ⟨ε₂, hε₂, h2⟩ := (hK.image hWc).exists_thickening_subset_open hN hKN
  set T := W ⁻¹' cthickening ε₁ (tsupport v) with hT
  have hTc : IsCompact T := (hW.1.1.homeomorph W).isCompact_preimage.mpr hvc.isCompact.cthickening
  have hTO : T ⊆ O := fun z hz => by
    obtain ⟨y, hy, e⟩ := h1 hz
    rwa [← hWi e]
  obtain ⟨R, hR⟩ := hTc.isBounded.subset_ball 0
  obtain ⟨w, hwC, hwd, hwE⟩ := exists_approx hW hk1 hk hv hvc R (show 0 < min ε₁ (ε₂ / 2) by positivity) hE
  have hd1 : ∀ z ∈ ball (0 : ℂ) R, dist (w z) (W z) ≤ ε₁ := fun z hz => (hwd z hz).trans (min_le_left _ _)
  have hd2 : ∀ z ∈ ball (0 : ℂ) R, dist (w z) (W z) ≤ ε₂ / 2 := fun z hz => (hwd z hz).trans (min_le_right _ _)
  obtain ⟨v', hv'C, hi, hv'T, hen⟩ := exists_patch (hv.comp hwC) hTc hR fun z hz hzT => by
    by_contra h0
    exact hzT (mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport v h0) (by rw [dist_comm]; exact hd1 z hz))
  have hsupp : tsupport v' ⊆ T := closure_minimal (fun z hz => by_contra fun h => hz (hv'T z h)) hTc.isClosed
  refine ⟨v', hv'C, hTc.of_isClosed_subset (isClosed_tsupport _) hsupp, fun z => ?_, ?_, hsupp.trans hTO, by rw [hen]; exact hwE⟩
  · by_cases h : z ∈ ball (0 : ℂ) R
    · rw [hi z h]; exact hv01 _
    · rw [hv'T z fun h' => h (hR h')]; exact ⟨le_rfl, zero_le_one⟩
  · -- near `K`
    have hKR : K ⊆ ball 0 R := fun z hz => by
      have h3 : v (W z) ≠ 0 := by rw [hN1 _ (hKN (mem_image_of_mem W hz))]; exact one_ne_zero
      have h4 : W z ∈ cthickening ε₁ (tsupport v) := self_subset_cthickening _ (subset_tsupport v h3)
      exact hR h4
    have h6 : W '' K ⊆ thickening (ε₂ / 2) (W '' K) := self_subset_thickening (half_pos hε₂) _
    have h7 : IsOpen (W ⁻¹' thickening (ε₂ / 2) (W '' K)) := isOpen_thickening.preimage hWc
    have h8 : K ⊆ W ⁻¹' thickening (ε₂ / 2) (W '' K) := image_subset_iff.mp h6
    refine eventually_nhdsSet_iff_exists.mpr ⟨ball 0 R ∩ W ⁻¹' thickening (ε₂ / 2) (W '' K), isOpen_ball.inter h7, subset_inter hKR h8, fun z hz => ?_⟩
    rw [hi z hz.1]
    refine hN1 _ (h2 ?_)
    have h5 : W z ∈ thickening (ε₂ / 2) (W '' K) := hz.2
    obtain ⟨y, hy, hzy⟩ := mem_thickening_iff.mp h5
    exact mem_thickening_iff.mpr ⟨y, hy, (dist_triangle _ (W z) _).trans_lt (by linarith [hd2 z hz.1])⟩

/-- **Pulling back a cut-off function by a conformal map.** -/
theorem CapLt.pull_conformal {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfi : InjOn f U) {K O : Set ℂ} (hKU : K ⊆ U) (hO : O ⊆ U) {E : ℝ≥0∞} (h : CapLt (f '' K) (f '' O) E) : CapLt K O E := by
  obtain ⟨v, hv, hvc, hv01, hvK, hvO, hE⟩ := h
  set g := Function.invFunOn f U with hg
  have hgf : ∀ z ∈ U, g (f z) = z := fun z hz => hfi.leftInvOn_invFunOn hz
  have hgc : ContinuousOn g (f '' U) := (hf.invFunOn hU hfi).continuousOn
  have hsub : tsupport v ⊆ f '' U := hvO.trans (image_mono hO)
  -- the preimage of the support
  have hpre : U ∩ f ⁻¹' tsupport v = g '' tsupport v := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨f z, h2, hgf z h1⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hsub hw
      rw [hgf y hy]
      exact ⟨hy, hw⟩
  have hK : IsCompact (U ∩ f ⁻¹' tsupport v) := hpre ▸ hvc.isCompact.image_of_continuousOn (hgc.mono hsub)
  have hsO : U ∩ f ⁻¹' tsupport v ⊆ O := by
    rw [hpre]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hvO hw
    rwa [hgf y (hO hy)]
  have h0 : ∀ z ∉ U ∩ f ⁻¹' tsupport v, Covering.pull U f v z = 0 := fun z hz => by
    by_cases h : z ∈ U
    · rw [Covering.pull_of_mem h]
      by_contra h'
      exact hz ⟨h, subset_tsupport v h'⟩
    · exact indicator_of_notMem h _
  have hts : tsupport (Covering.pull U f v) ⊆ U ∩ f ⁻¹' tsupport v := closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) hK.isClosed
  refine ⟨Covering.pull U f v, Covering.contDiff_pull hU hf hv hK, hK.of_isClosed_subset (isClosed_tsupport _) hts, fun z => ?_, ?_, hts.trans hsO, ?_⟩
  · by_cases h : z ∈ U
    · rw [Covering.pull_of_mem h]; exact hv01 _
    · rw [Covering.pull, indicator_of_notMem h]; exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨N, hN, hKN, hN1⟩ := eventually_nhdsSet_iff_exists.mp hvK
    refine eventually_nhdsSet_iff_exists.mpr ⟨U ∩ f ⁻¹' N, hf.continuousOn.isOpen_inter_preimage hU hN, subset_inter hKU (image_subset_iff.mp hKN), fun z hz => ?_⟩
    rw [Covering.pull_of_mem hz.1]
    exact hN1 _ hz.2
  · refine (Covering.energy_pull_le (d := 1) hU hf hv hK fun y => ?_).trans_lt (by simpa using hE)
    exact Set.encard_le_one_iff.mpr fun a b ha hb => hfi ha.1 hb.1 (ha.2.trans hb.2.symm)

end MLC.Qc
