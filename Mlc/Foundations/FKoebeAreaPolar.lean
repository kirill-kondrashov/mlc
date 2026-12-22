import Mlc.Foundations.FKoebeAreaInfinity
/-!
# The area of the omitted set of an exterior map near infinity

* **Theorem `volume_starRegion_le`**: the star-shaped region
  `|w| ≤ R + a(w)/R + D/R²`, `a(w) = Re(b w̄²)/|w|²`, has area at most
  `π (R + D/R²)² + π |b|²/R²`. In polar coordinates its boundary is `τ(θ) = R + D/R² + α(θ)/R`
  with `α(θ) = Re(b e^{-2iθ})`, the area is `∫ τ²/2 dθ`, and `∫ α = 0`.
* **Theorem `volume_compl_image_le`**: for `g(ζ) = ζ + φ(1/ζ)`, `φ(0) = 0`, there are `R₀`, `D`
  with `area(ℂ ∖ g({|ζ| > R})) ≤ π (R + D/R²)² + π |φ'(0)|²/R²` for `R ≥ R₀`
  (from the covering theorem `mem_image_of_lt`).
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology MeasureTheory Real

lemma integral_cos_two_mul_neg_pi_pi : ∫ θ in (-π)..π, Real.cos (2 * θ) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) two_ne_zero, integral_cos]
  simp

lemma integral_sin_two_mul_neg_pi_pi : ∫ θ in (-π)..π, Real.sin (2 * θ) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left (fun x => Real.sin x) two_ne_zero, integral_sin]
  simp

/-- The angular term in polar coordinates: `a(ρ e^{iθ}) = Re(b) cos 2θ + Im(b) sin 2θ`. -/
lemma angTerm_circleMap (b : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (θ : ℝ) :
    angTerm b (circleMap 0 ρ θ) = b.re * Real.cos (2 * θ) + b.im * Real.sin (2 * θ) := by
  unfold angTerm
  rw [norm_circleMap_zero, abs_of_pos hρ, circleMap_zero, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  have hρ2 : ρ ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hρ2, Real.cos_two_mul, Real.sin_two_mul]
  simp only [sq, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination (-(b.re * ρ ^ 2)) * this

/-- The star-shaped region `|w| ≤ R + a(w)/R + D/R²`. -/
def starRegion (b : ℂ) (R D : ℝ) : Set ℂ := {w | ‖w‖ ≤ R + angTerm b w / R + D / R ^ 2}

lemma measurable_angTerm (b : ℂ) : Measurable (angTerm b) := by
  unfold angTerm
  exact (Complex.continuous_re.comp (continuous_const.mul
    (Complex.continuous_conj.pow 2))).measurable.div (continuous_norm.pow 2).measurable

lemma measurableSet_starRegion (b : ℂ) (R D : ℝ) : MeasurableSet (starRegion b R D) :=
  measurableSet_le measurable_norm
    ((measurable_const.add ((measurable_angTerm b).div_const R)).add measurable_const)

lemma abs_alpha_le (b : ℂ) (θ : ℝ) :
    |b.re * Real.cos (2 * θ) + b.im * Real.sin (2 * θ)| ≤ ‖b‖ := by
  have hsq : (b.re * Real.cos (2 * θ) + b.im * Real.sin (2 * θ)) ^ 2 ≤ ‖b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have := Real.sin_sq_add_cos_sq (2 * θ)
    nlinarith [sq_nonneg (b.re * Real.sin (2 * θ) - b.im * Real.cos (2 * θ))]
  exact abs_le_of_sq_le_sq' hsq (norm_nonneg b) |> fun h => abs_le.2 h

/-- **The area of the star-shaped region.** -/
theorem volume_starRegion_le (b : ℂ) {R D : ℝ} (hR : 0 < R) (hRB : ‖b‖ ≤ R ^ 2) (hD : 0 ≤ D) :
    volume (starRegion b R D) ≤
      ENNReal.ofReal (π * (R + D / R ^ 2) ^ 2 + π * ‖b‖ ^ 2 / R ^ 2) := by
  set α : ℝ → ℝ := fun θ => b.re * Real.cos (2 * θ) + b.im * Real.sin (2 * θ) with hα
  set K : ℝ := R + D / R ^ 2 with hK
  set τ : ℝ → ℝ := fun θ => K + α θ / R with hτ
  have hK0 : R ≤ K := by
    have : 0 ≤ D / R ^ 2 := by positivity
    linarith
  have hτ0 : ∀ θ, 0 ≤ τ θ := by
    intro θ
    have h1 := abs_alpha_le b θ
    have h2 : -R ≤ α θ / R := by
      rw [le_div_iff₀ hR]
      have := neg_abs_le (α θ)
      nlinarith
    simp only [τ]
    linarith
  have hτc : Continuous τ := by
    simp only [τ, α]
    fun_prop
  set Q : Set (ℝ × ℝ) := {p | p.1 ≤ τ p.2} with hQ
  have hQm : MeasurableSet Q := measurableSet_le measurable_fst (hτc.measurable.comp measurable_snd)
  have hS := measurableSet_starRegion b R D
  -- polar coordinates
  have h1 : volume (starRegion b R D) =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * Q.indicator 1 p := by
    rw [← lintegral_indicator_one hS, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
    refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    rw [smul_eq_mul, polarCoord_symm_eq_circleMap]
    congr 1
    have hmem : circleMap 0 p.1 p.2 ∈ starRegion b R D ↔ p ∈ Q := by
      simp only [starRegion, mem_ofPred_eq, hQ, τ, α]
      rw [norm_circleMap_zero, abs_of_pos hp.1, angTerm_circleMap b hp.1, hK]
      constructor <;> intro h <;> linarith
    by_cases h : p ∈ Q
    · rw [indicator_of_mem h, indicator_of_mem (hmem.2 h)]
      rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hmem.1 h'))]
  have hFm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 * Q.indicator 1 p :=
    measurable_fst.ennreal_ofReal.mul (measurable_one.indicator hQm)
  have h2 : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * Q.indicator 1 p =
      ∫⁻ θ in Ioo (-π) π, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * Q.indicator 1 (ρ, θ) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm _ hFm.aemeasurable]
  -- the radial integral
  have hinner : ∀ θ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * Q.indicator 1 (ρ, θ) =
      ENNReal.ofReal (τ θ ^ 2 / 2) := by
    intro θ
    have : ∀ ρ, ENNReal.ofReal ρ * Q.indicator 1 (ρ, θ) =
        (Iic (τ θ)).indicator (fun ρ => ENNReal.ofReal ρ) ρ := by
      intro ρ
      by_cases h : ρ ≤ τ θ
      · rw [indicator_of_mem (show (ρ, θ) ∈ Q from h), indicator_of_mem (show ρ ∈ Iic (τ θ) from h)]
        simp
      · rw [indicator_of_notMem (show (ρ, θ) ∉ Q from h),
          indicator_of_notMem (show ρ ∉ Iic (τ θ) from h)]
        simp
    simp_rw [this]
    rw [setLIntegral_indicator measurableSet_Iic, inter_comm, Ioi_inter_Iic,
      ← ofReal_integral_eq_lintegral_ofReal (f := fun x : ℝ => x)
        (continuous_id.integrableOn_Ioc (a := (0 : ℝ)) (b := τ θ))
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => hx.1.le)),
      ← intervalIntegral.integral_of_le (hτ0 θ), integral_id]
    congr 1
    ring
  -- the angular integral
  set u : ℝ → ℝ := fun θ => (K ^ 2 + ‖b‖ ^ 2 / R ^ 2) / 2 + K / R * α θ with hu
  have hτu : ∀ θ, τ θ ^ 2 / 2 ≤ u θ := by
    intro θ
    have h1 := abs_alpha_le b θ
    have hα2 : α θ ^ 2 ≤ ‖b‖ ^ 2 := by
      have := sq_abs (α θ)
      nlinarith [abs_nonneg (α θ)]
    simp only [τ, u]
    have : (α θ / R) ^ 2 ≤ ‖b‖ ^ 2 / R ^ 2 := by
      rw [div_pow]
      gcongr
    have e : (K + α θ / R) ^ 2 / 2 = K ^ 2 / 2 + K / R * α θ + (α θ / R) ^ 2 / 2 := by ring
    rw [e]
    linarith
  have huc : Continuous u := by
    simp only [u, α]
    fun_prop
  have hint : ∫ θ in (-π)..π, u θ = π * K ^ 2 + π * ‖b‖ ^ 2 / R ^ 2 := by
    simp only [u, α]
    rw [intervalIntegral.integral_add intervalIntegrable_const
      ((Continuous.intervalIntegrable (by fun_prop) _ _)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add ((Continuous.intervalIntegrable (by fun_prop) _ _))
        ((Continuous.intervalIntegrable (by fun_prop) _ _)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_two_mul_neg_pi_pi, integral_sin_two_mul_neg_pi_pi]
    simp only [smul_eq_mul, mul_zero, add_zero]
    ring
  have hu0 : ∀ θ, 0 ≤ u θ := fun θ => (by positivity : 0 ≤ τ θ ^ 2 / 2).trans (hτu θ)
  calc volume (starRegion b R D)
      = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (τ θ ^ 2 / 2) := by
        rw [h1, h2]
        exact lintegral_congr fun θ => hinner θ
    _ ≤ ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (u θ) :=
        lintegral_mono fun θ => ENNReal.ofReal_le_ofReal (hτu θ)
    _ = ENNReal.ofReal (∫ θ in Ioo (-π) π, u θ) := by
        rw [ofReal_integral_eq_lintegral_ofReal (huc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
          (Eventually.of_forall hu0)]
    _ = ENNReal.ofReal (π * (R + D / R ^ 2) ^ 2 + π * ‖b‖ ^ 2 / R ^ 2) := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
          (by linarith [pi_pos]), hint]

/-- **The omitted set of an exterior map has area `≤ πR² + o(1)`.** -/
theorem volume_compl_image_le {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφ0 : φ 0 = 0) :
    ∃ R₀ ≥ 1, ∃ D ≥ 0, ∀ R ≥ R₀, volume (extMap φ '' {ζ | R < ‖ζ‖})ᶜ ≤
      ENNReal.ofReal (π * (R + D / R ^ 2) ^ 2 + π * ‖deriv φ 0‖ ^ 2 / R ^ 2) := by
  obtain ⟨R₀, hR₀, D, hD, hcov⟩ := mem_image_of_lt hφ hφ0
  refine ⟨max R₀ (‖deriv φ 0‖ + 1), le_max_of_le_left hR₀, D, hD, fun R hR => ?_⟩
  have hR1 : R₀ ≤ R := le_of_max_le_left hR
  have hRb : ‖deriv φ 0‖ + 1 ≤ R := le_of_max_le_right hR
  have hR0 : 0 < R := by linarith
  have hRB : ‖deriv φ 0‖ ≤ R ^ 2 := by nlinarith [norm_nonneg (deriv φ 0)]
  refine le_trans (measure_mono ?_) (volume_starRegion_le (deriv φ 0) hR0 hRB hD)
  intro w hw
  by_contra h
  exact hw (hcov R hR1 w (lt_of_not_ge h))

end MLC.Foundations.Koebe
