import Mlc.Research.AreaMultiplicity
import Mlc.Research.ContractionModel

/-!
# Schwarz–Pick for the hyperbolic area of the disc (V.6.2.2, V.3.1)

The hyperbolic-area method (Ye, Buff, Petersen; Drach for the Covering Lemma) rests on the
Schwarz–Pick lemma in the form: a holomorphic map between hyperbolic domains does not increase the
hyperbolic metric, `f^* ϱ_V ≤ ϱ_U`. For a covering it is an isometry, for an inclusion of domains
it is the monotonicity of the density. This module proves the form for self-maps of the unit disc
`𝔻`, in the infinitesimal and in the area form, from the Schwarz lemma of Mathlib:

* `schwarz_pick_deriv`: `(1 - |z|²) |f'(z)| ≤ 1 - |f(z)|²` for holomorphic `f : 𝔻 → 𝔻`;
* `hypDensity`, `hypDensity_mul_deriv_le`: the density `2 / (1 - |z|²)` of the hyperbolic metric of
  curvature `-1`, and `ϱ(f z) |f'(z)| ≤ ϱ(z)`;
* `hypArea_image_le`: the hyperbolic area of the image of a measurable set `E`, on which `f` is
  injective, is at most that of `E`;
* `hypDensity_ball_mono`: the density of the disc `B(0, r)` is at least the density of `𝔻`
  (domain monotonicity, the inequality `ρ ≤ τ` of Petersen's proof, for a disc inside a disc).

What is not proved: the hyperbolic metrics of the punctured planes `ℂ ∖ X`, which need the
uniformization theorem, and the covering property that makes `Q_c : ℂ ∖ Z → ℂ ∖ Y` an isometry. The
disc is the only hyperbolic domain with an elementary density in Mathlib.
-/

namespace MLC.Research.WV2

open MeasureTheory Set Metric Complex
open MLC.Research MLC.Research.ContractionModel

noncomputable section

/-! ### The derivative of the disc automorphism -/

/-- **The derivative of `u ↦ (u - a) / (1 - conj a · u)`.** -/
theorem hasDerivAt_mob {a u : ℂ} (hu : 1 - (starRingEnd ℂ) a * u ≠ 0) :
    HasDerivAt (mob a) ((1 - (Complex.normSq a : ℂ)) / (1 - (starRingEnd ℂ) a * u) ^ 2) u := by
  unfold mob
  have h1 : HasDerivAt (fun u : ℂ => u - a) 1 u := (hasDerivAt_id u).sub_const a
  have h2 : HasDerivAt (fun u : ℂ => 1 - (starRingEnd ℂ) a * u) (-(starRingEnd ℂ) a) u := by
    simpa using ((hasDerivAt_id u).const_mul ((starRingEnd ℂ) a)).const_sub 1
  have h3 := h1.div h2 hu
  convert h3 using 1
  rw [Complex.normSq_eq_conj_mul_self]
  ring

/-! ### The Schwarz–Pick lemma, infinitesimal form -/

/-- **Schwarz–Pick (infinitesimal form) for the unit disc.** A holomorphic self-map `f` of the unit
disc satisfies `(1 - |z|²) |f'(z)| ≤ 1 - |f(z)|²`. -/
theorem schwarz_pick_deriv {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {w : ℂ} (hw : ‖w‖ < 1) :
    (1 - ‖w‖ ^ 2) * ‖deriv f w‖ ≤ 1 - ‖f w‖ ^ 2 := by
  have hw' : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw
  have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hf hw')
  have hnw : ‖-w‖ < 1 := by simpa using hw
  have hm1 : MapsTo (mob (-w)) (ball 0 1) (ball 0 1) := fun u hu =>
    mem_ball_zero_iff.mpr (norm_mob_lt_one hnw (mem_ball_zero_iff.mp hu))
  have hm2 : MapsTo (mob (f w)) (ball 0 1) (ball 0 1) := fun u hu =>
    mem_ball_zero_iff.mpr (norm_mob_lt_one hfw (mem_ball_zero_iff.mp hu))
  have hd1 := differentiableOn_mob hnw
  have hd2 := differentiableOn_mob hfw
  have hdf : DifferentiableOn ℂ (f ∘ mob (-w)) (ball 0 1) := hd.comp hd1 hm1
  have hmf : MapsTo (f ∘ mob (-w)) (ball 0 1) (ball 0 1) := hf.comp hm1
  have hg : DifferentiableOn ℂ (mob (f w) ∘ f ∘ mob (-w)) (ball 0 1) := hd2.comp hdf hmf
  have hgm : MapsTo (mob (f w) ∘ f ∘ mob (-w)) (ball 0 1)
      (closedBall ((mob (f w) ∘ f ∘ mob (-w)) 0) 1) := by
    have h0 : (mob (f w) ∘ f ∘ mob (-w)) 0 = 0 := by simp [mob]
    rw [h0]
    exact fun u hu => ball_subset_closedBall ((hm2.comp hmf) hu)
  have hbound := norm_deriv_le_one_of_mapsTo_ball hg hgm one_pos
  -- the chain rule at `0`
  have hm1_0 : mob (-w) 0 = w := by simp [mob]
  have hder1 : HasDerivAt (mob (-w)) ((1 - (Complex.normSq (-w) : ℂ)) / 1) 0 := by
    have := hasDerivAt_mob (a := -w) (u := 0) (by simp)
    simpa using this
  have hfd : HasDerivAt f (deriv f w) (mob (-w) 0) := by
    rw [hm1_0]
    exact (hd.differentiableAt (isOpen_ball.mem_nhds hw')).hasDerivAt
  have hne : 1 - (starRingEnd ℂ) (f w) * f w ≠ 0 := by
    have h := one_sub_conj_mul_ne_zero hfw hfw
    exact h
  have hder2 : HasDerivAt (mob (f w)) ((1 - (Complex.normSq (f w) : ℂ)) /
      (1 - (starRingEnd ℂ) (f w) * f w) ^ 2) (f w) := hasDerivAt_mob hne
  have hcomp1 : HasDerivAt (f ∘ mob (-w)) (deriv f w * ((1 - (Complex.normSq (-w) : ℂ)) / 1)) 0 :=
    HasDerivAt.comp (0 : ℂ) hfd hder1
  have hcomp2 : HasDerivAt (mob (f w) ∘ f ∘ mob (-w))
      (((1 - (Complex.normSq (f w) : ℂ)) / (1 - (starRingEnd ℂ) (f w) * f w) ^ 2) *
        (deriv f w * ((1 - (Complex.normSq (-w) : ℂ)) / 1))) 0 := by
    have hfv : f (mob (-w) 0) = f w := by rw [hm1_0]
    have hder2' : HasDerivAt (mob (f w)) ((1 - (Complex.normSq (f w) : ℂ)) /
        (1 - (starRingEnd ℂ) (f w) * f w) ^ 2) ((f ∘ mob (-w)) 0) := by
      simpa [Function.comp, hfv] using hder2
    exact HasDerivAt.comp (0 : ℂ) hder2' hcomp1
  rw [hcomp2.deriv] at hbound
  have hN : (Complex.normSq (f w) : ℂ) = ((‖f w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_norm_sq]
  have hNw : (Complex.normSq (-w) : ℂ) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.normSq_eq_norm_sq, norm_neg]
  have hconj : (starRingEnd ℂ) (f w) * f w = ((‖f w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [hconj, hN, hNw] at hbound
  have hpos1 : 0 < 1 - ‖f w‖ ^ 2 := by nlinarith [norm_nonneg (f w)]
  have hpos2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have e : (((1 - ((‖f w‖ ^ 2 : ℝ) : ℂ)) / (1 - ((‖f w‖ ^ 2 : ℝ) : ℂ)) ^ 2) *
      (deriv f w * ((1 - ((‖w‖ ^ 2 : ℝ) : ℂ)) / 1))) =
      (((1 - ‖w‖ ^ 2) / (1 - ‖f w‖ ^ 2) : ℝ) : ℂ) * deriv f w := by
    have h1 : (1 - ((‖f w‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖f w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (1 - ((‖w‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2]
    have h3 : ((1 - ‖f w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos1.ne'
    push_cast
    field_simp
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (div_pos hpos2 hpos1)] at hbound
  rw [div_mul_eq_mul_div, div_le_one hpos1] at hbound
  linarith

/-! ### The hyperbolic density of the disc -/

/-- The density of the hyperbolic metric of curvature `-1` of the unit disc. -/
def hypDensity (z : ℂ) : ℝ := 2 / (1 - ‖z‖ ^ 2)

lemma hypDensity_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < hypDensity z := by
  unfold hypDensity
  have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  positivity

/-- **Schwarz–Pick for the hyperbolic metric**: `ϱ(f z) |f'(z)| ≤ ϱ(z)`. -/
theorem hypDensity_mul_deriv_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    hypDensity (f z) * ‖deriv f z‖ ≤ hypDensity z := by
  have h := schwarz_pick_deriv hd hf hz
  have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hz))
  have hp1 : 0 < 1 - ‖f z‖ ^ 2 := by nlinarith [norm_nonneg (f z)]
  have hp2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  unfold hypDensity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hp1 hp2]
  nlinarith [norm_nonneg (deriv f z)]

/-- **The hyperbolic area does not increase under an injective holomorphic self-map of the disc.**
For a measurable `E ⊆ 𝔻` on which `f` is injective, the hyperbolic area of `f(E)` is at most that
of `E`. -/
theorem hypArea_image_le {f : ℂ → ℂ} {E : Set ℂ} (hE : MeasurableSet E) (hEb : E ⊆ ball 0 1)
    (hd : DifferentiableOn ℂ f (ball 0 1)) (hf : MapsTo f (ball 0 1) (ball 0 1))
    (hinj : InjOn f E) :
    ∫⁻ w in f '' E, ENNReal.ofReal (hypDensity w ^ 2) ≤
      ∫⁻ z in E, ENNReal.ofReal (hypDensity z ^ 2) := by
  have hder : ∀ z ∈ E, HasFDerivWithinAt f (mulCLM (deriv f z)) E z := fun z hz =>
    ((hd.differentiableAt (isOpen_ball.mem_nhds (hEb hz))).hasDerivAt.hasFDerivAt.restrictScalars
      ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hE hder hinj
    (fun w => ENNReal.ofReal (hypDensity w ^ 2))]
  refine setLIntegral_mono' hE fun z hz => ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 (hEb hz)
  have hfz := hypDensity_mul_deriv_le hd hf hz1
  rw [det_mulCLM, abs_of_nonneg (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h0 : 0 ≤ hypDensity (f z) * ‖deriv f z‖ :=
    mul_nonneg (hypDensity_pos (mem_ball_zero_iff.1 (hf (hEb hz)))).le (norm_nonneg _)
  calc ‖deriv f z‖ ^ 2 * hypDensity (f z) ^ 2 = (hypDensity (f z) * ‖deriv f z‖) ^ 2 := by ring
    _ ≤ hypDensity z ^ 2 := pow_le_pow_left₀ h0 hfz 2

/-- **Domain monotonicity of the hyperbolic density**: the density of the disc `B(0, r)`,
`2 r / (r² - |z|²)`, is at least that of the unit disc on `B(0, r)`, for `0 < r ≤ 1`. -/
theorem hypDensity_ball_mono {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) {z : ℂ} (hz : ‖z‖ < r) :
    hypDensity z ≤ 2 * r / (r ^ 2 - ‖z‖ ^ 2) := by
  unfold hypDensity
  have hz0 := norm_nonneg z
  have hp : 0 < r ^ 2 - ‖z‖ ^ 2 := by nlinarith
  have hq : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hq hp]
  nlinarith


/-- **The hyperbolic distance in the disc `B(0, R)`.** The density `2R / (R² - t²)` of the hyperbolic
metric of `B(0, R)` integrates along a radius to `log ((R + r) / (R - r))`. So the dilatation
`(R + r) / (R - r)` of the λ-lemma at a parameter at distance `r` from the center of the disc of
motion is `exp (d)` with `d` the hyperbolic distance: the Bers–Royden form `K ≤ e^d`. -/
theorem hypDist_disc {R r : ℝ} (hr : 0 ≤ r) (hrR : r < R) :
    ∫ t in (0 : ℝ)..r, 2 * R / (R ^ 2 - t ^ 2) = Real.log ((R + r) / (R - r)) := by
  have hR : 0 < R := hr.trans_lt hrR
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun s : ℝ => Real.log (R + s) - Real.log (R - s)) (2 * R / (R ^ 2 - t ^ 2)) t := by
    intro t ht
    rw [Set.uIcc_of_le hr] at ht
    have h1 : R + t ≠ 0 := by linarith [ht.1]
    have h2 : R - t ≠ 0 := by linarith [ht.2]
    have d1 : HasDerivAt (fun s : ℝ => Real.log (R + s)) (1 / (R + t)) t := by
      simpa using ((hasDerivAt_id t).const_add R).log h1
    have d2 : HasDerivAt (fun s : ℝ => Real.log (R - s)) (-1 / (R - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub R).log h2
    have h3 : R ^ 2 - t ^ 2 ≠ 0 := by
      have : R ^ 2 - t ^ 2 = (R + t) * (R - t) := by ring
      rw [this]
      exact mul_ne_zero h1 h2
    convert d1.sub d2 using 1
    field_simp
    ring
  have hcont : IntervalIntegrable (fun t : ℝ => 2 * R / (R ^ 2 - t ^ 2)) MeasureTheory.volume 0 r := by
    apply ContinuousOn.intervalIntegrable
    have hc2 : ContinuousOn (fun t : ℝ => R ^ 2 - t ^ 2) (Set.uIcc 0 r) :=
      (continuous_const.sub (continuous_pow 2)).continuousOn
    refine ContinuousOn.div continuousOn_const hc2 ?_
    intro t ht
    rw [Set.uIcc_of_le hr] at ht
    have hpos : 0 < R ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact hpos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
  simp only [add_zero, sub_zero, Real.log_div (by linarith : R + r ≠ 0) (by linarith : R - r ≠ 0)]
  ring

/-- **A short radius has a short hyperbolic length.** For `0 ≤ r ≤ 1/2` the hyperbolic distance
`log ((1 + r)/(1 - r))` of the unit disc from `0` to a point of modulus `r` is at most `3 r`. -/
theorem hypDist_unit_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) :
    Real.log ((1 + r) / (1 - r)) ≤ 3 * r := by
  have hr1 : 0 < 1 - r := by linarith
  have h2 : Real.log (1 + r) ≤ r := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + r)
    linarith
  have h3 : Real.log (1 - r)⁻¹ ≤ (1 - r)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.2 hr1)
  have h4 : (1 - r)⁻¹ - 1 ≤ 2 * r := by
    rw [inv_eq_one_div, div_sub_one hr1.ne', div_le_iff₀ hr1]
    nlinarith
  have h5 := Real.log_inv (1 - r)
  rw [Real.log_div (by linarith) hr1.ne']
  linarith

/-- **From the modulus to the hyperbolic diameter (the arithmetic of the Grötzsch estimate).** Let
`z` be a point of modulus `r` of a continuum `E ∋ 0` in the unit disc, and let `μ` be the modulus of
`𝔻 ∖ E`. The Grötzsch ring bound `μ ≤ log (4/r)/(2π)` and `μ ≥ log 8/(2π)` give
`d_𝔻(0, z) = log ((1 + r)/(1 - r)) ≤ 12 e^{-2π μ}`: the hyperbolic diameter of `E` in the disc decays
exponentially in the modulus of the annulus around it. -/
theorem hypDist_le_of_modulus {r μ : ℝ} (hr : 0 < r) (hμ : μ ≤ Real.log (4 / r) / (2 * Real.pi))
    (hbig : Real.log 8 / (2 * Real.pi) ≤ μ) :
    Real.log ((1 + r) / (1 - r)) ≤ 12 * Real.exp (-(2 * Real.pi * μ)) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hμ' : 2 * Real.pi * μ ≤ Real.log (4 / r) := by
    have := (le_div_iff₀ hpi).1 hμ
    linarith [mul_comm μ (2 * Real.pi)]
  have hr4 : r ≤ 4 * Real.exp (-(2 * Real.pi * μ)) := by
    have h1 : Real.exp (2 * Real.pi * μ) ≤ 4 / r := by
      have := Real.exp_le_exp.2 hμ'
      rwa [Real.exp_log (by positivity)] at this
    have h2 := (le_div_iff₀ hr).1 h1
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    linarith [mul_comm r (Real.exp (2 * Real.pi * μ))]
  have h8 : Real.exp (-(2 * Real.pi * μ)) ≤ 1 / 8 := by
    have hb : Real.log 8 ≤ 2 * Real.pi * μ := by
      have := (div_le_iff₀ hpi).1 hbig
      linarith [mul_comm μ (2 * Real.pi)]
    have := Real.exp_le_exp.2 hb
    rw [Real.exp_log (by norm_num)] at this
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) this
  have hr2 : r ≤ 1 / 2 := by linarith
  calc Real.log ((1 + r) / (1 - r)) ≤ 3 * r := hypDist_unit_le hr.le hr2
    _ ≤ 12 * Real.exp (-(2 * Real.pi * μ)) := by linarith

end

end MLC.Research.WV2
