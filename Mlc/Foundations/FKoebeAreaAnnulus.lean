import Mlc.Foundations.FKoebeBessel
import Mlc.Research.AreaMultiplicity
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# The area of the image of an annulus under a univalent exterior map

Let `φ` be holomorphic on the unit disc and `g(ζ) = ζ + φ(1/ζ)` (`extMap φ`), so that
`g(ζ) = ζ + b₀ + Σ_{n ≥ 1} bₙ ζ^{-n}` on `|ζ| > 1` with `bₙ = coeff φ n` the Taylor coefficients of
`φ`. This is the class `Σ` of Pommerenke (*Univalent functions*, §1.2) and Duren (§2.1) when `g` is
injective on `|ζ| > 1`.

* `hasDerivAt_extMap`: `g'(ζ) = H(1/ζ)` with `H(z) = 1 - z² φ'(z)` (`extDerivAux φ`).
* `circleCoeff_extDerivAux_zero`, `circleCoeff_extDerivAux_succ`: the Fourier coefficients of `H`
  on `|z| = s` are `1` (order `0`) and `-(j+1) b_{j+1} s^{j+2}` (order `j+2`); this is Cauchy's
  formula for `φ'`.
* `circleAverage_deriv_extMap_ge`: Bessel's inequality on `|ζ| = ρ > 1`:
  `(1/2π) ∫ |g'(ρ e^{iθ})|² dθ ≥ 1 + Σ_{j<N} (j+1)² |b_{j+1}|² ρ^{-2(j+2)}`.
* **Theorem `area_image_annulus_ge`**: if `g` is injective on `|ζ| > 1`, then for `1 < r < R` and
  every `N` the area of `g({r < |ζ| < R})` is at least
  `π (R² - r²) + π Σ_{n=1}^{N} n |bₙ|² (r^{-2n} - R^{-2n})`.
  The route is the change of variables formula of Mathlib
  (`lintegral_abs_det_fderiv_eq_addHaar_image`, with Jacobian `|g'|²`), polar coordinates
  (`Complex.lintegral_comp_polarCoord_symm`) and Bessel's inequality on each circle
  (`FKoebeBessel.lean`); no Green formula is used. (Equality holds, by Parseval; only the
  inequality is needed for the area theorem.)
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology MeasureTheory Real

/-- The exterior map `g(ζ) = ζ + φ(1/ζ)`. -/
noncomputable def extMap (φ : ℂ → ℂ) (ζ : ℂ) : ℂ := ζ + φ ζ⁻¹

/-- `H(z) = 1 - z² φ'(z)`, so that `g'(ζ) = H(1/ζ)`. -/
noncomputable def extDerivAux (φ : ℂ → ℂ) (z : ℂ) : ℂ := 1 - z ^ 2 * deriv φ z

/-- The annulus `r < |ζ| < R`. -/
def annulus (r R : ℝ) : Set ℂ := {ζ | r < ‖ζ‖ ∧ ‖ζ‖ < R}

lemma measurableSet_annulus (r R : ℝ) : MeasurableSet (annulus r R) :=
  (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

lemma inv_mem_ball_of_one_lt {ζ : ℂ} (h : 1 < ‖ζ‖) : ζ⁻¹ ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ h

lemma ne_zero_of_one_lt_norm {ζ : ℂ} (h : 1 < ‖ζ‖) : ζ ≠ 0 := by
  rintro rfl
  simp at h
  linarith

variable {φ : ℂ → ℂ}

lemma hasDerivAt_extMap (hφ : DifferentiableOn ℂ φ (ball 0 1)) {ζ : ℂ} (h : 1 < ‖ζ‖) :
    HasDerivAt (extMap φ) (extDerivAux φ ζ⁻¹) ζ := by
  have hζ := ne_zero_of_one_lt_norm h
  have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ
  have h2 : HasDerivAt φ (deriv φ ζ⁻¹) ζ⁻¹ :=
    (hφ.differentiableAt (isOpen_ball.mem_nhds (inv_mem_ball_of_one_lt h))).hasDerivAt
  have h3 := (hasDerivAt_id ζ).add (h2.comp ζ h1)
  have e : extMap φ = fun w => id w + (φ ∘ fun w : ℂ => w⁻¹) w := rfl
  rw [e]
  convert h3 using 1
  simp only [extDerivAux]
  field_simp
  ring

lemma differentiableOn_extDerivAux (hφ : DifferentiableOn ℂ φ (ball 0 1)) :
    DifferentiableOn ℂ (extDerivAux φ) (ball 0 1) :=
  (differentiableOn_const 1).sub ((differentiableOn_id.pow 2).mul (hφ.deriv isOpen_ball))

lemma circleCoeff_extDerivAux_zero (hφ : DifferentiableOn ℂ φ (ball 0 1)) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) : circleCoeff (extDerivAux φ) s ((0 : ℕ) : ℤ) = 1 := by
  rw [circleCoeff_eq_coeff hs0 ((differentiableOn_extDerivAux hφ).mono
    (closedBall_subset_ball hs1)) 0, coeff_zero]
  simp [extDerivAux]

lemma circleCoeff_extDerivAux_succ (hφ : DifferentiableOn ℂ φ (ball 0 1)) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (j : ℕ) :
    circleCoeff (extDerivAux φ) s ((j + 2 : ℕ) : ℤ) =
      -((s : ℂ) ^ (j + 2) * ((j + 1 : ℂ) * coeff φ (j + 1))) := by
  rw [circleCoeff_eq_circleIntegral _ hs0 (j + 2)]
  have hd : DifferentiableOn ℂ (deriv φ) (closedBall 0 s) :=
    (hφ.deriv isOpen_ball).mono (closedBall_subset_ball hs1)
  have hsph : ∀ z ∈ sphere (0 : ℂ) s, z ≠ 0 := by
    intro z hz h0
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hz
    linarith
  have hsplit : (∮ z in C(0, s), (1 / z ^ (j + 2 + 1)) • extDerivAux φ z) =
      ∮ z in C(0, s), ((z - 0) ^ (-((j + 3 : ℕ) : ℤ)) - (1 / (z - 0) ^ (j + 1)) • deriv φ z) := by
    refine circleIntegral.integral_congr hs0.le fun z hz => ?_
    have hz0 := hsph z hz
    simp only [extDerivAux, smul_eq_mul, sub_zero, zpow_neg, zpow_natCast]
    field_simp
    ring
  have hc1 : CircleIntegrable (fun z : ℂ => (z - 0) ^ (-((j + 3 : ℕ) : ℤ))) 0 s := by
    refine ContinuousOn.circleIntegrable hs0.le ?_
    refine ContinuousOn.zpow₀ (continuousOn_id.sub continuousOn_const) _ fun z hz => ?_
    left
    simpa using hsph z hz
  have hc2 : CircleIntegrable (fun z : ℂ => (1 / (z - 0) ^ (j + 1)) • deriv φ z) 0 s := by
    refine ContinuousOn.circleIntegrable hs0.le ?_
    have hp : ContinuousOn (fun z : ℂ => (z - 0) ^ (j + 1)) (sphere (0 : ℂ) s) :=
      ((continuous_id.sub continuous_const).pow _).continuousOn
    have hf0 := ContinuousOn.div (f := fun _ : ℂ => (1 : ℂ)) (g := fun z : ℂ => (z - 0) ^ (j + 1))
      continuousOn_const hp (fun z hz => by simp only [sub_zero]; exact pow_ne_zero _ (hsph z hz))
    have hf : ContinuousOn (fun z : ℂ => 1 / (z - 0) ^ (j + 1)) (sphere (0 : ℂ) s) := hf0
    have hsm := ContinuousOn.smul hf (hd.continuousOn.mono sphere_subset_closedBall)
    exact hsm
  rw [hsplit, circleIntegral.integral_sub hc1 hc2,
    circleIntegral.integral_sub_zpow_of_ne (by omega), hd.circleIntegral_one_div_sub_center_pow_smul hs0 j,
    ← iteratedDeriv_succ', coeff, smul_eq_mul, Nat.factorial_succ]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hf : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  push_cast
  field_simp
  ring

lemma norm_natCast_add_one (j : ℕ) : ‖(j + 1 : ℂ)‖ = j + 1 := by
  have : (j + 1 : ℂ) = ((j + 1 : ℕ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_natCast]
  push_cast
  ring

/-- **Bessel's inequality for `H = 1 - z² φ'`** on the circle `|z| = s < 1`. -/
theorem circleAverage_extDerivAux_ge (hφ : DifferentiableOn ℂ φ (ball 0 1)) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) (N : ℕ) :
    1 + ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * ‖coeff φ (j + 1)‖ ^ 2 * s ^ (2 * (j + 2)) ≤
      circleAverage (fun z => ‖extDerivAux φ z‖ ^ 2) 0 s := by
  have hcont : Continuous fun θ : ℝ => extDerivAux φ (circleMap 0 s θ) := by
    refine ((differentiableOn_extDerivAux hφ).continuousOn.mono
      (sphere_subset_ball (r := s) hs1)).comp_continuous (continuous_circleMap 0 s) fun θ => ?_
    simp [abs_of_pos hs0]
  set S : Finset ℤ := insert ((0 : ℕ) : ℤ)
    ((Finset.range N).image fun j : ℕ => ((j + 2 : ℕ) : ℤ)) with hS
  have hB := sum_sq_norm_circleCoeff_le hcont S
  have h0 : ((0 : ℕ) : ℤ) ∉ (Finset.range N).image fun j : ℕ => ((j + 2 : ℕ) : ℤ) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro j _ h
    omega
  have hinj : InjOn (fun j : ℕ => ((j + 2 : ℕ) : ℤ)) (Finset.range N : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  rw [hS, Finset.sum_insert h0, Finset.sum_image hinj, circleCoeff_extDerivAux_zero hφ hs0 hs1]
    at hB
  refine le_trans (le_of_eq ?_) hB
  rw [norm_one, one_pow]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [circleCoeff_extDerivAux_succ hφ hs0 hs1 j, norm_neg, norm_mul, norm_mul, norm_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, norm_natCast_add_one]
  ring

/-- `|g'|²` averaged on the circle `|ζ| = ρ > 1` is at least `1 + Σ (j+1)² |b_{j+1}|² ρ^{-2(j+2)}`. -/
theorem circleAverage_deriv_extMap_ge (hφ : DifferentiableOn ℂ φ (ball 0 1)) {ρ : ℝ}
    (hρ : 1 < ρ) (N : ℕ) :
    1 + ∑ j ∈ Finset.range N, ((j : ℝ) + 1) ^ 2 * ‖coeff φ (j + 1)‖ ^ 2 * ρ⁻¹ ^ (2 * (j + 2)) ≤
      circleAverage (fun z => ‖deriv (extMap φ) z‖ ^ 2) 0 ρ := by
  have hρ0 : 0 < ρ := by linarith
  have heq : circleAverage (fun z => ‖deriv (extMap φ) z‖ ^ 2) 0 ρ =
      circleAverage (fun z => ‖extDerivAux φ z‖ ^ 2) 0 ρ⁻¹ := by
    rw [← circleAverage_comp_inv]
    refine circleAverage_congr_sphere fun z hz => ?_
    have hz' : ‖z‖ = ρ := by simpa [abs_of_pos hρ0] using hz
    rw [(hasDerivAt_extMap hφ (hz' ▸ hρ)).deriv]
  rw [heq]
  exact circleAverage_extDerivAux_ge hφ (inv_pos.2 hρ0) (inv_lt_one_of_one_lt₀ hρ) N

/-! ### Integration in polar coordinates -/

lemma polarCoord_symm_eq_circleMap (p : ℝ × ℝ) :
    Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
  rw [Complex.polarCoord_symm_apply, circleMap_zero, Complex.exp_mul_I]
  push_cast
  ring

lemma ofReal_setIntegral_le_setLIntegral {f : ℝ → ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (h0 : ∀ x ∈ s, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in s, f x) ≤ ∫⁻ x in s, ENNReal.ofReal (f x) := by
  by_cases hm : AEStronglyMeasurable f (volume.restrict s)
  · rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_iff' hs).2 (Eventually.of_forall h0)) hm]
    exact ENNReal.ofReal_toReal_le
  · rw [integral_non_aestronglyMeasurable hm, ENNReal.ofReal_zero]
    exact zero_le

/-- The radial density `2πρ (1 + Σ (j+1)² |b_{j+1}|² ρ^{-2(j+2)})`. -/
noncomputable def radialDensity (φ : ℂ → ℂ) (N : ℕ) (ρ : ℝ) : ℝ :=
  2 * π * ρ * (1 + ∑ j ∈ Finset.range N,
    ((j : ℝ) + 1) ^ 2 * ‖coeff φ (j + 1)‖ ^ 2 * ρ⁻¹ ^ (2 * (j + 2)))

/-- Its primitive `πρ² - π Σ (j+1) |b_{j+1}|² ρ^{-2(j+1)}`. -/
noncomputable def radialPrimitive (φ : ℂ → ℂ) (N : ℕ) (ρ : ℝ) : ℝ :=
  π * ρ ^ 2 - π * ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * ‖coeff φ (j + 1)‖ ^ 2 * ρ⁻¹ ^ (2 * (j + 1))

lemma hasDerivAt_radialPrimitive (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (radialPrimitive φ N) (radialDensity φ N ρ) ρ := by
  have hρ0 : ρ ≠ 0 := hρ.ne'
  have hterm : ∀ j ∈ Finset.range N, HasDerivAt
      (fun x : ℝ => ((j : ℝ) + 1) * ‖coeff φ (j + 1)‖ ^ 2 * x⁻¹ ^ (2 * (j + 1)))
      (((j : ℝ) + 1) * ‖coeff φ (j + 1)‖ ^ 2 *
        (((2 * (j + 1) : ℕ) : ℝ) * ρ⁻¹ ^ (2 * (j + 1) - 1) * (-(ρ ^ 2)⁻¹))) ρ := by
    intro j _
    exact ((hasDerivAt_inv hρ0).pow (2 * (j + 1))).const_mul _
  have h := ((hasDerivAt_pow 2 ρ).const_mul π).sub ((HasDerivAt.fun_sum hterm).const_mul π)
  unfold radialPrimitive
  convert h using 1
  unfold radialDensity
  have hj : ∀ j : ℕ, π * (((j : ℝ) + 1) * ‖coeff φ (j + 1)‖ ^ 2 *
      (((2 * (j + 1) : ℕ) : ℝ) * ρ⁻¹ ^ (2 * (j + 1) - 1) * (-(ρ ^ 2)⁻¹))) =
      -(2 * π * ρ * (((j : ℝ) + 1) ^ 2 * ‖coeff φ (j + 1)‖ ^ 2 * ρ⁻¹ ^ (2 * (j + 2)))) := by
    intro j
    have he : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    rw [he]
    simp only [inv_pow]
    push_cast
    field_simp
    ring
  rw [Finset.mul_sum, Finset.sum_congr rfl (fun j _ => hj j), Finset.sum_neg_distrib, mul_add,
    Finset.mul_sum]
  have h2 : (2 : ℕ) - 1 = 1 := rfl
  simp only [h2, pow_one]
  push_cast
  ring

lemma radialDensity_nonneg (N : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 ≤ radialDensity φ N ρ := by
  unfold radialDensity
  have : 0 ≤ ∑ j ∈ Finset.range N,
      ((j : ℝ) + 1) ^ 2 * ‖coeff φ (j + 1)‖ ^ 2 * ρ⁻¹ ^ (2 * (j + 2)) :=
    Finset.sum_nonneg fun j _ => by positivity
  positivity

lemma integral_radialDensity (N : ℕ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    ∫ ρ in r..R, radialDensity φ N ρ = radialPrimitive φ N R - radialPrimitive φ N r := by
  have hpos : ∀ x ∈ uIcc r R, 0 < x := by
    intro x hx
    rw [uIcc_of_le hrR] at hx
    exact hr.trans_le hx.1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hasDerivAt_radialPrimitive N (hpos x hx)) ?_
  refine ContinuousOn.intervalIntegrable fun x hx => ContinuousAt.continuousWithinAt ?_
  have hx0 : x ≠ 0 := (hpos x hx).ne'
  unfold radialDensity
  fun_prop (disch := assumption)

/-- **The area of the image of an annulus.** If `g(ζ) = ζ + φ(1/ζ)` is injective on `|ζ| > 1`, then
for `1 < r < R` the area of `g({r < |ζ| < R})` is at least
`π(R² - r²) + π Σ_{n=1}^{N} n |bₙ|² (r^{-2n} - R^{-2n})`, `bₙ = coeff φ n`. -/
theorem area_image_annulus_ge (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn (extMap φ) {ζ | 1 < ‖ζ‖}) {r R : ℝ} (hr : 1 < r) (hrR : r < R) (N : ℕ) :
    ENNReal.ofReal (radialPrimitive φ N R - radialPrimitive φ N r) ≤
      volume (extMap φ '' annulus r R) := by
  have hr0 : 0 < r := by linarith
  set g := extMap φ
  set G : ℂ → ENNReal := fun ζ => ENNReal.ofReal (‖deriv g ζ‖ ^ 2) with hG
  have hA : MeasurableSet (annulus r R) := measurableSet_annulus r R
  have hAsub : annulus r R ⊆ {ζ | 1 < ‖ζ‖} := fun ζ hζ => hr.trans hζ.1
  -- the change of variables
  have harea : ∫⁻ ζ in annulus r R, G ζ = volume (g '' annulus r R) := by
    have h := lintegral_abs_det_fderiv_eq_addHaar_image (volume : Measure ℂ) hA
      (f := g) (f' := fun ζ => MLC.Research.mulCLM (deriv g ζ))
      (fun ζ hζ => ((hasDerivAt_extMap hφ (hAsub hζ)).deriv ▸
        (hasDerivAt_extMap hφ (hAsub hζ))).hasFDerivAt.restrictScalars ℝ |>.hasFDerivWithinAt)
      (hinj.mono hAsub)
    rw [← h]
    refine lintegral_congr fun ζ => ?_
    rw [MLC.Research.det_mulCLM, abs_of_nonneg (by positivity)]
  have hGm : Measurable G := (measurable_deriv g).norm.pow_const 2 |>.ennreal_ofReal
  have hcm : Measurable fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
    have : Continuous fun p : ℝ × ℝ => circleMap 0 p.1 p.2 := by
      simp only [circleMap_zero]
      fun_prop
    exact this.measurable
  -- polar coordinates
  have hpolar : ∫⁻ p in Ioo r R ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * G (circleMap 0 p.1 p.2) ≤
      ∫⁻ ζ in annulus r R, G ζ := by
    rw [← lintegral_indicator hA, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target]
    calc ∫⁻ p in Ioo r R ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * G (circleMap 0 p.1 p.2)
        = ∫⁻ p in Ioo r R ×ˢ Ioo (-π) π,
            ENNReal.ofReal p.1 • (annulus r R).indicator G (Complex.polarCoord.symm p) := by
          refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
          rw [polarCoord_symm_eq_circleMap, indicator_of_mem, smul_eq_mul]
          have : ‖circleMap 0 p.1 p.2‖ = p.1 := by
            rw [norm_circleMap_zero, abs_of_pos (hr0.trans hp.1.1)]
          show r < ‖circleMap 0 p.1 p.2‖ ∧ ‖circleMap 0 p.1 p.2‖ < R
          rw [this]
          exact hp.1
      _ ≤ _ := lintegral_mono_set (prod_mono (fun x hx => hr0.trans hx.1) subset_rfl)
  have hprod : ∫⁻ p in Ioo r R ×ˢ Ioo (-π) π, ENNReal.ofReal p.1 * G (circleMap 0 p.1 p.2) =
      ∫⁻ ρ in Ioo r R, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * G (circleMap 0 ρ θ) := by
    rw [Measure.volume_eq_prod]
    exact setLIntegral_prod _ ((measurable_fst.ennreal_ofReal.mul (hGm.comp hcm)).aemeasurable)
  -- the bound on each circle
  have hcircle : ∀ ρ ∈ Ioo r R, ENNReal.ofReal (radialDensity φ N ρ) ≤
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * G (circleMap 0 ρ θ) := by
    intro ρ hρ
    have hρ1 : 1 < ρ := hr.trans hρ.1
    have hρ0 : 0 < ρ := by linarith
    have hav := circleAverage_deriv_extMap_ge hφ hρ1 N
    have hint : ∫ θ in Ioo (-π) π, ‖deriv g (circleMap 0 ρ θ)‖ ^ 2 =
        2 * π * circleAverage (fun z => ‖deriv g z‖ ^ 2) 0 ρ := by
      rw [circleAverage_eq_integral_add (-π), smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul,
        intervalIntegral.integral_comp_add_right (fun θ => ‖deriv g (circleMap 0 ρ θ)‖ ^ 2),
        intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_Ioc_eq_integral_Ioo]
      congr 1
      ring_nf
    calc ENNReal.ofReal (radialDensity φ N ρ)
        ≤ ENNReal.ofReal (ρ * ∫ θ in Ioo (-π) π, ‖deriv g (circleMap 0 ρ θ)‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hint, radialDensity]
          have := mul_le_mul_of_nonneg_left hav (show 0 ≤ 2 * π * ρ by positivity)
          nlinarith [this]
      _ = ENNReal.ofReal ρ * ENNReal.ofReal (∫ θ in Ioo (-π) π, ‖deriv g (circleMap 0 ρ θ)‖ ^ 2) :=
          ENNReal.ofReal_mul hρ0.le
      _ ≤ ENNReal.ofReal ρ * ∫⁻ θ in Ioo (-π) π, G (circleMap 0 ρ θ) := by
          gcongr
          exact ofReal_setIntegral_le_setLIntegral measurableSet_Ioo fun _ _ => by positivity
      _ = ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * G (circleMap 0 ρ θ) := by
          rw [lintegral_const_mul]
          exact hGm.comp (continuous_circleMap 0 ρ).measurable
  -- the radial integral
  have hrad : ENNReal.ofReal (radialPrimitive φ N R - radialPrimitive φ N r) ≤
      ∫⁻ ρ in Ioo r R, ENNReal.ofReal (radialDensity φ N ρ) := by
    rw [← integral_radialDensity N hr0 hrR.le, intervalIntegral.integral_of_le hrR.le,
      integral_Ioc_eq_integral_Ioo]
    exact ofReal_setIntegral_le_setLIntegral measurableSet_Ioo fun ρ hρ =>
      radialDensity_nonneg N (hr0.trans hρ.1).le
  calc ENNReal.ofReal (radialPrimitive φ N R - radialPrimitive φ N r)
      ≤ ∫⁻ ρ in Ioo r R, ENNReal.ofReal (radialDensity φ N ρ) := hrad
    _ ≤ ∫⁻ ρ in Ioo r R, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal ρ * G (circleMap 0 ρ θ) :=
        setLIntegral_mono' measurableSet_Ioo hcircle
    _ = _ := hprod.symm
    _ ≤ _ := hpolar
    _ = _ := harea

end MLC.Foundations.Koebe
