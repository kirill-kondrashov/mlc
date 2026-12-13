import Mlc.Foundations.FKoebeClass
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Fourier coefficients on circles and Bessel's inequality

* **Definition `circleCoeff F ρ n`**: the `n`-th Fourier coefficient
  `(1/2π) ∫₀^{2π} F(ρ e^{iθ}) e^{-inθ} dθ` of `F` on the circle `|z| = ρ`.
* **Theorem `sum_sq_norm_circleCoeff_le`** (Bessel's inequality): for `F` continuous on the circle
  and every finite set `S` of frequencies, `Σ_{n ∈ S} |cₙ|² ≤ (1/2π) ∫ |F(ρ e^{iθ})|² dθ`
  (the circle average of `|F|²`). It is Parseval's identity of Mathlib
  (`hasSum_sq_fourierCoeffOn`) for the function `θ ↦ F(ρ e^{iθ})`.
* **Theorem `circleCoeff_eq_circleIntegral`**: for `n ≥ 0`,
  `cₙ = ρⁿ (2πi)⁻¹ ∮_{|z|=ρ} F(z) z^{-n-1} dz`, and for a function holomorphic on the closed disc
  (`circleCoeff_eq_coeff`) `cₙ = ρⁿ aₙ` with the Taylor coefficient `aₙ` (Cauchy's formula).
* **Lemma `circleAverage_comp_inv`**: the circle average of `f(1/z)` on `|z| = ρ` is the circle
  average of `f` on `|z| = 1/ρ`.

These are the analytic inputs of the area theorem (`FKoebeAreaAnnulus.lean`).
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology MeasureTheory Real
open scoped Nat

/-- The `n`-th Fourier coefficient of `F` on the circle `|z| = ρ`:
`(1/2π) ∫₀^{2π} e^{-inθ} F(ρ e^{iθ}) dθ`. -/
noncomputable def circleCoeff (F : ℂ → ℂ) (ρ : ℝ) (n : ℤ) : ℂ :=
  (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..2 * π, exp (-(n * θ * I)) • F (circleMap 0 ρ θ)

/-- **Bessel's inequality** on a circle. -/
theorem sum_sq_norm_circleCoeff_le {F : ℂ → ℂ} {ρ : ℝ}
    (hF : Continuous fun θ : ℝ => F (circleMap 0 ρ θ)) (S : Finset ℤ) :
    ∑ n ∈ S, ‖circleCoeff F ρ n‖ ^ 2 ≤ circleAverage (fun z => ‖F z‖ ^ 2) 0 ρ := by
  have hab : (0 : ℝ) < 2 * π := two_pi_pos
  set f : ℝ → ℂ := fun θ => F (circleMap 0 ρ θ) with hf_def
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
    hF.continuousOn
  have hL2 : MemLp f 2 (volume.restrict (Ioc 0 (2 * π))) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact measure_Ioc_lt_top
    refine MemLp.of_bound hF.aestronglyMeasurable C ?_
    exact (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx =>
      hC x (Ioc_subset_Icc_self hx))
  have H := hasSum_sq_fourierCoeffOn hab hL2
  have hcoeff : ∀ n : ℤ, fourierCoeffOn hab f n = circleCoeff F ρ n := by
    intro n
    rw [fourierCoeffOn_eq_integral, circleCoeff, sub_zero, one_div]
    refine congrArg ((2 * π)⁻¹ • ·) ?_
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [f]
    congr 1
    haveI : Fact (0 < 2 * π - 0) := ⟨by linarith⟩
    rw [fourier_coe_apply]
    congr 1
    push_cast
    field_simp
  have h := sum_le_hasSum S (fun i _ => sq_nonneg _) H
  simp only [hcoeff, sub_zero] at h
  convert h using 1
  simp [circleAverage, f]

/-- The Fourier coefficient of nonnegative order as a circle integral. -/
theorem circleCoeff_eq_circleIntegral (F : ℂ → ℂ) {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) :
    circleCoeff F ρ n = (ρ : ℂ) ^ n * (2 * π * I)⁻¹ *
      ∮ z in C(0, ρ), (1 / z ^ (n + 1)) • F z := by
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have key : ∀ θ : ℝ, deriv (circleMap 0 ρ) θ • ((1 / circleMap 0 ρ θ ^ (n + 1)) •
      F (circleMap 0 ρ θ)) = (I / (ρ : ℂ) ^ n) * (exp (-(n * θ * I)) • F (circleMap 0 ρ θ)) := by
    intro θ
    rw [deriv_circleMap, circleMap_zero, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have he : exp (θ * I) ≠ 0 := exp_ne_zero _
    have hexp : exp (-(n * θ * I)) = (exp (θ * I) ^ n)⁻¹ := by
      rw [Complex.exp_neg, ← Complex.exp_nat_mul]
      ring_nf
    rw [hexp]
    field_simp
    ring
  unfold circleIntegral
  simp_rw [key]
  rw [intervalIntegral.integral_const_mul, circleCoeff, Complex.real_smul]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  push_cast
  field_simp
  refine intervalIntegral.integral_congr fun x _ => ?_
  show cexp (-(↑n * ↑x * I)) • F (circleMap 0 ρ x) = cexp (-(↑n * I * ↑x)) • F (circleMap 0 ρ x)
  rw [show (n : ℂ) * I * (x : ℂ) = n * x * I by ring]

/-- For a function holomorphic on the closed disc of radius `ρ`, the Fourier coefficient of order
`n ≥ 0` on the circle `|z| = ρ` is `ρⁿ aₙ`. -/
theorem circleCoeff_eq_coeff {H : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hH : DifferentiableOn ℂ H (closedBall 0 ρ)) (n : ℕ) :
    circleCoeff H ρ n = (ρ : ℂ) ^ n * coeff H n := by
  rw [circleCoeff_eq_circleIntegral H hρ n]
  have h := hH.circleIntegral_one_div_sub_center_pow_smul hρ n
  simp only [sub_zero] at h
  rw [h, coeff, smul_eq_mul]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  field_simp

/-- The circle average of `f(1/z)` on `|z| = ρ` is the circle average of `f` on `|z| = 1/ρ`. -/
lemma circleAverage_comp_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (ρ : ℝ) : circleAverage (fun z => f z⁻¹) 0 ρ = circleAverage f 0 ρ⁻¹ := by
  rw [circleAverage_eq_circleAverage_zero_one (f := fun z => f z⁻¹),
    circleAverage_eq_circleAverage_zero_one (f := f)]
  refine Eq.trans ?_ (circleAverage_zero_one_congr_inv (f := fun z => f (((ρ⁻¹ : ℝ) : ℂ) * z + 0)))
  congr 1
  ext z
  congr 1
  push_cast
  simp only [add_zero, mul_inv]

end MLC.Foundations.Koebe
