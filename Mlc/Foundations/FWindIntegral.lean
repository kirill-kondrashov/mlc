import Mlc.Foundations.FWindHolo
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The argument principle as a contour integral

For `f` analytic on a neighbourhood of `closedBall c R` (`R > 0`) and zero-free on the circle:

* `logChange_eq_circleIntegral`: the change of a continuous logarithm of `f` along the circle is
  the contour integral `∮_{|z-c|=R} f'(z)/f(z) dz` (Ahlfors' definition of the change of
  argument);
* `circleIntegral_logDeriv_eq` (**argument principle, integral form**):
  `∮_{|z-c|=R} f'(z)/f(z) dz = 2πi · ∑ᶠ z, divisor f (closedBall c R) z`;
* `windingNumber_eq_circleIntegral`: for the circle, the winding number around a point `a` off the
  circle is `(2πi)⁻¹ ∮ dz/(z - a)`, the definition of the index in Ahlfors, *Complex analysis*,
  §4.2.1; the topological winding number of `FWindBasic` agrees with it.
-/

open Complex Set Topology Metric Filter
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

variable {f : ℂ → ℂ} {c : ℂ} {R : ℝ}

/-- The change of logarithm of `f` along the circle `|z - c| = R` equals
`∮ f'(z)/f(z) dz`. -/
theorem logChange_eq_circleIntegral (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hS : ∀ z ∈ sphere c R, f z ≠ 0) (γ : C(𝕀, ℂ)) (hγ : ∀ t, γ t = f (circleLoop c R 1 t)) :
    logChange γ 0 = ∮ z in C(c, R), deriv f z / f z := by
  set cm := circleMap c R with hcm
  have hmem : ∀ θ, cm θ ∈ closedBall c R := fun θ =>
    sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ)
  have hne : ∀ θ, f (cm θ) ≠ 0 := fun θ => hS _ (circleMap_mem_sphere c hR.le θ)
  -- the integrand
  let k : ℝ → ℂ := fun θ => (circleMap 0 R θ * I) * (deriv f (cm θ) / f (cm θ))
  have hdf : ∀ θ, ContinuousAt (fun θ => deriv f (cm θ)) θ := fun θ =>
    ((hf (cm θ) (hmem θ)).deriv.continuousAt).comp (continuous_circleMap c R).continuousAt
  have hfc : ∀ θ, ContinuousAt (fun θ => f (cm θ)) θ := fun θ =>
    ((hf (cm θ) (hmem θ)).continuousAt).comp (continuous_circleMap c R).continuousAt
  have hk : Continuous k := continuous_iff_continuousAt.mpr fun θ =>
    ((continuous_circleMap 0 R).continuousAt.mul continuousAt_const).mul
      ((hdf θ).div (hfc θ) (hne θ))
  let L : ℝ → ℂ := fun u => ∫ θ in (0 : ℝ)..u, k θ
  have hL : ∀ u, HasDerivAt L (k u) u := fun u => (hk.integral_hasStrictDerivAt 0 u).hasDerivAt
  -- `f ∘ cm · e^{-L}` is constant
  have hfd : ∀ θ, HasDerivAt (fun θ => f (cm θ)) (deriv f (cm θ) * (circleMap 0 R θ * I)) θ :=
    fun θ => ((hf (cm θ) (hmem θ)).differentiableAt.hasDerivAt).comp θ
      (hasDerivAt_circleMap c R θ)
  let h : ℝ → ℂ := fun θ => f (cm θ) * exp (-L θ)
  have hh : ∀ θ, HasDerivAt h 0 θ := by
    intro θ
    have := (hfd θ).mul ((hL θ).neg.cexp)
    convert this using 1
    simp only [k]
    field_simp [hne θ]
    ring
  have hconst : ∀ θ, h θ = h 0 := fun θ =>
    is_const_of_deriv_eq_zero (fun θ => (hh θ).differentiableAt) (fun θ => (hh θ).deriv) θ 0
  have hL0 : L 0 = 0 := intervalIntegral.integral_same
  have hexp : ∀ θ, f (cm 0) * exp (L θ) = f (cm θ) := fun θ => by
    have := hconst θ
    simp only [h, hL0, neg_zero, exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  -- the lift along the loop
  have hLc : Continuous L := continuous_iff_continuousAt.mpr fun u => (hL u).continuousAt
  have hloopc : ∀ t : 𝕀, circleLoop c R 1 t = cm (2 * π * t) := fun t => by
    simp [circleLoop, hcm]
  rw [logChange_eq_of_lift γ 0 (L := fun t => log (f (cm 0)) + L (2 * π * t))
    (by fun_prop) (fun t => by
      rw [exp_add, exp_log (hne 0), hexp, sub_zero, hγ, hloopc])]
  simp only [Set.Icc.coe_one, mul_one, Set.Icc.coe_zero, mul_zero, hL0, add_zero,
    add_sub_cancel_left]
  rw [circleIntegral]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  simp only [k, deriv_circleMap, smul_eq_mul, hcm]

/-- **The argument principle, integral form**: if `f` is analytic on a neighbourhood of the
closed disc and has no zero on the circle, `∮ f'/f = 2πi · (number of zeros in the disc)`. -/
theorem circleIntegral_logDeriv_eq (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hS : ∀ z ∈ sphere c R, f z ≠ 0) :
    (∮ z in C(c, R), deriv f z / f z) =
      2 * π * I * (∑ᶠ z, MeromorphicOn.divisor f (closedBall c R) z : ℤ) := by
  have hmem : ∀ t, circleLoop c R 1 t ∈ closedBall c R := fun t => by
    rw [mem_closedBall, dist_eq_norm, norm_circleLoop_sub, abs_of_pos hR]
  let γ : C(𝕀, ℂ) := ⟨fun t => f (circleLoop c R 1 t),
    hf.continuousOn.comp_continuous (circleLoop c R 1).continuous hmem⟩
  have hγ0 : ∀ t, γ t ≠ 0 := fun t => hS _ (by
    rw [mem_sphere, dist_eq_norm, norm_circleLoop_sub, abs_of_pos hR])
  rw [← logChange_eq_circleIntegral hR hf hS γ (fun t => rfl),
    logChange_eq_windingNumber γ hγ0 (by simp [γ, circleLoop_zero, circleLoop_one]),
    argument_principle_disc hR hf hS γ (fun t => rfl)]
  ring

/-- The winding number of the circle around a point off it is Ahlfors' integral
`(2πi)⁻¹ ∮ dz/(z - a)`. -/
theorem windingNumber_eq_circleIntegral (hR : 0 < R) {a : ℂ} (ha : a ∉ sphere c R) :
    (windingNumber (circleLoop c R 1) a : ℂ) =
      (2 * π * I)⁻¹ * ∮ z in C(c, R), (z - a)⁻¹ := by
  have hS : ∀ z ∈ sphere c R, z - a ≠ 0 := fun z hz h => ha (sub_eq_zero.mp h ▸ hz)
  have hf : AnalyticOnNhd ℂ (fun z => z - a) (closedBall c R) := fun z _ => by fun_prop
  let γ : C(𝕀, ℂ) := ⟨fun t => circleLoop c R 1 t - a, by fun_prop⟩
  have hav : ∀ t, circleLoop c R 1 t ≠ a := fun t h => ha (by
    rw [← h, mem_sphere, dist_eq_norm, norm_circleLoop_sub, abs_of_pos hR])
  have h1 := logChange_eq_circleIntegral hR hf hS γ (fun t => rfl)
  have h2 : logChange γ 0 = logChange (circleLoop c R 1) a :=
    logChange_congr (fun t => by simp [γ])
  rw [h2, logChange_eq_windingNumber _ hav (by rw [circleLoop_zero, circleLoop_one])] at h1
  have hd : (fun z => deriv (fun z => z - a) z / (z - a)) = fun z => (z - a)⁻¹ := by
    funext z; simp
  rw [hd] at h1
  rw [← h1]
  field_simp

end MLC.Foundations.Wind
