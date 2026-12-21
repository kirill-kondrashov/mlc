import Mlc.Foundations.FDynWakeConnected
import Mlc.Foundations.FDynParaSep

/-!
# A wake minus two parameter rays and a finite set is connected

The parameter rays of angle `θ` are continuous, injective in `(θ mod 1, r)`, run off to infinity
(`G_M(paraRay θ r) = log r` and `G_M` is bounded on compact sets) and, when they land, meet `M` only at
their landing point. Hence two parameter rays of angles that differ by a non-integer, landing at two
distinct points, are two disjoint `RayToInfty` curves, and `isPreconnected_diff_two_rays_finite` shows that
a connected open set containing them (the wake) stays connected after their removal together with any
finite set. This is the topological part (F7b) of the clopen argument in the wake of a ray pair.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- The parameter ray runs off to infinity. -/
theorem tendsto_norm_paraRay (θ : ℝ) : Tendsto (fun r => ‖paraRay θ r‖) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) |b|).exists_bound_of_continuousOn
    continuous_greenM.continuousOn
  filter_upwards [eventually_gt_atTop (max 1 (Real.exp C))] with r hr
  have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr
  by_contra hlt
  have hmem : paraRay θ r ∈ closedBall (0 : ℂ) |b| := by
    rw [mem_closedBall, dist_zero_right]
    exact le_trans (not_le.mp hlt).le (le_abs_self b)
  have h1 := hC _ hmem
  rw [greenM_paraRay hr1] at h1
  have h2 : C < Real.log r := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    exact lt_of_le_of_lt (le_max_right _ _) hr
  linarith [le_abs_self (Real.log r), (Real.norm_eq_abs _ ▸ h1 : |Real.log r| ≤ C)]

/-- A limit of the parameter ray as `r ↓ 1` lies in `M`. -/
theorem mem_mandelbrot_of_paraRay_tendsto {θ : ℝ} {x : ℂ}
    (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 x)) : x ∈ MandelbrotSet := by
  by_contra hx
  have hg : greenM x = 0 := by
    have h1 : Tendsto (fun r => greenM (paraRay θ r)) (𝓝[>] 1) (𝓝 (greenM x)) :=
      (continuous_greenM.tendsto x).comp h
    have h2 : Tendsto (fun r : ℝ => Real.log r) (𝓝[>] 1) (𝓝 0) := by
      have := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
      simpa using this
    refine tendsto_nhds_unique h1 (h2.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (greenM_paraRay hr).symm
  have h3 := one_lt_norm_phiMExt hx
  rw [norm_phiMExt hx, hg] at h3
  simp at h3

/-- Two points of parameter rays coincide only for the same radius and angles differing by an integer. -/
lemma paraRayPt_eq {θ θ' r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') (h : paraRayPt θ r = paraRayPt θ' r') :
    r = r' ∧ ∃ k : ℤ, θ = θ' + k := by
  have hn : r = r' := by
    have := congrArg norm h
    rwa [norm_paraRayPt θ hr.le, norm_paraRayPt θ' hr'.le] at this
  subst hn
  refine ⟨rfl, ?_⟩
  unfold paraRayPt at h
  have h1 := mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h1
  refine ⟨n, ?_⟩
  have h2 : (2 * Real.pi * θ : ℂ) = 2 * Real.pi * θ' + n * (2 * Real.pi) := by
    have := mul_right_cancel₀ Complex.I_ne_zero (by
      calc ((2 * Real.pi * θ : ℝ) : ℂ) * I = ((2 * Real.pi * θ' : ℝ) : ℂ) * I + n * (2 * π * I) := hn
        _ = ((2 * Real.pi * θ' : ℝ) + n * (2 * Real.pi) : ℂ) * I := by push_cast; ring)
    exact_mod_cast this
  have h3 : (2 * Real.pi * θ : ℝ) = 2 * Real.pi * θ' + n * (2 * Real.pi) := by exact_mod_cast h2
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpi
  linarith

/-- A parameter ray that lands is a `RayToInfty`. -/
theorem rayToInfty_paraRay {θ : ℝ} {x : ℂ} (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 x)) :
    RayToInfty (paraRay θ) x where
  cont := continuousOn_paraRay θ
  inj := fun r hr r' hr' e =>
    (paraRayPt_eq (by linarith [mem_Ioi.mp hr]) (by linarith [mem_Ioi.mp hr'])
      ((paraRay_eq_iff hr hr').mp e)).1
  infty := tendsto_norm_paraRay θ
  land := h
  ne := fun r hr e => paraRay_mem hr (e ▸ mem_mandelbrot_of_paraRay_tendsto h)

lemma paraRay_ne_of_angle {θ θ' r r' : ℝ} (hr : 1 < r) (hr' : 1 < r') (hθ : ∀ k : ℤ, θ ≠ θ' + k) :
    paraRay θ r ≠ paraRay θ' r' := fun e => by
  obtain ⟨-, k, hk⟩ := paraRayPt_eq (by linarith) (by linarith) ((paraRay_eq_iff hr hr').mp e)
  exact hθ k hk

/-- **F7b.** A connected open set containing two parameter rays that land at distinct points, with
angles not congruent modulo `1`, stays connected after the removal of the two rays, their landing points
and a finite set, provided some point of `Ω` lies on a third parameter ray. -/
theorem isPreconnected_diff_two_paraRays {Ω : Set ℂ} (hO : IsOpen Ω) (hc : IsPreconnected Ω)
    {θ₁ θ₂ : ℝ} {x₁ x₂ : ℂ} (hl₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 x₁))
    (hl₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 x₂)) (hθ : ∀ k : ℤ, θ₁ ≠ θ₂ + k) (hx : x₁ ≠ x₂)
    (hΩ₁ : ∀ r, 1 < r → paraRay θ₁ r ∈ Ω) (hΩ₂ : ∀ r, 1 < r → paraRay θ₂ r ∈ Ω)
    (hx₁ : x₁ ∈ Ω) (hx₂ : x₂ ∈ Ω)
    (hex : ∃ φ r : ℝ, 1 < r ∧ paraRay φ r ∈ Ω ∧ (∀ k : ℤ, φ ≠ θ₁ + k) ∧ ∀ k : ℤ, φ ≠ θ₂ + k)
    {S : Set ℂ} (hS : S.Finite) :
    IsPreconnected (Ω \ (rayWithLanding (paraRay θ₁) x₁ ∪ rayWithLanding (paraRay θ₂) x₂ ∪ S)) := by
  have hM₁ := mem_mandelbrot_of_paraRay_tendsto hl₁
  have hM₂ := mem_mandelbrot_of_paraRay_tendsto hl₂
  have hnot : ∀ {φ r : ℝ}, 1 < r → paraRay φ r ≠ x₁ ∧ paraRay φ r ≠ x₂ := fun {φ r} hr =>
    ⟨fun e => paraRay_mem hr (e ▸ hM₁), fun e => paraRay_mem hr (e ▸ hM₂)⟩
  refine isPreconnected_diff_two_rays_finite hO hc (rayToInfty_paraRay hl₁) (rayToInfty_paraRay hl₂)
    ?_ ?_ ?_ ?_ hS
  · rintro z (⟨r, hr, rfl⟩ | rfl)
    exacts [hΩ₁ r hr, hx₁]
  · rintro z (⟨r, hr, rfl⟩ | rfl)
    exacts [hΩ₂ r hr, hx₂]
  · rw [Set.disjoint_left]
    rintro z (⟨r, hr, rfl⟩ | rfl) (⟨r', hr', hrr⟩ | hz)
    · exact paraRay_ne_of_angle hr hr' hθ hrr.symm
    · exact (hnot hr).2 hz
    · exact (hnot hr').1 hrr
    · exact hx hz
  · obtain ⟨φ, r, hr, hΩ, h1, h2⟩ := hex
    refine ⟨paraRay φ r, hΩ, ?_⟩
    rintro ((⟨r', hr', hrr⟩ | hz) | (⟨r', hr', hrr⟩ | hz))
    · exact paraRay_ne_of_angle hr hr' h1 hrr.symm
    · exact (hnot hr).1 hz
    · exact paraRay_ne_of_angle hr hr' h2 hrr.symm
    · exact (hnot hr).2 hz

end

end MLC.Quadratic
