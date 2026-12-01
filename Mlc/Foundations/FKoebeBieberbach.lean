import Mlc.Foundations.FKoebeSqrt
/-!
# Bieberbach's theorem `|a₂| ≤ 2`

**Theorem `bieberbach`** (Bieberbach 1916; Pommerenke, *Univalent functions*, Thm. 1.5; Duren,
Thm. 2.2): for `f ∈ S`, `|a₂| ≤ 2`, where `a₂ = f''(0)/2` (`coeff f 2`). The Koebe function
attains it (`coeff_two_koebe`), so the bound is sharp (`bieberbach_sharp`).

Proof: the odd square-root transform `s(z) = √(f(z²)) = z + (a₂/2) z³ + ⋯` is univalent
(`FKoebeSqrt.lean`), so `g(ζ) = 1/s(1/ζ) = ζ - (a₂/2)/ζ + ⋯` is univalent on `|ζ| > 1`, and the
area theorem gives `|a₂/2| ≤ 1`. The coefficient `-a₂/2` of `g` is computed as the limit of
`(1/q(z) - 1)/z²` at `0`, with `q(z)² = f(z²)/z²` (`coeff_one_dslope_inv_sqrt`).

* `deriv_dslope_eq_coeff_two`: for `f` analytic at `0`, `(f(z) - f(0))/z` has derivative `a₂` at
  `0` (Taylor's theorem of Mathlib with an analytic remainder).
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology

variable {f : ℂ → ℂ}

/-- The derivative at `0` of `(f(z) - f(0))/z` is the second Taylor coefficient. -/
theorem deriv_dslope_eq_coeff_two (ha : AnalyticAt ℂ f 0) : deriv (dslope f 0) 0 = coeff f 2 := by
  obtain ⟨E, hEa, hfE⟩ := ha.exists_eq_sum_add_pow_mul 3
  have hform : dslope f 0 = fun z => deriv f 0 + z * coeff f 2 + z ^ 2 * E z := by
    ext z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [dslope_same]
      simp
    · rw [dslope_of_ne _ hz, slope_def_field, hfE z, hfE 0]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff, iteratedDeriv_zero,
        iteratedDeriv_one, smul_eq_mul]
      norm_num [Nat.factorial]
      field_simp
      ring
  rw [hform]
  have h : HasDerivAt (fun z : ℂ => deriv f 0 + z * coeff f 2 + z ^ 2 * E z)
      (1 * coeff f 2 + ((2 : ℕ) * (0 : ℂ) ^ (2 - 1) * 1 * E 0 + (0 : ℂ) ^ 2 * deriv E 0)) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℂ)).mul_const (coeff f 2)).const_add (deriv f 0)
    have h2 := ((hasDerivAt_id (0 : ℂ)).pow 2).mul hEa.differentiableAt.hasDerivAt
    exact h1.add h2
  rw [h.deriv]
  simp

/-- The second coefficient of the exterior map of the square-root transform is `-a₂/2`. -/
theorem coeff_one_dslope_inv_sqrt (hf : IsSchlicht f) {q : ℂ → ℂ}
    (hqd : DifferentiableOn ℂ q (ball 0 1)) (hq00 : q 0 = 1) (hq0 : ∀ z, q z ≠ 0)
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, q z ^ 2 = dslope f 0 (z ^ 2))
    (hev : ∀ z ∈ ball (0 : ℂ) 1, q (-z) = q z) :
    coeff (dslope (fun z => (q z)⁻¹) 0) 1 = -(coeff f 2 / 2) := by
  obtain ⟨hFd, hF0, -⟩ := hf.dslope_props
  set F := dslope f 0 with hF
  set k : ℂ → ℂ := fun z => (q z)⁻¹ with hk
  set φ := dslope k 0 with hφ
  have hkd : DifferentiableOn ℂ k (ball 0 1) := hqd.inv fun z _ => hq0 z
  have hφd : DifferentiableOn ℂ φ (ball 0 1) :=
    (Complex.differentiableOn_dslope ball_mem_nhds_zero).2 hkd
  -- `a₂ = F'(0)`
  have ha : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt ball_mem_nhds_zero
  have hFa2 : HasDerivAt F (coeff f 2) 0 := by
    rw [← deriv_dslope_eq_coeff_two ha]
    exact (hFd.differentiableAt ball_mem_nhds_zero).hasDerivAt
  -- `k` is even, so `k'(0) = 0`, so `φ(0) = 0`
  have hk0 : deriv k 0 = 0 := by
    have hev' : (fun z => k (-z)) =ᶠ[𝓝 0] k := by
      filter_upwards [ball_mem_nhds_zero] with z hz
      simp only [k, hev z hz]
    have h := deriv_comp_neg k 0
    rw [hev'.deriv_eq, neg_zero] at h
    linear_combination h / 2
  have hφ0 : φ 0 = 0 := by rw [hφ, dslope_same, hk0]
  -- the limit of `(F(w) - 1)/w`
  have hslopeF : Tendsto (fun w => (F w - 1) / w) (𝓝[≠] 0) (𝓝 (coeff f 2)) := by
    have := hFa2.tendsto_slope
    refine this.congr' (Eventually.of_forall fun w => ?_)
    rw [slope_def_field, hF0, sub_zero]
  have hz2 : Tendsto (fun z : ℂ => z ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun z : ℂ => z ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact pow_ne_zero 2 hz
  have hG : Tendsto (fun z => (F (z ^ 2) - 1) / z ^ 2) (𝓝[≠] 0) (𝓝 (coeff f 2)) :=
    hslopeF.comp hz2
  have hqc : Tendsto q (𝓝[≠] 0) (𝓝 1) := by
    have := (hqd.differentiableAt ball_mem_nhds_zero).continuousAt.tendsto
    rw [hq00] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z => -((F (z ^ 2) - 1) / z ^ 2) * (q z * (1 + q z))⁻¹) (𝓝[≠] 0)
      (𝓝 (-(coeff f 2) * (1 * (1 + 1))⁻¹)) :=
    hG.neg.mul ((hqc.mul (tendsto_const_nhds.add hqc)).inv₀ (by norm_num))
  -- the slope of `φ` at `0`
  have hev1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), 1 + q z ≠ 0 := by
    have : ∀ᶠ z in 𝓝[≠] (0 : ℂ), q z ∈ ball (1 : ℂ) 1 := hqc (ball_mem_nhds 1 one_pos)
    filter_upwards [this] with z hz h
    rw [mem_ball, dist_eq_norm, show q z = -1 by linear_combination h] at hz
    norm_num at hz
  have hslopeφ : Tendsto (slope φ 0) (𝓝[≠] 0) (𝓝 (-(coeff f 2) * (1 * (1 + 1))⁻¹)) := by
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hev1, nhdsWithin_le_nhds ball_mem_nhds_zero]
      with z hz h1 hzb
    have hz0 : z ≠ 0 := hz
    have hqz := hq0 z
    rw [slope_def_field, hφ0, sub_zero, sub_zero, hφ, dslope_of_ne _ hz0, slope_def_field,
      sub_zero]
    simp only [k, hq00, inv_one]
    rw [← hsq z hzb]
    field_simp
    ring
  have hφd0 : HasDerivAt φ (deriv φ 0) 0 :=
    (hφd.differentiableAt ball_mem_nhds_zero).hasDerivAt
  have := tendsto_nhds_unique hφd0.tendsto_slope hslopeφ
  rw [coeff_one, this]
  ring

/-- **Bieberbach's theorem**: `|a₂| ≤ 2` for `f ∈ S`. -/
theorem bieberbach (hf : IsSchlicht f) : ‖coeff f 2‖ ≤ 2 := by
  obtain ⟨q, hqd, hq00, hq0, hsq, hev⟩ := exists_sqrt_transform hf
  have hkd : DifferentiableOn ℂ (fun z => (q z)⁻¹) (ball 0 1) := hqd.inv fun z _ => hq0 z
  have hφd : DifferentiableOn ℂ (dslope (fun z => (q z)⁻¹) 0) (ball 0 1) :=
    (Complex.differentiableOn_dslope ball_mem_nhds_zero).2 hkd
  have h := norm_coeff_one_le_one hφd (injOn_extMap_sqrtTransform hf hq00 hq0 hsq hev)
  rw [coeff_one_dslope_inv_sqrt hf hqd hq00 hq0 hsq hev, norm_neg, norm_div] at h
  simp at h
  linarith

/-- Bieberbach's bound is attained by the Koebe function. -/
theorem bieberbach_sharp : ∃ f, IsSchlicht f ∧ ‖coeff f 2‖ = 2 :=
  ⟨koebe, isSchlicht_koebe, by rw [coeff_two_koebe]; norm_num⟩

end MLC.Foundations.Koebe
