import Mlc.Foundations.FKoebeBieberbach
/-!
# The Koebe one-quarter theorem

**Theorem `koebe_quarter`** (Koebe 1907, Bieberbach 1916; Pommerenke, *Univalent functions*,
Cor. 1.4; Duren, Thm. 2.3): for `f ∈ S`, `f(𝔻) ⊇ {|w| < 1/4}`. The constant is sharp: the Koebe
function omits `-1/4` (`koebe_omits`).

Proof: if `f` omits `w`, then `F = w f/(w - f) ∈ S` (`isSchlicht_omit`) with
`a₂(F) = a₂(f) + 1/w` (`coeff_two_omit`), so Bieberbach's theorem gives
`1/|w| ≤ |a₂(F)| + |a₂(f)| ≤ 4`.

**Theorem `ball_subset_image`** (the rescaled form): if `ψ` is holomorphic and injective on the disc
`B(c, ρ)`, then `ψ(B(c, ρ)) ⊇ B(ψ(c), |ψ'(c)| ρ/4)`.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology

variable {f : ℂ → ℂ}

/-- The omitted-value transform `w f/(w - f)` of a function of class `S`. -/
theorem isSchlicht_omit (hf : IsSchlicht f) {w : ℂ} (hw : w ∉ f '' ball 0 1) :
    IsSchlicht fun z => w * f z / (w - f z) := by
  have hne : ∀ z ∈ ball (0 : ℂ) 1, w - f z ≠ 0 := fun z hz h =>
    hw ⟨z, hz, by linear_combination -h⟩
  have hw0 : w ≠ 0 := fun h => hw ⟨0, mem_ball_self one_pos, by rw [hf.map_zero, h]⟩
  have hd0 : HasDerivAt f 1 0 := by
    rw [← hf.deriv_zero]
    exact (hf.differentiableOn.differentiableAt ball_mem_nhds_zero).hasDerivAt
  refine ⟨?_, ?_, by simp [hf.map_zero], ?_⟩
  · exact (hf.differentiableOn.const_mul w).div (hf.differentiableOn.const_sub w) hne
  · intro z₁ h₁ z₂ h₂ h
    simp only at h
    have h1 := hne z₁ h₁
    have h2 := hne z₂ h₂
    rw [div_eq_div_iff h1 h2] at h
    have : w ^ 2 * (f z₁ - f z₂) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.1 h') hw0
    · exact hf.injOn h₁ h₂ (sub_eq_zero.1 h')
  · have h : HasDerivAt (fun z => w * f z / (w - f z)) _ 0 :=
      (hd0.const_mul w).div (hd0.const_sub w) (by rw [hf.map_zero, sub_zero]; exact hw0)
    rw [h.deriv, hf.map_zero]
    field_simp
    ring_nf

/-- `a₂(w f/(w - f)) = a₂(f) + 1/w`. -/
theorem coeff_two_omit (hf : IsSchlicht f) {w : ℂ} (hw : w ∉ f '' ball 0 1) :
    coeff (fun z => w * f z / (w - f z)) 2 = coeff f 2 + w⁻¹ := by
  have hF := isSchlicht_omit hf hw
  have hw0 : w ≠ 0 := fun h => hw ⟨0, mem_ball_self one_pos, by rw [hf.map_zero, h]⟩
  have haF : AnalyticAt ℂ (fun z => w * f z / (w - f z)) 0 :=
    hF.differentiableOn.analyticAt ball_mem_nhds_zero
  have ha : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt ball_mem_nhds_zero
  rw [← deriv_dslope_eq_coeff_two haF]
  have hform : dslope (fun z => w * f z / (w - f z)) 0 =ᶠ[𝓝 0]
      fun z => w * dslope f 0 z / (w - f z) := by
    filter_upwards with z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [dslope_same, hF.deriv_zero, dslope_same, hf.deriv_zero, hf.map_zero, sub_zero,
        mul_one, div_self hw0]
    · rw [dslope_of_ne _ hz, dslope_of_ne _ hz, slope_def_field, slope_def_field]
      simp only [hf.map_zero, sub_zero, mul_zero, zero_div]
      ring
  rw [hform.deriv_eq]
  have hd : HasDerivAt (dslope f 0) (coeff f 2) 0 := by
    rw [← deriv_dslope_eq_coeff_two ha]
    exact ((Complex.differentiableOn_dslope ball_mem_nhds_zero).2 hf.differentiableOn
      |>.differentiableAt ball_mem_nhds_zero).hasDerivAt
  have hd0 : HasDerivAt f 1 0 := by
    rw [← hf.deriv_zero]
    exact (hf.differentiableOn.differentiableAt ball_mem_nhds_zero).hasDerivAt
  have h : HasDerivAt (fun z => w * dslope f 0 z / (w - f z)) _ 0 :=
    (hd.const_mul w).div (hd0.const_sub w) (by rw [hf.map_zero, sub_zero]; exact hw0)
  rw [h.deriv, dslope_same, hf.deriv_zero, hf.map_zero, sub_zero]
  field_simp
  ring

/-- A function of class `S` takes every value `w` with `|w| < 1/4`: an omitted value has
`|w| ≥ 1/4`. -/
theorem quarter_le_norm_of_omit (hf : IsSchlicht f) {w : ℂ} (hw : w ∉ f '' ball 0 1) :
    1 / 4 ≤ ‖w‖ := by
  have hw0 : w ≠ 0 := fun h => hw ⟨0, mem_ball_self one_pos, by rw [hf.map_zero, h]⟩
  have h1 := bieberbach (isSchlicht_omit hf hw)
  rw [coeff_two_omit hf hw] at h1
  have h2 := bieberbach hf
  have h3 : ‖w⁻¹‖ ≤ 4 := by
    calc ‖w⁻¹‖ = ‖(coeff f 2 + w⁻¹) - coeff f 2‖ := by ring_nf
      _ ≤ ‖coeff f 2 + w⁻¹‖ + ‖coeff f 2‖ := norm_sub_le _ _
      _ ≤ 4 := by linarith
  rw [norm_inv] at h3
  have hpos : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [inv_le_iff_one_le_mul₀ hpos] at h3
  linarith

/-- **The Koebe one-quarter theorem.** -/
theorem koebe_quarter (hf : IsSchlicht f) : ball (0 : ℂ) (1 / 4) ⊆ f '' ball 0 1 := by
  intro w hw
  by_contra h
  have := quarter_le_norm_of_omit hf h
  rw [mem_ball_zero_iff] at hw
  linarith

/-- The constant `1/4` is sharp: the Koebe function omits `-1/4`. -/
theorem koebe_omits : (-1 / 4 : ℂ) ∉ koebe '' ball 0 1 := by
  rintro ⟨z, hz, h⟩
  have h1 := one_sub_ne_zero_of_mem_ball hz
  simp only [koebe] at h
  field_simp at h
  have : (z + 1) ^ 2 = 0 := by linear_combination h
  have hz1 : z = -1 := by linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 this
  rw [hz1, mem_ball_zero_iff, norm_neg, norm_one] at hz
  exact lt_irrefl _ hz

/-- The normalization `(ψ(c + ρ z) - ψ(c)) / (ρ ψ'(c))` of a univalent map of a disc is of class
`S`. -/
theorem isSchlicht_normalize {ψ : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hψ : DifferentiableOn ℂ ψ (ball c ρ)) (hinj : InjOn ψ (ball c ρ)) :
    IsSchlicht fun z => (ψ (c + ρ * z) - ψ c) / (ρ * deriv ψ c) := by
  have hd : deriv ψ c ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self hρ)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hmaps : ∀ z ∈ ball (0 : ℂ) 1, c + ρ * z ∈ ball c ρ := by
    intro z hz
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
    rw [mem_ball_zero_iff] at hz
    nlinarith
  have haff : ∀ z, HasDerivAt (fun z : ℂ => c + ρ * z) ρ z := fun z => by
    simpa using ((hasDerivAt_id z).const_mul (ρ : ℂ)).const_add c
  refine ⟨?_, ?_, by simp, ?_⟩
  · intro z hz
    have h1 := (hψ.differentiableAt (isOpen_ball.mem_nhds (hmaps z hz))).hasDerivAt.comp z (haff z)
    exact ((h1.sub_const (ψ c)).div_const _).differentiableAt.differentiableWithinAt
  · intro z₁ h₁ z₂ h₂ h
    simp only at h
    have h' : ψ (c + ρ * z₁) = ψ (c + ρ * z₂) := by
      field_simp at h
      linear_combination h
    have := hinj (hmaps z₁ h₁) (hmaps z₂ h₂) h'
    have : (ρ : ℂ) * (z₁ - z₂) = 0 := by linear_combination this
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hρc
    · exact sub_eq_zero.1 h0
  · have h0ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self (by norm_num)
    have hm0 : c + (ρ : ℂ) * 0 ∈ ball c ρ := hmaps 0 h0ball
    have hdiff0 : DifferentiableAt ℂ ψ (c + (ρ : ℂ) * 0) :=
      hψ.differentiableAt (isOpen_ball.mem_nhds hm0)
    have h1 := HasDerivAt.comp (h := fun z : ℂ => c + (ρ : ℂ) * z) (0 : ℂ) hdiff0.hasDerivAt (haff 0)
    simp only [mul_zero, add_zero] at h1
    have h2 : HasDerivAt (fun z => (ψ (c + ρ * z) - ψ c) / (ρ * deriv ψ c)) _ 0 :=
      (h1.sub_const (ψ c)).div_const _
    rw [h2.deriv]
    field_simp

/-- **Koebe's theorem for a univalent map of a disc**: `ψ(B(c, ρ)) ⊇ B(ψ(c), |ψ'(c)| ρ/4)`. -/
theorem ball_subset_image {ψ : ℂ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hψ : DifferentiableOn ℂ ψ (ball c ρ)) (hinj : InjOn ψ (ball c ρ)) :
    ball (ψ c) (‖deriv ψ c‖ * ρ / 4) ⊆ ψ '' ball c ρ := by
  have hd : deriv ψ c ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self hρ)
  have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hS := isSchlicht_normalize hρ hψ hinj
  intro w hw
  set v : ℂ := (w - ψ c) / (ρ * deriv ψ c) with hv
  have hv1 : v ∈ ball (0 : ℂ) (1 / 4) := by
    rw [mem_ball_zero_iff, hv, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hρ, div_lt_iff₀ (by positivity)]
    rw [mem_ball, dist_eq_norm] at hw
    linarith
  obtain ⟨z, hz, hfz⟩ := koebe_quarter hS hv1
  refine ⟨c + ρ * z, ?_, ?_⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hρ]
    rw [mem_ball_zero_iff] at hz
    nlinarith
  · simp only [hv] at hfz
    field_simp at hfz
    linear_combination hfz

end MLC.Foundations.Koebe
