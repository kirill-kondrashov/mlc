import Mlc.Foundations.FKoebeQuarter
/-!
# The Koebe transform and the basic distortion inequality

For `f ∈ S` and `ζ ∈ 𝔻` the **Koebe transform** (Pommerenke, *Univalent functions*, §1.3; Duren,
§2.3)
`T(z) = (f(σ(z)) - f(ζ)) / ((1 - |ζ|²) f'(ζ))`, `σ(z) = (z + ζ)/(1 + ζ̄ z)`,
belongs to `S` (`isSchlicht_koebeTransform`), and its second coefficient is
`a₂(T) = ((1 - |ζ|²) f''(ζ)/f'(ζ) - 2ζ̄)/2` (`coeff_two_koebeTransform`). With Bieberbach's
theorem this gives

**Theorem `norm_distortion_le`**: `|(1 - |ζ|²) f''(ζ)/f'(ζ) - 2ζ̄| ≤ 4`, equivalently
`|ζ f''(ζ)/f'(ζ) - 2|ζ|²/(1 - |ζ|²)| ≤ 4|ζ|/(1 - |ζ|²)` (`norm_distortion_le'`).

`mobius ζ` is the disc automorphism `σ`; `normSq_one_add_conj_mul_sub` is the identity
`|1 + ζ̄z|² - |z + ζ|² = (1 - |z|²)(1 - |ζ|²)`.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology

/-- The disc automorphism `σ_ζ(z) = (z + ζ)/(1 + ζ̄ z)`. -/
noncomputable def mobius (ζ z : ℂ) : ℂ := (z + ζ) / (1 + (starRingEnd ℂ) ζ * z)

lemma normSq_one_add_conj_mul_sub (ζ z : ℂ) :
    normSq (1 + (starRingEnd ℂ) ζ * z) - normSq (z + ζ) = (1 - normSq z) * (1 - normSq ζ) := by
  simp only [normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma one_add_conj_mul_ne_zero {ζ z : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 + (starRingEnd ℂ) ζ * z ≠ 0 := by
  intro h
  have h1 : ‖(starRingEnd ℂ) ζ * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    rw [mem_ball_zero_iff] at hζ hz
    nlinarith [norm_nonneg ζ, norm_nonneg z]
  rw [show (starRingEnd ℂ) ζ * z = -1 by linear_combination h, norm_neg, norm_one] at h1
  exact lt_irrefl _ h1

lemma mobius_mem_ball {ζ z : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    mobius ζ z ∈ ball (0 : ℂ) 1 := by
  have hne := one_add_conj_mul_ne_zero hζ hz
  rw [mem_ball_zero_iff] at hζ hz ⊢
  rw [mobius, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  have h := normSq_one_add_conj_mul_sub ζ z
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq] at h
  have hpos : 0 < (1 - ‖z‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg z, norm_nonneg ζ]
  have : ‖z + ζ‖ ^ 2 < ‖1 + (starRingEnd ℂ) ζ * z‖ ^ 2 := by linarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this

lemma injOn_mobius {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) : InjOn (mobius ζ) (ball 0 1) := by
  intro z₁ h₁ z₂ h₂ h
  have n1 := one_add_conj_mul_ne_zero hζ h₁
  have n2 := one_add_conj_mul_ne_zero hζ h₂
  simp only [mobius] at h
  rw [div_eq_div_iff n1 n2] at h
  have hD : 1 - (starRingEnd ℂ) ζ * ζ ≠ 0 := by
    rw [mul_comm, Complex.mul_conj]
    intro h'
    have : normSq ζ = 1 := by exact_mod_cast (by linear_combination -h' : (normSq ζ : ℂ) = 1)
    rw [Complex.normSq_eq_norm_sq] at this
    rw [mem_ball_zero_iff] at hζ
    nlinarith [norm_nonneg ζ]
  have : (z₁ - z₂) * (1 - (starRingEnd ℂ) ζ * ζ) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h' | h'
  · exact sub_eq_zero.1 h'
  · exact absurd h' hD

lemma hasDerivAt_mobius {ζ z : ℂ} (hne : 1 + (starRingEnd ℂ) ζ * z ≠ 0) :
    HasDerivAt (mobius ζ) ((1 - (starRingEnd ℂ) ζ * ζ) / (1 + (starRingEnd ℂ) ζ * z) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => w + ζ) 1 z := (hasDerivAt_id z).add_const ζ
  have h2 : HasDerivAt (fun w : ℂ => 1 + (starRingEnd ℂ) ζ * w) ((starRingEnd ℂ) ζ) z := by
    simpa using ((hasDerivAt_id z).const_mul ((starRingEnd ℂ) ζ)).const_add 1
  have h : HasDerivAt (mobius ζ) _ z := h1.div h2 hne
  convert h using 1
  field_simp
  ring

/-- The **Koebe transform** of `f` at `ζ`. -/
noncomputable def koebeTransform (f : ℂ → ℂ) (ζ : ℂ) (z : ℂ) : ℂ :=
  (f (mobius ζ z) - f ζ) / ((1 - (starRingEnd ℂ) ζ * ζ) * deriv f ζ)

variable {f : ℂ → ℂ}

lemma one_sub_conj_mul_self_ne_zero {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    1 - (starRingEnd ℂ) ζ * ζ ≠ 0 := by
  rw [mul_comm, Complex.mul_conj]
  intro h'
  have : normSq ζ = 1 := by exact_mod_cast (by linear_combination -h' : (normSq ζ : ℂ) = 1)
  rw [Complex.normSq_eq_norm_sq] at this
  rw [mem_ball_zero_iff] at hζ
  nlinarith [norm_nonneg ζ]

lemma hasDerivAt_koebeTransform (hf : IsSchlicht f) {ζ z : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    HasDerivAt (koebeTransform f ζ) (deriv f (mobius ζ z) *
      ((1 - (starRingEnd ℂ) ζ * ζ) / (1 + (starRingEnd ℂ) ζ * z) ^ 2) /
        ((1 - (starRingEnd ℂ) ζ * ζ) * deriv f ζ)) z := by
  have hm := hasDerivAt_mobius (one_add_conj_mul_ne_zero hζ hz)
  have hfd : HasDerivAt f (deriv f (mobius ζ z)) (mobius ζ z) :=
    (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (mobius_mem_ball hζ hz))).hasDerivAt
  exact ((hfd.comp z hm).sub_const (f ζ)).div_const _

/-- The Koebe transform belongs to `S`. -/
theorem isSchlicht_koebeTransform (hf : IsSchlicht f) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    IsSchlicht (koebeTransform f ζ) := by
  have hD := one_sub_conj_mul_self_ne_zero hζ
  have hf' := hf.deriv_ne_zero hζ
  refine ⟨fun z hz => (hasDerivAt_koebeTransform hf hζ hz).differentiableAt.differentiableWithinAt,
    ?_, ?_, ?_⟩
  · intro z₁ h₁ z₂ h₂ h
    simp only [koebeTransform] at h
    have h' : f (mobius ζ z₁) = f (mobius ζ z₂) := by
      have := mul_ne_zero hD hf'
      field_simp at h
      linear_combination h
    exact injOn_mobius hζ h₁ h₂ (hf.injOn (mobius_mem_ball hζ h₁) (mobius_mem_ball hζ h₂) h')
  · simp [koebeTransform, mobius]
  · rw [(hasDerivAt_koebeTransform hf hζ (mem_ball_self one_pos)).deriv]
    simp only [mul_zero, add_zero, one_pow, div_one]
    have : mobius ζ 0 = ζ := by simp [mobius]
    rw [this]
    field_simp

/-- **The second coefficient of the Koebe transform**:
`a₂(T) = ((1 - |ζ|²) f''(ζ)/f'(ζ) - 2ζ̄)/2`. -/
theorem coeff_two_koebeTransform (hf : IsSchlicht f) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    coeff (koebeTransform f ζ) 2 =
      ((1 - (starRingEnd ℂ) ζ * ζ) * deriv (deriv f) ζ / deriv f ζ - 2 * (starRingEnd ℂ) ζ) / 2 := by
  have hD := one_sub_conj_mul_self_ne_zero hζ
  have hf' := hf.deriv_ne_zero hζ
  set D := 1 - (starRingEnd ℂ) ζ * ζ
  set cz := (starRingEnd ℂ) ζ
  rw [coeff_two]
  have hev : deriv (koebeTransform f ζ) =ᶠ[𝓝 0] fun z =>
      deriv f (mobius ζ z) * (D / (1 + cz * z) ^ 2) / (D * deriv f ζ) := by
    filter_upwards [ball_mem_nhds_zero] with z hz
    exact (hasDerivAt_koebeTransform hf hζ hz).deriv
  rw [hev.deriv_eq]
  have hm0 := hasDerivAt_mobius (z := 0) (one_add_conj_mul_ne_zero hζ (mem_ball_self one_pos))
  have hmob0 : mobius ζ 0 = ζ := by simp [mobius]
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) ζ) ζ :=
    ((hf.differentiableOn.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
  have h1 : HasDerivAt (fun z => deriv f (mobius ζ z))
      (deriv (deriv f) ζ * (D / (1 + cz * 0) ^ 2)) 0 := by
    rw [← hmob0] at hdd
    have := hdd.comp (0 : ℂ) hm0
    rw [hmob0] at this
    exact this
  have hlin : HasDerivAt (fun z : ℂ => 1 + cz * z) cz 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).const_mul cz).const_add 1
  have h2 : HasDerivAt (fun z : ℂ => D / (1 + cz * z) ^ 2)
      ((0 * (1 + cz * 0) ^ 2 - D * ((2 : ℕ) * (1 + cz * 0) ^ (2 - 1) * cz)) /
        ((1 + cz * 0) ^ 2) ^ 2) 0 :=
    (hasDerivAt_const (0 : ℂ) D).div (hlin.pow 2) (by simp)
  have h3 : HasDerivAt (fun z => deriv f (mobius ζ z) * (D / (1 + cz * z) ^ 2) / (D * deriv f ζ))
      _ 0 := (h1.mul h2).div_const _
  rw [h3.deriv, hmob0]
  field_simp
  ring

/-- **The basic distortion inequality** `|(1 - |ζ|²) f''(ζ)/f'(ζ) - 2ζ̄| ≤ 4`. -/
theorem norm_distortion_le (hf : IsSchlicht f) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖(1 - (starRingEnd ℂ) ζ * ζ) * deriv (deriv f) ζ / deriv f ζ - 2 * (starRingEnd ℂ) ζ‖ ≤ 4 := by
  have h := bieberbach (isSchlicht_koebeTransform hf hζ)
  rw [coeff_two_koebeTransform hf hζ, norm_div] at h
  simp at h
  linarith

/-- **The distortion inequality** in the form
`|ζ f''(ζ)/f'(ζ) - 2|ζ|²/(1 - |ζ|²)| ≤ 4|ζ|/(1 - |ζ|²)`. -/
theorem norm_distortion_le' (hf : IsSchlicht f) {ζ : ℂ} (hζ : ζ ∈ ball (0 : ℂ) 1) :
    ‖ζ * deriv (deriv f) ζ / deriv f ζ - 2 * ‖ζ‖ ^ 2 / (1 - ‖ζ‖ ^ 2)‖ ≤
      4 * ‖ζ‖ / (1 - ‖ζ‖ ^ 2) := by
  have h := norm_distortion_le hf hζ
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
  have hpos : 0 < 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  have hconj : (starRingEnd ℂ) ζ * ζ = ((‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hD : (1 - (starRingEnd ℂ) ζ * ζ) = ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hconj]; push_cast; ring
  have hf' := hf.deriv_ne_zero hζ
  have hcast : (1 : ℂ) - (‖ζ‖ : ℂ) ^ 2 = ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hpos' : (1 : ℂ) - (‖ζ‖ : ℂ) ^ 2 ≠ 0 := by rw [hcast]; exact_mod_cast hpos.ne'
  have hzc : ζ * (starRingEnd ℂ) ζ = (‖ζ‖ : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have key : ζ * deriv (deriv f) ζ / deriv f ζ - 2 * ‖ζ‖ ^ 2 / (1 - ‖ζ‖ ^ 2) =
      (ζ / (1 - (‖ζ‖ : ℂ) ^ 2)) *
        ((1 - (starRingEnd ℂ) ζ * ζ) * deriv (deriv f) ζ / deriv f ζ - 2 * (starRingEnd ℂ) ζ) := by
    calc ζ * deriv (deriv f) ζ / deriv f ζ - 2 * ‖ζ‖ ^ 2 / (1 - ‖ζ‖ ^ 2)
        = ζ * deriv (deriv f) ζ / deriv f ζ - 2 * (ζ * (starRingEnd ℂ) ζ) / (1 - (‖ζ‖ : ℂ) ^ 2) := by
          rw [hzc]
      _ = (ζ / (1 - (‖ζ‖ : ℂ) ^ 2)) *
          ((1 - (‖ζ‖ : ℂ) ^ 2) * deriv (deriv f) ζ / deriv f ζ - 2 * (starRingEnd ℂ) ζ) := by
          field_simp
      _ = _ := by rw [hD]; push_cast; ring
  rw [key, norm_mul, norm_div, hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  calc ‖ζ‖ / (1 - ‖ζ‖ ^ 2) * _ ≤ ‖ζ‖ / (1 - ‖ζ‖ ^ 2) * 4 := by gcongr
    _ = 4 * ‖ζ‖ / (1 - ‖ζ‖ ^ 2) := by ring

end MLC.Foundations.Koebe
