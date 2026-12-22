import Mlc.Foundations.FKoebeInverse
/-!
# Consequences: the ratio `zf'/f`, discs in the image, and conformal maps of the disc

For `f ∈ S` and `|z| = r < 1`:

* **Theorem `norm_mul_deriv_div_bounds`** (Duren, Thm. 2.7): `(1 - r)/(1 + r) ≤ |z f'(z)/f(z)| ≤
  (1 + r)/(1 - r)` for `z ≠ 0`: the growth theorem applied to the Koebe transform at `-z`.
* **Theorem `ball_subset_image_ball`**: `f(B(0, r)) ⊇ B(0, r/(1 + r)²)` (the lower growth bound
  and Koebe's quarter theorem).

For a conformal map `ψ : 𝔻 → V` with `a = |ψ'(0)|` (`ψ` holomorphic and injective on `𝔻`):

* **Theorem `conformal_distortion`**: `a(1 - r)/(1 + r)³ ≤ |ψ'(z)| ≤ a(1 + r)/(1 - r)³`;
* **Theorem `conformal_growth`**: `a r/(1 + r)² ≤ |ψ(z) - ψ(0)| ≤ a r/(1 - r)²`;
* **Theorem `conformal_ball_subset_image_ball`**: `ψ(B(0, r)) ⊇ B(ψ(0), a r/(1 + r)²)`.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology

variable {f ψ : ℂ → ℂ}

/-- **The bounds on `zf'/f`** (Duren, Thm. 2.7). -/
theorem norm_mul_deriv_div_bounds (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) :
    (1 - ‖z‖) / (1 + ‖z‖) ≤ ‖z * deriv f z / f z‖ ∧ ‖z * deriv f z / f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  have hT := isSchlicht_koebeTransform hf hz
  have hmz : -z ∈ ball (0 : ℂ) 1 := neg_mem_ball hz
  have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hr0 : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hfz := hf.ne_zero hz hz0
  have hfd := hf.deriv_ne_zero hz
  have hmob : mobius z (-z) = 0 := by simp [mobius]
  have hconj : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hval : koebeTransform f z (-z) = -f z / (((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * deriv f z) := by
    rw [koebeTransform, hmob, hf.map_zero, zero_sub, hconj]
    push_cast
    ring
  have hpos : 0 < 1 - ‖z‖ ^ 2 := by nlinarith
  have hnorm : ‖koebeTransform f z (-z)‖ = ‖f z‖ / ((1 - ‖z‖ ^ 2) * ‖deriv f z‖) := by
    rw [hval, norm_div, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hup := norm_le hT hmz
  have hlo := norm_ge hT hmz
  rw [hnorm, norm_neg] at hup hlo
  have hratio : ‖z * deriv f z / f z‖ = ‖z‖ * ‖deriv f z‖ / ‖f z‖ := by
    rw [norm_div, norm_mul]
  have hfpos : 0 < ‖f z‖ := norm_pos_iff.2 hfz
  have hdpos : 0 < ‖deriv f z‖ := norm_pos_iff.2 hfd
  have h1r : 0 < 1 - ‖z‖ := by linarith
  have hsq : 1 - ‖z‖ ^ 2 = (1 - ‖z‖) * (1 + ‖z‖) := by ring
  rw [hratio]
  constructor
  · -- from `|f|/((1 - r²)|f'|) ≤ r/(1 - r)²`
    rw [div_le_iff₀ (by positivity), hsq] at hup
    rw [div_le_div_iff₀ (by positivity) hfpos]
    have : ‖f z‖ * (1 - ‖z‖) ≤ ‖z‖ * ((1 - ‖z‖) * (1 + ‖z‖) * ‖deriv f z‖) / (1 - ‖z‖) := by
      rw [div_eq_mul_inv] at hup ⊢
      have e : ‖z‖ * ((1 - ‖z‖) * (1 + ‖z‖) * ‖deriv f z‖) * (1 - ‖z‖)⁻¹ =
          ‖z‖ * ((1 - ‖z‖) ^ 2)⁻¹ * ((1 - ‖z‖) * (1 + ‖z‖) * ‖deriv f z‖) * (1 - ‖z‖) := by
        field_simp
      rw [e]
      nlinarith
    rw [le_div_iff₀ h1r] at this
    nlinarith
  · rw [le_div_iff₀ (by positivity), hsq] at hlo
    rw [div_le_div_iff₀ hfpos h1r]
    have e : ‖z‖ / (1 + ‖z‖) ^ 2 * ((1 - ‖z‖) * (1 + ‖z‖) * ‖deriv f z‖) =
        ‖z‖ * (1 - ‖z‖) * ‖deriv f z‖ / (1 + ‖z‖) := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)] at hlo
    nlinarith

/-- **A disc in the image**: `f(B(0, r)) ⊇ B(0, r/(1 + r)²)` for `f ∈ S`, `0 < r ≤ 1`. -/
theorem ball_subset_image_ball (hf : IsSchlicht f) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ball (0 : ℂ) (r / (1 + r) ^ 2) ⊆ f '' ball 0 r := by
  intro w hw
  have hq : r / (1 + r) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - r)]
  have hw4 : w ∈ ball (0 : ℂ) (1 / 4) := ball_subset_ball hq hw
  obtain ⟨z, hz, rfl⟩ := koebe_quarter hf hw4
  refine ⟨z, ?_, rfl⟩
  rw [mem_ball_zero_iff] at hw ⊢
  by_contra hzr
  push Not at hzr
  have hlo := norm_ge hf hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  -- `s ↦ s/(1 + s)²` is increasing on `[0, 1]`
  have hmono : r / (1 + r) ^ 2 ≤ ‖z‖ / (1 + ‖z‖) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hzr) (sub_nonneg.2 ((mul_le_of_le_one_left (norm_nonneg z) hr1).trans hz1.le)),
      norm_nonneg z]
  linarith

/-- The normalization of a conformal map of the disc and its derivative. -/
lemma deriv_normalize_disc (hψ : DifferentiableOn ℂ ψ (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun w => (ψ w - ψ 0) / deriv ψ 0) z = deriv ψ z / deriv ψ 0 := by
  have h := ((hψ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.sub_const (ψ 0)).div_const
    (deriv ψ 0)
  exact h.deriv

/-- **Koebe distortion for a conformal map of the disc.** -/
theorem conformal_distortion (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hinj : InjOn ψ (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv ψ 0‖ * ((1 - ‖z‖) / (1 + ‖z‖) ^ 3) ≤ ‖deriv ψ z‖ ∧
      ‖deriv ψ z‖ ≤ ‖deriv ψ 0‖ * ((1 + ‖z‖) / (1 - ‖z‖) ^ 3) := by
  have hS := isSchlicht_normalize_disc hψ hinj
  have hd : deriv ψ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self one_pos)
  have hp : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 hd
  have h1 := norm_deriv_ge hS hz
  have h2 := norm_deriv_le hS hz
  rw [deriv_normalize_disc hψ hz, norm_div] at h1 h2
  constructor
  · rw [le_div_iff₀ hp] at h1
    linarith
  · rw [div_le_iff₀ hp] at h2
    linarith

/-- **Koebe growth for a conformal map of the disc.** -/
theorem conformal_growth (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hinj : InjOn ψ (ball 0 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv ψ 0‖ * (‖z‖ / (1 + ‖z‖) ^ 2) ≤ ‖ψ z - ψ 0‖ ∧
      ‖ψ z - ψ 0‖ ≤ ‖deriv ψ 0‖ * (‖z‖ / (1 - ‖z‖) ^ 2) := by
  have hS := isSchlicht_normalize_disc hψ hinj
  have hd : deriv ψ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self one_pos)
  have hp : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 hd
  have h1 := norm_ge hS hz
  have h2 := norm_le hS hz
  simp only [norm_div] at h1 h2
  constructor
  · rw [le_div_iff₀ hp] at h1
    linarith
  · rw [div_le_iff₀ hp] at h2
    linarith

/-- **A disc in the image of a conformal map**: `ψ(B(0, r)) ⊇ B(ψ(0), |ψ'(0)| r/(1 + r)²)`. -/
theorem conformal_ball_subset_image_ball (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ball (ψ 0) (‖deriv ψ 0‖ * (r / (1 + r) ^ 2)) ⊆ ψ '' ball 0 r := by
  have hS := isSchlicht_normalize_disc hψ hinj
  have hd : deriv ψ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self one_pos)
  have hp : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 hd
  intro w hw
  have hv : (w - ψ 0) / deriv ψ 0 ∈ ball (0 : ℂ) (r / (1 + r) ^ 2) := by
    rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ hp]
    rw [mem_ball, dist_eq_norm] at hw
    linarith
  obtain ⟨z, hz, hfz⟩ := ball_subset_image_ball hS hr0 hr1 hv
  refine ⟨z, hz, ?_⟩
  simp only at hfz
  field_simp at hfz
  linear_combination hfz

end MLC.Foundations.Koebe
