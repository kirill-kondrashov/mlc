import Mlc.Foundations.FKoebeConformal
/-!
# Koebe's distortion theorem on an arbitrary disc

For `ψ` holomorphic and injective on a disc `B(c, R)` with `a = |ψ'(c)|`, and `0 ≤ t < 1`:

* **Theorem `disc_distortion`**: for `|z - c| = tR`,
  `a(1 - t)/(1 + t)³ ≤ |ψ'(z)| ≤ a(1 + t)/(1 - t)³`.
* **Theorem `disc_distortion_ratio`** (the form used for univalent pull-backs with "Koebe space"):
  for `z, w ∈ B̄(c, tR)`, `|ψ'(z)| ≤ ((1 + t)/(1 - t))⁴ |ψ'(w)|`.
* **Theorem `disc_shape`**: `B(ψ(c), a tR/(1 + t)²) ⊆ ψ(B(c, tR))` and
  `ψ(B̄(c, tR)) ⊆ B̄(ψ(c), a tR/(1 - t)²)`; the image of the smaller disc is round up to the factor
  `((1 + t)/(1 - t))²`.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology

variable {ψ : ℂ → ℂ} {c : ℂ} {R : ℝ}

lemma affine_mem_ball (hR : 0 < R) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    c + (R : ℂ) * z ∈ ball c R := by
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hR]
  rw [mem_ball_zero_iff] at hz
  nlinarith

lemma deriv_normalize (hR : 0 < R) (hψ : DifferentiableOn ℂ ψ (ball c R)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv (fun z => (ψ (c + R * z) - ψ c) / (R * deriv ψ c)) z =
      deriv ψ (c + R * z) / deriv ψ c := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have haff : HasDerivAt (fun z : ℂ => c + R * z) R z := by
    simpa using ((hasDerivAt_id z).const_mul (R : ℂ)).const_add c
  have h1 := (hψ.differentiableAt (isOpen_ball.mem_nhds (affine_mem_ball hR hz))).hasDerivAt.comp
    z haff
  have h2 : HasDerivAt (fun z => (ψ (c + R * z) - ψ c) / (R * deriv ψ c)) _ z :=
    (h1.sub_const (ψ c)).div_const _
  rw [h2.deriv]
  by_cases hd : deriv ψ c = 0
  · simp [hd]
  · field_simp

/-- The point `z` of `B(c, R)` as `c + R ζ` with `|ζ| = |z - c|/R < 1`. -/
lemma exists_preimage_affine (hR : 0 < R) {z : ℂ} (hz : z ∈ ball c R) :
    ∃ ζ ∈ ball (0 : ℂ) 1, z = c + R * ζ ∧ ‖ζ‖ = ‖z - c‖ / R := by
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  refine ⟨(z - c) / R, ?_, by field_simp; ring, ?_⟩
  · rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
      div_lt_one hR]
    rwa [mem_ball, dist_eq_norm] at hz
  · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]

/-- **Koebe distortion on a disc.** -/
theorem disc_distortion (hR : 0 < R) (hψ : DifferentiableOn ℂ ψ (ball c R))
    (hinj : InjOn ψ (ball c R)) {z : ℂ} (hz : z ∈ ball c R) :
    ‖deriv ψ c‖ * ((1 - ‖z - c‖ / R) / (1 + ‖z - c‖ / R) ^ 3) ≤ ‖deriv ψ z‖ ∧
      ‖deriv ψ z‖ ≤ ‖deriv ψ c‖ * ((1 + ‖z - c‖ / R) / (1 - ‖z - c‖ / R) ^ 3) := by
  have hS := isSchlicht_normalize hR hψ hinj
  have hd : deriv ψ c ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self hR)
  have hp : 0 < ‖deriv ψ c‖ := norm_pos_iff.2 hd
  obtain ⟨ζ, hζ, rfl, hn⟩ := exists_preimage_affine hR hz
  have h1 := norm_deriv_ge hS hζ
  have h2 := norm_deriv_le hS hζ
  rw [deriv_normalize hR hψ hζ, norm_div, hn] at h1 h2
  constructor
  · rw [le_div_iff₀ hp] at h1
    linarith
  · rw [div_le_iff₀ hp] at h2
    linarith

/-- **The distortion ratio**: for `z, w ∈ B̄(c, tR)`, `|ψ'(z)| ≤ ((1 + t)/(1 - t))⁴ |ψ'(w)|`. -/
theorem disc_distortion_ratio (hR : 0 < R) (hψ : DifferentiableOn ℂ ψ (ball c R))
    (hinj : InjOn ψ (ball c R)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {z w : ℂ}
    (hz : z ∈ closedBall c (t * R)) (hw : w ∈ closedBall c (t * R)) :
    ‖deriv ψ z‖ ≤ ((1 + t) / (1 - t)) ^ 4 * ‖deriv ψ w‖ := by
  have hd : deriv ψ c ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self hR)
  have hp : 0 < ‖deriv ψ c‖ := norm_pos_iff.2 hd
  have hsub : closedBall c (t * R) ⊆ ball c R :=
    closedBall_subset_ball (by nlinarith)
  have htz : ‖z - c‖ / R ≤ t := by
    rw [div_le_iff₀ hR]; rw [mem_closedBall, dist_eq_norm] at hz; exact hz
  have htw : ‖w - c‖ / R ≤ t := by
    rw [div_le_iff₀ hR]; rw [mem_closedBall, dist_eq_norm] at hw; exact hw
  have hsz : 0 ≤ ‖z - c‖ / R := by positivity
  have hsw : 0 ≤ ‖w - c‖ / R := by positivity
  obtain ⟨-, hzup⟩ := disc_distortion hR hψ hinj (hsub hz)
  obtain ⟨hwlo, -⟩ := disc_distortion hR hψ hinj (hsub hw)
  set s := ‖z - c‖ / R
  set u := ‖w - c‖ / R
  have h1t : 0 < 1 - t := by linarith
  -- monotonicity of the two Koebe functions
  have hup : (1 + s) / (1 - s) ^ 3 ≤ (1 + t) / (1 - t) ^ 3 := by
    have h1s : 0 < 1 - s := by linarith
    calc (1 + s) / (1 - s) ^ 3 ≤ (1 + t) / (1 - s) ^ 3 := by gcongr
      _ ≤ (1 + t) / (1 - t) ^ 3 := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity)
        exact pow_le_pow_left₀ h1t.le (by linarith) 3
  have hlo : (1 - t) / (1 + t) ^ 3 ≤ (1 - u) / (1 + u) ^ 3 := by
    calc (1 - t) / (1 + t) ^ 3 ≤ (1 - u) / (1 + t) ^ 3 := by gcongr
      _ ≤ (1 - u) / (1 + u) ^ 3 := by
        apply div_le_div_of_nonneg_left (by linarith) (by positivity)
        exact pow_le_pow_left₀ (by linarith) (by linarith) 3
  have hA : ‖deriv ψ z‖ ≤ ‖deriv ψ c‖ * ((1 + t) / (1 - t) ^ 3) :=
    hzup.trans (by gcongr)
  have hB : ‖deriv ψ c‖ * ((1 - t) / (1 + t) ^ 3) ≤ ‖deriv ψ w‖ :=
    le_trans (by gcongr) hwlo
  have e : ((1 + t) / (1 - t)) ^ 4 * (‖deriv ψ c‖ * ((1 - t) / (1 + t) ^ 3)) =
      ‖deriv ψ c‖ * ((1 + t) / (1 - t) ^ 3) := by
    field_simp
  calc ‖deriv ψ z‖ ≤ ‖deriv ψ c‖ * ((1 + t) / (1 - t) ^ 3) := hA
    _ = ((1 + t) / (1 - t)) ^ 4 * (‖deriv ψ c‖ * ((1 - t) / (1 + t) ^ 3)) := e.symm
    _ ≤ ((1 + t) / (1 - t)) ^ 4 * ‖deriv ψ w‖ := by gcongr

/-- **The shape of the image of a smaller disc.** -/
theorem disc_shape (hR : 0 < R) (hψ : DifferentiableOn ℂ ψ (ball c R))
    (hinj : InjOn ψ (ball c R)) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ball (ψ c) (‖deriv ψ c‖ * R * (t / (1 + t) ^ 2)) ⊆ ψ '' ball c (t * R) ∧
      ψ '' closedBall c (t * R) ⊆ closedBall (ψ c) (‖deriv ψ c‖ * R * (t / (1 - t) ^ 2)) := by
  have hS := isSchlicht_normalize hR hψ hinj
  have hd : deriv ψ c ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self hR)
  have hp : 0 < ‖deriv ψ c‖ := norm_pos_iff.2 hd
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hnR : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  constructor
  · intro w hw
    have hv : (w - ψ c) / (R * deriv ψ c) ∈ ball (0 : ℂ) (t / (1 + t) ^ 2) := by
      rw [mem_ball_zero_iff, norm_div, norm_mul, hnR, div_lt_iff₀ (by positivity)]
      rw [mem_ball, dist_eq_norm] at hw
      linarith
    obtain ⟨ζ, hζ, hfζ⟩ := ball_subset_image_ball hS ht0 ht1.le hv
    refine ⟨c + R * ζ, ?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hnR]
      rw [mem_ball_zero_iff] at hζ
      nlinarith
    · simp only at hfζ
      field_simp at hfζ
      linear_combination hfζ
  · rintro _ ⟨z, hz, rfl⟩
    have hsub : closedBall c (t * R) ⊆ ball c R := closedBall_subset_ball (by nlinarith)
    obtain ⟨ζ, hζ, rfl, hn⟩ := exists_preimage_affine hR (hsub hz)
    have h := norm_le hS hζ
    simp only [norm_div, norm_mul, hnR] at h
    have hζt : ‖ζ‖ ≤ t := by
      rw [hn, div_le_iff₀ hR]
      rw [mem_closedBall, dist_eq_norm] at hz
      exact hz
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
    have hmono : ‖ζ‖ / (1 - ‖ζ‖) ^ 2 ≤ t / (1 - t) ^ 2 := by
      have h1 : 0 < 1 - t := by linarith
      calc ‖ζ‖ / (1 - ‖ζ‖) ^ 2 ≤ t / (1 - ‖ζ‖) ^ 2 := by gcongr
        _ ≤ t / (1 - t) ^ 2 := by
          apply div_le_div_of_nonneg_left ht0.le (by positivity)
          exact pow_le_pow_left₀ h1.le (by linarith) 2
    rw [mem_closedBall, dist_eq_norm]
    rw [div_le_iff₀ (by positivity)] at h
    calc ‖ψ (c + R * ζ) - ψ c‖ ≤ ‖ζ‖ / (1 - ‖ζ‖) ^ 2 * (R * ‖deriv ψ c‖) := h
      _ ≤ t / (1 - t) ^ 2 * (R * ‖deriv ψ c‖) := by gcongr
      _ = ‖deriv ψ c‖ * R * (t / (1 - t) ^ 2) := by ring

end MLC.Foundations.Koebe
