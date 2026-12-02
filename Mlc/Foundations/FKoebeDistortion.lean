import Mlc.Foundations.FKoebeTransform
/-!
# The Koebe distortion and growth theorems

For `f ∈ S` and `|z| = r < 1` (Pommerenke, *Univalent functions*, Thm. 1.6; Duren, Thms. 2.5–2.6):

* **Theorem `norm_deriv_le`** (distortion, upper): `|f'(z)| ≤ (1 + r)/(1 - r)³`;
* **Theorem `norm_deriv_ge`** (distortion, lower): `|f'(z)| ≥ (1 - r)/(1 + r)³`;
* **Theorem `norm_le`** (growth, upper): `|f(z)| ≤ r/(1 - r)²`.

All are sharp for the Koebe function. The proof integrates the distortion inequality
`|ζ f''/f' - 2r²/(1 - r²)| ≤ 4r/(1 - r²)` (`FKoebeTransform.lean`) along the radius: with
`F(t) = f'(t u)`, `|u| = 1`, `d/dt log|F(t)| = Re(u f''(tu)/f'(tu)) ∈ [(2t-4)/(1-t²), (2t+4)/(1-t²)]`
(`hasDerivAt_log_norm`, `re_logDeriv_bounds`), and Mathlib's comparison theorem
(`image_le_of_deriv_right_le_deriv_boundary`) bounds `log|f'|`; the growth bound follows from the
bound on `|f'|` and `image_norm_le_of_norm_deriv_right_le_deriv_boundary`.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology

/-- The derivative of `log |F|` for a nonvanishing complex function `F` of a real variable is
`Re(F'/F)`. -/
theorem hasDerivAt_log_norm {F : ℝ → ℂ} {F' : ℂ} {t : ℝ} (hF : HasDerivAt F F' t)
    (hne : F t ≠ 0) : HasDerivAt (fun s => Real.log ‖F s‖) ((F' / F t).re) t := by
  have hre : HasDerivAt (fun s => (F s).re) F'.re t := by
    simpa using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hF
  have him : HasDerivAt (fun s => (F s).im) F'.im t := by
    simpa using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hF
  have hn : HasDerivAt (fun s => (F s).re ^ 2 + (F s).im ^ 2)
      ((2 : ℕ) * (F t).re ^ (2 - 1) * F'.re + (2 : ℕ) * (F t).im ^ (2 - 1) * F'.im) t :=
    (hre.pow 2).add (him.pow 2)
  have hpos : 0 < (F t).re ^ 2 + (F t).im ^ 2 := by
    have := Complex.normSq_pos.2 hne
    rw [Complex.normSq_apply] at this
    nlinarith
  have hlog := (hn.log hpos.ne').div_const 2
  have heq : (fun s => Real.log ‖F s‖) = fun s => Real.log ((F s).re ^ 2 + (F s).im ^ 2) / 2 := by
    ext s
    rw [show (F s).re ^ 2 + (F s).im ^ 2 = ‖F s‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring,
      Real.log_pow]
    push_cast
    ring
  rw [heq]
  convert hlog using 1
  rw [Complex.div_re, Complex.normSq_apply]
  field_simp
  ring

variable {f : ℂ → ℂ}

/-- Bounds on the radial logarithmic derivative: for `|u| = 1`, `0 ≤ t < 1`,
`(2t - 4)/(1 - t²) ≤ Re(u f''(tu)/f'(tu)) ≤ (2t + 4)/(1 - t²)`. -/
theorem re_logDeriv_bounds (hf : IsSchlicht f) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    (2 * t - 4) / (1 - t ^ 2) ≤ (u * deriv (deriv f) (t * u) / deriv f (t * u)).re ∧
      (u * deriv (deriv f) (t * u) / deriv f (t * u)).re ≤ (2 * t + 4) / (1 - t ^ 2) := by
  have hζ : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0]
    exact ht1
  have h := norm_distortion_le hf hζ
  set X := (1 - (starRingEnd ℂ) (t * u) * (t * u)) * deriv (deriv f) (t * u) / deriv f (t * u) -
    2 * (starRingEnd ℂ) (t * u)
  have huc : u * (starRingEnd ℂ) u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  have hXre : (u * X).re = (1 - t ^ 2) * (u * deriv (deriv f) (t * u) / deriv f (t * u)).re - 2 * t := by
    have e : u * X = ((1 - t ^ 2 : ℝ) : ℂ) * (u * deriv (deriv f) (t * u) / deriv f (t * u)) -
        ((2 * t : ℝ) : ℂ) := by
      simp only [X, map_mul, Complex.conj_ofReal]
      have : (starRingEnd ℂ) u * u = 1 := by rw [mul_comm]; exact huc
      push_cast
      linear_combination (-(t : ℂ) ^ 2 * u * deriv (deriv f) (t * u) / deriv f (t * u) -
        2 * t) * this
    rw [e, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re]
  have hbound : |(u * X).re| ≤ 4 := by
    calc |(u * X).re| ≤ ‖u * X‖ := Complex.abs_re_le_norm _
      _ = ‖X‖ := by rw [norm_mul, hu, one_mul]
      _ ≤ 4 := h
  rw [hXre] at hbound
  rw [abs_le] at hbound
  constructor
  · rw [div_le_iff₀ hpos]
    linarith
  · rw [le_div_iff₀ hpos]
    linarith

lemma hasDerivAt_radial_deriv (hf : IsSchlicht f) {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t < 1) :
    HasDerivAt (fun s : ℝ => deriv f (s * u)) (u * deriv (deriv f) (t * u)) t := by
  have hζ : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht0]
    exact ht1
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) (t * u)) (t * u) :=
    ((hf.differentiableOn.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ => w * u) u (t : ℂ) := by
    simpa using (hasDerivAt_id (t : ℂ)).mul_const u
  have := (hdd.comp (t : ℂ) hlin).comp_ofReal
  simpa [mul_comm] using this

lemma radial_mem_ball {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ht0]
  exact ht1

/-- The two-sided radial bound on `log |f'|`. -/
theorem log_norm_deriv_bounds (hf : IsSchlicht f) {u : ℂ} (hu : ‖u‖ = 1) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) :
    Real.log (1 - r) - 3 * Real.log (1 + r) ≤ Real.log ‖deriv f (r * u)‖ ∧
      Real.log ‖deriv f (r * u)‖ ≤ Real.log (1 + r) - 3 * Real.log (1 - r) := by
  have hne : ∀ t ∈ Icc (0 : ℝ) r, deriv f ((t : ℂ) * u) ≠ 0 := fun t ht =>
    hf.deriv_ne_zero (radial_mem_ball hu ht.1 (ht.2.trans_lt hr1))
  have hD : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt (fun s : ℝ => Real.log ‖deriv f (s * u)‖)
      ((u * deriv (deriv f) (t * u) / deriv f (t * u)).re) t := fun t ht =>
    hasDerivAt_log_norm (hasDerivAt_radial_deriv hf hu ht.1 (ht.2.trans_lt hr1)) (hne t ht)
  have hcont : ContinuousOn (fun s : ℝ => Real.log ‖deriv f (s * u)‖) (Icc 0 r) := fun t ht =>
    (hD t ht).continuousAt.continuousWithinAt
  have h0 : Real.log ‖deriv f ((0 : ℝ) * u)‖ = 0 := by
    simp [hf.deriv_zero]
  have hIco : ∀ t ∈ Ico (0 : ℝ) r, t ∈ Icc (0 : ℝ) r := fun t ht => Ico_subset_Icc_self ht
  have hB1 : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt (fun s => Real.log (1 + s) - 3 * Real.log (1 - s))
      (1 / (1 + t) + 3 / (1 - t)) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have := (((hasDerivAt_id t).const_add 1).log h1.ne').sub
      ((((hasDerivAt_id t).const_sub 1).log h2.ne').const_mul 3)
    convert this using 1
    simp
    ring
  have hB2 : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt (fun s => -Real.log (1 - s) + 3 * Real.log (1 + s))
      (1 / (1 - t) + 3 / (1 + t)) t := by
    intro t ht
    have h1 : 0 < 1 + t := by linarith [ht.1]
    have h2 : 0 < 1 - t := by linarith [ht.2]
    have := ((((hasDerivAt_id t).const_sub 1).log h2.ne').neg).add
      ((((hasDerivAt_id t).const_add 1).log h1.ne').const_mul 3)
    convert this using 1
    simp
    ring
  have hrmem : r ∈ Icc (0 : ℝ) r := ⟨hr0, le_rfl⟩
  constructor
  · -- lower bound via `-log|f'|`
    have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := r)
      (f := fun s : ℝ => -Real.log ‖deriv f (s * u)‖)
      (f' := fun t => -(u * deriv (deriv f) (t * u) / deriv f (t * u)).re)
      (B := fun s => -Real.log (1 - s) + 3 * Real.log (1 + s))
      (B' := fun t => 1 / (1 - t) + 3 / (1 + t)) hcont.neg
      (fun t ht => (hD t (hIco t ht)).neg.hasDerivWithinAt) (by simp [hf.deriv_zero])
      (fun t ht => (hB2 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hB2 t (hIco t ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht1 : t < 1 := ht.2.trans hr1
        obtain ⟨hlo, -⟩ := re_logDeriv_bounds hf hu ht.1 ht1
        have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1]
        have e : 1 / (1 - t) + 3 / (1 + t) = -((2 * t - 4) / (1 - t ^ 2)) := by
          have h1 : 1 - t ≠ 0 := by linarith
          have h2 : 1 + t ≠ 0 := by linarith [ht.1]
          have h3 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1]
          field_simp
          ring
        simp only
        rw [e]
        linarith) hrmem
    simp only at this
    linarith
  · have := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := r)
      (f := fun s : ℝ => Real.log ‖deriv f (s * u)‖)
      (f' := fun t => (u * deriv (deriv f) (t * u) / deriv f (t * u)).re)
      (B := fun s => Real.log (1 + s) - 3 * Real.log (1 - s))
      (B' := fun t => 1 / (1 + t) + 3 / (1 - t)) hcont
      (fun t ht => (hD t (hIco t ht)).hasDerivWithinAt) (by simp [hf.deriv_zero])
      (fun t ht => (hB1 t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hB1 t (hIco t ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht1 : t < 1 := ht.2.trans hr1
        obtain ⟨-, hhi⟩ := re_logDeriv_bounds hf hu ht.1 ht1
        have e : 1 / (1 + t) + 3 / (1 - t) = (2 * t + 4) / (1 - t ^ 2) := by
          have h1 : 1 - t ≠ 0 := by linarith
          have h2 : 1 + t ≠ 0 := by linarith [ht.1]
          have h3 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1]
          field_simp
          ring
        simp only
        rw [e]
        exact hhi) hrmem
    simpa using this

lemma exists_unit_mul {z : ℂ} (hz : z ≠ 0) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = (‖z‖ : ℂ) * u := by
  refine ⟨z / ‖z‖, ?_, ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hz)]
  · have : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
    field_simp

/-- **Koebe distortion theorem, upper bound**: `|f'(z)| ≤ (1 + r)/(1 - r)³`, `r = |z|`. -/
theorem norm_deriv_le (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3 := by
  have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.deriv_zero]
  obtain ⟨u, hu, hzu⟩ := exists_unit_mul hz0
  have h := (log_norm_deriv_bounds hf hu (norm_nonneg z) hr1).2
  rw [← hzu] at h
  have hpos : 0 < 1 - ‖z‖ := by linarith
  have hne := hf.deriv_ne_zero hz
  have e : Real.log (1 + ‖z‖) - 3 * Real.log (1 - ‖z‖) = Real.log ((1 + ‖z‖) / (1 - ‖z‖) ^ 3) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [e] at h
  exact (Real.log_le_log_iff (norm_pos_iff.2 hne) (by positivity)).1 h

/-- **Koebe distortion theorem, lower bound**: `|f'(z)| ≥ (1 - r)/(1 + r)³`, `r = |z|`. -/
theorem norm_deriv_ge (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ := by
  have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.deriv_zero]
  obtain ⟨u, hu, hzu⟩ := exists_unit_mul hz0
  have h := (log_norm_deriv_bounds hf hu (norm_nonneg z) hr1).1
  rw [← hzu] at h
  have hpos : 0 < 1 - ‖z‖ := by linarith
  have hne := hf.deriv_ne_zero hz
  have e : Real.log (1 - ‖z‖) - 3 * Real.log (1 + ‖z‖) = Real.log ((1 - ‖z‖) / (1 + ‖z‖) ^ 3) := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [e] at h
  exact (Real.log_le_log_iff (by positivity) (norm_pos_iff.2 hne)).1 h

/-- **Koebe growth theorem, upper bound**: `|f(z)| ≤ r/(1 - r)²`, `r = |z|`. -/
theorem norm_le (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 := by
  have hr1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  rcases eq_or_ne z 0 with rfl | hz0
  · simp [hf.map_zero]
  obtain ⟨u, hu, hzu⟩ := exists_unit_mul hz0
  set r := ‖z‖
  have hD : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt (fun s : ℝ => f (s * u)) (u * deriv f (t * u)) t := by
    intro t ht
    have hζ := radial_mem_ball hu ht.1 (ht.2.trans_lt hr1)
    have hfd : HasDerivAt f (deriv f (t * u)) (t * u) :=
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ => w * u) u (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const u
    have := (hfd.comp (t : ℂ) hlin).comp_ofReal
    simpa [mul_comm] using this
  -- the comparison function `t/(1 - t)²` on a neighbourhood of `[0, r]`
  set B : ℝ → ℝ := fun t => t / (1 - t) ^ 2 with hB
  set B' : ℝ → ℝ := fun t => (1 + t) / (1 - t) ^ 3 with hB'
  have hBd : ∀ t, t < 1 → HasDerivAt B (B' t) t := by
    intro t ht
    have h1 : (1 - t) ≠ 0 := by linarith
    have h : HasDerivAt (fun s : ℝ => s / (1 - s) ^ 2) _ t :=
      (hasDerivAt_id' t).div (((hasDerivAt_id' t).const_sub 1).pow 2) (pow_ne_zero 2 h1)
    convert h using 1
    simp only [B']
    field_simp
    ring
  have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 0) (b := r)
    (f := fun s : ℝ => f (s * u)) (f' := fun t => u * deriv f (t * u)) (B := B) (B' := B')
    (fun t ht => (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hD t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (by simp [hf.map_zero, B])
    (fun t ht => (hBd t (ht.2.trans_lt hr1)).continuousAt.continuousWithinAt)
    (fun t ht => (hBd t (ht.2.trans hr1)).hasDerivWithinAt)
    (fun t ht => by
      have hζ := radial_mem_ball hu ht.1 (ht.2.trans hr1)
      have h := norm_deriv_le hf hζ
      have hn : ‖(t : ℂ) * u‖ = t := by
        rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      rw [hn] at h
      rw [norm_mul, hu, one_mul]
      exact h) ⟨norm_nonneg z, le_rfl⟩
  simp only [B] at this
  rw [← hzu] at this
  exact this

end MLC.Foundations.Koebe
