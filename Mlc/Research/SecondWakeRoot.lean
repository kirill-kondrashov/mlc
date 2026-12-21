import Mlc.Research.HalfRootRays

/-!
# The ray `5/12` lands at the real root of `c³ + 2c² + 2c + 2`

The landing point of the ray `5/12` lies in the wake of the `1/2`-limb (it is not the root `-3/4`,
`neg_three_quarters_not_mem_rayAccum_five_twelfths`). Its candidates are `-2`, `±i` and the roots of
`c³ + c² - c + 1` and `c³ + 2c² + 2c + 2` (`rayAccum_five_twelfths_cases'`). Each non-real candidate is the
landing point of a ray from outside the `1/2`-limb, so the landing point is real; on the real axis it is left
of `-3/4` (the segment `(-3/4, 1/4]` is outside the wake), and `real_five_twelfths_landing` identifies it.

* `eq_or_eq_conj_of_roots_real_cubic`: two non-real roots of a real monic cubic are equal or mirror images.
* `sixth_lands_at_pm_I`: the ray `1/6` lands at `i` or `-i`.
* `quarter_lands_nonreal`: the ray `1/4` lands at a non-real root of `c³ + 2c² + 2c + 2`.
* `one_twelfth_lands_nonreal`: the ray `1/12` lands at a non-real root of `c³ + c² - c + 1`. The other
  non-real candidates are landing points of the rays `1/6`, `1/4` or of their mirror images; a common
  landing point with `1/6` or `1/4` would give a wake that separates the rays `1/15`, `2/15`
  (`fifteenths_land_together`), and one with `5/6` or `3/4` would be real (`mem_realSeg_of_land_together`).
* `five_twelfths_lands_real`: **the rays `5/12` and `7/12` land together at the real root
  `x ≈ -1.5437` of `c³ + 2c² + 2c + 2`**, with `-2 < x < -3/4`.

By hand: the classical landing of a preperiodic parameter ray at a Misiurewicz parameter, for the angle
`5/12`, by wakes and elimination. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

/-! ## Algebra -/

/-- **Two non-real roots of a real monic cubic are equal or mirror images**: otherwise, with the mirror image,
they would be three roots with a real sum. -/
lemma eq_or_eq_conj_of_roots_real_cubic {p q r : ℝ} {x y : ℂ}
    (hx : x ^ 3 + p * x ^ 2 + q * x + r = 0) (hy : y ^ 3 + p * y ^ 2 + q * y + r = 0)
    (hxi : x.im ≠ 0) (hyi : y.im ≠ 0) : y = x ∨ y = conj x := by
  by_contra hne
  simp only [not_or] at hne
  have hc : conj x ^ 3 + p * conj x ^ 2 + q * conj x + r = 0 := by
    have := congrArg conj hx
    simp only [map_add, map_mul, map_pow, Complex.conj_ofReal, map_zero] at this
    exact this
  have g1 : y ^ 2 + x * y + x ^ 2 + p * (y + x) + q = 0 := by
    have : (y - x) * (y ^ 2 + x * y + x ^ 2 + p * (y + x) + q) = 0 := by linear_combination hy - hx
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.1)
  have g2 : y ^ 2 + conj x * y + conj x ^ 2 + p * (y + conj x) + q = 0 := by
    have : (y - conj x) * (y ^ 2 + conj x * y + conj x ^ 2 + p * (y + conj x) + q) = 0 := by
      linear_combination hy - hc
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne.2)
  have h3 : (x - conj x) * (y + x + conj x + p) = 0 := by linear_combination g1 - g2
  have hy' : y = -p - x - conj x := by
    linear_combination (mul_eq_zero.1 h3).resolve_left (sub_conj_ne_zero hxi)
  apply hyi
  rw [hy']
  simp

lemma eq_or_eq_conj_of_roots_A {x y : ℂ} (hx : x ^ 3 + 2 * x ^ 2 + 2 * x + 2 = 0)
    (hy : y ^ 3 + 2 * y ^ 2 + 2 * y + 2 = 0) (hxi : x.im ≠ 0) (hyi : y.im ≠ 0) : y = x ∨ y = conj x :=
  eq_or_eq_conj_of_roots_real_cubic (p := 2) (q := 2) (r := 2) (by push_cast; linear_combination hx)
    (by push_cast; linear_combination hy) hxi hyi

lemma eq_or_eq_conj_of_roots_B {x y : ℂ} (hx : x ^ 3 + x ^ 2 - x + 1 = 0)
    (hy : y ^ 3 + y ^ 2 - y + 1 = 0) (hxi : x.im ≠ 0) (hyi : y.im ≠ 0) : y = x ∨ y = conj x :=
  eq_or_eq_conj_of_roots_real_cubic (p := 1) (q := -1) (r := 1) (by push_cast; linear_combination hx)
    (by push_cast; linear_combination hy) hxi hyi

lemma eq_or_eq_conj_of_sq_add_one {w u : ℂ} (hw : w ^ 2 + 1 = 0) (hu : u ^ 2 + 1 = 0) :
    u = w ∨ u = conj w := by
  rcases eq_I_or_neg_I hw with rfl | rfl <;> rcases eq_I_or_neg_I hu with rfl | rfl <;> simp

/-- The real root of `c³ + 2c² + 2c + 2 = (c + 3/4)((c + 5/8)² + 43/64) + 77/64` is left of `-3/4`. -/
lemma lt_of_root_A_real {t : ℝ} (h : (t : ℂ) ^ 3 + 2 * (t : ℂ) ^ 2 + 2 * t + 2 = 0) : t < -3 / 4 := by
  have h' : t ^ 3 + 2 * t ^ 2 + 2 * t + 2 = 0 := by exact_mod_cast h
  by_contra hle
  have h0 : 0 ≤ t + 3 / 4 := by linarith [not_lt.1 hle]
  nlinarith [mul_nonneg h0 (sq_nonneg (t + 5 / 8))]

/-- The real root of `c³ + c² - c + 1 = (c - 1/3)²(c + 5/3) + 22/27` is left of `-3/4`. -/
lemma lt_of_root_B_real {t : ℝ} (h : (t : ℂ) ^ 3 + (t : ℂ) ^ 2 - t + 1 = 0) : t < -3 / 4 := by
  have h' : t ^ 3 + t ^ 2 - t + 1 = 0 := by exact_mod_cast h
  by_contra hle
  have h0 : 0 ≤ t + 5 / 3 := by linarith [not_lt.1 hle]
  nlinarith [mul_nonneg (sq_nonneg (t - 1 / 3)) h0]

/-- A non-real parabolic parameter of period `4` is not `±i`. -/
lemma nonrealFour_ne_of_sq_add_one {a w : ℂ} (ha : NonrealFour a) (hw : w ^ 2 + 1 = 0) : a ≠ w := by
  intro haw
  rw [← haw] at hw
  have : (1 : ℂ) = 0 := by
    rcases ha with h | ⟨h, -⟩
    · linear_combination (8*a/185 - 11/185) * h + (48/37 - 128*a/185) * hw
    · linear_combination (-44*a/2017 - 9/2017) * h + (2816*a^2/2017 + 6912*a/2017 + 3232/2017) * hw
  exact one_ne_zero this

/-- A non-real parabolic parameter of period `4` is not a root of `c³ + 2c² + 2c + 2`. -/
lemma nonrealFour_ne_of_root_A {a v : ℂ} (ha : NonrealFour a) (hv : v ^ 3 + 2 * v ^ 2 + 2 * v + 2 = 0) :
    a ≠ v := by
  intro hav
  rw [← hav] at hv
  have : (1 : ℂ) = 0 := by
    rcases ha with h | ⟨h, -⟩
    · linear_combination (752*a^2/24461 + 1192*a/24461 + 489/24461) * h + (11008/24461 - 12032*a/24461) * hv
    · linear_combination (1440*a^2/74719 + 2732*a/74719 + 1769/74719) * h + (-92160*a^2/74719 - 197888*a/74719 - 82048/74719) * hv
  exact one_ne_zero this

/-! ## Landing points outside the `1/2`-limb -/

lemma exists_landing {q : ℚ} {θ : ℝ} (hq : (q : ℝ) = θ) :
    ∃ y ∈ rayAccum θ, Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 y) := by
  subst hq
  exact rayAccum_nonempty_landing q

lemma mem_Icc_of_ofReal_mem {t : ℝ} (h : (t : ℂ) ∈ MandelbrotSet) : t ∈ Icc (-2 : ℝ) (1 / 4) := by
  have : t ∈ {x : ℝ | (x : ℂ) ∈ MandelbrotSet} := h
  rwa [mandelbrot_real_slice] at this

/-- A ray of angle in `(2/3, 4/3)` does not land in the wake of the `1/2`-limb. -/
lemma not_mem_halfWake_of_tendsto' {φ : ℝ} (hφ : 2 / 3 < φ ∧ φ < 4 / 3) {x : ℂ}
    (hx : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 x)) : x ∉ halfWake :=
  not_mem_wake_of_tendsto_opposite paraRay_one_third_lands paraRay_two_thirds_lands (by norm_num)
    (by norm_num) ⟨hφ.1, by linarith [hφ.2]⟩ hx

/-- A ray from outside the `1/2`-limb does not land at a real point left of `-3/4`. -/
lemma not_tendsto_real_left {φ : ℝ} (hφ : -1 / 3 < φ ∧ φ < 1 / 3) {x : ℂ}
    (hx : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 x)) (hxi : x.im = 0) (hxl : x.re < -3 / 4) : False := by
  rw [← ofReal_re_of_im_eq_zero hxi] at hx
  exact not_mem_halfWake_of_tendsto hφ hx
    (ofReal_mem_halfWake (mem_Icc_of_ofReal_mem (mem_mandelbrot_of_tendsto hx)).1 hxl)

/-- **The ray `1/6` lands at `i` or `-i`**: the other candidate `-2` lies in the wake of the `1/2`-limb. -/
theorem sixth_lands_at_pm_I : ∃ w : ℂ, w ^ 2 + 1 = 0 ∧ Tendsto (paraRay (1 / 6)) (𝓝[>] 1) (𝓝 w) := by
  obtain ⟨w, hw, hl⟩ := exists_landing (q := 1 / 6) (θ := 1 / 6) (by norm_num)
  refine ⟨w, ?_, hl⟩
  rcases rayAccum_sixth_cases' hw with h | h | h
  · rw [h] at hl
    exact absurd neg_two_mem_halfWake (not_mem_halfWake_of_tendsto ⟨by norm_num, by norm_num⟩ hl)
  · rw [h, Complex.I_sq]; ring
  · rw [h, neg_sq, Complex.I_sq]; ring

/-- **The ray `1/4` lands at a non-real root of `c³ + 2c² + 2c + 2`**: `-2` and the real root lie in the wake of
the `1/2`-limb. -/
theorem quarter_lands_nonreal : ∃ v : ℂ, v ^ 3 + 2 * v ^ 2 + 2 * v + 2 = 0 ∧ v.im ≠ 0 ∧
    Tendsto (paraRay (1 / 4)) (𝓝[>] 1) (𝓝 v) := by
  obtain ⟨v, hv, hl⟩ := exists_landing (q := 1 / 4) (θ := 1 / 4) (by norm_num)
  rcases rayAccum_quarter_cases' hv with h | h
  · rw [h] at hl
    exact absurd neg_two_mem_halfWake (not_mem_halfWake_of_tendsto ⟨by norm_num, by norm_num⟩ hl)
  · refine ⟨v, h, fun hi => ?_, hl⟩
    exact not_tendsto_real_left ⟨by norm_num, by norm_num⟩ hl hi
      (lt_of_root_A_real (by rw [ofReal_re_of_im_eq_zero hi]; exact h))

/-- **The ray `1/12` lands at a non-real root of `c³ + c² - c + 1`.** The real candidates lie in the wake of the
`1/2`-limb; `±i` and the non-real roots of `c³ + 2c² + 2c + 2` are the landing points of the rays `1/6`, `1/4`
or of their mirror images. A common landing point with `1/6` or `1/4` would bound a wake separating the rays
`2/15` and `1/15`, which land together; one with `5/6` or `3/4` would be real. -/
theorem one_twelfth_lands_nonreal : ∃ u : ℂ, u ^ 3 + u ^ 2 - u + 1 = 0 ∧ u.im ≠ 0 ∧
    Tendsto (paraRay (1 / 12)) (𝓝[>] 1) (𝓝 u) := by
  obtain ⟨u, hu, hl⟩ := exists_landing (q := 1 / 12) (θ := 1 / 12) (by norm_num)
  obtain ⟨a, haF, ha1, ha2⟩ := fifteenths_land_together
  have hclose : ∀ {θ : ℝ} {w : ℂ}, 2 / 15 < θ → θ < 1 / 3 → Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 w) →
      (u = w ∨ u = conj w) → a ≠ u → u.im ≠ 0 → False := by
    intro θ w h1 h2 hθ hw hau hui
    rcases hw with rfl | rfl
    · exact not_land_together_across_wake hl hθ (by linarith) (by linarith) (φ := 2 / 15)
        (φ' := 1 / 15 + 1) ⟨by norm_num, h1⟩ ⟨by linarith, by norm_num⟩ ha2 (tendsto_paraRay_add_one ha1)
        hau
    · exact hui (im_eq_zero_of_mem_realSeg (mem_realSeg_of_land_together (by norm_num) (by linarith)
        (by norm_num) (by linarith) hl (tendsto_paraRay_one_sub rfl hθ)))
  rcases rayAccum_one_twelfth_cases' hu with h | h | h | h | h
  · rw [h] at hl
    exact absurd neg_two_mem_halfWake (not_mem_halfWake_of_tendsto ⟨by norm_num, by norm_num⟩ hl)
  · obtain ⟨w, hw, hw6⟩ := sixth_lands_at_pm_I
    have hu2 : u ^ 2 + 1 = 0 := by rw [h, Complex.I_sq]; ring
    exact (hclose (by norm_num) (by norm_num) hw6 (eq_or_eq_conj_of_sq_add_one hw hu2)
      (nonrealFour_ne_of_sq_add_one haF hu2) (by rw [h]; simp)).elim
  · obtain ⟨w, hw, hw6⟩ := sixth_lands_at_pm_I
    have hu2 : u ^ 2 + 1 = 0 := by rw [h, neg_sq, Complex.I_sq]; ring
    exact (hclose (by norm_num) (by norm_num) hw6 (eq_or_eq_conj_of_sq_add_one hw hu2)
      (nonrealFour_ne_of_sq_add_one haF hu2) (by rw [h]; simp)).elim
  · refine ⟨u, h, fun hi => ?_, hl⟩
    exact not_tendsto_real_left ⟨by norm_num, by norm_num⟩ hl hi
      (lt_of_root_B_real (by rw [ofReal_re_of_im_eq_zero hi]; exact h))
  · exfalso
    by_cases hi : u.im = 0
    · exact not_tendsto_real_left ⟨by norm_num, by norm_num⟩ hl hi
        (lt_of_root_A_real (by rw [ofReal_re_of_im_eq_zero hi]; exact h))
    · obtain ⟨v, hv, hvi, hv4⟩ := quarter_lands_nonreal
      exact hclose (by norm_num) (by norm_num) hv4 (eq_or_eq_conj_of_roots_A hv h hvi hi)
        (nonrealFour_ne_of_root_A haF h) hi

/-! ## The landing point of the ray `5/12` -/

/-- **The rays `5/12` and `7/12` land together at the real root `x` of `c³ + 2c² + 2c + 2`, `-2 < x < -3/4`.**
The landing point lies in the wake of the `1/2`-limb; its non-real candidates are landing points of the rays
`1/6`, `1/4`, `1/12` or of their mirror images, all outside this wake; on the real axis it is left of `-3/4`,
and `real_five_twelfths_landing` identifies it. -/
theorem five_twelfths_lands_real : ∃ x : ℝ, x ∈ Ioo (-2 : ℝ) (-3 / 4) ∧ x ^ 3 + 2 * x ^ 2 + 2 * x + 2 = 0 ∧
    Tendsto (paraRay (5 / 12)) (𝓝[>] 1) (𝓝 (x : ℂ)) ∧ Tendsto (paraRay (7 / 12)) (𝓝[>] 1) (𝓝 (x : ℂ)) := by
  obtain ⟨y, hy, hl⟩ := exists_landing (q := 5 / 12) (θ := 5 / 12) (by norm_num)
  have hy34 : y ≠ -3 / 4 := by
    rintro rfl
    exact neg_three_quarters_not_mem_rayAccum_five_twelfths hy
  have hW : y ∈ halfWake :=
    mem_wake_of_tendsto paraRay_one_third_lands paraRay_two_thirds_lands (by norm_num) (by norm_num)
      ⟨by norm_num, by norm_num⟩ hl hy34
  have hout : ∀ {θ : ℝ} {w : ℂ}, 0 < θ → θ < 1 / 3 → Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 w) →
      (y = w ∨ y = conj w) → False := by
    intro θ w h1 h2 hθ hw
    rcases hw with rfl | rfl
    · exact not_mem_halfWake_of_tendsto ⟨by linarith, h2⟩ hθ hW
    · exact not_mem_halfWake_of_tendsto' ⟨by linarith, by linarith⟩ (tendsto_paraRay_one_sub rfl hθ) hW
  have hreal : y.im = 0 := by
    by_contra hi
    rcases rayAccum_five_twelfths_cases' hy with h | h | h | h | h
    · exact hi (by rw [h]; simp)
    · obtain ⟨w, hw, hw6⟩ := sixth_lands_at_pm_I
      exact hout (by norm_num) (by norm_num) hw6
        (eq_or_eq_conj_of_sq_add_one hw (by rw [h, Complex.I_sq]; ring))
    · obtain ⟨w, hw, hw6⟩ := sixth_lands_at_pm_I
      exact hout (by norm_num) (by norm_num) hw6
        (eq_or_eq_conj_of_sq_add_one hw (by rw [h, neg_sq, Complex.I_sq]; ring))
    · obtain ⟨u, hu, hui, hu12⟩ := one_twelfth_lands_nonreal
      exact hout (by norm_num) (by norm_num) hu12 (eq_or_eq_conj_of_roots_B hu h hui hi)
    · obtain ⟨v, hv, hvi, hv4⟩ := quarter_lands_nonreal
      exact hout (by norm_num) (by norm_num) hv4 (eq_or_eq_conj_of_roots_A hv h hvi hi)
  set t := y.re with ht
  have hyt : (t : ℂ) = y := ofReal_re_of_im_eq_zero hreal
  rw [← hyt] at hl hW hy34
  have hM := mem_Icc_of_ofReal_mem (mem_mandelbrot_of_tendsto hl)
  have htl : t < -3 / 4 := by
    by_contra hle
    have hne : t ≠ -3 / 4 := fun h => hy34 (by rw [h]; push_cast; ring)
    have hlt : -3 / 4 < t := lt_of_le_of_ne (not_lt.1 hle) (Ne.symm hne)
    have hcS : (-3 / 4 : ℂ) ∉ (fun s : ℝ => (s : ℂ)) '' Icc t (1 / 4) := by
      have := ofReal_not_mem_realSeg (a := t) (b := 1 / 4) (x := -3 / 4) (Or.inl hlt)
      push_cast at this
      exact this
    exact not_mem_wake_of_isPreconnected (isPreconnected_realSeg _ _)
      (subset_compl_paraRayGraph (realSeg_subset_mandelbrot (by linarith) le_rfl) hcS)
      ⟨1 / 4, ⟨hM.2, le_rfl⟩, by push_cast; ring⟩ ⟨t, ⟨le_rfl, hM.2⟩, rfl⟩
      (not_mem_halfWake_of_tendsto (φ := 0) ⟨by norm_num, by norm_num⟩ paraRay_zero_lands) hW
  have hA := real_five_twelfths_landing ⟨hM.1, htl⟩ hl
  have h2 : -2 < t := by
    rcases (hM.1).lt_or_eq with h | h
    · exact h
    · rw [← h] at hA; norm_num at hA
  refine ⟨t, ⟨h2, htl⟩, hA, hl, ?_⟩
  have := tendsto_paraRay_one_sub (θ' := 7 / 12) (by norm_num) hl
  rwa [Complex.conj_ofReal] at this

end

end MLC.Quadratic
