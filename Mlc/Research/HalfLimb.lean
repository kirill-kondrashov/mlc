import Mlc.Foundations.FDynConj
import Mlc.Foundations.FDynPreperiodicLanding
import Mlc.Foundations.FDynRotationFixed
import Mlc.Research.RealSlice
import Mlc.Research.ParameterGeometry
import Mlc.Research.ChebyshevJulia

/-!
# The `1/2`-limb: its root, its tip, and its connectedness

With the conjugation symmetry of `FDynConj.lean`, the rays of angles `0` and `1/2` are real, and the
first pieces of the parameter plane around the tip `c = -2` are located.

* `paraRay_zero_lands`: the parameter ray of angle `0` lands at the cusp `1/4` (it is periodic of
  period `1`, so it lands at a parameter where `f_c` has a fixed point of multiplier `1`).
* `paraRay_half_lands`: the parameter ray of angle `1/2` lands at `-2`. Its landing point is a
  Misiurewicz parameter with `f_c(c)` fixed (`c = -2`, or the centre `0`, which is interior) or the
  cusp `1/4`; the cusp is excluded because the rays of angles `0` and `1/2` are both real, so both
  would fill the half-line `(1/4, ∞)` and meet.
* `isPreconnected_mandelbrot_inter_closure_wake`: for any two parameter rays landing at one point,
  `M ∩ closure(wake)` is connected (a clopen piece of it that misses the landing point would be
  clopen in `M`).
* `neg_two_mem_halfWake`, `isConnected_halfLimb`: the tip `-2` lies in the wake of the rays `1/3`,
  `2/3` at the root `-3/4`, and the closed `1/2`-limb `M ∩ closure(wake)` is connected.

This is the start of the closure of Lemma T at the tip `c = -2` (question Q33). What remains for it is
a sequence of wakes shrinking to `-2` whose intersections with `M` are connected (the landing points
of their rays must be cut points of `M` with two branches only), and the shrinking itself, which needs
the parameter–dynamical link inside the wakes (`landing_together_dichotomy`) and the shrinking of the
dynamical pieces around the repelling fixed point `β`.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

/-! ## The real rays -/

lemma paraRay_half_im {r : ℝ} (hr : 1 < r) : (paraRay (1 / 2) r).im = 0 := by
  have h := paraRay_one_sub (1 / 2) hr
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  exact Complex.conj_eq_iff_im.1 h.symm

lemma paraRay_zero_im {r : ℝ} (hr : 1 < r) : (paraRay 0 r).im = 0 := by
  have h := paraRay_one_sub 0 hr
  rw [sub_zero, show (1 : ℝ) = 0 + ((1 : ℤ) : ℝ) by norm_num, paraRay_add_int _ _ hr] at h
  exact Complex.conj_eq_iff_im.1 h.symm

lemma deriv_iterate_one_fc (c z : ℂ) : deriv ((fc c)^[1]) z = 2 * z := by
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by
    simpa using (hasDerivAt_pow 2 z).add_const c
  have e : (fc c)^[1] = fun z => z ^ 2 + c := by funext z; simp [fc]
  rw [e, h.deriv]

/-- A fixed point of multiplier `1` exists only at the cusp. -/
lemma parabolic_one_cases {c z : ℂ} (hfix : (fc c)^[1] z = z) (hd : deriv ((fc c)^[1]) z = 1) :
    c = 1 / 4 ∧ z = 1 / 2 := by
  rw [deriv_iterate_one_fc] at hd
  have hz : z = 1 / 2 := by linear_combination hd / 2
  refine ⟨?_, hz⟩
  simp only [Function.iterate_one, fc] at hfix
  rw [hz] at hfix
  linear_combination hfix

lemma rayAccum_nonempty_landing (q : ℚ) :
    ∃ c₀ ∈ rayAccum (q : ℝ), Tendsto (paraRay (q : ℝ)) (𝓝[>] 1) (𝓝 c₀) := by
  obtain ⟨c₀, hc₀⟩ := (isConnected_rayAccum (q : ℝ)).nonempty
  exact ⟨c₀, hc₀, paraRay_tendsto_of_subsingleton hc₀ (rayAccum_subsingleton_of_rat q)⟩

/-- **The parameter ray of angle `0` lands at the cusp `1/4`.** -/
theorem paraRay_zero_lands : Tendsto (paraRay 0) (𝓝[>] 1) (𝓝 (1 / 4)) := by
  obtain ⟨c₀, hc₀, hland⟩ := rayAccum_nonempty_landing 0
  simp only [Rat.cast_zero] at hc₀ hland
  have hm : (2 : ℝ) ^ 1 * 0 = 0 + ((0 : ℤ) : ℝ) := by norm_num
  obtain ⟨z, -, hfix, hd⟩ := rayAccum_periodic_parabolic (p := 1) le_rfl hm hc₀
  rw [← (parabolic_one_cases hfix hd).1]
  exact hland

/-- The real part of a real ray of `M`'s exterior stays on one side of the real slice of `M`, and
near its landing point at the cusp it is to the right. -/
lemma re_paraRay_gt_quarter {θ : ℝ} (him : ∀ r : ℝ, 1 < r → (paraRay θ r).im = 0)
    (hland : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 (1 / 4))) {r : ℝ} (hr : 1 < r) :
    1 / 4 < (paraRay θ r).re := by
  have hout : ∀ r : ℝ, 1 < r → (paraRay θ r).re ∉ Icc (-2 : ℝ) (1 / 4) := by
    intro r hr hmem
    have hM : (((paraRay θ r).re : ℝ) : ℂ) ∈ MandelbrotSet := by
      have := mandelbrot_real_slice ▸ hmem
      exact this
    have e : (((paraRay θ r).re : ℝ) : ℂ) = paraRay θ r := Complex.ext (by simp) (by simp [him r hr])
    rw [e] at hM
    exact paraRay_mem hr hM
  have hcont : ContinuousOn (fun r => (paraRay θ r).re) (Ioi 1) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_paraRay θ)
  -- a point close to the landing point is to the right of the slice
  obtain ⟨r₀, hr₀, hr₀1⟩ : ∃ r₀ : ℝ, ‖paraRay θ r₀ - 1 / 4‖ < 1 ∧ 1 < r₀ := by
    obtain ⟨r₀, h1, h2⟩ :=
      ((hland.eventually (Metric.ball_mem_nhds (1 / 4 : ℂ) one_pos)).and self_mem_nhdsWithin).exists
    exact ⟨r₀, by simpa [dist_eq_norm] using h1, h2⟩
  have hgt₀ : 1 / 4 < (paraRay θ r₀).re := by
    have h1 : |(paraRay θ r₀ - 1 / 4).re| < 1 := lt_of_le_of_lt (abs_re_le_norm _) hr₀
    have h2 : (paraRay θ r₀ - 1 / 4).re = (paraRay θ r₀).re - 1 / 4 := by simp
    rw [h2] at h1
    have h3 := (abs_lt.1 h1).1
    by_contra hle
    exact hout r₀ hr₀1 ⟨by linarith, not_lt.1 hle⟩
  by_contra hle
  push Not at hle
  have hlt : (paraRay θ r).re < -2 := by
    by_contra h
    exact hout r hr ⟨not_lt.1 h, hle⟩
  -- the values at `r` and `r₀` are on two sides of `0`, which lies in the slice
  have hpre : IsPreconnected ((fun r => (paraRay θ r).re) '' Ioi 1) :=
    (isPreconnected_Ioi).image _ hcont
  have hzero : (0 : ℝ) ∈ (fun r => (paraRay θ r).re) '' Ioi 1 :=
    hpre.Icc_subset ⟨r, hr, rfl⟩ ⟨r₀, hr₀1, rfl⟩ ⟨by linarith, by linarith⟩
  obtain ⟨r', hr', h0⟩ := hzero
  exact hout r' hr' (by simp only at h0; rw [h0]; constructor <;> norm_num)

/-- The rays of angles `0` and `1/2` do not both land at the cusp. -/
lemma not_paraRay_half_lands_quarter : ¬ Tendsto (paraRay (1 / 2)) (𝓝[>] 1) (𝓝 (1 / 4)) := by
  intro hb
  have ha := paraRay_zero_lands
  have hA : ∀ r : ℝ, 1 < r → 1 / 4 < (paraRay 0 r).re := fun r hr =>
    re_paraRay_gt_quarter (fun r hr => paraRay_zero_im hr) ha hr
  have hB : ∀ r : ℝ, 1 < r → 1 / 4 < (paraRay (1 / 2) r).re := fun r hr =>
    re_paraRay_gt_quarter (fun r hr => paraRay_half_im hr) hb hr
  set t₀ := (paraRay (1 / 2) 2).re with ht₀
  have ht₀q : 1 / 4 < t₀ := hB 2 (by norm_num)
  -- a point of the ray `0` to the left of `t₀`
  obtain ⟨r₁, hr₁, hr₁1⟩ : ∃ r₁ : ℝ, (paraRay 0 r₁).re < t₀ ∧ 1 < r₁ := by
    have hre : Tendsto (fun r => (paraRay 0 r).re) (𝓝[>] 1) (𝓝 (1 / 4)) := by
      have := (Complex.continuous_re.tendsto _).comp ha
      exact this.congr (fun r => rfl) |>.trans (by norm_num)
    obtain ⟨r₁, h1, h2⟩ := ((hre.eventually (Iio_mem_nhds ht₀q)).and self_mem_nhdsWithin).exists
    exact ⟨r₁, h1, h2⟩
  -- a point of the ray `0` to the right of `t₀`
  obtain ⟨R, hR⟩ := exists_norm_psiM_gt (t₀ + 1)
  set r₂ : ℝ := max R 1 + 1 with hr₂
  have hr₂1 : 1 < r₂ := by simp only [hr₂]; linarith [le_max_right R 1]
  have hr₂R : R < ‖paraRayPt 0 r₂‖ := by
    rw [norm_paraRayPt 0 (by linarith)]; simp only [hr₂]; linarith [le_max_left R 1]
  have hnorm : t₀ + 1 < ‖paraRay 0 r₂‖ := hR _ hr₂R
  have hr₂t : t₀ < (paraRay 0 r₂).re := by
    have e : ‖paraRay 0 r₂‖ = (paraRay 0 r₂).re := by
      have h0 := paraRay_zero_im hr₂1
      rw [← Complex.re_add_im (paraRay 0 r₂), h0]
      simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs]
      exact abs_of_pos (by linarith [hA r₂ hr₂1])
    linarith
  -- the intermediate value theorem on the ray `0`
  have hcont : ContinuousOn (fun r => (paraRay 0 r).re) (Ioi 1) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_paraRay 0)
  have hpre : IsPreconnected ((fun r => (paraRay 0 r).re) '' Ioi 1) := isPreconnected_Ioi.image _ hcont
  obtain ⟨r, hr, hrt⟩ := hpre.Icc_subset ⟨r₁, hr₁1, rfl⟩ ⟨r₂, hr₂1, rfl⟩ ⟨hr₁.le, hr₂t.le⟩
  have heq : paraRay 0 r = paraRay (1 / 2) 2 :=
    Complex.ext hrt (by rw [paraRay_zero_im hr, paraRay_half_im (by norm_num)])
  obtain ⟨-, k, hk⟩ := (paraRay_eq_iff' hr (by norm_num)).1 heq
  have h2k : (2 * k : ℝ) = -1 := by linarith
  have : (2 * k : ℤ) = -1 := by exact_mod_cast h2k
  omega

/-- **The parameter ray of angle `1/2` lands at the tip `-2`.** -/
theorem paraRay_half_lands : Tendsto (paraRay (1 / 2)) (𝓝[>] 1) (𝓝 (-2)) := by
  obtain ⟨c₀, hc₀, hland⟩ := rayAccum_nonempty_landing (1 / 2)
  have hq : (((1 / 2 : ℚ)) : ℝ) = 1 / 2 := by norm_num
  rw [hq] at hc₀ hland
  have hm : (2 : ℝ) ^ (1 + 1) * (1 / 2) = 2 ^ 1 * (1 / 2) + ((1 : ℤ) : ℝ) := by norm_num
  rcases iterate_eq_or_parabolic (k := 1) (p := 1) le_rfl hm hc₀ with h | ⟨z, -, hfix, hd⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id, fc] at h
    have hfac : c₀ ^ 3 * (c₀ + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hfac with h0 | h2
    · exfalso
      have hc : c₀ = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h0
      have hint : (0 : ℂ) ∈ interior MandelbrotSet :=
        periodic_critical_mem_interior (p := 1) le_rfl (by simp [fc])
      exact rayAccum_not_mem_interior hc₀ (hc ▸ hint)
    · rwa [show c₀ = -2 by linear_combination h2] at hland
  · exfalso
    rw [(parabolic_one_cases hfix hd).1] at hland
    exact not_paraRay_half_lands_quarter hland

/-! ## Connectedness of a closed limb -/

/-- **`M` meets the closure of a wake in a connected set.** A piece of `M ∩ closure W` that is
clopen there and misses the landing point `c` lies in the open wake, so it is clopen in `M`. -/
theorem isPreconnected_mandelbrot_inter_closure_wake {θ₁ θ₂ : ℝ} {c : ℂ}
    (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c)) (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c)) :
    IsPreconnected (MandelbrotSet ∩ closure (wake θ₁ θ₂ c)) := by
  set W := wake θ₁ θ₂ c with hW
  set Kc := MandelbrotSet ∩ closure W with hKc
  have hWo : IsOpen W := isOpen_wake h₁ h₂
  have hcW : c ∉ W := fun h => wake_subset_compl h (Or.inl rfl)
  -- `M ∩ closure W ⊆ W ∪ {c}`
  have hsub : ∀ x ∈ Kc, x ≠ c → x ∈ W := by
    intro x ⟨hxM, hxcl⟩ hxc
    by_contra hxW
    have hfr : x ∈ frontier W := ⟨hxcl, by rwa [hWo.interior_eq]⟩
    rcases frontier_wake_subset h₁ h₂ hfr with h | ⟨r, hr, h | h⟩
    · exact hxc h
    · exact paraRay_mem hr (h ▸ hxM)
    · exact paraRay_mem hr (h ▸ hxM)
  have hKcl : IsClosed Kc := isClosed_mandelbrot.inter isClosed_closure
  have hcM : c ∈ MandelbrotSet := mem_mandelbrot_of_tendsto h₁
  have hMconn : IsPreconnected MandelbrotSet := isConnected_mandelbrot_set.isPreconnected
  -- a closed piece missing `c`, with a closed complement in `Kc`, is empty
  have key : ∀ t t' : Set ℂ, IsClosed t → IsClosed t' → Kc ⊆ t ∪ t' → Kc ∩ (t ∩ t') = ∅ →
      c ∉ Kc ∩ t' → (Kc ∩ t').Nonempty → False := by
    intro t t' ht ht' hcov hdisj hct' hne
    set O := W \ (Kc ∩ t) with hO
    have hOo : IsOpen O := hWo.sdiff (hKcl.inter ht)
    have hMO : MandelbrotSet ∩ O = Kc ∩ t' := by
      ext x
      constructor
      · rintro ⟨hxM, hxW, hxA⟩
        have hxK : x ∈ Kc := ⟨hxM, subset_closure hxW⟩
        rcases hcov hxK with h | h
        · exact absurd ⟨hxK, h⟩ hxA
        · exact ⟨hxK, h⟩
      · rintro ⟨hxK, hxt'⟩
        have hxc : x ≠ c := fun h => hct' (h ▸ ⟨hxK, hxt'⟩)
        refine ⟨hxK.1, hsub x hxK hxc, fun ⟨_, hxt⟩ => ?_⟩
        have : x ∈ Kc ∩ (t ∩ t') := ⟨hxK, hxt, hxt'⟩
        rw [hdisj] at this
        exact this
    have hcov' : MandelbrotSet ⊆ O ∪ (Kc ∩ t')ᶜ := by
      intro x hx
      by_cases h : x ∈ Kc ∩ t'
      · left; rw [← hMO] at h; exact h.2
      · right; exact h
    have hcO : c ∉ Kc ∩ t' := hct'
    obtain ⟨x, hxM, hxO, hxB⟩ := hMconn O (Kc ∩ t')ᶜ hOo (hKcl.inter ht').isOpen_compl hcov'
      (by obtain ⟨x, hx⟩ := hne; rw [← hMO] at hx; exact ⟨x, hx⟩) ⟨c, hcM, hcO⟩
    exact hxB (hMO ▸ ⟨hxM, hxO⟩)
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov hne hne'
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  by_cases hcK : c ∈ Kc ∩ t'
  · have hct : c ∉ Kc ∩ t := fun h => by
      have : c ∈ Kc ∩ (t ∩ t') := ⟨h.1, h.2, hcK.2⟩
      rw [hempty] at this; exact this
    exact key t' t ht' ht (by rw [union_comm]; exact hcov) (by rw [inter_comm t' t]; exact hempty)
      hct hne
  · exact key t t' ht ht' hcov hempty hcK hne'


/-! ## The tip lies in the wake of the `1/2`-limb -/

/-- The ray of angle `1/2` is the half-line to the left of `-2`. -/
lemma re_paraRay_half_lt {r : ℝ} (hr : 1 < r) : (paraRay (1 / 2) r).re < -2 := by
  have him : ∀ r : ℝ, 1 < r → (paraRay (1 / 2) r).im = 0 := fun r hr => paraRay_half_im hr
  have hland := paraRay_half_lands
  have hout : ∀ r : ℝ, 1 < r → (paraRay (1 / 2) r).re ∉ Icc (-2 : ℝ) (1 / 4) := by
    intro r hr hmem
    have hM : (((paraRay (1 / 2) r).re : ℝ) : ℂ) ∈ MandelbrotSet := by
      have := mandelbrot_real_slice ▸ hmem
      exact this
    have e : (((paraRay (1 / 2) r).re : ℝ) : ℂ) = paraRay (1 / 2) r :=
      Complex.ext (by simp) (by rw [Complex.ofReal_im, him r hr])
    rw [e] at hM
    exact paraRay_mem hr hM
  have hcont : ContinuousOn (fun r => (paraRay (1 / 2) r).re) (Ioi 1) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_paraRay _)
  obtain ⟨r₀, hr₀, hr₀1⟩ : ∃ r₀ : ℝ, ‖paraRay (1 / 2) r₀ - (-2)‖ < 1 ∧ 1 < r₀ := by
    obtain ⟨r₀, h1, h2⟩ :=
      ((hland.eventually (Metric.ball_mem_nhds (-2 : ℂ) one_pos)).and self_mem_nhdsWithin).exists
    exact ⟨r₀, by simpa [dist_eq_norm] using h1, h2⟩
  have hlt₀ : (paraRay (1 / 2) r₀).re < -2 := by
    have h1 : |(paraRay (1 / 2) r₀ - (-2)).re| < 1 := lt_of_le_of_lt (abs_re_le_norm _) hr₀
    have h2 : (paraRay (1 / 2) r₀ - (-2)).re = (paraRay (1 / 2) r₀).re + 2 := by simp
    rw [h2] at h1
    have h3 := (abs_lt.1 h1).2
    by_contra hle
    exact hout r₀ hr₀1 ⟨not_lt.1 hle, by linarith⟩
  by_contra hge
  push Not at hge
  have hgt : 1 / 4 < (paraRay (1 / 2) r).re := by
    by_contra h
    exact hout r hr ⟨hge, not_lt.1 h⟩
  have hpre : IsPreconnected ((fun r => (paraRay (1 / 2) r).re) '' Ioi 1) :=
    isPreconnected_Ioi.image _ hcont
  obtain ⟨r', hr', h0⟩ :=
    hpre.Icc_subset ⟨r₀, hr₀1, rfl⟩ ⟨r, hr, rfl⟩ (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Icc _ _)
  exact hout r' hr' (by simp only at h0; rw [h0]; constructor <;> norm_num)

lemma sin_two_pi_third_ne_zero : Real.sin (2 * π * (1 / 3)) ≠ 0 := by
  apply ne_of_gt
  apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]

lemma sin_two_pi_two_thirds_ne_zero : Real.sin (2 * π * (2 / 3)) ≠ 0 := by
  have e : 2 * π * (2 / 3) = π / 3 + π := by ring
  rw [e, Real.sin_add_pi]
  refine neg_ne_zero.2 (ne_of_gt ?_)
  apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]

/-- The wake of the `1/2`-limb, bounded by the rays of angles `1/3` and `2/3` at the root `-3/4`. -/
abbrev halfWake : Set ℂ := wake (1 / 3) (2 / 3) (-3 / 4)

/-- **The tip `-2` lies in the wake of the `1/2`-limb.** The real half-line `(-∞, -2]` misses the two
(non-real) rays and the root, and contains the ray of angle `1/2`. -/
theorem neg_two_mem_halfWake : (-2 : ℂ) ∈ halfWake := by
  set a : ℂ := paraRay (1 / 2) 2 with ha
  have hangle : ((1 : ℝ) / 3 + 2 / 3) / 2 = 1 / 2 := by norm_num
  have hW : halfWake = connectedComponentIn (paraRayGraph (1 / 3) (2 / 3) (-3 / 4))ᶜ a := by
    show connectedComponentIn _ (paraRay ((1 / 3 + 2 / 3) / 2) 2) = _
    rw [hangle]
  have hare : a.re < -2 := re_paraRay_half_lt (by norm_num)
  have haim : a.im = 0 := paraRay_half_im (by norm_num)
  have hseg : segment ℝ a (-2) ⊆ (paraRayGraph (1 / 3) (2 / 3) (-3 / 4))ᶜ := by
    intro x hx hxΓ
    obtain ⟨t, u, ht, hu, htu, rfl⟩ := hx
    have him : (t • a + u • (-2 : ℂ)).im = 0 := by
      simp only [Complex.add_im, Complex.smul_im, haim]; simp
    have hre' : (t • a + u • (-2 : ℂ)).re = t * a.re - 2 * u := by
      simp only [Complex.add_re, Complex.smul_re]; simp; ring
    have hre : (t • a + u • (-2 : ℂ)).re ≤ -2 := by rw [hre']; nlinarith
    rcases hxΓ with h | ⟨r, hr, h | h⟩
    · rw [h] at hre; norm_num at hre
    · exact paraRay_im_ne_zero hr sin_two_pi_third_ne_zero (h ▸ him)
    · exact paraRay_im_ne_zero hr sin_two_pi_two_thirds_ne_zero (h ▸ him)
  have hsubW : segment ℝ a (-2) ⊆ halfWake := by
    rw [hW]
    exact (convex_segment a (-2 : ℂ)).isPreconnected.subset_connectedComponentIn
      (left_mem_segment ℝ a (-2)) hseg
  exact hsubW (right_mem_segment ℝ a (-2))

/-- **The closed `1/2`-limb is connected**, and it contains the tip `-2`. -/
theorem isConnected_halfLimb : IsConnected (MandelbrotSet ∩ closure halfWake) :=
  ⟨⟨-2, mem_mandelbrot_of_tendsto paraRay_half_lands, subset_closure neg_two_mem_halfWake⟩,
    isPreconnected_mandelbrot_inter_closure_wake paraRay_one_third_lands paraRay_two_thirds_lands⟩


/-! ## Shrinking wakes give local connectivity in the weak sense -/

/-- **Wakes that shrink to a parameter make `M` connected im kleinen there.** If `c₀` lies in the
wakes `W_n` of pairs of parameter rays landing at common points, and the closed limbs
`M ∩ closure W_n` shrink to `c₀`, then every neighbourhood of `c₀` in `M` contains a connected one
(the closed limbs are connected by `isPreconnected_mandelbrot_inter_closure_wake`, and they are
neighbourhoods of `c₀` because the wakes are open). The open form of Lemma T needs, in addition,
that `M` meet the open wakes in connected sets. -/
theorem locallyConnectedAt_of_shrinking_wakes {c₀ : ℂ} (hc₀ : c₀ ∈ MandelbrotSet)
    (θ₁ θ₂ : ℕ → ℝ) (c : ℕ → ℂ)
    (h₁ : ∀ n, Tendsto (paraRay (θ₁ n)) (𝓝[>] 1) (𝓝 (c n)))
    (h₂ : ∀ n, Tendsto (paraRay (θ₂ n)) (𝓝[>] 1) (𝓝 (c n)))
    (hmem : ∀ n, c₀ ∈ wake (θ₁ n) (θ₂ n) (c n))
    (hshrink : ∀ ε > 0, ∃ n, MandelbrotSet ∩ closure (wake (θ₁ n) (θ₂ n) (c n)) ⊆ ball c₀ ε) :
    MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨c₀, hc₀⟩ := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ x : MandelbrotSet, dist x.1 c₀ < ε → x ∈ U := by
    obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.1 hU
    exact ⟨ε, hε, fun x hx => h (by simpa [Subtype.dist_eq] using hx)⟩
  obtain ⟨n, hn⟩ := hshrink ε hε
  set W := wake (θ₁ n) (θ₂ n) (c n)
  refine ⟨{x : MandelbrotSet | x.1 ∈ closure W}, ?_, ?_, ?_⟩
  · have hWo : IsOpen W := isOpen_wake (h₁ n) (h₂ n)
    have hopen : IsOpen {x : MandelbrotSet | x.1 ∈ W} := hWo.preimage continuous_subtype_val
    exact Filter.mem_of_superset (hopen.mem_nhds (hmem n)) (fun x hx => subset_closure hx)
  · have himg : ((↑) : MandelbrotSet → ℂ) '' {x : MandelbrotSet | x.1 ∈ closure W} =
        MandelbrotSet ∩ closure W := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩; exact ⟨x.2, hx⟩
      · rintro ⟨hz, hzW⟩; exact ⟨⟨z, hz⟩, hzW, rfl⟩
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, himg]
    exact isPreconnected_mandelbrot_inter_closure_wake (h₁ n) (h₂ n)
  · intro x hx
    exact hball x (by simpa [dist_eq_norm] using hn ⟨x.2, hx⟩)

/-! ## The rays `1/3` and `2/3` along the real segment `[-2, -3/4)` -/

/-- For real `c ∈ M` the dynamical rays of angles `1/3` and `2/3` are mirror images. -/
lemma dynRay_two_thirds_eq_conj {c : ℂ} (hc : conj c = c) (hM : c ∈ MandelbrotSet) {s : ℝ}
    (hs : 1 < s) : dynRay c (2 / 3) s = conj (dynRay c (1 / 3) s) := by
  have e : paraRayPt (2 / 3) s = paraRayPt (-(1 / 3)) s :=
    (paraRayPt_eq_iff (by linarith) (by linarith)).2 ⟨rfl, 1, by norm_num⟩
  show psiU c (paraRayPt (2 / 3) s) = _
  rw [e]
  exact dynRay_neg hc hM (1 / 3) hs

lemma third_periodic : (2 : ℝ) ^ 2 * (1 / 3) = 1 / 3 + ((1 : ℤ) : ℝ) := by norm_num
lemma two_thirds_periodic : (2 : ℝ) ^ 2 * (2 / 3) = 2 / 3 + ((2 : ℤ) : ℝ) := by norm_num

/-- The fixed points of `f_{-2}^2` are real. -/
lemma conj_eq_of_fixed_two_neg_two {z : ℂ} (hz : (fc (-2))^[2] z = z) : conj z = z := by
  have h : (z - 2) * (z + 1) * ((z + 1 / 2) ^ 2 - ((Real.sqrt 5 / 2 : ℝ) : ℂ) ^ 2) = 0 := by
    have h5 : ((Real.sqrt 5 / 2 : ℝ) : ℂ) ^ 2 = 5 / 4 := by
      rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
    rw [h5]
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id, fc] at hz
    linear_combination hz
  rcases mul_eq_zero.1 h with h | h
  · rcases mul_eq_zero.1 h with h | h
    · rw [sub_eq_zero.1 h]; exact map_ofNat _ 2
    · rw [eq_neg_of_add_eq_zero_left h, map_neg, map_one]
  · rw [sq_sub_sq] at h
    rcases mul_eq_zero.1 h with h | h
    · have : z = ((-(Real.sqrt 5 / 2) - 1 / 2 : ℝ) : ℂ) := by push_cast at h ⊢; linear_combination h
      rw [this, Complex.conj_ofReal]
    · have : z = ((Real.sqrt 5 / 2 - 1 / 2 : ℝ) : ℂ) := by push_cast at h ⊢; linear_combination h

      rw [this, Complex.conj_ofReal]

/-- At the tip `-2` the rays `1/3` and `2/3` land at one point. -/
lemma third_rays_land_together_neg_two (hM : (-2 : ℂ) ∈ MandelbrotSet) :
    ∃ z, Tendsto (fun s : ℝ => dynRay (-2) (1 / 3) s) (𝓝[>] 1) (𝓝 z) ∧
      Tendsto (fun s : ℝ => dynRay (-2) (2 / 3) s) (𝓝[>] 1) (𝓝 z) := by
  have hc : conj (-2 : ℂ) = -2 := by rw [map_neg, map_ofNat]
  obtain ⟨z, hz, hfix, -⟩ := dynRay_lands_periodic hM (by norm_num) third_periodic
  refine ⟨z, hz, ?_⟩
  have h2 : Tendsto (fun s : ℝ => conj (dynRay (-2) (1 / 3) s)) (𝓝[>] 1) (𝓝 (conj z)) :=
    (Complex.continuous_conj.tendsto z).comp hz
  rw [conj_eq_of_fixed_two_neg_two hfix] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (dynRay_two_thirds_eq_conj hc hM hs).symm

/-- **Along the real segment `[-2, -3/4)` the rays `1/3` and `2/3` land together, at a fixed point.**
The segment lies in `M`, has no parabolic parameter of period dividing `2`, and the rays land together
at `-2`; the dichotomy does the rest, and `f` exchanges the two rays, so their common landing point is
fixed. -/
theorem third_rays_land_at_fixed_point_real {x : ℝ} (hx : x ∈ Ico (-2 : ℝ) (-3 / 4)) :
    ∃ z, Tendsto (fun s : ℝ => dynRay (x : ℂ) (1 / 3) s) (𝓝[>] 1) (𝓝 z) ∧
      Tendsto (fun s : ℝ => dynRay (x : ℂ) (2 / 3) s) (𝓝[>] 1) (𝓝 z) ∧ fc (x : ℂ) z = z := by
  set T : Set ℂ := (fun y : ℝ => (y : ℂ)) '' Ico (-2 : ℝ) (-3 / 4) with hT
  have hTM : T ⊆ MandelbrotSet := by
    rintro _ ⟨y, hy, rfl⟩
    have hmem : y ∈ Icc (-2 : ℝ) (1 / 4) := ⟨hy.1, by linarith [hy.2]⟩
    rw [← mandelbrot_real_slice] at hmem
    exact hmem
  have hTF : ∀ c ∈ T, c ∉ {c : ℂ | ∃ z, (fc c)^[2] z = z ∧ deriv ((fc c)^[2]) z = 1} := by
    rintro _ ⟨y, hy, rfl⟩ ⟨z, hfix, hd⟩
    rcases parabolic_two_cases hfix hd with ⟨h, -⟩ | h
    · have h' : (y : ℂ) = 1 / 4 := h
      have := congrArg Complex.re h'
      norm_num at this
      linarith [hy.2]
    · have h' : (y : ℂ) = -3 / 4 := h
      have := congrArg Complex.re h'
      norm_num at this
      linarith [hy.2]
  have hTc : IsPreconnected T := isPreconnected_Ico.image _ Complex.continuous_ofReal.continuousOn
  have h2T : (-2 : ℂ) ∈ T := ⟨-2, ⟨le_rfl, by norm_num⟩, by push_cast; ring⟩
  have hxT : (x : ℂ) ∈ T := ⟨x, hx, rfl⟩
  rcases landing_together_dichotomy (by norm_num) third_periodic two_thirds_periodic hTM hTF hTc with
    h | h
  · obtain ⟨z, h1, h2⟩ := h _ hxT
    refine ⟨z, h1, h2, ?_⟩
    have h2' : Tendsto (fun s : ℝ => dynRay (x : ℂ) (2 ^ 1 * (1 / 3)) s) (𝓝[>] 1) (𝓝 z) := by
      norm_num; exact h2
    have := iterate_landing (hTM hxT) 1 h1 h2'
    simpa using this
  · exfalso
    obtain ⟨z, h1, h2⟩ := third_rays_land_together_neg_two (hTM h2T)
    exact h _ h2T z z h1 h2 rfl

/-! ## Candidate landing points of the rays `1/6`, `1/4`, `1/12`, `5/12`

The deeper wakes around the tip `-2` are bounded by preperiodic rays whose images have period `1` or
`2`. By `iterate_eq_or_parabolic`, an accumulation point of such a ray is a parabolic parameter of
period dividing `2` (`1/4` or `-3/4`) or satisfies the Misiurewicz equation, whose factors are listed
below; the centres `0` and `-1` are interior and drop out. -/

lemma neg_one_mem_interior : (-1 : ℂ) ∈ interior MandelbrotSet :=
  periodic_critical_mem_interior (p := 2) (by norm_num) (by norm_num [fc])

lemma zero_mem_interior : (0 : ℂ) ∈ interior MandelbrotSet :=
  periodic_critical_mem_interior (p := 1) le_rfl (by simp [fc])

lemma eq_I_or_neg_I {c : ℂ} (h : c ^ 2 + 1 = 0) : c = I ∨ c = -I := by
  have : (c - I) * (c + I) = 0 := by linear_combination h - I_sq
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

/-- A preperiodic ray whose image has period `2`: its accumulation points are Misiurewicz or `1/4`,
`-3/4`. -/
lemma rayAccum_period_two_cases {θ : ℝ} {k : ℕ} {m : ℤ}
    (hm : (2 : ℝ) ^ (k + 2) * θ = 2 ^ k * θ + m) {c : ℂ} (hc : c ∈ rayAccum θ) :
    (fc c)^[k + 2] c = (fc c)^[k] c ∨ c = 1 / 4 ∨ c = -3 / 4 := by
  rcases iterate_eq_or_parabolic (by norm_num) hm hc with h | ⟨z, -, hfix, hd⟩
  · exact Or.inl h
  · rcases parabolic_two_cases hfix hd with ⟨h, -⟩ | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- **The landing point of the ray `1/6`** is `-2`, `±i`, or one of the parabolic parameters `1/4`,
`-3/4`. -/
theorem rayAccum_sixth_cases {c : ℂ} (hc : c ∈ rayAccum (1 / 6)) :
    c = -2 ∨ c = I ∨ c = -I ∨ c = 1 / 4 ∨ c = -3 / 4 := by
  have hm : (2 : ℝ) ^ (1 + 2) * (1 / 6) = 2 ^ 1 * (1 / 6) + ((1 : ℤ) : ℝ) := by norm_num
  rcases rayAccum_period_two_cases hm hc with h | h
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id, fc] at h
    have hfac : (c + 2) * (c + 1) ^ 2 * c ^ 3 * (c ^ 2 + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hfac with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact Or.inl (by linear_combination h)
        · have : c = -1 := by linear_combination pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h
          exact absurd (this ▸ neg_one_mem_interior) (rayAccum_not_mem_interior hc)
      · have : c = 0 := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h
        exact absurd (this ▸ zero_mem_interior) (rayAccum_not_mem_interior hc)
    · rcases eq_I_or_neg_I h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- **The landing point of the ray `1/4`** is `-2`, a root of `c³ + 2c² + 2c + 2` (the real root
`≈ -1.5437` or the pair `≈ -0.2282 ± 1.1151 i`), or the cusp `1/4`. -/
theorem rayAccum_quarter_cases {c : ℂ} (hc : c ∈ rayAccum (1 / 4)) :
    c = -2 ∨ c ^ 3 + 2 * c ^ 2 + 2 * c + 2 = 0 ∨ c = 1 / 4 := by
  have hm : (2 : ℝ) ^ (2 + 1) * (1 / 4) = 2 ^ 2 * (1 / 4) + ((1 : ℤ) : ℝ) := by norm_num
  rcases iterate_eq_or_parabolic (by norm_num) hm hc with h | ⟨z, -, hfix, hd⟩
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id, fc] at h
    have hfac : (c + 2) * c ^ 4 * (c ^ 3 + 2 * c ^ 2 + 2 * c + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hfac with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (by linear_combination h)
      · have : c = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h
        exact absurd (this ▸ zero_mem_interior) (rayAccum_not_mem_interior hc)
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (parabolic_one_cases hfix hd).1)

/-- The Misiurewicz equation `f^4(c) = f^2(c)` of the rays `1/12` and `5/12`, without the centres. -/
lemma rayAccum_twelfths_cases {θ : ℝ} {m : ℤ} (hm : (2 : ℝ) ^ (2 + 2) * θ = 2 ^ 2 * θ + m) {c : ℂ}
    (hc : c ∈ rayAccum θ) :
    c = -2 ∨ c = I ∨ c = -I ∨ c ^ 3 + c ^ 2 - c + 1 = 0 ∨ c ^ 3 + 2 * c ^ 2 + 2 * c + 2 = 0 ∨
      c = 1 / 4 ∨ c = -3 / 4 := by
  rcases rayAccum_period_two_cases hm hc with h | h
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id, fc] at h
    have hfac : (c + 2) * (c + 1) ^ 3 * c ^ 4 * (c ^ 2 + 1) * (c ^ 3 + c ^ 2 - c + 1) *
        (c ^ 3 + 2 * c ^ 2 + 2 * c + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hfac with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · rcases mul_eq_zero.1 h with h | h
            · exact Or.inl (by linear_combination h)
            · have : c = -1 := by linear_combination pow_eq_zero_iff (n := 3) (by norm_num) |>.1 h
              exact absurd (this ▸ neg_one_mem_interior) (rayAccum_not_mem_interior hc)
          · have : c = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h
            exact absurd (this ▸ zero_mem_interior) (rayAccum_not_mem_interior hc)
        · rcases eq_I_or_neg_I h with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · rcases h with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- **The landing point of the ray `1/12`**: `-2`, `±i`, a root of `c³ + c² - c + 1` or of
`c³ + 2c² + 2c + 2`, or `1/4`, `-3/4`. -/
theorem rayAccum_one_twelfth_cases {c : ℂ} (hc : c ∈ rayAccum (1 / 12)) :
    c = -2 ∨ c = I ∨ c = -I ∨ c ^ 3 + c ^ 2 - c + 1 = 0 ∨ c ^ 3 + 2 * c ^ 2 + 2 * c + 2 = 0 ∨
      c = 1 / 4 ∨ c = -3 / 4 :=
  rayAccum_twelfths_cases (m := 1) (by norm_num) hc

/-- **The landing point of the ray `5/12`** (the second wake around `-2`): the same candidates as for
`1/12`. -/
theorem rayAccum_five_twelfths_cases {c : ℂ} (hc : c ∈ rayAccum (5 / 12)) :
    c = -2 ∨ c = I ∨ c = -I ∨ c ^ 3 + c ^ 2 - c + 1 = 0 ∨ c ^ 3 + 2 * c ^ 2 + 2 * c + 2 = 0 ∨
      c = 1 / 4 ∨ c = -3 / 4 :=
  rayAccum_twelfths_cases (m := 5) (by norm_num) hc

/-! ## The cusp `1/4` is not a landing point of the rays `1/6`, `1/12`, `5/12`

At the cusp the ray `0` of `f_{1/4}` lands at the parabolic fixed point `1/2`, so a periodic ray landing at
`1/2` has an integer angle (`dynRay_periodic_landing_integer`). The images `1/3`, `2/3` of the rays `1/6`,
`1/12`, `5/12` therefore do not land at `1/2`, and the critical orbit of `f_{1/4}` is not preperiodic. -/

/-- The ray `0` of `f_{1/4}` lands at the parabolic fixed point `1/2`. -/
lemma dynRay_quarter_zero_lands (hM : (1 / 4 : ℂ) ∈ MandelbrotSet) :
    Tendsto (fun s : ℝ => dynRay (1 / 4) 0 s) (𝓝[>] 1) (𝓝 (1 / 2)) := by
  obtain ⟨z, hz, hfix, -⟩ := dynRay_lands_periodic hM (p := 1) (ϑ := 0) (m := 0) le_rfl (by simp)
  simp only [Function.iterate_one, fc] at hfix
  have : (z - 1 / 2) ^ 2 = 0 := by linear_combination hfix
  rwa [show z = 1 / 2 by linear_combination pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this] at hz

/-- **The cusp is not an accumulation point of a preperiodic ray with a non-integer period-`2` image**,
when the critical orbit of `f_{1/4}` does not satisfy the Misiurewicz equation. -/
lemma quarter_not_mem_rayAccum {θ : ℝ} {k : ℕ} {m : ℤ} (hm : (2 : ℝ) ^ (k + 2) * θ = 2 ^ k * θ + m)
    (hmis : (fc (1 / 4))^[k + 2] (1 / 4 : ℂ) ≠ (fc (1 / 4))^[k] (1 / 4)) {q : ℚ}
    (hq : (2 : ℝ) ^ k * θ = q) (hqn : ¬ ∃ n : ℤ, (q : ℝ) = n) : (1 / 4 : ℂ) ∉ rayAccum θ := by
  intro hc
  have hM := rayAccum_subset_mandelbrot θ hc
  rcases iterate_eq_or_parabolic (by norm_num) hm hc with h | ⟨z, hz, hfix, hd⟩
  · exact hmis h
  rcases parabolic_two_cases hfix hd with ⟨-, rfl⟩ | h
  · rw [hq] at hz
    exact hqn (dynRay_periodic_landing_integer hM (by norm_num) (by norm_num)
      (dynRay_quarter_zero_lands hM) (p := 2) (m := m) (by norm_num) (by rw [← hq]; linear_combination hm)
      hz)
  · norm_num at h

/-- **The ray `1/6` does not land at the cusp `1/4`.** -/
theorem quarter_not_mem_rayAccum_sixth : (1 / 4 : ℂ) ∉ rayAccum (1 / 6) := by
  refine quarter_not_mem_rayAccum (k := 1) (m := 1) (q := 1 / 3) (by norm_num) ?_ (by norm_num) ?_
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id, fc]; norm_num
  · rintro ⟨n, hn⟩
    have h1 : (0 : ℤ) < n := by exact_mod_cast (by push_cast at hn; linarith : (0 : ℝ) < n)
    have h2 : n < 1 := by exact_mod_cast (by push_cast at hn; linarith : (n : ℝ) < 1)
    omega

/-- **The ray `1/12` does not land at the cusp `1/4`.** -/
theorem quarter_not_mem_rayAccum_one_twelfth : (1 / 4 : ℂ) ∉ rayAccum (1 / 12) := by
  refine quarter_not_mem_rayAccum (k := 2) (m := 1) (q := 1 / 3) (by norm_num) ?_ (by norm_num) ?_
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id, fc]; norm_num
  · rintro ⟨n, hn⟩
    have h1 : (0 : ℤ) < n := by exact_mod_cast (by push_cast at hn; linarith : (0 : ℝ) < n)
    have h2 : n < 1 := by exact_mod_cast (by push_cast at hn; linarith : (n : ℝ) < 1)
    omega

/-- **The ray `5/12` does not land at the cusp `1/4`.** -/
theorem quarter_not_mem_rayAccum_five_twelfths : (1 / 4 : ℂ) ∉ rayAccum (5 / 12) := by
  refine quarter_not_mem_rayAccum (k := 2) (m := 5) (q := 5 / 3) (by norm_num) ?_ (by norm_num) ?_
  · simp only [Function.iterate_succ_apply', Function.iterate_zero, id, fc]; norm_num
  · rintro ⟨n, hn⟩
    have h1 : (1 : ℤ) < n := by exact_mod_cast (by push_cast at hn; linarith : (1 : ℝ) < n)
    have h2 : n < 2 := by exact_mod_cast (by push_cast at hn; linarith : (n : ℝ) < 2)
    omega

/-- At the cusp the only fixed point of `f^3` with multiplier `1` is the parabolic fixed point `1/2`
(the Bezout identity of `f^3(z) - z` and `(f^3)'(z) - 1`, whose greatest common divisor is `z - 1/2`). -/
lemma parabolic_three_quarter {z : ℂ} (hfix : (fc (1 / 4))^[3] z = z)
    (hd : deriv ((fc (1 / 4))^[3]) z = 1) : z = 1 / 2 := by
  have hfun : (fc (1 / 4 : ℂ))^[3] = fun z => ((z ^ 2 + 1 / 4) ^ 2 + 1 / 4) ^ 2 + 1 / 4 := by
    funext z; simp [fc]
  have hder : HasDerivAt (fun z : ℂ => ((z ^ 2 + 1 / 4) ^ 2 + 1 / 4) ^ 2 + 1 / 4)
      (2 * ((z ^ 2 + 1 / 4) ^ 2 + 1 / 4) * (2 * (z ^ 2 + 1 / 4) * (2 * z))) z := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + 1 / 4) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).add_const (1 / 4 : ℂ)
    have h2 := (h1.pow 2).add_const (1 / 4 : ℂ)
    have h3 := (h2.pow 2).add_const (1 / 4 : ℂ)
    convert h3 using 1
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring
  rw [hfun] at hfix hd
  rw [hder.deriv] at hd
  simp only at hfix
  linear_combination
    (-4 * z ^ 5 / 9 - 2 * z ^ 4 / 9 - 7 * z ^ 3 / 9 - 5 * z ^ 2 / 18 - z / 2 - 4 / 3) * hfix +
    (z ^ 6 / 18 + z ^ 5 / 36 + z ^ 4 / 9 + z ^ 3 / 24 + 29 * z ^ 2 / 288 + 35 * z / 192 + 7 / 192) * hd

/-- **Periodic rays of period at most `3` do not land at the cusp**, unless their angle is an integer: the
ray lands at a parabolic point of period dividing `3`, which at `c = 1/4` is only `1/2`, where the ray `0`
lands. -/
theorem quarter_not_mem_rayAccum_periodic {φ : ℚ} {p : ℕ} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) {m : ℤ}
    (hm : (2 : ℝ) ^ p * φ = φ + m) (hφ : ¬ ∃ n : ℤ, (φ : ℝ) = n) : (1 / 4 : ℂ) ∉ rayAccum φ := by
  intro hc
  have hM := rayAccum_subset_mandelbrot _ hc
  obtain ⟨z, hz, hfix, hd⟩ := rayAccum_periodic_parabolic hp1 hm hc
  have hz2 : z = 1 / 2 := by
    interval_cases p
    · exact (parabolic_one_cases hfix hd).2
    · rcases parabolic_two_cases hfix hd with ⟨-, h⟩ | h
      · exact h
      · norm_num at h
    · exact parabolic_three_quarter hfix hd
  rw [hz2] at hz
  exact hφ (dynRay_periodic_landing_integer hM (by norm_num) (by norm_num)
    (dynRay_quarter_zero_lands hM) hp1 hm hz)

/-- **The ray `1/7` does not land at the cusp `1/4`.** -/
theorem quarter_not_mem_rayAccum_one_seventh : (1 / 4 : ℂ) ∉ rayAccum (1 / 7) := by
  have h := quarter_not_mem_rayAccum_periodic (φ := 1 / 7) (p := 3) (m := 1) (by norm_num) le_rfl
    (by push_cast; norm_num) ?_
  · simpa using h
  · rintro ⟨n, hn⟩
    have h1 : (0 : ℤ) < n := by exact_mod_cast (by push_cast at hn; linarith : (0 : ℝ) < n)
    have h2 : n < 1 := by exact_mod_cast (by push_cast at hn; linarith : (n : ℝ) < 1)
    omega

lemma dynRay_add_int (c : ℂ) (θ : ℝ) (k : ℤ) {s : ℝ} (hs : 0 < s) :
    dynRay c (θ + k) s = dynRay c θ s := by
  show psiU c (paraRayPt _ s) = psiU c (paraRayPt _ s)
  rw [(paraRayPt_eq_iff hs hs).2 ⟨rfl, k, rfl⟩]

/-- For real `c < -3/4` both fixed points of `f_c` are repelling for `f_c^2`. -/
lemma one_lt_norm_deriv_two_of_fixed {x : ℝ} (hx : x < -3 / 4) {z : ℂ} (hz : fc (x : ℂ) z = z) :
    1 < ‖deriv ((fc (x : ℂ))^[2]) z‖ := by
  have hfun : (fc (x : ℂ))^[2] = fun z : ℂ => (z ^ 2 + x) ^ 2 + x := by funext z; simp [fc]
  have hder : HasDerivAt (fun z : ℂ => (z ^ 2 + x) ^ 2 + x) (2 * (z ^ 2 + x) * (2 * z)) z := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + x) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).add_const (x : ℂ)
    have h2 := (h1.pow 2).add_const (x : ℂ)
    simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using h2
  have hz' : z ^ 2 + x = z := by simpa [fc] using hz
  rw [hfun, hder.deriv, hz']
  set t := Real.sqrt (1 - 4 * x)
  have ht2 : 2 < t := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have htt : (t : ℂ) ^ 2 = 1 - 4 * x := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hprod : (2 * z - 1 - t) * (2 * z - 1 + t) = 0 := by linear_combination 4 * hz' - htt
  have hreal : ∃ u : ℝ, 1 < |u| ∧ 2 * z = u := by
    rcases mul_eq_zero.1 hprod with h | h
    · exact ⟨1 + t, by rw [abs_of_pos (by linarith)]; linarith, by push_cast; linear_combination h⟩
    · exact ⟨1 - t, by rw [abs_of_neg (by linarith)]; linarith, by push_cast; linear_combination h⟩
  obtain ⟨u, hu, hzu⟩ := hreal
  have e : 2 * z * (2 * z) = ((u ^ 2 : ℝ) : ℂ) := by rw [hzu]; push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg u)]
  nlinarith [abs_nonneg u, sq_abs u]

/-- **A real landing point of the ray `5/12` in `[-2, -3/4)` is the real root `≈ -1.5437` of
`c³ + 2c² + 2c + 2`.** At such a parameter `L` the rays `1/3`, `2/3` land at a repelling fixed point
(`third_rays_land_at_fixed_point_real`), so the dynamical ray `5/12` lands at `L`
(`dynRay_lands_at_paraRay_landing`) and `f_L^2(L)` is that fixed point; hence `f_L^3(L) = f_L^2(L)`, and
`L = -2` is excluded because there the ray `2/3` lands at `2 cos (4π/3) = -1 ≠ f_{-2}^2(-2) = 2`
(`dynRay_neg_two_lands`). This excludes the real root `≈ -1.8393` of `c³ + c² - c + 1` and the tip
`-2` left by `rayAccum_five_twelfths_cases`. -/
theorem real_five_twelfths_landing {x : ℝ} (hx : x ∈ Ico (-2 : ℝ) (-3 / 4))
    (hpara : Tendsto (paraRay (5 / 12)) (𝓝[>] 1) (𝓝 (x : ℂ))) :
    x ^ 3 + 2 * x ^ 2 + 2 * x + 2 = 0 := by
  obtain ⟨z, -, h2, hfz⟩ := third_rays_land_at_fixed_point_real hx
  have hM : (x : ℂ) ∈ MandelbrotSet := mem_mandelbrot_of_tendsto hpara
  have h2' : Tendsto (fun s : ℝ => dynRay (x : ℂ) (2 ^ 2 * (5 / 12)) s) (𝓝[>] 1) (𝓝 z) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [show (2 : ℝ) ^ 2 * (5 / 12) = 2 / 3 + ((1 : ℤ) : ℝ) by norm_num,
      dynRay_add_int _ _ _ (by linarith [show (1 : ℝ) < s from hs])]
  have hdyn := dynRay_lands_at_paraRay_landing (k := 2) (p := 2) (m := 5) (by norm_num)
    (by norm_num) hpara h2' (one_lt_norm_deriv_two_of_fixed hx.2 hfz)
  have hit := iterate_landing hM 2 hdyn h2'
  have h3 : (fc (x : ℂ))^[3] (x : ℂ) = (fc (x : ℂ))^[2] (x : ℂ) := by
    rw [Function.iterate_succ_apply', hit, hfz]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id, fc] at h3
  have hfac : ((x + 2) * x ^ 4 * (x ^ 3 + 2 * x ^ 2 + 2 * x + 2) : ℝ) = 0 := by
    have : ((x : ℂ) + 2) * (x : ℂ) ^ 4 * ((x : ℂ) ^ 3 + 2 * (x : ℂ) ^ 2 + 2 * x + 2) = 0 := by
      linear_combination h3
    exact_mod_cast this
  rcases mul_eq_zero.1 hfac with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exfalso
      have hx2 : (x : ℂ) = -2 := by rw [show x = -2 by linarith]; push_cast; ring
      rw [hx2] at h2 hit
      have hz := tendsto_nhds_unique h2 (MLC.Research.dynRay_neg_two_lands (2 / 3))
      have hcos : Real.cos (2 * Real.pi * (2 / 3)) = -1 / 2 := by
        rw [show 2 * Real.pi * (2 / 3) = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
          Real.cos_pi_div_three]
        norm_num
      rw [hcos] at hz
      simp only [Function.iterate_succ_apply', Function.iterate_zero, id, fc] at hit
      rw [hz] at hit
      have := congrArg Complex.re hit
      norm_num at this
    · have : x = 0 := pow_eq_zero_iff (n := 4) (by norm_num) |>.1 h
      linarith [hx.2]
  · exact h

end

end MLC.Quadratic
