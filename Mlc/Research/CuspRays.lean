import Mlc.Research.HalfLimb

/-!
# The ray `1/4` does not land at the cusp

The parameter ray of angle `1/4` is preperiodic, and its image under doubling is the ray `0`, which lands at
the cusp `1/4`. The candidates of `rayAccum_quarter_cases` therefore include the cusp, and the dynamical
argument of `quarter_not_mem_rayAccum` (the image ray lands at the parabolic point) gives no contradiction
there. This file excludes the cusp with wakes.

* `parabolic_three_cases`, `rayAccum_period_three_cases`: a parameter where `f^3` has a fixed point of
  multiplier `1` is `1/4`, `-7/4`, or a root of `16c² + 4c + 7` (the roots of the `1/3`- and `2/3`-limbs);
  hence so is the landing point of a ray of period `3`.
* `not_mem_wake_of_tendsto_opposite`, `mem_wake_of_tendsto`, `not_mem_wake_of_isPreconnected`: a ray from the
  opposite sector does not land in a wake; a ray from the sector lands in it (or at its root); a connected
  set that misses the two rays and the root does not cross the wake boundary.
* `not_tendsto_paraRay_two_sevenths`: the ray `2/7` does not land at `-7/4`. Otherwise the rays `2/7`, `5/7`
  would bound a wake that contains the ray `1/3`, but its landing point `-3/4` is joined by the real
  segment `[-3/4, 1/4]` to the landing point of the ray `0`.
* `quarter_not_mem_rayAccum_quarter`: **the ray `1/4` does not land at `1/4`.** If it did, so would the ray
  `3/4`, and the wakes of the rays `0, 1/4` and `3/4, 1` would contain the landing points of the rays `1/7`
  and `6/7`: the two roots of `16c² + 4c + 7` (the real candidate `-7/4` is joined to `-2` by a real
  segment). The ray `2/7`, of period `3`, comes from the opposite sector of both wakes, so it lands
  at `-7/4`, which is excluded above.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

/-! ## Parabolic parameters of period dividing `3` -/

/-- **The parabolic parameters of period dividing `3`**: `1/4`, `-7/4`, and the roots of `16c² + 4c + 7`
(an explicit combination of `f^3(z) - z` and `(f^3)'(z) - 1` eliminates `z`). -/
lemma parabolic_three_cases {c z : ℂ} (hfix : (fc c)^[3] z = z) (hd : deriv ((fc c)^[3]) z = 1) :
    (4 * c - 1) * (4 * c + 7) * (16 * c ^ 2 + 4 * c + 7) ^ 2 = 0 := by
  have hfun : (fc c)^[3] = fun z => ((z ^ 2 + c) ^ 2 + c) ^ 2 + c := by
    funext z; simp [fc]
  have hder : HasDerivAt (fun z : ℂ => ((z ^ 2 + c) ^ 2 + c) ^ 2 + c)
      (2 * ((z ^ 2 + c) ^ 2 + c) * (2 * (z ^ 2 + c) * (2 * z))) z := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).add_const c
    have h2 := (h1.pow 2).add_const c
    have h3 := (h2.pow 2).add_const c
    convert h3 using 1
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    ring
  rw [hfun] at hfix hd
  rw [hder.deriv] at hd
  simp only at hfix
  linear_combination
    (4096 * c ^ 5 * z ^ 2 - 4096 * c ^ 5 * z + 8192 * c ^ 4 * z ^ 4 - 8192 * c ^ 4 * z ^ 3 -
      8192 * c ^ 4 * z ^ 2 - 4096 * c ^ 4 * z + 4096 * c ^ 3 * z ^ 6 - 4096 * c ^ 3 * z ^ 5 -
      12288 * c ^ 3 * z ^ 4 - 8192 * c ^ 3 * z ^ 3 - 15360 * c ^ 3 * z ^ 2 + 8192 * c ^ 3 * z -
      4096 * c ^ 2 * z ^ 6 - 4096 * c ^ 2 * z ^ 5 - 18432 * c ^ 2 * z ^ 4 + 11776 * c ^ 2 * z ^ 3 +
      2624 * c ^ 2 * z ^ 2 + 4608 * c ^ 2 * z + 4608 * c ^ 2 - 7168 * c * z ^ 6 + 3584 * c * z ^ 5 +
      9856 * c * z ^ 4 + 3584 * c * z ^ 2 + 3136 * z ^ 6) * hfix +
    (-512 * c ^ 6 * z + 512 * c ^ 6 - 1536 * c ^ 5 * z ^ 3 + 1536 * c ^ 5 * z ^ 2 + 512 * c ^ 5 * z +
      1024 * c ^ 5 - 1536 * c ^ 4 * z ^ 5 + 1536 * c ^ 4 * z ^ 4 + 2048 * c ^ 4 * z ^ 3 +
      2048 * c ^ 4 * z ^ 2 + 2944 * c ^ 4 * z - 512 * c ^ 4 - 512 * c ^ 3 * z ^ 7 + 512 * c ^ 3 * z ^ 6 +
      2048 * c ^ 3 * z ^ 5 + 1536 * c ^ 3 * z ^ 4 + 4736 * c ^ 3 * z ^ 3 - 1984 * c ^ 3 * z ^ 2 +
      1080 * c ^ 3 * z - 1152 * c ^ 3 + 512 * c ^ 2 * z ^ 7 + 512 * c ^ 2 * z ^ 6 + 3200 * c ^ 2 * z ^ 5 -
      1920 * c ^ 2 * z ^ 4 - 664 * c ^ 2 * z ^ 3 - 1024 * c ^ 2 * z ^ 2 - 1864 * c ^ 2 * z - 448 * c ^ 2 +
      896 * c * z ^ 7 - 448 * c * z ^ 6 - 1624 * c * z ^ 5 - 840 * c * z ^ 3 - 784 * c - 392 * z ^ 7 +
      343) * hd

/-- **The landing point of a ray of period `3`** is `1/4`, `-7/4`, or a root of `16c² + 4c + 7`. -/
theorem rayAccum_period_three_cases {θ : ℝ} {m : ℤ} (hm : (2 : ℝ) ^ 3 * θ = θ + m) {c : ℂ}
    (hc : c ∈ rayAccum θ) : c = 1 / 4 ∨ c = -7 / 4 ∨ 16 * c ^ 2 + 4 * c + 7 = 0 := by
  obtain ⟨z, -, hfix, hd⟩ := rayAccum_periodic_parabolic (by norm_num) hm hc
  rcases mul_eq_zero.1 (parabolic_three_cases hfix hd) with h | h
  · rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linear_combination h / 4)
    · exact Or.inr (Or.inl (by linear_combination h / 4))
  · exact Or.inr (Or.inr (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 h))

/-- The roots of `16c² + 4c + 7` have real part `-1/8`, so they are mirror images of each other. -/
lemma conj_eq_of_root {x : ℂ} (hx : 16 * x ^ 2 + 4 * x + 7 = 0) : conj x = -1 / 4 - x := by
  have hre := congrArg Complex.re hx
  have him := congrArg Complex.im hx
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, pow_two,
    Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.zero_im] at hre him
  have hb : x.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg (8 * x.re + 1)]
  have ha : 8 * x.re + 1 = 0 := by
    have : x.im * (8 * x.re + 1) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hb
  apply Complex.ext
  · simp; linarith
  · simp

/-- Two roots of `16c² + 4c + 7` are equal or mirror images. -/
lemma eq_or_eq_conj_of_roots {x y : ℂ} (hx : 16 * x ^ 2 + 4 * x + 7 = 0)
    (hy : 16 * y ^ 2 + 4 * y + 7 = 0) : y = x ∨ y = conj x := by
  rw [conj_eq_of_root hx]
  have : (y - x) * (y - (-1 / 4 - x)) = 0 := by linear_combination (hy - hx) / 16
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linear_combination h)
  · exact Or.inr (by linear_combination h)

/-! ## Landing points and wakes -/

variable {θ₁ θ₂ : ℝ} {c : ℂ}

/-- **A ray from the opposite sector does not land in the wake.** -/
lemma not_mem_wake_of_tendsto_opposite (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c))
    (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c)) (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {φ : ℝ}
    (hφ : θ₂ < φ ∧ φ < θ₁ + 1) {x : ℂ} (hx : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 x)) :
    x ∉ wake θ₁ θ₂ c := by
  intro hxW
  obtain ⟨r, hrW, hr⟩ :=
    ((hx.eventually ((isOpen_wake h₁ h₂).mem_nhds hxW)).and self_mem_nhdsWithin).exists
  exact wake_disjoint_opposite h₁ h₂ h12 h21 hφ hr hrW

/-- **A ray from the sector lands in the wake**, unless it lands at the root. -/
lemma mem_wake_of_tendsto (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 c))
    (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 c)) (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {φ : ℝ}
    (hφ : θ₁ < φ ∧ φ < θ₂) {x : ℂ} (hx : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 x)) (hxc : x ≠ c) :
    x ∈ wake θ₁ θ₂ c := by
  have hc := mem_mandelbrot_of_tendsto h₁
  have hxM := mem_mandelbrot_of_tendsto hx
  have hxcl : x ∈ closure (wake θ₁ θ₂ c) := by
    refine mem_closure_of_tendsto hx ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact paraSector_subset_wake h12 h21 hc ⟨(φ, r), ⟨hφ, hr⟩, rfl⟩
  by_contra hxW
  have hfr : x ∈ frontier (wake θ₁ θ₂ c) := ⟨hxcl, by rwa [(isOpen_wake h₁ h₂).interior_eq]⟩
  rcases frontier_wake_subset h₁ h₂ hfr with h | ⟨r, hr, h | h⟩
  · exact hxc h
  · exact paraRay_mem hr (h ▸ hxM)
  · exact paraRay_mem hr (h ▸ hxM)

/-- **A connected set off the two rays and the root lies inside or outside the wake.** -/
lemma not_mem_wake_of_isPreconnected {S : Set ℂ} (hS : IsPreconnected S)
    (hSΓ : S ⊆ (paraRayGraph θ₁ θ₂ c)ᶜ) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S)
    (hxW : x ∉ wake θ₁ θ₂ c) : y ∉ wake θ₁ θ₂ c := by
  intro hyW
  have h1 : S ⊆ connectedComponentIn (paraRayGraph θ₁ θ₂ c)ᶜ y :=
    hS.subset_connectedComponentIn hy hSΓ
  rw [← connectedComponentIn_eq hyW] at h1
  exact hxW (h1 hx)

/-- A subset of `M` that misses the root misses the two rays and the root. -/
lemma subset_compl_paraRayGraph {S : Set ℂ} (hSM : S ⊆ MandelbrotSet) (hc : c ∉ S) :
    S ⊆ (paraRayGraph θ₁ θ₂ c)ᶜ := by
  rintro x hx (h | ⟨r, hr, h | h⟩)
  · exact hc (h ▸ hx)
  · exact paraRay_mem hr (h ▸ hSM hx)
  · exact paraRay_mem hr (h ▸ hSM hx)

/-- A real segment of `M`. -/
lemma realSeg_subset_mandelbrot {a b : ℝ} (ha : -2 ≤ a) (hb : b ≤ 1 / 4) :
    (fun t : ℝ => (t : ℂ)) '' Icc a b ⊆ MandelbrotSet := by
  rintro _ ⟨t, ht, rfl⟩
  have : t ∈ {x : ℝ | (x : ℂ) ∈ MandelbrotSet} := by
    rw [mandelbrot_real_slice]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact this

lemma isPreconnected_realSeg (a b : ℝ) : IsPreconnected ((fun t : ℝ => (t : ℂ)) '' Icc a b) :=
  isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn

lemma ofReal_not_mem_realSeg {a b x : ℝ} (hx : x < a ∨ b < x) :
    (x : ℂ) ∉ (fun t : ℝ => (t : ℂ)) '' Icc a b := by
  rintro ⟨t, ht, h⟩
  have : t = x := by simp only at h; exact_mod_cast h
  subst this
  rcases hx with h | h <;> linarith [ht.1, ht.2]

lemma paraRay_one_lands : Tendsto (paraRay 1) (𝓝[>] 1) (𝓝 (1 / 4)) := by
  refine paraRay_zero_lands.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have := paraRay_add_int 0 1 hr
  simp only [Int.cast_one, zero_add] at this
  exact this.symm

lemma tendsto_paraRay_add_one {θ : ℝ} {x : ℂ} (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 x)) :
    Tendsto (paraRay (θ + 1)) (𝓝[>] 1) (𝓝 x) := by
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have := paraRay_add_int θ 1 hr
  simp only [Int.cast_one] at this
  exact this.symm

lemma tendsto_of_mem_rayAccum_rat {q : ℚ} {x : ℂ} (hx : x ∈ rayAccum (q : ℝ)) :
    Tendsto (paraRay (q : ℝ)) (𝓝[>] 1) (𝓝 x) :=
  paraRay_tendsto_of_subsingleton hx (rayAccum_subsingleton_of_rat q)

/-! ## The ray `2/7` does not land at `-7/4` -/

/-- **The ray `2/7` does not land at `-7/4`.** -/
theorem not_tendsto_paraRay_two_sevenths : ¬ Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 (-7 / 4)) := by
  intro h₁
  have h₂ : Tendsto (paraRay (5 / 7)) (𝓝[>] 1) (𝓝 (-7 / 4)) := by
    have := paraRay_one_sub_tendsto h₁
    rwa [show (1 : ℝ) - 2 / 7 = 5 / 7 by norm_num,
      Complex.conj_eq_iff_im.2 (by norm_num : (-7 / 4 : ℂ).im = 0)] at this
  have h12 : (2 / 7 : ℝ) < 5 / 7 := by norm_num
  have h21 : (5 / 7 : ℝ) < 2 / 7 + 1 := by norm_num
  -- the ray `1/3` lands at `-3/4` inside the wake
  have hin : (-3 / 4 : ℂ) ∈ wake (2 / 7) (5 / 7) (-7 / 4) :=
    mem_wake_of_tendsto h₁ h₂ h12 h21 (φ := 1 / 3) ⟨by norm_num, by norm_num⟩ paraRay_one_third_lands
      (by norm_num)
  -- the ray `1` (= `0`) lands at `1/4` outside it
  have hout : (1 / 4 : ℂ) ∉ wake (2 / 7) (5 / 7) (-7 / 4) :=
    not_mem_wake_of_tendsto_opposite h₁ h₂ h12 h21 (φ := 1) ⟨by norm_num, by norm_num⟩
      paraRay_one_lands
  -- the real segment `[-3/4, 1/4]` joins them off the two rays and `-7/4`
  set S := (fun t : ℝ => (t : ℂ)) '' Icc (-3 / 4) (1 / 4) with hS
  have hSM : S ⊆ MandelbrotSet := realSeg_subset_mandelbrot (by norm_num) le_rfl
  have hcS : (-7 / 4 : ℂ) ∉ S := by
    have := ofReal_not_mem_realSeg (a := -3 / 4) (b := 1 / 4) (x := -7 / 4) (Or.inl (by norm_num))
    push_cast at this
    exact this
  have hq : (1 / 4 : ℂ) ∈ S := ⟨1 / 4, ⟨by norm_num, le_rfl⟩, by push_cast; ring⟩
  have hr : (-3 / 4 : ℂ) ∈ S := ⟨-3 / 4, ⟨le_rfl, by norm_num⟩, by push_cast; ring⟩
  exact not_mem_wake_of_isPreconnected (isPreconnected_realSeg _ _) (subset_compl_paraRayGraph hSM hcS)
    hq hr hout hin

/-! ## The ray `1/4` does not land at the cusp -/

/-- **The ray `1/4` does not land at the cusp `1/4`.** -/
theorem quarter_not_mem_rayAccum_quarter : (1 / 4 : ℂ) ∉ rayAccum (1 / 4) := by
  intro hc
  have hq4 : (((1 / 4 : ℚ)) : ℝ) = 1 / 4 := by norm_num
  have hA : Tendsto (paraRay (1 / 4)) (𝓝[>] 1) (𝓝 (1 / 4)) := by
    have := tendsto_of_mem_rayAccum_rat (q := 1 / 4) (by rw [hq4]; exact hc)
    rwa [hq4] at this
  have hB : Tendsto (paraRay (3 / 4)) (𝓝[>] 1) (𝓝 (1 / 4)) := by
    have := paraRay_one_sub_tendsto hA
    rwa [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      Complex.conj_eq_iff_im.2 (by norm_num : (1 / 4 : ℂ).im = 0)] at this
  -- the landing point `x₁` of the ray `1/7` lies in the wake of the rays `0, 1/4`
  obtain ⟨x₁, hx₁, hl₁⟩ := rayAccum_nonempty_landing (1 / 7)
  have hq7 : (((1 / 7 : ℚ)) : ℝ) = 1 / 7 := by norm_num
  rw [hq7] at hx₁ hl₁
  have hx₁q : x₁ ≠ 1 / 4 := by
    rintro rfl; exact quarter_not_mem_rayAccum_one_seventh hx₁
  have hW₁ : x₁ ∈ wake 0 (1 / 4) (1 / 4) :=
    mem_wake_of_tendsto paraRay_zero_lands hA (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
      hl₁ hx₁q
  -- it is a root of `16c² + 4c + 7`: `-7/4` is joined to `-2` (landing point of the ray `1/2`) off the wake
  have hroot₁ : 16 * x₁ ^ 2 + 4 * x₁ + 7 = 0 := by
    rcases rayAccum_period_three_cases (m := 1) (by norm_num) hx₁ with h | h | h
    · exact absurd h hx₁q
    · exfalso
      have hm2 : (-2 : ℂ) ∉ wake 0 (1 / 4) (1 / 4) :=
        not_mem_wake_of_tendsto_opposite paraRay_zero_lands hA (by norm_num) (by norm_num) (φ := 1 / 2)
          ⟨by norm_num, by norm_num⟩ paraRay_half_lands
      set S := (fun t : ℝ => (t : ℂ)) '' Icc (-2) (-7 / 4) with hS
      have hSM : S ⊆ MandelbrotSet := realSeg_subset_mandelbrot le_rfl (by norm_num)
      have hcS : (1 / 4 : ℂ) ∉ S := by
        have := ofReal_not_mem_realSeg (a := -2) (b := -7 / 4) (x := 1 / 4) (Or.inr (by norm_num))
        push_cast at this
        exact this
      have h2 : (-2 : ℂ) ∈ S := ⟨-2, ⟨le_rfl, by norm_num⟩, by push_cast; ring⟩
      have h7 : (-7 / 4 : ℂ) ∈ S := ⟨-7 / 4, ⟨by norm_num, le_rfl⟩, by push_cast; ring⟩
      exact not_mem_wake_of_isPreconnected (isPreconnected_realSeg _ _)
        (subset_compl_paraRayGraph hSM hcS) h2 h7 hm2 (h ▸ hW₁)
    · exact h
  -- its mirror image, the landing point of the ray `6/7`, lies in the wake of the rays `3/4, 1`
  have hl₆ : Tendsto (paraRay (6 / 7)) (𝓝[>] 1) (𝓝 (conj x₁)) := by
    have := paraRay_one_sub_tendsto hl₁
    rwa [show (1 : ℝ) - 1 / 7 = 6 / 7 by norm_num] at this
  have hconj_ne : conj x₁ ≠ 1 / 4 := by
    intro h
    apply hx₁q
    have := congrArg conj h
    rw [Complex.conj_conj] at this
    rw [this]; apply Complex.ext <;> simp
  have hW₆ : conj x₁ ∈ wake (3 / 4) 1 (1 / 4) :=
    mem_wake_of_tendsto hB paraRay_one_lands (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩
      hl₆ hconj_ne
  -- the ray `2/7` lands at a root of `16c² + 4c + 7`, hence at `x₁` or its mirror image: both excluded
  obtain ⟨x₂, hx₂, hl₂⟩ := rayAccum_nonempty_landing (2 / 7)
  have hq27 : (((2 / 7 : ℚ)) : ℝ) = 2 / 7 := by norm_num
  rw [hq27] at hx₂ hl₂
  rcases rayAccum_period_three_cases (m := 2) (by norm_num) hx₂ with h | h | h
  · have h' := quarter_not_mem_rayAccum_periodic (φ := 2 / 7) (p := 3) (m := 2) (by norm_num) le_rfl
      (by push_cast; norm_num) ?_
    · rw [hq27] at h'
      exact h' (h ▸ hx₂)
    · rintro ⟨n, hn⟩
      have h1 : (0 : ℤ) < n := by exact_mod_cast (by push_cast at hn; linarith : (0 : ℝ) < n)
      have h2 : n < 1 := by exact_mod_cast (by push_cast at hn; linarith : (n : ℝ) < 1)
      omega
  · exact not_tendsto_paraRay_two_sevenths (h ▸ hl₂)
  · rcases eq_or_eq_conj_of_roots hroot₁ h with rfl | rfl
    · exact not_mem_wake_of_tendsto_opposite paraRay_zero_lands hA (by norm_num) (by norm_num)
        (φ := 2 / 7) ⟨by norm_num, by norm_num⟩ hl₂ hW₁
    · exact not_mem_wake_of_tendsto_opposite hB paraRay_one_lands (by norm_num) (by norm_num)
        (φ := 2 / 7 + 1) ⟨by norm_num, by norm_num⟩ (tendsto_paraRay_add_one hl₂) hW₆

/-- **The landing point of the ray `1/4`** is `-2` or a root of `c³ + 2c² + 2c + 2`. -/
theorem rayAccum_quarter_cases' {c : ℂ} (hc : c ∈ rayAccum (1 / 4)) :
    c = -2 ∨ c ^ 3 + 2 * c ^ 2 + 2 * c + 2 = 0 := by
  rcases rayAccum_quarter_cases hc with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (h ▸ hc) quarter_not_mem_rayAccum_quarter

end

end MLC.Quadratic
