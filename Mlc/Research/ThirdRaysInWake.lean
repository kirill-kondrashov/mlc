import Mlc.Research.HalfLimb
import Mlc.Research.SecondWakeRoot

/-!
# The rays `1/3`, `2/3` land together at a repelling fixed point throughout a wake around the tip

`third_rays_land_at_fixed_point_real` treats the real segment `[-2, -3/4)`. The first input of the induction
on the wakes `W_n` around the tip `-2` (`SideData` at every parameter of `M ∩ W_n`) needs the same on all of
`M ∩ closure W` for a wake `W` that misses the two period-`2` parabolic parameters `1/4`, `-3/4`:
`M ∩ closure W` is connected (`isPreconnected_mandelbrot_inter_closure_wake`) and contains the tip, so the
dichotomy `landing_together_dichotomy` propagates the landing at the tip.

* `not_mem_closure_wake_of_landing_opposite`: a landing point of a parameter ray in the opposite sector of a wake
  is not in the closure of the wake.
* `third_rays_land_of_mem_closure_wake`: for `c ∈ M ∩ closure W`, the rays `1/3`, `2/3` of `f_c` land at one
  fixed point.
* `third_rays_repelling_of_mem_closure_wake`: that fixed point is repelling for `f_c^2`.
* `neg_two_mem_closure_wake`, `exists_third_rays_data_second_wake`: the case of the second wake
  `W_2 = wake (5/12) (7/12) x₂`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- A landing point of a parameter ray in the opposite sector, off the two rays and their landing point, is not in
the closure of the wake. -/
theorem not_mem_closure_wake_of_landing_opposite {θ₁ θ₂ φ : ℝ} {x y : ℂ}
    (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 x)) (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 x))
    (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) (hφ : θ₂ < φ ∧ φ < θ₁ + 1)
    (hl : Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 y)) (hy : y ∉ paraRayGraph θ₁ θ₂ x) :
    y ∉ closure (wake θ₁ θ₂ x) := by
  have hopen := isOpen_wake h₁ h₂
  have hyW : y ∉ wake θ₁ θ₂ x := by
    intro hyW
    obtain ⟨r, hr, hr1⟩ := ((hl.eventually (hopen.mem_nhds hyW)).and
      (self_mem_nhdsWithin : ∀ᶠ r : ℝ in 𝓝[>] 1, r ∈ Ioi 1)).exists
    exact wake_disjoint_opposite h₁ h₂ h12 h21 hφ hr1 hr
  intro hcl
  exact hy (frontier_wake_subset h₁ h₂ ⟨hcl, by rwa [hopen.interior_eq]⟩)

/-- **The rays `1/3`, `2/3` land together at a fixed point, throughout `M ∩ closure W`.** The wake `W` of two
parameter rays landing together contains the tip `-2` in its closure and misses the parabolic parameters `1/4`,
`-3/4` of period `2` in its closure. -/
theorem third_rays_land_of_mem_closure_wake {θ₁ θ₂ : ℝ} {x : ℂ}
    (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 x)) (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 x))
    (h2 : (-2 : ℂ) ∈ closure (wake θ₁ θ₂ x)) (hq : (1 / 4 : ℂ) ∉ closure (wake θ₁ θ₂ x))
    (hm : (-3 / 4 : ℂ) ∉ closure (wake θ₁ θ₂ x)) {c : ℂ} (hc : c ∈ MandelbrotSet)
    (hcW : c ∈ closure (wake θ₁ θ₂ x)) :
    ∃ z, Tendsto (fun s : ℝ => dynRay c (1 / 3) s) (𝓝[>] 1) (𝓝 z) ∧
      Tendsto (fun s : ℝ => dynRay c (2 / 3) s) (𝓝[>] 1) (𝓝 z) ∧ fc c z = z := by
  set T : Set ℂ := MandelbrotSet ∩ closure (wake θ₁ θ₂ x) with hT
  have hTM : T ⊆ MandelbrotSet := inter_subset_left
  have hM2 : (-2 : ℂ) ∈ MandelbrotSet := MLC.Research.neg_two_mem_mandelbrot
  have hTF : ∀ c ∈ T, c ∉ {c : ℂ | ∃ z, (fc c)^[2] z = z ∧ deriv ((fc c)^[2]) z = 1} := by
    rintro c₁ hc₁ ⟨z, hfix, hd⟩
    rcases parabolic_two_cases hfix hd with ⟨h, -⟩ | h
    · exact hq ((show c₁ = 1 / 4 from h) ▸ hc₁.2)
    · exact hm ((show c₁ = -3 / 4 from h) ▸ hc₁.2)
  have hTc : IsPreconnected T := isPreconnected_mandelbrot_inter_closure_wake h₁ h₂
  have h2T : (-2 : ℂ) ∈ T := ⟨hM2, h2⟩
  have hcT : c ∈ T := ⟨hc, hcW⟩
  rcases landing_together_dichotomy (by norm_num) third_periodic two_thirds_periodic hTM hTF hTc with
    h | h
  · obtain ⟨z, h1, h2'⟩ := h _ hcT
    refine ⟨z, h1, h2', ?_⟩
    have h2'' : Tendsto (fun s : ℝ => dynRay c (2 ^ 1 * (1 / 3)) s) (𝓝[>] 1) (𝓝 z) := by
      norm_num; exact h2'
    have := iterate_landing hc 1 h1 h2''
    simpa using this
  · exfalso
    obtain ⟨z, h1, h2'⟩ := third_rays_land_together_neg_two hM2
    exact h _ h2T z z h1 h2' rfl

/-- The common landing point of the rays `1/3`, `2/3` is a repelling fixed point of `f_c^2`. -/
theorem third_rays_repelling_of_mem_closure_wake {θ₁ θ₂ : ℝ} {x : ℂ}
    (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 x)) (h₂ : Tendsto (paraRay θ₂) (𝓝[>] 1) (𝓝 x))
    (h2 : (-2 : ℂ) ∈ closure (wake θ₁ θ₂ x)) (hq : (1 / 4 : ℂ) ∉ closure (wake θ₁ θ₂ x))
    (hm : (-3 / 4 : ℂ) ∉ closure (wake θ₁ θ₂ x)) {c : ℂ} (hc : c ∈ MandelbrotSet)
    (hcW : c ∈ closure (wake θ₁ θ₂ x)) :
    ∃ z, Tendsto (fun s : ℝ => dynRay c (1 / 3) s) (𝓝[>] 1) (𝓝 z) ∧
      Tendsto (fun s : ℝ => dynRay c (2 / 3) s) (𝓝[>] 1) (𝓝 z) ∧ fc c z = z ∧
      1 < ‖deriv ((fc c)^[2]) z‖ := by
  obtain ⟨z, h13, h23, hfz⟩ := third_rays_land_of_mem_closure_wake h₁ h₂ h2 hq hm hc hcW
  have hpar : c ∉ {c : ℂ | ∃ z, (fc c)^[2] z = z ∧ deriv ((fc c)^[2]) z = 1} := by
    rintro ⟨z', hfix, hd⟩
    rcases parabolic_two_cases hfix hd with ⟨h, -⟩ | h
    · exact hq ((show c = 1 / 4 from h) ▸ hcW)
    · exact hm ((show c = -3 / 4 from h) ▸ hcW)
  obtain ⟨z', h13', -, hrep⟩ := landing_repelling_of_not_parabolic hc (by norm_num : 1 ≤ 2)
    third_periodic hpar
  exact ⟨z, h13, h23, hfz, by rwa [tendsto_nhds_unique h13 h13']⟩

/-- The tip `-2` lies in the closure of the wake of two rays whose angles surround `1/2`. -/
theorem neg_two_mem_closure_wake {θ₁ θ₂ : ℝ} {x : ℂ}
    (h₁ : Tendsto (paraRay θ₁) (𝓝[>] 1) (𝓝 x))
    (h12 : θ₁ < 1 / 2) (h21 : 1 / 2 < θ₂) (hθ : θ₂ < θ₁ + 1) :
    (-2 : ℂ) ∈ closure (wake θ₁ θ₂ x) := by
  have hc := mem_mandelbrot_of_tendsto h₁
  have hsec : ∀ r : ℝ, 1 < r → paraRay (1 / 2) r ∈ wake θ₁ θ₂ x := fun r hr =>
    paraSector_subset_wake (by linarith) hθ hc ⟨((1 / 2 : ℝ), r), ⟨⟨h12, h21⟩, hr⟩, rfl⟩
  refine mem_closure_of_tendsto paraRay_half_lands ?_
  filter_upwards [self_mem_nhdsWithin] with r hr using hsec r hr

/-- **The second wake.** For the wake `W_2` of the rays `5/12`, `7/12`, which land together at the real
`x₂ ∈ (-2, -3/4)`, the rays `1/3`, `2/3` of `f_c` land together at a repelling fixed point, for every
`c ∈ M ∩ closure W_2`. -/
theorem exists_third_rays_data_second_wake : ∃ x : ℝ, x ∈ Ioo (-2 : ℝ) (-3 / 4) ∧
    Tendsto (paraRay (5 / 12)) (𝓝[>] 1) (𝓝 (x : ℂ)) ∧ Tendsto (paraRay (7 / 12)) (𝓝[>] 1) (𝓝 (x : ℂ)) ∧
    ∀ c ∈ MandelbrotSet, c ∈ closure (wake (5 / 12) (7 / 12) (x : ℂ)) →
      ∃ z, Tendsto (fun s : ℝ => dynRay c (1 / 3) s) (𝓝[>] 1) (𝓝 z) ∧
        Tendsto (fun s : ℝ => dynRay c (2 / 3) s) (𝓝[>] 1) (𝓝 z) ∧ fc c z = z ∧
        1 < ‖deriv ((fc c)^[2]) z‖ := by
  obtain ⟨x, hx, -, h5, h7⟩ := five_twelfths_lands_real
  have h2 := neg_two_mem_closure_wake (θ₂ := 7 / 12) h5 (by norm_num) (by norm_num) (by norm_num)
  have hnot : ∀ {φ : ℝ} {y : ℂ}, y ∈ MandelbrotSet → y ≠ (x : ℂ) → (7 / 12 < φ ∧ φ < 5 / 12 + 1) →
      Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 y) → y ∉ closure (wake (5 / 12) (7 / 12) (x : ℂ)) := by
    intro φ y hyM hyx hφ hl
    refine not_mem_closure_wake_of_landing_opposite h5 h7 (by norm_num) (by norm_num) hφ hl ?_
    rintro (h | ⟨r, hr, h | h⟩)
    · exact hyx h
    · exact paraRay_mem hr (h ▸ hyM)
    · exact paraRay_mem hr (h ▸ hyM)
  have hq : (1 / 4 : ℂ) ∉ closure (wake (5 / 12) (7 / 12) (x : ℂ)) := by
    refine hnot (φ := 1) ?_ ?_ ⟨by norm_num, by norm_num⟩ ?_
    · have : (1 / 4 : ℝ) ∈ {t : ℝ | (t : ℂ) ∈ MandelbrotSet} := by
        rw [mandelbrot_real_slice]; exact ⟨by norm_num, le_rfl⟩
      simpa using this
    · intro h
      have := congrArg Complex.re h
      norm_num at this
      linarith [hx.2]
    · refine paraRay_zero_lands.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have := paraRay_add_int 0 1 (show 1 < r from hr)
      simpa using this.symm
  have hm : (-3 / 4 : ℂ) ∉ closure (wake (5 / 12) (7 / 12) (x : ℂ)) := by
    refine hnot (φ := 2 / 3) ?_ ?_ ⟨by norm_num, by norm_num⟩ paraRay_two_thirds_lands
    · have : (-3 / 4 : ℝ) ∈ {t : ℝ | (t : ℂ) ∈ MandelbrotSet} := by
        rw [mandelbrot_real_slice]; exact ⟨by norm_num, by norm_num⟩
      simpa using this
    · intro h
      have := congrArg Complex.re h
      norm_num at this
      linarith [hx.2]
  exact ⟨x, hx, h5, h7, fun c hc hcW => third_rays_repelling_of_mem_closure_wake h5 h7 h2 hq hm hc hcW⟩

end

end MLC.Quadratic
