import Mlc.Foundations.FDynConverseLanding
import Mlc.Foundations.FDynCycleContinuation
import Mlc.Foundations.FRiemMontel

/-!
# The dynamical rays as holomorphic functions of the parameter, below the critical level

* `differentiableAt_implicit`: a continuous solution `ζ(c)` of `φ(c, ζ(c)) = w` is holomorphic, if `φ` is continuous, holomorphic in each
  variable, and `∂φ/∂z ≠ 0`.
* `differentiableOn_dynRay_param`: at a high potential the point of the ray `θ` of `f_c` is holomorphic in `c`.
* **`exists_ray_family`**: let the disc `B` not meet the parameter rays `2^j θ`, `j ≥ 0`. Then the points of the ray `θ` of `f_c` at the potential
  `t` continue to all `t > 0` and all `c ∈ B`, holomorphically in `c`: a chain of square roots, as the ray `2^{j+1} θ` does not run into `c`.
* **`exists_paraRay_lands_of_parabolic`**: let the ray `θ`, `2^d θ ≡ θ`, of `f_{c₁}`, `c₁ ∈ M`, land at a point with the multiplier `1` for `f^d`. Then
  a parameter ray `2^j θ`, `j < d`, lands at `c₁`. Otherwise the family has a holomorphic limit `w(c)` on a disc (Montel), a fixed point of `f_c^d`,
  whose multiplier has modulus `≥ 1` (on `M` as `w(c)` is a landing point, off `M` as there is no attracting cycle) and is `1` at `c₁`; so it is
  constant, but only finitely many parameters have a fixed point of `f^d` with the multiplier `1`.

By hand: the direction "a parabolic landing point gives a parameter ray" is classical (Douady–Hubbard; Milnor, *Periodic orbits, external rays and
the Mandelbrot set*); this proof uses no count of the hyperbolic components and no transversality. No improvement on the literature.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-! ## An implicit function -/

/-- **A continuous solution of `φ(c, ζ(c)) = w` is holomorphic**, if `φ` is continuous near `(c₀, z₀)` and holomorphic in each variable. -/
theorem differentiableAt_implicit {φ : ℂ → ℂ → ℂ} {ζ : ℂ → ℂ} {c₀ w : ℂ} {r : ℝ} (hr : 0 < r)
    (hcont : ∀ z ∈ closedBall (ζ c₀) r, ContinuousAt (fun p : ℂ × ℂ => φ p.1 p.2) (c₀, z))
    (hz : ∀ᶠ c in 𝓝 c₀, DifferentiableOn ℂ (φ c) (closedBall (ζ c₀) r)) (hc : DifferentiableAt ℂ (fun c => φ c (ζ c₀)) c₀)
    (hd : deriv (φ c₀) (ζ c₀) ≠ 0) (hζ : ContinuousAt ζ c₀) (hw : ∀ᶠ c in 𝓝 c₀, φ c (ζ c) = w) : DifferentiableAt ℂ ζ c₀ := by
  set z₀ := ζ c₀ with hz₀
  have hz0 := hz.self_of_nhds
  have hdiff0 : DifferentiableAt ℂ (φ c₀) z₀ := hz0.differentiableAt (closedBall_mem_nhds _ hr)
  set g : ℂ → ℂ → ℂ := fun c z => φ c z - φ c₀ z with hg
  -- `g_c` is uniformly small
  have hsmall : ∀ ε > 0, ∀ᶠ c in 𝓝 c₀, ∀ z ∈ closedBall z₀ r, ‖g c z‖ < ε := by
    intro ε hε
    refine (isCompact_closedBall z₀ r).eventually_forall_of_forall_eventually fun z hz => ?_
    have h1 : ContinuousAt (fun p : ℂ × ℂ => φ p.1 p.2 - φ c₀ p.2) (c₀, z) := by
      refine (hcont z hz).sub ?_
      exact ContinuousAt.comp (g := fun p : ℂ × ℂ => φ p.1 p.2) (f := fun p : ℂ × ℂ => (c₀, p.2)) (hcont z hz)
        (continuousAt_const.prodMk continuousAt_snd)
    have h2 := h1.norm.eventually_lt (continuousAt_const (y := ε)) (by simpa using hε)
    exact h2
  -- the slopes of `g_c` are small
  have hslope : Tendsto (fun c => (g c (ζ c) - g c z₀) / (ζ c - z₀)) (𝓝 c₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hsmall (ε * (r / 2) / 2) (by positivity), hz, hζ.eventually_mem (ball_mem_nhds z₀ (half_pos hr))] with c h1 h2 h3
    have hgd : DifferentiableOn ℂ (g c) (closedBall z₀ r) := h2.sub hz0
    have hder : ∀ z ∈ ball z₀ (r / 2), ‖deriv (g c) z‖ ≤ ε / 2 := by
      intro z hz
      have hsub : closedBall z (r / 2) ⊆ closedBall z₀ r := closedBall_subset_closedBall' (by linarith [mem_ball.1 hz])
      have := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hr) (hgd.diffContOnCl_ball hsub)
        (fun x hx => (h1 x (hsub (sphere_subset_closedBall hx))).le)
      refine this.trans (le_of_eq ?_)
      field_simp
    have hlip := (convex_ball z₀ (r / 2)).norm_image_sub_le_of_norm_deriv_le (f := g c)
      (fun z hz => hgd.differentiableAt (closedBall_mem_nhds_of_mem (ball_subset_ball (by linarith) hz))) hder (mem_ball_self (half_pos hr)) h3
    rw [dist_zero_right, norm_div]
    rcases eq_or_ne (ζ c - z₀) 0 with h0 | h0
    · rw [h0, norm_zero, div_zero]; exact hε
    · rw [div_lt_iff₀ (norm_pos_iff.2 h0)]
      nlinarith [norm_pos_iff.2 h0]
  set A : ℂ → ℂ := fun c => dslope (φ c₀) z₀ (ζ c) + (g c (ζ c) - g c z₀) / (ζ c - z₀) with hA
  have hAlim : Tendsto A (𝓝 c₀) (𝓝 (deriv (φ c₀) z₀)) := by
    have h1 : ContinuousAt (dslope (φ c₀) z₀) z₀ := continuousAt_dslope_same.2 hdiff0
    have h2 : Tendsto (fun c => dslope (φ c₀) z₀ (ζ c)) (𝓝 c₀) (𝓝 (deriv (φ c₀) z₀)) := by
      have := h1.tendsto.comp hζ.tendsto
      rwa [dslope_same] at this
    simpa using h2.add hslope
  have hAeq : ∀ c, (ζ c - z₀) * A c = φ c (ζ c) - φ c z₀ := by
    intro c
    rcases eq_or_ne (ζ c - z₀) 0 with h0 | h0
    · rw [h0, sub_eq_zero.1 h0]; ring
    · have h1 : (ζ c - z₀) * dslope (φ c₀) z₀ (ζ c) = φ c₀ (ζ c) - φ c₀ z₀ := by
        have := sub_smul_dslope (φ c₀) z₀ (ζ c)
        rwa [smul_eq_mul] at this
      simp only [hA, hg, mul_add, h1]
      field_simp
      ring
  have hw0 : φ c₀ z₀ = w := hw.self_of_nhds
  have hlim : Tendsto (slope ζ c₀) (𝓝[≠] c₀) (𝓝 (-deriv (fun c => φ c z₀) c₀ / deriv (φ c₀) z₀)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hc.hasDerivAt).neg.div (hAlim.mono_left nhdsWithin_le_nhds) hd
    refine h1.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hw, nhdsWithin_le_nhds (hAlim.eventually_ne hd)] with c h2 h3
    have h4 := hAeq c
    rw [h2, ← hw0] at h4
    show -(slope (fun c => φ c z₀) c₀ c) / A c = slope ζ c₀ c
    rw [slope_def_field, slope_def_field, div_eq_iff h3, ← hz₀, div_mul_eq_mul_div, h4]
    ring
  exact (hasDerivAt_iff_tendsto_slope.2 hlim).differentiableAt

/-! ## The rays at a high potential -/

lemma differentiable_orbit_param (z : ℂ) (j : ℕ) : Differentiable ℂ (fun c => orbit c z j) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    have : (fun c => orbit c z (j + 1)) = fun c => (orbit c z j) ^ 2 + c := by
      funext c; simp [orbit_succ, fc]
    rw [this]
    exact (ih.pow 2).add differentiable_id

/-- The Böttcher coordinate at a fixed point `z` is holomorphic in the parameter. -/
lemma differentiableAt_bottcher_param {c₀ z : ℂ} (h : R c₀ < ‖z‖) : DifferentiableAt ℂ (fun c => bottcher c z) c₀ := by
  have hU : IsOpen {c : ℂ | R c < ‖z‖} := isOpen_lt continuous_R continuous_const
  have hterm : ∀ j : ℕ, DifferentiableOn ℂ (fun c : ℂ => bottcherTerm c z j) {c : ℂ | R c < ‖z‖} := by
    intro j c hc
    have hcd : z ∈ bottcherDom c := hc
    have hj := norm_gt_of_mem_dom hcd j
    have hne : orbit c z j ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hj
      linarith [R_pos c]
    have h1 : DifferentiableAt ℂ (fun c : ℂ => orbit c z j) c := differentiable_orbit_param _ _ c
    have h2 : DifferentiableAt ℂ (fun c : ℂ => 1 + c / orbit c z j ^ 2) c :=
      (differentiableAt_const (1 : ℂ)).add ((differentiableAt_id (𝕜 := ℂ)).div (h1.pow 2) (pow_ne_zero 2 hne))
    have h3 := h2.clog (one_add_div_sq_mem_slitPlane hj)
    simp only [bottcherTerm]
    exact ((differentiableAt_const _).mul h3).differentiableWithinAt
  have hexp : DifferentiableOn ℂ (fun c : ℂ => bottcherExp c z) {c : ℂ | R c < ‖z‖} := by
    refine differentiableOn_tsum_of_summable_norm (u := fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1) * (3 / 8))
      ?_ hterm hU (fun j c hc => ?_)
    · have hg : Summable fun j : ℕ => (1 / 2 : ℝ) ^ j :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine ((hg.mul_right (3 / 8 : ℝ)).mul_left (1 / 2 : ℝ)).congr fun j => ?_
      ring
    · have hcd : z ∈ bottcherDom c := hc
      refine (norm_bottcherTerm_le_uniform hcd j).trans ?_
      have := norm_div_R_sq_le c
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ((differentiableOn_const z).mul hexp.cexp).differentiableAt (hU.mem_nhds h)

/-- The derivative of the Böttcher coordinate in `z` does not vanish. -/
lemma deriv_bottcher_ne_zero {c z : ℂ} (h : farRadius c < ‖z‖) : deriv (bottcher c) z ≠ 0 :=
  MLC.Foundations.Riem.deriv_ne_zero_of_injOn (isOpen_lt continuous_const continuous_norm)
    ((bottcher_differentiableOn c).mono fun _ hz => lt_of_le_of_lt (R_le_big c) hz) (bottcher_injOn c) (lt_of_le_of_lt (le_max_left _ _) h)

/-- **The points of a ray at a high potential are holomorphic in the parameter.** -/
theorem differentiableAt_dynRay_param {c₀ : ℂ} {θ s : ℝ} (hs : Real.exp (green_function c₀ 0) < s) (hfar : farRadius c₀ < ‖dynRay c₀ θ s‖) :
    DifferentiableAt ℂ (fun c => dynRay c θ s) c₀ := by
  have hG : ∀ᶠ c in 𝓝 c₀, Real.exp (green_function c 0) < s :=
    (Real.continuous_exp.comp continuous_green_zero).continuousAt.eventually_lt continuousAt_const hs
  have hcont : ContinuousAt (fun c => dynRay c θ s) c₀ := by
    have hopen : IsOpen {p : ℂ × ℝ × ℝ | Real.exp (green_function p.1 0) < p.2.2} :=
      isOpen_lt ((Real.continuous_exp.comp continuous_green_zero).comp continuous_fst) (by fun_prop)
    have h1 := continuousOn_dynRay.continuousAt (hopen.mem_nhds (x := (c₀, θ, s)) hs)
    exact ContinuousAt.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2) (f := fun c : ℂ => (c, θ, s)) h1
      (continuousAt_id.prodMk continuousAt_const)
  have hR : R c₀ < ‖dynRay c₀ θ s‖ := far_subset_dom hfar
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (isOpen_bottcherDom c₀) _ hR
  have hcfar : Continuous farRadius := continuous_farRadius
  refine differentiableAt_implicit (φ := bottcher) (w := paraRayPt θ s) (r := r / 2) (half_pos hr) ?_ ?_ (differentiableAt_bottcher_param hR)
    (deriv_bottcher_ne_zero hfar) hcont ?_
  · intro z hz
    have hz' : R c₀ < ‖z‖ := hsub (closedBall_subset_ball (by linarith) hz)
    have := continuousOn_bottcherExp_joint.continuousAt (isOpen_bottcherDom_joint.mem_nhds (x := (c₀, z)) hz')
    exact continuousAt_snd.mul this.cexp
  · have h1 : ∀ᶠ c in 𝓝 c₀, ∀ z ∈ closedBall (dynRay c₀ θ s) (r / 2), R c < ‖z‖ := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually fun z hz => ?_
      exact isOpen_bottcherDom_joint.mem_nhds (x := (c₀, z)) (hsub (closedBall_subset_ball (by linarith) hz))
    filter_upwards [h1] with c hc
    exact (bottcher_differentiableOn c).mono hc
  · filter_upwards [hG, hcfar.continuousAt.eventually_lt hcont.norm hfar] with c h1 h2
    have h3 := (psiU_mem (paraRayPt_mem_Omc (ξ := θ) h1)).2
    exact (bottcherU_eq_bottcher (goodLog_choice c).1.eq_log h2).symm.trans h3

/-- On a compact set of parameters the points of high potential are far away. -/
lemma exists_far_potential {K : Set ℂ} (hK : IsCompact K) : ∃ T : ℝ, 0 < T ∧ ∀ c ∈ K, green_function c 0 < T ∧
    ∀ z, T ≤ green_function c z → farRadius c < ‖z‖ := by
  obtain ⟨M₁, h₁⟩ := hK.bddAbove_image continuous_farRadius.continuousOn
  obtain ⟨M₂, h₂⟩ := (hK.prod (isCompact_closedBall (0 : ℂ) M₁)).bddAbove_image continuous_green_joint.continuousOn
  obtain ⟨M₃, h₃⟩ := hK.bddAbove_image continuous_green_zero.continuousOn
  refine ⟨max 1 (max (M₂ + 1) (M₃ + 1)), by positivity, fun c hc => ⟨?_, fun z hz => ?_⟩⟩
  · have : green_function c 0 ≤ M₃ := h₃ (mem_image_of_mem _ hc)
    linarith [le_max_right (1 : ℝ) (max (M₂ + 1) (M₃ + 1)), le_max_right (M₂ + 1) (M₃ + 1)]
  · by_contra h
    have h4 := h₁ (mem_image_of_mem _ hc)
    have h5 := h₂ (mem_image_of_mem _ (x := (c, z)) ⟨hc, by rw [mem_closedBall, dist_zero_right]; exact (not_lt.1 h).trans h4⟩)
    simp only at h5
    linarith [le_max_right (1 : ℝ) (max (M₂ + 1) (M₃ + 1)), le_max_left (M₂ + 1) (M₃ + 1)]

/-! ## The chain of square roots -/

/-- If the ray `θ` of `f_c` runs into `c`, `c` is on the parameter ray `θ`. -/
lemma eq_paraRay_of_dynRay_eq {c : ℂ} {θ s : ℝ} (hs : Real.exp (green_function c 0) < s) (h : dynRay c θ s = c) : c = paraRay θ s := by
  have h1 : 1 < s := (one_le_exp_green_zero c).trans_lt hs
  have hg := green_dynRay (ξ := θ) hs
  have hc : c ∉ MandelbrotSet := by
    intro hc
    rw [h] at hg
    have h0 : green_function c c = 0 := by
      have h2 := PuzzleBase.green_fc (c := c) 0
      have h3 : green_function c 0 = 0 := by
        by_contra h3
        exact (green_function_pos_iff_not_mem_K c 0).1 (lt_of_le_of_ne (green_function_nonneg c 0) (Ne.symm h3)) hc
      rw [h3, show fc c 0 = c by simp [fc]] at h2
      linarith
    rw [h0] at hg
    exact absurd hg (Real.log_pos h1).ne
  have hw := paraRayPt_mem_Omc (ξ := θ) hs
  have hgood : GoodLog c (ellOut c) := ⟨ellOut_spec hc, bottcherU_injOn hc (ellOut_spec hc), bottcherU_surjOn hc (ellOut_spec hc)⟩
  have h2 : psiC c (ellOut c) (paraRayPt θ s) = c := (psiC_eq_of_good hgood (goodLog_choice c) hw).trans h
  have h3 : PhiMExt c = paraRayPt θ s := by
    have := (psiC_mem' hgood hw).2
    rwa [h2] at this
  have hp := psiM_mem (one_lt_norm_paraRayPt (θ := θ) h1)
  exact phiMExt_injOn hc hp.1 (h3.trans hp.2.symm)

/-- **The continued rays.** Let the disc `B` not meet the parameter rays `2^j θ`, and let `T > G_c(0)` be a potential above which the rays are
holomorphic in the parameter `c ∈ B`. For every `k` the ray `θ` has a continuation `E(c, t)` to the potentials `t > T / 2^k`. -/
theorem exists_ray_family {c₁ : ℂ} {ρ T : ℝ} {θ : ℝ} (hρ : 0 < ρ) (hT : 0 < T) (hTc : ∀ c ∈ ball c₁ ρ, green_function c 0 < T)
    (hol : ∀ c ∈ ball c₁ ρ, ∀ (φ : ℝ) (t : ℝ), T < t → DifferentiableAt ℂ (fun c => dynRay c φ (Real.exp t)) c)
    (hoff : ∀ (j : ℕ) (r : ℝ), 1 < r → paraRay (2 ^ j * θ) r ∉ ball c₁ ρ) (k : ℕ) :
    ∀ j : ℕ, ∃ E : ℂ × ℝ → ℂ, ContinuousOn E (ball c₁ ρ ×ˢ Ioi (T / 2 ^ k)) ∧
      (∀ c ∈ ball c₁ ρ, ∀ t, T / 2 ^ k < t → green_function c (E (c, t)) = t) ∧
      (∀ c ∈ ball c₁ ρ, ∀ t, T / 2 ^ k < t → green_function c 0 < t → E (c, t) = dynRay c (2 ^ j * θ) (Real.exp t)) ∧
      ∀ c ∈ ball c₁ ρ, ∀ t, T / 2 ^ k < t → DifferentiableAt ℂ (fun c => E (c, t)) c := by
  have hrayc : ∀ φ : ℝ, ContinuousOn (fun p : ℂ × ℝ => dynRay p.1 φ (Real.exp p.2)) {p | green_function p.1 0 < p.2} := fun φ => by
    refine continuousOn_dynRay.comp (f := fun p : ℂ × ℝ => (p.1, φ, Real.exp p.2)) (by fun_prop) fun p hp => ?_
    exact Real.exp_lt_exp.2 hp
  have hgr : ∀ (c : ℂ) (φ t : ℝ), green_function c 0 < t → green_function c (dynRay c φ (Real.exp t)) = t := fun c φ t ht => by
    rw [green_dynRay (Real.exp_lt_exp.2 ht), Real.log_exp]
  induction k with
  | zero =>
    intro j
    simp only [pow_zero, div_one]
    exact ⟨fun p => dynRay p.1 (2 ^ j * θ) (Real.exp p.2), (hrayc _).mono fun p hp => (hTc _ hp.1).trans hp.2,
      fun c hc t ht => hgr c _ t ((hTc c hc).trans ht), fun c hc t ht _ => rfl, fun c hc t ht => hol c hc _ t ht⟩
  | succ k ih =>
    intro j
    obtain ⟨E', h1, h2, h3, h4⟩ := ih (j + 1)
    set U : Set (ℂ × ℝ) := ball c₁ ρ ×ˢ Ioi (T / 2 ^ (k + 1)) with hU
    have hdb : ∀ {t : ℝ}, T / 2 ^ (k + 1) < t → T / 2 ^ k < 2 * t := fun {t} ht => by
      have : T / 2 ^ k = 2 * (T / 2 ^ (k + 1)) := by rw [pow_succ]; field_simp
      linarith
    have hpos : 0 < T / 2 ^ (k + 1) := by positivity
    set H : ℂ × ℝ → ℂ := fun p => E' (p.1, 2 * p.2) - p.1 with hH
    have hHc : ContinuousOn H U := by
      refine ContinuousOn.sub (h1.comp (f := fun p : ℂ × ℝ => (p.1, 2 * p.2)) (by fun_prop) fun p hp => ⟨hp.1, hdb hp.2⟩) continuousOn_fst
    -- the continued ray `2^{j+1} θ` does not run into `c`
    have hne : ∀ p ∈ U, H p ≠ 0 := by
      rintro ⟨c, t⟩ ⟨hc, ht⟩ h0
      have hc : c ∈ ball c₁ ρ := hc
      have ht : T / 2 ^ (k + 1) < t := ht
      have h5 : E' (c, 2 * t) = c := sub_eq_zero.1 h0
      have h6 := h2 c hc (2 * t) (hdb ht)
      have h7 : green_function c c = 2 * green_function c 0 := by
        have := PuzzleBase.green_fc (c := c) 0
        rwa [show fc c 0 = c by simp [fc]] at this
      rw [h5, h7] at h6
      have h8 : green_function c 0 < 2 * t := by linarith
      have h9 := h3 c hc (2 * t) (hdb ht) h8
      rw [h5] at h9
      have h10 := eq_paraRay_of_dynRay_eq (Real.exp_lt_exp.2 h8) h9.symm
      exact hoff (j + 1) (Real.exp (2 * t)) (Real.one_lt_exp_iff.2 (by linarith)) (h10 ▸ hc)
    have hUo : IsOpen U := isOpen_ball.prod isOpen_Ioi
    have hUs : IsSimplyConnected U := by
      have hconv : Convex ℝ U := (convex_ball _ _).prod (convex_Ioi _)
      have hn : U.Nonempty := ⟨(c₁, T / 2 ^ (k + 1) + 1), mem_ball_self hρ, by simp⟩
      have := hconv.contractibleSpace hn
      exact (inferInstance : SimplyConnectedSpace U)
    obtain ⟨F, hFc, hF⟩ := Complex.exists_continuousOn_pow_eq hUs hUo hHc (by rintro ⟨p, hp, h0⟩; exact hne p hp h0) (two_ne_zero)
    -- the true ray is a square root too
    set D : ℂ × ℝ → ℂ := fun p => dynRay p.1 (2 ^ j * θ) (Real.exp p.2) with hD
    have hDsq : ∀ p ∈ U, green_function p.1 0 < p.2 → D p ^ 2 = H p := by
      rintro ⟨c, t⟩ ⟨hc, ht⟩ hG
      have hc : c ∈ ball c₁ ρ := hc
      have ht : T / 2 ^ (k + 1) < t := ht
      have hG : green_function c 0 < t := hG
      have h5 := fc_dynRay (c := c) (ξ := 2 ^ j * θ) (Real.exp_lt_exp.2 hG)
      have h6 := h3 c hc (2 * t) (hdb ht) (by linarith)
      have e1 : (2 : ℝ) * (2 ^ j * θ) = 2 ^ (j + 1) * θ := by ring
      have e2 : Real.exp t ^ 2 = Real.exp (2 * t) := by rw [← Real.exp_nat_mul]; norm_num
      rw [e1, e2, ← h6] at h5
      show dynRay c (2 ^ j * θ) (Real.exp t) ^ 2 = E' (c, 2 * t) - c
      rw [← h5, fc]; ring
    have hT1 : T / 2 ^ (k + 1) < T + 1 := by
      have : T / 2 ^ (k + 1) ≤ T := div_le_self hT.le (one_le_pow₀ one_le_two)
      linarith
    have hp₀ : (c₁, T + 1) ∈ U := ⟨mem_ball_self hρ, hT1⟩
    -- the right sign at one point
    obtain ⟨σ, hσ, hσ0⟩ : ∃ σ : ℂ, σ ^ 2 = 1 ∧ σ * F (c₁, T + 1) = D (c₁, T + 1) := by
      have h5 : D (c₁, T + 1) ^ 2 = F (c₁, T + 1) ^ 2 :=
        (hDsq _ hp₀ (by show green_function c₁ 0 < T + 1; linarith [hTc c₁ (mem_ball_self hρ)])).trans (hF _).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h | h
      · exact ⟨1, one_pow 2, by rw [h, one_mul]⟩
      · exact ⟨-1, by norm_num, by rw [h, neg_one_mul]⟩
    set E : ℂ × ℝ → ℂ := fun p => σ * F p with hE
    have hEc : ContinuousOn E U := continuousOn_const.mul hFc
    have hEsq : ∀ p, E p ^ 2 = H p := fun p => by simp only [hE]; rw [mul_pow, hσ, one_mul, hF]
    have hDne : ∀ p ∈ U, green_function p.1 0 < p.2 → D p ≠ 0 := fun p hp hG h0 => hne p hp (by rw [← hDsq p hp hG, h0]; ring)
    -- equal on a connected set through a point where they are equal
    have hprop : ∀ S ⊆ U, IsPreconnected S → (∀ p ∈ S, green_function p.1 0 < p.2) → ∀ p ∈ S, E p = D p → EqOn E D S := by
      intro S hSU hS hG p hp he
      exact hS.eq_of_sq_eq (hEc.mono hSU) ((hrayc _).mono hG)
        (fun q hq => by simp only [Pi.pow_apply]; rw [hEsq, hDsq q (hSU hq) (hG q hq)]) (fun hq => hDne _ (hSU hq) (hG _ hq)) hp he
    have hlevel : ∀ c ∈ ball c₁ ρ, E (c, T + 1) = D (c, T + 1) := by
      intro c hc
      refine hprop (ball c₁ ρ ×ˢ {T + 1}) (fun p hp => ⟨hp.1, by rw [mem_Ioi, hp.2]; exact hT1⟩)
        ((convex_ball _ _).isPreconnected.prod isPreconnected_singleton) (fun p hp => ?_) (c₁, T + 1) ⟨mem_ball_self hρ, rfl⟩ hσ0 ⟨hc, rfl⟩
      rw [show p.2 = T + 1 from hp.2]; linarith [hTc _ hp.1]
    have hED : ∀ c ∈ ball c₁ ρ, ∀ t, T / 2 ^ (k + 1) < t → green_function c 0 < t → E (c, t) = D (c, t) := by
      intro c hc t ht hG
      have hsub : ∀ p ∈ ({c} : Set ℂ) ×ˢ (Ioi (T / 2 ^ (k + 1)) ∩ Ioi (green_function c 0)), p ∈ U ∧ green_function p.1 0 < p.2 := by
        rintro ⟨c', t'⟩ ⟨hc', ht'⟩
        have hc' : c' = c := hc'
        subst hc'
        exact ⟨⟨hc, ht'.1⟩, ht'.2⟩
      exact hprop _ (fun p hp => (hsub p hp).1) (isPreconnected_singleton.prod ((convex_Ioi _).inter (convex_Ioi _)).isPreconnected)
        (fun p hp => (hsub p hp).2) (c, T + 1) ⟨rfl, hT1, by have := hTc c hc; show green_function c 0 < T + 1; linarith⟩ (hlevel c hc)
        ⟨rfl, ht, hG⟩
    refine ⟨E, hEc, fun c hc t ht => ?_, hED, fun c hc t ht => ?_⟩
    · have h5 : fc c (E (c, t)) = E' (c, 2 * t) := by
        rw [fc, hEsq]; simp only [hH]; ring
      have h6 := PuzzleBase.green_fc (c := c) (E (c, t))
      rw [h5, h2 c hc _ (hdb ht)] at h6
      linarith
    · have hmem : (c, t) ∈ U := ⟨hc, ht⟩
      refine differentiableAt_of_pow_eq (m := 2) two_pos (H := fun c => E' (c, 2 * t) - c) ?_ ((h4 c hc _ (hdb ht)).sub differentiableAt_id)
        (hne _ hmem) (Eventually.of_forall fun c' => hEsq (c', t))
      exact ContinuousAt.comp (g := E) (f := fun c : ℂ => (c, t)) (hEc.continuousAt (hUo.mem_nhds hmem)) (by fun_prop)

/-! ## A parabolic landing point gives a parameter ray -/

/-- `M` accumulates at each of its points. -/
lemma accPt_mandelbrot {c₁ : ℂ} (hc₁ : c₁ ∈ MandelbrotSet) : AccPt c₁ (𝓟 MandelbrotSet) := by
  have h0 : (0 : ℂ) ∈ MandelbrotSet := mem_mandelbrot_of_attracting (z := 0) (n := 1) le_rfl (by simp [fc]) (by
    have : deriv ((fc 0)^[1]) 0 = 0 := by
      have e : (fc 0)^[1] = fun z : ℂ => z ^ 2 := by funext z; simp [fc]
      rw [e]; simp
    rw [this]; simp)
  have h2 : (-1 : ℂ) ∈ MandelbrotSet := mem_mandelbrot_of_attracting (z := 0) (n := 2) one_le_two (by simp [fc]) (by
    have : deriv ((fc (-1))^[2]) 0 = 0 := by
      have e : (fc (-1))^[2] = fun z : ℂ => (z ^ 2 + -1) ^ 2 + -1 := by funext z; simp [fc]
      have h : HasDerivAt (fun z : ℂ => (z ^ 2 + -1) ^ 2 + -1) _ 0 := ((((hasDerivAt_id (0 : ℂ)).pow 2).add_const (-1)).pow 2).add_const (-1)
      rw [e, h.deriv]; simp
    rw [this]; simp)
  refine isPreconnected_mandelbrot.preperfect_of_nontrivial ⟨0, h0, -1, h2, by norm_num⟩ c₁ hc₁

/-- A parameter outside a landing parameter ray and its landing point has a disc that does not meet the ray. -/
lemma exists_ball_disjoint_paraRay {θ : ℝ} {x c₁ : ℂ} (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 x)) (hc₁ : c₁ ∈ MandelbrotSet) (hne : c₁ ≠ x) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ r, 1 < r → paraRay θ r ∉ ball c₁ ρ := by
  have hcl := RayToInfty.isClosed_rayWithLanding (rayToInfty_paraRay h)
  have hc : c₁ ∉ rayWithLanding (paraRay θ) x := by
    rintro (⟨r, hr, h1⟩ | h1)
    · exact paraRay_mem hr (h1 ▸ hc₁)
    · exact hne h1
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl c₁ hc
  filter_upwards [Ioo_mem_nhdsGT hε] with ρ hρ r hr hmem
  exact hsub (ball_subset_ball hρ.2.le hmem) (Or.inl ⟨r, hr, rfl⟩)

/-- **The landing point of a ray, as a holomorphic function of the parameter**, on a disc that does not meet the parameter rays `2^j θ`. -/
theorem exists_landing_family {c₁ : ℂ} {ρ θ : ℝ} (hρ : 0 < ρ) (hoff : ∀ (j : ℕ) (r : ℝ), 1 < r → paraRay (2 ^ j * θ) r ∉ ball c₁ ρ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (ball c₁ ρ) ∧
      ∀ c ∈ ball c₁ ρ, c ∈ MandelbrotSet → ∀ w, Tendsto (fun s : ℝ => dynRay c θ s) (𝓝[>] 1) (𝓝 w) → g c = w := by
  obtain ⟨T, hT, hTB⟩ := exists_far_potential (isCompact_closedBall c₁ ρ)
  have hfam := exists_ray_family (θ := θ) hρ hT (fun c hc => (hTB c (ball_subset_closedBall hc)).1) (fun c hc φ t ht => by
    have hG := (hTB c (ball_subset_closedBall hc)).1.trans ht
    refine differentiableAt_dynRay_param (Real.exp_lt_exp.2 hG) ((hTB c (ball_subset_closedBall hc)).2 _ ?_)
    rw [green_dynRay (Real.exp_lt_exp.2 hG), Real.log_exp]; exact ht.le) hoff
  choose E hE using fun k => hfam k 0
  set t : ℕ → ℝ := fun k => 2 * T / 2 ^ k with ht
  have htk : ∀ k, T / 2 ^ k < t k := fun k => by
    simp only [ht]; gcongr; linarith
  have ht0 : ∀ k, 0 < t k := fun k => lt_trans (by positivity) (htk k)
  -- a limit
  obtain ⟨g, ψ, hψ, hlim, hgd⟩ := MLC.Foundations.Riem.montel_of_bounded (U := ball c₁ ρ) isOpen_ball (f := fun k c => E k (c, t k))
    (M := max (48 * (1 + (‖c₁‖ + ρ))) (Real.exp (2 * T) + 1))
    (fun k c hc => ((hE k).2.2.2 c hc _ (htk k)).differentiableWithinAt) (fun k c hc => by
      have h1 := (hE k).2.1 c hc _ (htk k)
      have h2 : t k ≤ 2 * T := div_le_self (by linarith) (one_le_pow₀ one_le_two)
      refine (norm_le_of_green_le c (h1.le.trans h2)).trans (max_le_max ?_ le_rfl)
      have h3 : ‖c‖ ≤ ‖c₁‖ + ρ := by
        have := norm_le_norm_add_norm_sub' c c₁
        rw [mem_ball, dist_eq_norm] at hc
        linarith
      gcongr)
  have hsM : Tendsto (fun k => Real.exp (t (ψ k))) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => Real.one_lt_exp_iff.2 (ht0 _)⟩
    have h1 : Tendsto t atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul (2 * T)
      rw [mul_zero] at this
      refine this.congr fun k => ?_
      simp only [ht, div_eq_mul_inv, one_mul, inv_pow]
    have h2 := (Real.continuous_exp.tendsto 0).comp (h1.comp hψ.tendsto_atTop)
    rwa [Real.exp_zero] at h2
  -- on `M` it is the landing point
  have hgM : ∀ c ∈ ball c₁ ρ, c ∈ MandelbrotSet → ∀ w, Tendsto (fun s : ℝ => dynRay c θ s) (𝓝[>] 1) (𝓝 w) → g c = w := by
    intro c hc hcM w hw
    refine tendsto_nhds_unique (hlim.tendsto_at hc) ((hw.comp hsM).congr fun k => ?_)
    have h0 : green_function c 0 = 0 := by
      by_contra h3
      exact (green_function_pos_iff_not_mem_K c 0).1 (lt_of_le_of_ne (green_function_nonneg c 0) (Ne.symm h3)) hcM
    have := (hE (ψ k)).2.2.1 c hc _ (htk _) (by rw [h0]; exact ht0 _)
    rw [pow_zero, one_mul] at this
    exact this.symm
  exact ⟨g, hgd.analyticOnNhd isOpen_ball, hgM⟩

/-- **A family of fixed points with the multiplier `1` at the centre of a disc is not repelling or indifferent on the disc.** -/
theorem false_of_one_le_multiplier {c₁ : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ} (hd : 1 ≤ d) {g : ℂ → ℂ} (hgA : AnalyticOnNhd ℂ g (ball c₁ ρ))
    (hfix : ∀ c ∈ ball c₁ ρ, (fc c)^[d] (g c) = g c) (hge : ∀ c ∈ ball c₁ ρ, 1 ≤ ‖deriv ((fc c)^[d]) (g c)‖)
    (h1 : deriv ((fc c₁)^[d]) (g c₁) = 1) : False := by
  set lam : ℂ → ℂ := fun c => deriv ((fc c)^[d]) (g c) with hlam
  have hlamd : ∀ c ∈ ball c₁ ρ, DifferentiableAt ℂ lam c := fun c hc => (analyticAt_multiplier d (hgA c hc)).differentiableAt
  have hge : ∀ c ∈ ball c₁ ρ, 1 ≤ ‖lam c‖ := hge
  have h1 : lam c₁ = 1 := h1
  have hconst : EqOn (fun c => (lam c)⁻¹) (fun _ => (lam c₁)⁻¹) (ball c₁ ρ) := by
    refine Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected isOpen_ball (fun c hc => ?_) (mem_ball_self hρ) ?_
    · refine ((hlamd c hc).inv fun h0 => ?_).differentiableWithinAt
      have := hge c hc
      rw [h0, norm_zero] at this; linarith
    · intro c hc
      show ‖(lam c)⁻¹‖ ≤ ‖(lam c₁)⁻¹‖
      rw [h1, norm_inv, inv_one, norm_one]
      exact inv_le_one_of_one_le₀ (hge c hc)
  have hinf : (ball c₁ ρ).Infinite := infinite_of_mem_nhds c₁ (ball_mem_nhds c₁ hρ)
  refine hinf ((finite_parabolic hd).subset fun c hc => ⟨g c, hfix c hc, ?_⟩)
  have h2 : (lam c)⁻¹ = (lam c₁)⁻¹ := hconst hc
  rw [h1, inv_inj] at h2
  exact h2

/-- **A parabolic landing point gives a parameter ray.** Let the ray `θ`, `2^d θ ≡ θ`, of `f_{c₁}`, `c₁ ∈ M`, land at `z` with the multiplier `1` for
`f^d`. Then a parameter ray `2^j θ`, `j < d`, lands at `c₁`. -/
theorem exists_paraRay_lands_of_parabolic {c₁ z : ℂ} (hc₁ : c₁ ∈ MandelbrotSet) {θ : ℝ} {d : ℕ} (hd : 1 ≤ d) {m : ℤ}
    (hm : (2 : ℝ) ^ d * θ = θ + m) (hz : Tendsto (fun s : ℝ => dynRay c₁ θ s) (𝓝[>] 1) (𝓝 z)) (hmul : deriv ((fc c₁)^[d]) z = 1) :
    ∃ j < d, Tendsto (paraRay (2 ^ j * θ)) (𝓝[>] 1) (𝓝 c₁) := by
  by_contra hno
  push Not at hno
  have hper : ∀ j : ℕ, (2 : ℝ) ^ (0 + d) * (2 ^ j * θ) = 2 ^ 0 * (2 ^ j * θ) + ((2 ^ j * m : ℤ) : ℝ) := fun j => by
    push_cast
    linear_combination (2 : ℝ) ^ j * hm
  have hland : ∀ j : ℕ, ∃ x, Tendsto (paraRay (2 ^ j * θ)) (𝓝[>] 1) (𝓝 x) := fun j => by
    obtain ⟨x, hx⟩ := (isConnected_rayAccum (2 ^ j * θ)).nonempty
    exact ⟨x, paraRay_tendsto_of_subsingleton hx (rayAccum_subsingleton_preperiodic hd (hper j))⟩
  choose x hx using hland
  -- the disc
  have hev : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ j ∈ Finset.range d, ∀ r, 1 < r → paraRay (2 ^ j * θ) r ∉ ball c₁ ρ :=
    (Finset.eventually_all _).2 fun j hj => exists_ball_disjoint_paraRay (hx j) hc₁ fun h =>
      hno j (Finset.mem_range.1 hj) (h ▸ hx j)
  obtain ⟨ρ, hρoff, hρ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hρ : 0 < ρ := hρ
  have hoff : ∀ (j : ℕ) (r : ℝ), 1 < r → paraRay (2 ^ j * θ) r ∉ ball c₁ ρ := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro r hr
      rcases lt_or_ge j d with hj | hj
      · exact hρoff j (Finset.mem_range.2 hj) r hr
      · have e : (2 : ℝ) ^ j * θ = 2 ^ (j - d) * θ + ((2 ^ (j - d) * m : ℤ) : ℝ) := by
          have : (2 : ℝ) ^ j = 2 ^ (j - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
          push_cast
          rw [this]
          linear_combination (2 : ℝ) ^ (j - d) * hm
        rw [e, paraRay_add_int _ _ hr]
        exact ih (j - d) (by omega) r hr
  obtain ⟨g, hgA, hgM⟩ := exists_landing_family hρ hoff
  have hfix : ∀ c ∈ ball c₁ ρ, (fc c)^[d] (g c) = g c := by
    have hA : AnalyticOnNhd ℂ (fun c => (fc c)^[d] (g c)) (ball c₁ ρ) := by
      have : ∀ n : ℕ, AnalyticOnNhd ℂ (fun c => (fc c)^[n] (g c)) (ball c₁ ρ) := fun n => by
        induction n with
        | zero => exact hgA
        | succ n ih =>
          have e : (fun c => (fc c)^[n + 1] (g c)) = fun c => ((fc c)^[n] (g c)) ^ 2 + c := by
            funext c; rw [Function.iterate_succ_apply', fc]
          rw [e]; exact (ih.pow 2).add analyticOnNhd_id
      exact this d
    refine hA.eqOn_of_preconnected_of_frequently_eq hgA (convex_ball _ _).isPreconnected (mem_ball_self hρ) ?_
    have hacc := accPt_iff_frequently_nhdsNE.1 (accPt_mandelbrot hc₁)
    refine (hacc.and_eventually (nhdsWithin_le_nhds (ball_mem_nhds c₁ hρ))).mono fun c hc => ?_
    obtain ⟨w, hw, hw1, -⟩ := dynRay_lands_periodic hc.1 hd hm
    show (fc c)^[d] (g c) = g c
    rw [hgM c hc.2 hc.1 w hw, hw1]
  refine false_of_one_le_multiplier hρ hd hgA hfix (fun c hc => ?_) (by rw [hgM c₁ (mem_ball_self hρ) hc₁ z hz, hmul])
  by_contra h
  have hcM := mem_mandelbrot_of_attracting hd (hfix c hc) (not_le.1 h)
  obtain ⟨w, hw, -, hw1⟩ := dynRay_lands_periodic hcM hd hm
  exact h (by rwa [hgM c hc hcM w hw])

end

end MLC.Quadratic
