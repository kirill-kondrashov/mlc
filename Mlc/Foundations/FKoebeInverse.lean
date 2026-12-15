import Mlc.Foundations.FKoebeCollar
/-!
# The inverse of a univalent map, the lower growth bound and the conformal radius

* **Theorem `isOpen_image_of_injOn`**, **`hasDerivAt_invFunOn`**: a holomorphic injective map `ψ`
  of an open set `U` is open, and its inverse `ψ⁻¹ = invFunOn ψ U` is holomorphic on `ψ(U)` with
  `(ψ⁻¹)'(ψ(z)) = 1/ψ'(z)` (inverse function theorem of Mathlib,
  `HasDerivAt.of_local_left_inverse`). In particular a conformal bijection `𝔻 → V` and a conformal
  bijection `V → 𝔻` are the same data.
* **Theorem `norm_ge`** (Koebe growth theorem, lower bound; Pommerenke Thm. 1.6, Duren Thm. 2.6):
  `|f(z)| ≥ r/(1 + r)²`, `r = |z|`, for `f ∈ S`. Proof: if `|f(z)| < 1/4` the segment `[0, f(z)]`
  lies in `f(𝔻)` (Koebe's quarter theorem); along its preimage `γ(t) = f⁻¹(t f(z))`,
  `d/dt Φ(|γ|) ≤ |f(z)|` for `Φ(s) = s/(1 + s)²`, by the lower distortion bound.
* **Theorem `conformal_radius_bounds`**: for a conformal map `ψ : 𝔻 → V` with `ψ(0) = c` and
  `B(c, d) ⊆ V`, `d ≤ |ψ'(0)|` (Schwarz's lemma for `ψ⁻¹`); with Koebe, `B(c, |ψ'(0)|/4) ⊆ V`.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology Function

variable {ψ : ℂ → ℂ} {U : Set ℂ}

/-- A univalent holomorphic map is open on open subsets. -/
theorem isOpen_image_of_injOn (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hinj : InjOn ψ U)
    {s : Set ℂ} (hs : IsOpen s) (hsU : s ⊆ U) : IsOpen (ψ '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have hzU := hsU hz
  have hd := deriv_ne_zero_of_injOn hU hψ hinj hzU
  have hs' : HasStrictDerivAt ψ (deriv ψ z) z :=
    (hψ.analyticAt (hU.mem_nhds hzU)).hasStrictDerivAt
  rw [← hs'.map_nhds_eq hd]
  exact image_mem_map (hs.mem_nhds hz)

/-- **The inverse of a univalent map is holomorphic.** -/
theorem hasDerivAt_invFunOn (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U) (hinj : InjOn ψ U)
    {z : ℂ} (hz : z ∈ U) : HasDerivAt (invFunOn ψ U) (deriv ψ z)⁻¹ (ψ z) := by
  have hne : U.Nonempty := ⟨z, hz⟩
  haveI : Nonempty ℂ := ⟨z⟩
  have hleft : ∀ x ∈ U, invFunOn ψ U (ψ x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hcont : ContinuousAt (invFunOn ψ U) (ψ z) := by
    rw [ContinuousAt, _root_.tendsto_nhds]
    intro N hN hzN
    rw [hleft z hz] at hzN
    obtain ⟨s, hsN, hs, hzs⟩ : ∃ s ⊆ N, IsOpen s ∧ z ∈ s := ⟨N, subset_rfl, hN, hzN⟩
    have hsU : s ∩ U ⊆ U := inter_subset_right
    have hopen := isOpen_image_of_injOn hU hψ hinj (hs.inter hU) hsU
    refine Filter.mem_of_superset (hopen.mem_nhds ⟨z, ⟨hzs, hz⟩, rfl⟩) ?_
    rintro _ ⟨x, hx, rfl⟩
    show invFunOn ψ U (ψ x) ∈ N
    rw [hleft x hx.2]
    exact hsN hx.1
  have hψd : HasDerivAt ψ (deriv ψ z) (invFunOn ψ U (ψ z)) := by
    rw [hleft z hz]
    exact (hψ.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  refine hψd.of_local_left_inverse hcont (deriv_ne_zero_of_injOn hU hψ hinj hz) ?_
  have hopen := isOpen_image_of_injOn hU hψ hinj hU subset_rfl
  filter_upwards [hopen.mem_nhds ⟨z, hz, rfl⟩] with y hy
  exact invFunOn_eq (by obtain ⟨x, hx, rfl⟩ := hy; exact ⟨x, hx, rfl⟩)

/-- The inverse is holomorphic on the image. -/
theorem differentiableOn_invFunOn (hU : IsOpen U) (hψ : DifferentiableOn ℂ ψ U)
    (hinj : InjOn ψ U) : DifferentiableOn ℂ (invFunOn ψ U) (ψ '' U) := by
  rintro _ ⟨z, hz, rfl⟩
  exact (hasDerivAt_invFunOn hU hψ hinj hz).differentiableAt.differentiableWithinAt

/-! ### The lower growth bound -/

variable {f : ℂ → ℂ}

lemma hasDerivAt_growthFun {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun x : ℝ => x / (1 + x) ^ 2) ((1 - s) / (1 + s) ^ 3) s := by
  have h1 : (1 + s) ≠ 0 := by linarith
  have h : HasDerivAt (fun x : ℝ => x / (1 + x) ^ 2) _ s :=
    (hasDerivAt_id' s).div (((hasDerivAt_id' s).const_add 1).pow 2) (pow_ne_zero 2 h1)
  convert h using 1
  field_simp
  ring

/-- **Koebe growth theorem, lower bound**: `|f(z)| ≥ r/(1 + r)²`, `r = |z|`. -/
theorem norm_ge (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ := by
  set r := ‖z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg z
  have hr1 : r < 1 := mem_ball_zero_iff.1 hz
  have hquarter : r / (1 + r) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1 - r)]
  by_cases hbig : 1 / 4 ≤ ‖f z‖
  · linarith
  push_neg at hbig
  rcases eq_or_ne z 0 with h0 | hz0
  · simp [hr, h0]
  set m := ‖f z‖ with hm
  set w₀ := f z with hw₀
  have hw0 : w₀ ≠ 0 := hf.ne_zero hz hz0
  have hmpos : 0 < m := norm_pos_iff.2 hw0
  set g := invFunOn f (ball (0 : ℂ) 1) with hg
  haveI : Nonempty ℂ := ⟨0⟩
  have hleft : ∀ x ∈ ball (0 : ℂ) 1, g (f x) = x := fun x hx => hf.injOn.leftInvOn_invFunOn hx
  -- the segment `[0, w₀]` lies in `f(𝔻)`
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w₀ ∈ f '' ball 0 1 := by
    intro t ht
    apply koebe_quarter hf
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    calc t * m ≤ 1 * m := by gcongr; exact ht.2
      _ < 1 / 4 := by linarith
  set γ : ℝ → ℂ := fun t => g ((t : ℂ) * w₀) with hγ
  have hγmem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := fun t ht =>
    invFunOn_mem (by obtain ⟨x, hx, h⟩ := hseg t ht; exact ⟨x, hx, h⟩)
  have hfγ : ∀ t ∈ Icc (0 : ℝ) 1, f (γ t) = (t : ℂ) * w₀ := fun t ht =>
    invFunOn_eq (by obtain ⟨x, hx, h⟩ := hseg t ht; exact ⟨x, hx, h⟩)
  have hγ1 : γ 1 = z := by simp [γ, hw₀, hleft z hz]
  have hγd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (w₀ * (deriv f (γ t))⁻¹) t := by
    intro t ht
    have h1 := hasDerivAt_invFunOn isOpen_ball hf.differentiableOn hf.injOn (hγmem t ht)
    rw [hfγ t ht] at h1
    have hlin : HasDerivAt (fun w : ℂ => w * w₀) w₀ (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).mul_const w₀
    have := (h1.comp (t : ℂ) hlin).comp_ofReal
    refine this.congr_deriv ?_
    ring
  have hγne : ∀ t ∈ Icc (0 : ℝ) 1, t ≠ 0 → γ t ≠ 0 := by
    intro t ht ht0 h
    have := hfγ t ht
    rw [h, hf.map_zero] at this
    have : (t : ℂ) * w₀ = 0 := this.symm
    rcases mul_eq_zero.1 this with h' | h'
    · exact ht0 (by exact_mod_cast h')
    · exact hw0 h'
  -- the comparison function
  set k : ℝ → ℝ := fun t => t * m - ‖γ t‖ / (1 + ‖γ t‖) ^ 2 with hk
  have hkcont : ContinuousOn k (Icc 0 1) := by
    intro t ht
    have hc : ContinuousAt γ t := (hγd t ht).continuousAt
    have : ContinuousAt (fun s => ‖γ s‖ / (1 + ‖γ s‖) ^ 2) t := by
      refine ContinuousAt.div hc.norm (ContinuousAt.pow (continuousAt_const.add hc.norm) 2) ?_
      show (1 + ‖γ t‖) ^ 2 ≠ 0
      positivity
    exact ((continuousAt_id.mul continuousAt_const).sub this).continuousWithinAt
  have hkd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt k
      (m - (1 - ‖γ t‖) / (1 + ‖γ t‖) ^ 3 *
        (‖γ t‖ * ((w₀ * (deriv f (γ t))⁻¹) / γ t).re)) t := by
    intro t ht
    have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have hne := hγne t htI ht.1.ne'
    have hlog := hasDerivAt_log_norm (hγd t htI) hne
    have hnorm : HasDerivAt (fun s => ‖γ s‖)
        (‖γ t‖ * ((w₀ * (deriv f (γ t))⁻¹) / γ t).re) t := by
      have h1 := hlog.exp
      rw [Real.exp_log (norm_pos_iff.2 hne)] at h1
      refine h1.congr_of_eventuallyEq ?_
      have hev : ∀ᶠ s in 𝓝 t, γ s ≠ 0 := (hγd t htI).continuousAt.eventually_ne hne
      filter_upwards [hev] with s hs
      exact (Real.exp_log (norm_pos_iff.2 hs)).symm
    have hΦ := (hasDerivAt_growthFun (norm_nonneg (γ t))).comp t hnorm
    exact ((hasDerivAt_id t).mul_const m).sub hΦ |>.congr_deriv (by simp)
  have hmono : MonotoneOn k (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hkcont ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hkd t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hkd t ht).deriv]
      have htI : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      set s := ‖γ t‖ with hs_def
      have hs1 : s < 1 := mem_ball_zero_iff.1 (hγmem t htI)
      have hs0 : 0 ≤ s := norm_nonneg _
      have hne := hγne t htI ht.1.ne'
      have hfd := hf.deriv_ne_zero (hγmem t htI)
      have hdist := norm_deriv_ge hf (hγmem t htI)
      -- `‖γ‖ Re(γ'/γ) ≤ ‖γ'‖ ≤ m (1 + s)³/(1 - s)`
      have h1 : s * ((w₀ * (deriv f (γ t))⁻¹) / γ t).re ≤ m * ‖(deriv f (γ t))⁻¹‖ := by
        calc s * ((w₀ * (deriv f (γ t))⁻¹) / γ t).re
            ≤ s * ‖(w₀ * (deriv f (γ t))⁻¹) / γ t‖ := by gcongr; exact re_le_norm _
          _ = m * ‖(deriv f (γ t))⁻¹‖ := by
            rw [norm_div, norm_mul, ← hs_def, hm]
            have : s ≠ 0 := norm_ne_zero_iff.2 hne
            field_simp
      have h2 : ‖(deriv f (γ t))⁻¹‖ ≤ (1 + s) ^ 3 / (1 - s) := by
        rw [norm_inv]
        have hp : 0 < (1 - s) / (1 + s) ^ 3 := by
          apply div_pos <;> [linarith; positivity]
        calc ‖deriv f (γ t)‖⁻¹ ≤ ((1 - s) / (1 + s) ^ 3)⁻¹ := by
              gcongr
          _ = (1 + s) ^ 3 / (1 - s) := by rw [inv_div]
      have hΦ' : 0 ≤ (1 - s) / (1 + s) ^ 3 := by
        apply div_nonneg <;> [linarith; positivity]
      have h3 : (1 - s) / (1 + s) ^ 3 * (s * ((w₀ * (deriv f (γ t))⁻¹) / γ t).re) ≤
          (1 - s) / (1 + s) ^ 3 * (m * ((1 + s) ^ 3 / (1 - s))) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 hmpos.le)) hΦ'
      have h4 : (1 - s) / (1 + s) ^ 3 * (m * ((1 + s) ^ 3 / (1 - s))) = m := by
        have : 1 - s ≠ 0 := by linarith
        field_simp
      linarith
  have hk0 : k 0 = 0 := by
    simp only [k, hγ, Complex.ofReal_zero, zero_mul, zero_mul]
    have : g 0 = 0 := by
      have := hleft 0 (mem_ball_self one_pos)
      rwa [hf.map_zero] at this
    simp [this]
  have := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [hk0] at this
  simp only [k, hγ1, one_mul] at this
  linarith

/-! ### The conformal radius -/

/-- **The conformal radius**: for a conformal map `ψ : 𝔻 → V` with `B(ψ(0), d) ⊆ V`,
`d ≤ |ψ'(0)|`; together with Koebe's `B(ψ(0), |ψ'(0)|/4) ⊆ V`. -/
theorem conformal_radius_ge (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hinj : InjOn ψ (ball 0 1))
    {d : ℝ} (hd : 0 < d) (hball : ball (ψ 0) d ⊆ ψ '' ball 0 1) : d ≤ ‖deriv ψ 0‖ := by
  haveI : Nonempty ℂ := ⟨0⟩
  set g := invFunOn ψ (ball (0 : ℂ) 1)
  have hleft : ∀ x ∈ ball (0 : ℂ) 1, g (ψ x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hg0 : g (ψ 0) = 0 := hleft 0 (mem_ball_self one_pos)
  have hgd : DifferentiableOn ℂ g (ball (ψ 0) d) :=
    (differentiableOn_invFunOn isOpen_ball hψ hinj).mono hball
  have hmaps : MapsTo g (ball (ψ 0) d) (ball 0 1) := fun y hy =>
    invFunOn_mem (by obtain ⟨x, hx, h⟩ := hball hy; exact ⟨x, hx, h⟩)
  have hmaps' : MapsTo g (ball (ψ 0) d) (closedBall (g (ψ 0)) 1) := by
    rw [hg0]
    exact hmaps.mono_right ball_subset_closedBall
  have hS := Complex.norm_deriv_le_div_of_mapsTo_ball hgd hmaps' hd
  have hgder := hasDerivAt_invFunOn isOpen_ball hψ hinj (mem_ball_self one_pos)
  rw [hgder.deriv, norm_inv] at hS
  have hdz : deriv ψ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hψ hinj (mem_ball_self one_pos)
  have hp : 0 < ‖deriv ψ 0‖ := norm_pos_iff.2 hdz
  rw [one_div, inv_le_inv₀ hp hd] at hS
  exact hS

/-- **Two-sided conformal radius bound**: the largest `d` with `B(ψ(0), d) ⊆ V` satisfies
`|ψ'(0)|/4 ≤ d ≤ |ψ'(0)|`; here in the form: `B(ψ(0), |ψ'(0)|/4) ⊆ V`, and no larger disc than
`B(ψ(0), |ψ'(0)|)` about `ψ(0)` fits in `V`. -/
theorem conformal_radius_bounds (hψ : DifferentiableOn ℂ ψ (ball 0 1))
    (hinj : InjOn ψ (ball 0 1)) :
    ball (ψ 0) (‖deriv ψ 0‖ / 4) ⊆ ψ '' ball 0 1 ∧
      ∀ d > 0, ball (ψ 0) d ⊆ ψ '' ball 0 1 → d ≤ ‖deriv ψ 0‖ :=
  ⟨ball_subset_of_conformal hψ hinj, fun _ hd h => conformal_radius_ge hψ hinj hd h⟩

end MLC.Foundations.Koebe
