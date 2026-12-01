import Mlc.Foundations.FRiemAut
/-!
# The Schwarz–Pick lemma and the pseudo-hyperbolic distance of domains; a non-example

* `norm_mobius_le_of_mapsTo_ball` (**Schwarz–Pick**): a holomorphic self-map of the unit disc does
  not increase the pseudo-hyperbolic distance `‖mobius u v‖`.
* `domainPseudoHyp_anti`: for open sets `U ⊆ W`, both conformally equivalent to the disc, the
  pseudo-hyperbolic distance of `W` is at most that of `U` (monotonicity under inclusion);
  `domainPseudoHyp_conformal`: it is invariant under conformal bijections.
* `not_hasSqrtProperty_of_sphere_subset`: an open set that contains the unit circle and omits `0`
  (an annulus, the punctured plane) lacks the square root property: `z` has no continuous square
  root on the circle. Hence the punctured plane is not simply connected
  (`not_isSimplyConnected_compl_zero`); this shows that `HasSqrtProperty` is a genuine restriction.
-/

open Set Filter Topology Metric Function ComplexConjugate

namespace MLC.Foundations.Riem

/-- **The Schwarz–Pick lemma**, in pseudo-hyperbolic form. -/
theorem norm_mobius_le_of_mapsTo_ball {ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ ψ (ball 0 1))
    (hm : MapsTo ψ (ball 0 1) (ball 0 1)) {u v : ℂ} (hu : u ∈ ball (0 : ℂ) 1)
    (hv : v ∈ ball (0 : ℂ) 1) : ‖mobius (ψ u) (ψ v)‖ ≤ ‖mobius u v‖ := by
  have hu' : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hv' : ‖v‖ < 1 := mem_ball_zero_iff.mp hv
  have hnu : ‖-u‖ < 1 := by rwa [norm_neg]
  have hψu : ‖ψ u‖ < 1 := mem_ball_zero_iff.mp (hm hu)
  set θ := mobius (ψ u) ∘ ψ ∘ mobius (-u)
  have hθd : DifferentiableOn ℂ θ (ball 0 1) :=
    (differentiableOn_mobius hψu).comp (hd.comp (differentiableOn_mobius hnu) (mapsTo_mobius hnu))
      (hm.comp (mapsTo_mobius hnu))
  have hθm : MapsTo θ (ball 0 1) (closedBall 0 1) := fun x hx =>
    ball_subset_closedBall (((mapsTo_mobius hψu).comp (hm.comp (mapsTo_mobius hnu))) hx)
  have hθ0 : θ 0 = 0 := by simp [θ]
  have hx : ‖mobius u v‖ < 1 := norm_mobius_lt hu' hv'
  have := Complex.norm_le_norm_of_mapsTo_ball hθd hθm hθ0 hx
  simpa [θ, mobius_neg_mobius hu' hv'] using this

/-- Monotonicity of the pseudo-hyperbolic distance under inclusion of domains. -/
theorem pseudoHyp_le_of_subset {U W : Set ℂ} (hU : IsOpen U) (hUW : U ⊆ W) {F G : ℂ → ℂ}
    (hF : IsConformalOntoDisc U F) (hG : IsConformalOntoDisc W G) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) : ‖mobius (G z) (G w)‖ ≤ ‖mobius (F z) (F w)‖ := by
  obtain ⟨hFd, hFi, hFim⟩ := hF
  obtain ⟨hGd, -, hGim⟩ := hG
  set H := invFunOn F U
  have hHm : MapsTo H (ball 0 1) U := by rw [← hFim]; exact fun _ hx => invFunOn_mem hx
  have hψd : DifferentiableOn ℂ (G ∘ H) (ball 0 1) :=
    (hGd.mono hUW).comp (hFim ▸ differentiableOn_invFunOn hU hFd hFi) hHm
  have hψm : MapsTo (G ∘ H) (ball 0 1) (ball 0 1) := fun x hx => by
    rw [← hGim]; exact mem_image_of_mem G (hUW (hHm hx))
  have hz' : F z ∈ ball (0 : ℂ) 1 := hFim ▸ mem_image_of_mem F hz
  have hw' : F w ∈ ball (0 : ℂ) 1 := hFim ▸ mem_image_of_mem F hw
  have := norm_mobius_le_of_mapsTo_ball hψd hψm hz' hw'
  simpa [H, hFi.leftInvOn_invFunOn hz, hFi.leftInvOn_invFunOn hw] using this

theorem domainPseudoHyp_anti {U W : Set ℂ} (hU : IsOpen U) (hW : IsOpen W) (hUW : U ⊆ W)
    (hFU : ∃ F, IsConformalOntoDisc U F) (hFW : ∃ G, IsConformalOntoDisc W G) {z w : ℂ}
    (hz : z ∈ U) (hw : w ∈ U) : domainPseudoHyp W z w ≤ domainPseudoHyp U z w := by
  obtain ⟨F, hF⟩ := hFU
  obtain ⟨G, hG⟩ := hFW
  rw [domainPseudoHyp_eq hU hF hz hw, domainPseudoHyp_eq hW hG (hUW hz) (hUW hw)]
  exact pseudoHyp_le_of_subset hU hUW hF hG hz hw

/-- Conformal invariance of the pseudo-hyperbolic distance of a domain. -/
theorem domainPseudoHyp_conformal {U U' : Set ℂ} (hU : IsOpen U) (hU' : IsOpen U')
    {φ : ℂ → ℂ} (hφd : DifferentiableOn ℂ φ U) (hφi : InjOn φ U) (hφim : φ '' U = U')
    {F : ℂ → ℂ} (hF : IsConformalOntoDisc U' F) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    domainPseudoHyp U' (φ z) (φ w) = domainPseudoHyp U z w := by
  obtain ⟨hFd, hFi, hFim⟩ := hF
  have hmaps : MapsTo φ U U' := fun x hx => hφim ▸ mem_image_of_mem φ hx
  have hc : IsConformalOntoDisc U (F ∘ φ) :=
    ⟨hFd.comp hφd hmaps, hFi.comp hφi hmaps, by rw [image_comp, hφim, hFim]⟩
  rw [domainPseudoHyp_eq hU' ⟨hFd, hFi, hFim⟩ (hmaps hz) (hmaps hw), domainPseudoHyp_eq hU hc hz hw]
  rfl

/-- An open set containing the unit circle and omitting `0` lacks the square root property:
the identity has no holomorphic (indeed no continuous) square root on it. -/
theorem not_hasSqrtProperty_of_sphere_subset {U : Set ℂ} (hS : sphere (0 : ℂ) 1 ⊆ U)
    (h0 : (0 : ℂ) ∉ U) : ¬ HasSqrtProperty U := by
  intro hsq
  obtain ⟨q, hqd, hq⟩ := hsq id differentiableOn_id (fun z hz h => h0 (h ▸ hz))
  have hcirc : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ U := fun t => hS (by
    simp [Complex.norm_exp_ofReal_mul_I])
  set g : ℝ → ℂ := fun t => q (Complex.exp (t * Complex.I)) * Complex.exp (-(t / 2) * Complex.I)
    with hg
  have hgc : Continuous g := by
    refine Continuous.mul ?_ (by fun_prop)
    exact hqd.continuousOn.comp_continuous (by fun_prop) hcirc
  have hg2 : ∀ t, g t * g t = 1 := by
    intro t
    have h1 := hq _ (hcirc t)
    simp only [id] at h1
    calc g t * g t = q (Complex.exp (t * Complex.I)) ^ 2 *
          (Complex.exp (-(t / 2) * Complex.I) * Complex.exp (-(t / 2) * Complex.I)) := by
            rw [hg]; ring
      _ = 1 := by
        rw [h1, ← Complex.exp_add, ← Complex.exp_add]
        rw [show (t : ℂ) * Complex.I + (-(t / 2) * Complex.I + -(t / 2) * Complex.I) = 0 by ring,
          Complex.exp_zero]
  have hpm : ∀ t, g t = 1 ∨ g t = -1 := fun t => mul_self_eq_one_iff.mp (hg2 t)
  have hg2π : g (2 * Real.pi) = -g 0 := by
    simp only [hg]
    have e1 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      push_cast; exact Complex.exp_two_pi_mul_I
    have e2 : Complex.exp (-(((2 * Real.pi : ℝ) : ℂ) / 2) * Complex.I) = -1 := by
      push_cast
      rw [show -(2 * (Real.pi : ℂ) / 2) * Complex.I = -(Real.pi * Complex.I) by ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [e1, e2]
    simp
  set h : ℝ → ℝ := fun t => (g t).re * (g 0).re with hh
  have hre : ∀ t, (g t).re = 1 ∨ (g t).re = -1 := fun t => by
    rcases hpm t with h | h <;> simp [h]
  have hh0 : h 0 = 1 := by
    rcases hre 0 with h1 | h1 <;> simp [hh, h1]
  have hh2 : h (2 * Real.pi) = -1 := by
    simp only [hh, hg2π, Complex.neg_re]
    rcases hre 0 with h1 | h1 <;> simp [h1]
  have hcont : ContinuousOn h (Icc 0 (2 * Real.pi)) :=
    ((Complex.continuous_re.comp hgc).mul continuous_const).continuousOn
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc' (by positivity) hcont
    (show (0 : ℝ) ∈ Icc (h (2 * Real.pi)) (h 0) by rw [hh0, hh2]; norm_num)
  rcases hre t with h1 | h1 <;> rcases hre 0 with h2 | h2 <;> simp [hh, h1, h2] at ht

theorem not_hasSqrtProperty_compl_zero : ¬ HasSqrtProperty ({0}ᶜ : Set ℂ) :=
  not_hasSqrtProperty_of_sphere_subset (fun z hz h => by
    rw [mem_singleton_iff] at h; simp [h] at hz) (by simp)

/-- The punctured plane is not simply connected. -/
theorem not_isSimplyConnected_compl_zero : ¬ IsSimplyConnected ({0}ᶜ : Set ℂ) := fun h =>
  not_hasSqrtProperty_compl_zero (hasSqrtProperty_of_isSimplyConnected isOpen_compl_singleton h)

end MLC.Foundations.Riem
