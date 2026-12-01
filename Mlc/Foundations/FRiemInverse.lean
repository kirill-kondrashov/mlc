import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Injective holomorphic maps: open image, nonvanishing derivative, holomorphic inverse

Let `F` be holomorphic and injective on an open set `V ⊆ ℂ`. Then

* `isOpen_image_of_injOn`: `F` maps open subsets of `V` to open sets (open mapping theorem);
* `continuousAt_invFunOn`: the inverse `invFunOn F V` is continuous on `F '' V`;
* `deriv_ne_zero_of_injOn`: `deriv F z ≠ 0` for every `z ∈ V`
  (Conway, *Functions of one complex variable*, IV.7.6; Rudin, *Real and Complex Analysis*, 10.33);
* `differentiableOn_invFunOn`: the inverse is holomorphic on `F '' V`, and
  `exists_holomorphic_inverse` packages the inverse.

The proof of `deriv_ne_zero_of_injOn` avoids the argument principle: the critical points of `F`
are isolated, so the continuous inverse is holomorphic on a punctured neighbourhood of `F z₀`
(inverse function theorem), hence at `F z₀` by Riemann's removable singularity theorem; the chain
rule applied to `invFunOn F V ∘ F = id` then gives `deriv F z₀ ≠ 0`.
-/

open Set Filter Topology Metric Function

namespace MLC.Foundations.Riem

variable {F : ℂ → ℂ} {V : Set ℂ}

/-- An injective function on an open subset of `ℂ` is constant near no point. -/
theorem not_eventually_const_of_injOn (hV : IsOpen V) (hinj : InjOn F V) {z₀ : ℂ}
    (hz : z₀ ∈ V) : ¬ ∀ᶠ z in 𝓝 z₀, F z = F z₀ := by
  intro h
  have h' : ∀ᶠ z in 𝓝[≠] z₀, (F z = F z₀ ∧ z ∈ V) ∧ z ∈ ({z₀}ᶜ : Set ℂ) :=
    (eventually_nhdsWithin_of_eventually_nhds (h.and (hV.mem_nhds hz))).and
      self_mem_nhdsWithin
  obtain ⟨z, ⟨hz1, hzV⟩, hz2⟩ := h'.exists
  exact hz2 (hinj hzV hz hz1)

/-- **Open mapping theorem** for injective holomorphic maps (no connectedness needed). -/
theorem isOpen_image_of_injOn (hV : IsOpen V) (hF : DifferentiableOn ℂ F V) (hinj : InjOn F V)
    {O : Set ℂ} (hO : IsOpen O) (hOV : O ⊆ V) : IsOpen (F '' O) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have han : AnalyticAt ℂ F x := hF.analyticOnNhd hV x (hOV hx)
  rcases han.eventually_constant_or_nhds_le_map_nhds with h | h
  · exact absurd h (not_eventually_const_of_injOn hV hinj (hOV hx))
  · exact h (image_mem_map (hO.mem_nhds hx))

/-- The inverse of an injective holomorphic map is continuous on the image. -/
theorem continuousAt_invFunOn (hV : IsOpen V) (hF : DifferentiableOn ℂ F V) (hinj : InjOn F V)
    {w : ℂ} (hw : w ∈ F '' V) : ContinuousAt (invFunOn F V) w := by
  set G := invFunOn F V with hG
  have hGw : G w ∈ V := invFunOn_mem hw
  have hFG : F (G w) = w := invFunOn_eq hw
  rw [ContinuousAt, tendsto_def]
  intro O hO
  set O' := interior O ∩ V
  have hO' : IsOpen O' := isOpen_interior.inter hV
  have hmem : G w ∈ O' := ⟨mem_interior_iff_mem_nhds.mpr hO, hGw⟩
  have himg : F '' O' ∈ 𝓝 w := by
    rw [← hFG]
    exact (isOpen_image_of_injOn hV hF hinj hO' inter_subset_right).mem_nhds ⟨_, hmem, rfl⟩
  refine mem_of_superset himg ?_
  rintro _ ⟨x, hx, rfl⟩
  show G (F x) ∈ O
  rw [hG, hinj.leftInvOn_invFunOn hx.2]
  exact interior_subset hx.1

theorem eventually_apply_invFunOn (hV : IsOpen V) (hF : DifferentiableOn ℂ F V)
    (hinj : InjOn F V) {w : ℂ} (hw : w ∈ F '' V) : ∀ᶠ y in 𝓝 w, F (invFunOn F V y) = y := by
  filter_upwards [(isOpen_image_of_injOn hV hF hinj hV le_rfl).mem_nhds hw] with y hy
  exact invFunOn_eq hy

/-- **The derivative of an injective holomorphic map does not vanish.** -/
theorem deriv_ne_zero_of_injOn (hV : IsOpen V) (hF : DifferentiableOn ℂ F V) (hinj : InjOn F V)
    {z₀ : ℂ} (hz₀ : z₀ ∈ V) : deriv F z₀ ≠ 0 := by
  set G := invFunOn F V with hG
  have han : AnalyticOnNhd ℂ (deriv F) V := (hF.analyticOnNhd hV).deriv
  have hiso : ∀ᶠ z in 𝓝[≠] z₀, deriv F z ≠ 0 := by
    rcases (han z₀ hz₀).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exfalso
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp (h.and (hV.mem_nhds hz₀))
      apply not_eventually_const_of_injOn hV hinj hz₀
      filter_upwards [ball_mem_nhds z₀ hr] with z hz
      have := (convex_ball z₀ r).norm_image_sub_le_of_norm_deriv_le (f := F) (C := 0)
        (fun y hy => hF.differentiableAt (hV.mem_nhds (hball y hy).2))
        (fun y hy => by rw [(hball y hy).1]; simp) (mem_ball_self hr) hz
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
      exact this
    · exact h
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hiso.and (hV.mem_nhds hz₀))
  have hw₀ : F z₀ ∈ F '' V := ⟨z₀, hz₀, rfl⟩
  have hGF : G (F z₀) = z₀ := hinj.leftInvOn_invFunOn hz₀
  set s := F '' V ∩ G ⁻¹' (ball z₀ R) with hs
  have hsn : s ∈ 𝓝 (F z₀) := by
    refine inter_mem ((isOpen_image_of_injOn hV hF hinj hV le_rfl).mem_nhds hw₀) ?_
    refine (continuousAt_invFunOn hV hF hinj hw₀).preimage_mem_nhds ?_
    rw [← hG, hGF]; exact ball_mem_nhds z₀ hR
  have hdiff : DifferentiableOn ℂ G (s \ {F z₀}) := by
    rintro w ⟨⟨hwV, hwB⟩, hne⟩
    have hxV : G w ∈ V := invFunOn_mem hwV
    have hFx : F (G w) = w := invFunOn_eq hwV
    have hxne : G w ≠ z₀ := by
      intro h; apply hne; rw [← hFx, h]; rfl
    have hder : deriv F (G w) ≠ 0 := (hball (G w) hwB).1 hxne
    exact (HasDerivAt.of_local_left_inverse (continuousAt_invFunOn hV hF hinj hwV)
      (hF.differentiableAt (hV.mem_nhds hxV)).hasDerivAt hder
      (eventually_apply_invFunOn hV hF hinj hwV)).differentiableAt.differentiableWithinAt
  have hGd : DifferentiableAt ℂ G (F z₀) :=
    ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hsn).mp
      ⟨hdiff, continuousAt_invFunOn hV hF hinj hw₀⟩).differentiableAt hsn
  have hcomp : HasDerivAt (G ∘ F) (deriv G (F z₀) * deriv F z₀) z₀ :=
    hGd.hasDerivAt.comp z₀ (hF.differentiableAt (hV.mem_nhds hz₀)).hasDerivAt
  have hid : HasDerivAt id (deriv G (F z₀) * deriv F z₀) z₀ := by
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [hV.mem_nhds hz₀] with z hz
    exact (hinj.leftInvOn_invFunOn hz).symm
  have h1 := hid.unique (hasDerivAt_id z₀)
  intro h
  rw [h, mul_zero] at h1
  exact zero_ne_one h1

/-- The inverse of an injective holomorphic map has the inverse derivative. -/
theorem hasDerivAt_invFunOn (hV : IsOpen V) (hF : DifferentiableOn ℂ F V) (hinj : InjOn F V)
    {w : ℂ} (hw : w ∈ F '' V) :
    HasDerivAt (invFunOn F V) (deriv F (invFunOn F V w))⁻¹ w := by
  have hx := invFunOn_mem hw
  exact HasDerivAt.of_local_left_inverse (continuousAt_invFunOn hV hF hinj hw)
    (hF.differentiableAt (hV.mem_nhds hx)).hasDerivAt (deriv_ne_zero_of_injOn hV hF hinj hx)
    (eventually_apply_invFunOn hV hF hinj hw)

/-- **The inverse of an injective holomorphic map is holomorphic.** -/
theorem differentiableOn_invFunOn (hV : IsOpen V) (hF : DifferentiableOn ℂ F V)
    (hinj : InjOn F V) : DifferentiableOn ℂ (invFunOn F V) (F '' V) := fun _ hw =>
  (hasDerivAt_invFunOn hV hF hinj hw).differentiableAt.differentiableWithinAt

/-- An injective holomorphic map on an open set is a biholomorphism onto its (open) image. -/
theorem exists_holomorphic_inverse (hV : IsOpen V) (hF : DifferentiableOn ℂ F V)
    (hinj : InjOn F V) :
    IsOpen (F '' V) ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (F '' V) ∧ MapsTo G (F '' V) V ∧
      LeftInvOn G F V ∧ RightInvOn G F (F '' V) :=
  ⟨isOpen_image_of_injOn hV hF hinj hV le_rfl, invFunOn F V,
    differentiableOn_invFunOn hV hF hinj, fun _ hw => invFunOn_mem hw,
    hinj.leftInvOn_invFunOn, fun _ hw => invFunOn_eq hw⟩

end MLC.Foundations.Riem
