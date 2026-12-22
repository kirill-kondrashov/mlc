import Mlc.Foundations.FRiemPick
import Mathlib.Topology.Homotopy.Equiv

/-!
# Simple connectivity, square roots and conformal equivalence with the disc

For a connected open set `U ⊆ ℂ` the following are equivalent (Rudin, *Real and Complex Analysis*,
Thm. 13.11, the implications used here):

* `U` is simply connected (`IsSimplyConnected U`, Mathlib's homotopy-theoretic definition);
* every zero-free holomorphic function on `U` has a holomorphic square root (`HasSqrtProperty U`);
* `U = ℂ` or `U` is conformally equivalent to the unit disc.

Proved: `isSimplyConnected_iff_hasSqrtProperty` and `isSimplyConnected_of_isConformalOntoDisc`
(a domain conformally equivalent to the disc is homeomorphic to it, hence simply connected).
Also `exists_conformal_of_isSimplyConnected`: any two simply connected proper subdomains are
conformally equivalent, with any prescribed pair of base points.
-/

open Set Filter Topology Metric Function

namespace MLC.Foundations.Riem

/-- A conformal bijection of an open set onto the disc is a homeomorphism of subtypes. -/
noncomputable def homeomorphBallOfIsConformalOntoDisc {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : IsConformalOntoDisc U F) : U ≃ₜ ball (0 : ℂ) 1 where
  toFun z := ⟨F z, hF.2.2 ▸ mem_image_of_mem F z.2⟩
  invFun w := ⟨invFunOn F U w, invFunOn_mem (show (w : ℂ) ∈ F '' U by rw [hF.2.2]; exact w.2)⟩
  left_inv z := Subtype.ext (hF.2.1.leftInvOn_invFunOn z.2)
  right_inv w := Subtype.ext (invFunOn_eq (show (w : ℂ) ∈ F '' U by rw [hF.2.2]; exact w.2))
  continuous_toFun := (hF.1.continuousOn.domRestrict).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have := (differentiableOn_invFunOn hU hF.1 hF.2.1).continuousOn
    rw [hF.2.2] at this
    exact this.domRestrict

/-- A domain conformally equivalent to the disc is simply connected. -/
theorem isSimplyConnected_of_isConformalOntoDisc {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : IsConformalOntoDisc U F) : IsSimplyConnected U := by
  have : SimplyConnectedSpace (ball (0 : ℂ) 1) :=
    isSimplyConnected_of_convex (convex_ball 0 1) ⟨0, mem_ball_self one_pos⟩
  exact (homeomorphBallOfIsConformalOntoDisc hU hF).toHomotopyEquiv.simplyConnectedSpace

/-- **Simple connectivity is the square root property** for connected open subsets of `ℂ`. -/
theorem isSimplyConnected_iff_hasSqrtProperty {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U) :
    IsSimplyConnected U ↔ HasSqrtProperty U := by
  refine ⟨hasSqrtProperty_of_isSimplyConnected hU, fun hsq => ?_⟩
  by_cases hne : U = univ
  · subst hne; exact isSimplyConnected_of_convex convex_univ univ_nonempty
  · obtain ⟨a, ha⟩ := hUc.nonempty
    obtain ⟨F, hFd, hFi, hFim, -⟩ :=
      riemann_mapping_of_hasSqrtProperty hU hUc.isPreconnected hsq hne ha
    exact isSimplyConnected_of_isConformalOntoDisc hU ⟨hFd, hFi, hFim⟩

/-- An open set `U ⊊ ℂ` is simply connected iff it is conformally equivalent to the
disc. -/
theorem isSimplyConnected_iff_exists_isConformalOntoDisc {U : Set ℂ} (hU : IsOpen U)
    (hne : U ≠ univ) :
    IsSimplyConnected U ↔ ∃ F, IsConformalOntoDisc U F :=
  ⟨fun h => exists_isConformalOntoDisc hU h hne, fun ⟨_, hF⟩ => isSimplyConnected_of_isConformalOntoDisc hU hF⟩

/-- Any two simply connected proper subdomains of `ℂ` are conformally equivalent, by a map sending
a prescribed point `a ∈ U` to a prescribed point `b ∈ W`. -/
theorem exists_conformal_of_isSimplyConnected {U W : Set ℂ} (hU : IsOpen U) (hW : IsOpen W)
    (hUs : IsSimplyConnected U) (hWs : IsSimplyConnected W) (hUne : U ≠ univ) (hWne : W ≠ univ)
    {a b : ℂ} (ha : a ∈ U) (hb : b ∈ W) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ U ∧ InjOn φ U ∧ φ '' U = W ∧ φ a = b := by
  obtain ⟨F, hFd, hFi, hFim, hFa, -⟩ := riemann_mapping hU hUs hUne ha
  obtain ⟨G, hGd, hGi, hGim, hGb, -⟩ := riemann_mapping hW hWs hWne hb
  set H := invFunOn G W
  have hHm : MapsTo H (ball 0 1) W := by rw [← hGim]; exact fun _ hx => invFunOn_mem hx
  have hHi : InjOn H (ball 0 1) := by
    intro x hx y hy h
    rw [← hGim] at hx hy
    rw [← invFunOn_eq hx, ← invFunOn_eq hy]; exact congrArg G h
  have hHim : H '' ball 0 1 = W := by
    refine hHm.image_subset.antisymm fun x hx => ⟨G x, hGim ▸ mem_image_of_mem G hx, ?_⟩
    exact hGi.leftInvOn_invFunOn hx
  have hFm : MapsTo F U (ball 0 1) := fun x hx => hFim ▸ mem_image_of_mem F hx
  refine ⟨H ∘ F, (hGim ▸ differentiableOn_invFunOn hW hGd hGi).comp hFd hFm,
    hHi.comp hFi hFm, by rw [image_comp, hFim, hHim], ?_⟩
  simp only [comp_apply, hFa, H]
  rw [← hGb]
  exact hGi.leftInvOn_invFunOn hb

end MLC.Foundations.Riem
