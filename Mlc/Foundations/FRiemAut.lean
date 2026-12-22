import Mlc.Foundations.FRiemUnique
/-!
# Automorphisms of the disc and the conformally invariant pseudo-hyperbolic distance

* `eq_mul_of_bijOn_ball_of_map_zero`: a holomorphic bijection of the unit disc fixing `0` is a
  rotation (Schwarz lemma applied to the map and to its inverse).
* `eq_mul_mobius_of_bijOn_ball`: **every holomorphic bijection of the unit disc onto itself is
  `w ↦ C * mobius c w`** with `‖C‖ = 1`, `‖c‖ < 1` (Ahlfors, *Complex Analysis*, §4.3.4;
  Rudin, *Real and Complex Analysis*, 12.6).
* `norm_mobius_mobius_mobius`: the pseudo-hyperbolic distance `‖mobius u v‖` of the disc is invariant
  under the Möbius automorphisms, and hence (`pseudoHyp_aut`) under all automorphisms.
* `IsConformalOntoDisc U F`: `F` is a holomorphic bijection of `U` onto the disc.
  `pseudoHyp_indep`: for two such maps, `‖mobius (F₁ z) (F₁ w)‖ = ‖mobius (F₂ z) (F₂ w)‖`.
  Hence `domainPseudoHyp U z w` (the pseudo-hyperbolic distance of a simply connected domain
  `U ⊊ ℂ`, Beardon–Minda §6) is well defined by any Riemann map (`domainPseudoHyp_eq`); the
  hyperbolic distance is `2 artanh` of it (the metric of the disc is built elsewhere).
-/

open Set Filter Topology Metric Function ComplexConjugate

namespace MLC.Foundations.Riem

/-- `F` maps `U` holomorphically and bijectively onto the unit disc. -/
def IsConformalOntoDisc (U : Set ℂ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F U ∧ InjOn F U ∧ F '' U = ball 0 1

theorem isConformalOntoDisc_id : IsConformalOntoDisc (ball 0 1) id :=
  ⟨differentiableOn_id, injOn_id _, image_id _⟩

/-- A holomorphic bijection of the disc that fixes `0` is a rotation. -/
theorem eq_mul_of_bijOn_ball_of_map_zero {ψ : ℂ → ℂ} (hψ : IsConformalOntoDisc (ball 0 1) ψ)
    (h0 : ψ 0 = 0) : ‖deriv ψ 0‖ = 1 ∧ EqOn ψ (fun w => deriv ψ 0 * w) (ball 0 1) := by
  obtain ⟨hd, hi, him⟩ := hψ
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hmaps : MapsTo ψ (ball 0 1) (closedBall (ψ 0) 1) := by
    intro w hw; rw [h0]; exact ball_subset_closedBall (him ▸ mem_image_of_mem ψ hw)
  have hle := Complex.norm_deriv_le_one_of_mapsTo_ball hd hmaps one_pos
  set G := invFunOn ψ (ball 0 1)
  have h0' : (0 : ℂ) ∈ ψ '' ball 0 1 := ⟨0, hz, h0⟩
  have hG0 : G 0 = 0 := by
    have := hi.leftInvOn_invFunOn hz; rwa [h0] at this
  have hGd : DifferentiableOn ℂ G (ball 0 1) := him ▸ differentiableOn_invFunOn isOpen_ball hd hi
  have hGmaps : MapsTo G (ball 0 1) (closedBall (G 0) 1) := by
    intro w hw
    rw [hG0]
    rw [← him] at hw
    exact ball_subset_closedBall (invFunOn_mem hw)
  have hGle := Complex.norm_deriv_le_one_of_mapsTo_ball hGd hGmaps one_pos
  have hGder := hasDerivAt_invFunOn isOpen_ball hd hi h0'
  rw [show invFunOn ψ (ball 0 1) 0 = 0 from hG0] at hGder
  rw [hGder.deriv, norm_inv] at hGle
  have hne : deriv ψ 0 ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hd hi hz
  have hpos : 0 < ‖deriv ψ 0‖ := norm_pos_iff.mpr hne
  have h1 : ‖deriv ψ 0‖ = 1 := by
    have : 1 ≤ ‖deriv ψ 0‖ := by
      rw [inv_le_one₀ hpos] at hGle; exact hGle
    linarith
  refine ⟨h1, ?_⟩
  have heq := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hd hmaps hz
    (by rw [dslope_same, h1, div_one])
  intro w hw
  have := heq hw
  simp only [dslope_same, h0, zero_add, sub_zero, smul_eq_mul] at this
  rw [this, mul_comm]

/-- **The automorphisms of the disc.** Every holomorphic bijection of the unit disc onto itself is
a rotation composed with a Möbius automorphism `mobius c`. -/
theorem eq_mul_mobius_of_bijOn_ball {ψ : ℂ → ℂ} (hψ : IsConformalOntoDisc (ball 0 1) ψ) :
    ∃ C c : ℂ, ‖C‖ = 1 ∧ ‖c‖ < 1 ∧ EqOn ψ (fun w => C * mobius c w) (ball 0 1) := by
  obtain ⟨hd, hi, him⟩ := hψ
  have h0 : (0 : ℂ) ∈ ψ '' ball 0 1 := by rw [him]; exact mem_ball_self one_pos
  obtain ⟨c, hc, hψc⟩ := h0
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.mp hc
  have hnc : ‖-c‖ < 1 := by rwa [norm_neg]
  set θ := ψ ∘ mobius (-c)
  have hθ : IsConformalOntoDisc (ball 0 1) θ :=
    ⟨hd.comp (differentiableOn_mobius hnc) (mapsTo_mobius hnc),
      hi.comp (injOn_mobius hnc) (mapsTo_mobius hnc),
      by rw [image_comp, image_mobius hnc, him]⟩
  have hθ0 : θ 0 = 0 := by simp [θ, hψc]
  obtain ⟨-, hrot⟩ := eq_mul_of_bijOn_ball_of_map_zero hθ hθ0
  refine ⟨deriv θ 0, c, (eq_mul_of_bijOn_ball_of_map_zero hθ hθ0).1, hc', fun w hw => ?_⟩
  have hw' : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1 : θ (mobius c w) = deriv θ 0 * mobius c w := hrot (mapsTo_mobius hc' hw)
  show ψ w = deriv θ 0 * mobius c w
  rw [← h1]
  show ψ w = ψ (mobius (-c) (mobius c w))
  rw [mobius_neg_mobius hc' hw']

/-- The pseudo-hyperbolic distance `‖mobius u v‖` is invariant under `mobius c`. -/
theorem norm_mobius_mobius_mobius {c u v : ℂ} (hc : ‖c‖ < 1) (hu : ‖u‖ < 1) (hv : ‖v‖ < 1) :
    ‖mobius (mobius c u) (mobius c v)‖ = ‖mobius u v‖ := by
  have hA := one_sub_conj_mul_ne_zero hc hu
  have hB := one_sub_conj_mul_ne_zero hc hv
  have hA' : 1 - c * conj u ≠ 0 := by
    intro h; apply hA
    have := congrArg conj h
    simpa [map_sub, map_mul, mul_comm] using this
  have hs := one_sub_conj_mul_self_ne_zero hc
  have huv := one_sub_conj_mul_ne_zero hu hv
  have hnum : mobius c v - mobius c u =
      (1 - conj c * c) * (v - u) / ((1 - conj c * u) * (1 - conj c * v)) := by
    simp only [mobius]
    rw [div_sub_div _ _ hB hA, div_eq_div_iff (mul_ne_zero hB hA) (mul_ne_zero hA hB)]
    ring
  have hden : 1 - conj (mobius c u) * mobius c v =
      (1 - conj c * c) * (1 - conj u * v) / ((1 - c * conj u) * (1 - conj c * v)) := by
    simp only [mobius, map_div₀, map_sub, map_mul, map_one, Complex.conj_conj]
    rw [div_mul_div_comm, one_sub_div (mul_ne_zero hA' hB),
      div_eq_div_iff (mul_ne_zero hA' hB) (mul_ne_zero hA' hB)]
    ring
  have hnA : ‖1 - c * conj u‖ = ‖1 - conj c * u‖ := by
    rw [← Complex.norm_conj]; simp [map_sub, map_mul, mul_comm]
  rw [mobius, hnum, hden, mobius]
  simp only [norm_div, norm_mul]
  rw [hnA]
  have h1 : 0 < ‖1 - conj c * c‖ := norm_pos_iff.mpr hs
  have h2 : 0 < ‖1 - conj c * u‖ := norm_pos_iff.mpr hA
  have h3 : 0 < ‖1 - conj c * v‖ := norm_pos_iff.mpr hB
  have h4 : 0 < ‖1 - conj u * v‖ := norm_pos_iff.mpr huv
  field_simp

/-- The pseudo-hyperbolic distance is invariant under rotations. -/
theorem norm_mobius_mul {C u v : ℂ} (hC : ‖C‖ = 1) :
    ‖mobius (C * u) (C * v)‖ = ‖mobius u v‖ := by
  have hCC : conj C * C = 1 := by
    rw [conj_mul_self_eq, hC]; simp
  have : mobius (C * u) (C * v) = C * mobius u v := by
    simp only [mobius, map_mul]
    rw [show conj C * conj u * (C * v) = (conj C * C) * (conj u * v) by ring, hCC, one_mul]
    ring
  rw [this, norm_mul, hC, one_mul]

/-- The pseudo-hyperbolic distance of the disc is invariant under every automorphism. -/
theorem pseudoHyp_aut {ψ : ℂ → ℂ} (hψ : IsConformalOntoDisc (ball 0 1) ψ) {u v : ℂ}
    (hu : u ∈ ball (0 : ℂ) 1) (hv : v ∈ ball (0 : ℂ) 1) :
    ‖mobius (ψ u) (ψ v)‖ = ‖mobius u v‖ := by
  obtain ⟨C, c, hC, hc, heq⟩ := eq_mul_mobius_of_bijOn_ball hψ
  rw [heq hu, heq hv, norm_mobius_mul hC,
    norm_mobius_mobius_mobius hc (mem_ball_zero_iff.mp hu) (mem_ball_zero_iff.mp hv)]

/-- **Independence of the Riemann map.** Two conformal bijections of `U` onto the disc induce the
same pseudo-hyperbolic distance on `U`. -/
theorem pseudoHyp_indep {U : Set ℂ} (hU : IsOpen U) {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsConformalOntoDisc U F₁) (h₂ : IsConformalOntoDisc U F₂) {z w : ℂ} (hz : z ∈ U)
    (hw : w ∈ U) : ‖mobius (F₁ z) (F₁ w)‖ = ‖mobius (F₂ z) (F₂ w)‖ := by
  obtain ⟨h₁d, h₁i, h₁im⟩ := h₁
  obtain ⟨h₂d, h₂i, h₂im⟩ := h₂
  set G := invFunOn F₁ U
  have hGm : MapsTo G (ball 0 1) U := by rw [← h₁im]; exact fun _ hw => invFunOn_mem hw
  have hGi : InjOn G (ball 0 1) := by
    intro x hx y hy h
    rw [← h₁im] at hx hy
    rw [← invFunOn_eq hx, ← invFunOn_eq hy]; exact congrArg F₁ h
  have hGim : G '' ball 0 1 = U := by
    refine hGm.image_subset.antisymm fun x hx => ⟨F₁ x, h₁im ▸ mem_image_of_mem F₁ hx, ?_⟩
    exact h₁i.leftInvOn_invFunOn hx
  have hψ : IsConformalOntoDisc (ball 0 1) (F₂ ∘ G) :=
    ⟨h₂d.comp (h₁im ▸ differentiableOn_invFunOn hU h₁d h₁i) hGm, h₂i.comp hGi hGm,
      by rw [image_comp, hGim, h₂im]⟩
  have hz' : F₁ z ∈ ball (0 : ℂ) 1 := h₁im ▸ mem_image_of_mem F₁ hz
  have hw' : F₁ w ∈ ball (0 : ℂ) 1 := h₁im ▸ mem_image_of_mem F₁ hw
  have := pseudoHyp_aut hψ hz' hw'
  simp only [comp_apply, G, h₁i.leftInvOn_invFunOn hz, h₁i.leftInvOn_invFunOn hw] at this
  exact this.symm

open Classical in
/-- The pseudo-hyperbolic distance of a domain conformally equivalent to the disc, computed with
any conformal bijection onto the disc (and `0` if there is none). -/
noncomputable def domainPseudoHyp (U : Set ℂ) (z w : ℂ) : ℝ :=
  if h : ∃ F, IsConformalOntoDisc U F then ‖mobius (h.choose z) (h.choose w)‖ else 0

theorem domainPseudoHyp_eq {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ} (hF : IsConformalOntoDisc U F)
    {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) : domainPseudoHyp U z w = ‖mobius (F z) (F w)‖ := by
  have h : ∃ F, IsConformalOntoDisc U F := ⟨F, hF⟩
  rw [domainPseudoHyp, dite_eq_left h]
  exact pseudoHyp_indep hU h.choose_spec hF hz hw

/-- On the disc, `domainPseudoHyp` is the pseudo-hyperbolic distance `|w - z| / |1 - z̄ w|`. -/
theorem domainPseudoHyp_ball {z w : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1) :
    domainPseudoHyp (ball 0 1) z w = ‖w - z‖ / ‖1 - conj z * w‖ := by
  rw [domainPseudoHyp_eq isOpen_ball isConformalOntoDisc_id hz hw, mobius, norm_div]
  rfl

/-- Every simply connected open `U ⊊ ℂ` is conformally equivalent to the disc, so its
pseudo-hyperbolic distance is given by any Riemann map. -/
theorem exists_isConformalOntoDisc {U : Set ℂ} (hU : IsOpen U) (hsc : IsSimplyConnected U)
    (hne : U ≠ univ) : ∃ F, IsConformalOntoDisc U F := by
  obtain ⟨a, ha⟩ := hsc.nonempty
  obtain ⟨F, hFd, hFi, hFim, -⟩ := riemann_mapping hU hsc hne ha
  exact ⟨F, hFd, hFi, hFim⟩

end MLC.Foundations.Riem
