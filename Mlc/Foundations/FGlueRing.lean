import Mlc.Foundations.FGlueCollar
/-!
# Loop width of the ring domains cut out by a Riemann map (register entries R203 (a), R201 (a))

Let `V ⊊ ℂ` be simply connected and open, `φ : V → 𝔻` a Riemann map with inverse `ψ`, and
`E_ρ = ψ(B̄(0, ρ))`, `0 < ρ < 1`. The ring domain `V ∖ E_ρ` is mapped by `φ` conformally onto the
round annulus `{ρ < |w| < 1}`; its classical modulus is `log(1/ρ)/2π`.

* **`extWidth_eq_of_conformalDiscChart`**: the repository's loop width of `V ∖ E_ρ` is exactly
  `log(1/ρ)/2π`. Upper bound: agent `new`'s transport `ConformalDiscChart.extWidth_le_disc` and the
  round annulus; lower bound: agent `koebe`'s collar `modulus_ge_of_conformal` for every
  `ρ < R < 1`, and `R → 1`.
* **`exists_ring_uniformization`** (with `riem`'s `riemann_mapping`): for every simply connected
  open `V ⊊ ℂ` and `z₀ ∈ V` there is a conformal bijection `φ` of `V` onto `𝔻` with `φ z₀ = 0` such
  that, for every `ρ ∈ (0, 1)`, `w = φ(z)/ρ` maps `V ∖ E_ρ` conformally onto `{1 < |w| < R}` with
  `R = exp(2π · W(V ∖ E_ρ))`, `W` the repository's loop width.

This is R203 (a) and R201 (a) for the ring domains `V ∖ E` whose inner complement `E` is the image
of a closed disc under a Riemann map of `V` (a hyperbolic disc of `V` about `z₀`). The general
ring domain needs the uniformization of doubly connected domains, which is not built.
-/

namespace MLC.Foundations.Glue

open Set Metric MeasureTheory Real MLC.Research Filter Topology

/-- **The loop width of `V ∖ ψ(B̄(0, ρ))` is the classical modulus `log(1/ρ)/2π`.** -/
theorem extWidth_eq_of_conformalDiscChart {V : Set ℂ} {φ ψ : ℂ → ℂ}
    (hc : New.ConformalDiscChart V φ ψ) (hψd : DifferentiableOn ℂ ψ (ball 0 1))
    (hψimg : ψ '' ball 0 1 = V) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    extWidth volume (loopFamily (V \ ψ '' closedBall 0 ρ) (ψ '' closedBall 0 ρ) V) =
      ENNReal.ofReal (Real.log (1 / ρ) / (2 * π)) := by
  set E := ψ '' closedBall 0 ρ with hE
  have hEV : E ⊆ V := hc.image_closedBall_subset hρ1
  have hφE : φ '' E = closedBall 0 ρ := by
    rw [hE, image_image]
    refine (EqOn.image_eq (f₂ := id) fun w hw => hc.right_inv w (closedBall_subset_ball hρ1 hw)).trans
      (image_id _)
  refine le_antisymm ?_ ?_
  · have h := hc.extWidth_le_disc hEV
    rw [hφE, extWidth_loopFamily_round_open (c := 0) hρ hρ1] at h
    exact h
  · have hψinj : InjOn ψ (ball 0 1) := fun u hu w hw h => by
      rw [← hc.right_inv u hu, h, hc.right_inv w hw]
    have hcont : ContinuousAt (fun R : ℝ => Real.log (R / ρ) / (2 * π)) 1 :=
      ((continuousAt_id.div_const ρ).log (by simp [hρ.ne'])).div_const _
    have ht : Tendsto (fun R : ℝ => ENNReal.ofReal (Real.log (R / ρ) / (2 * π))) (𝓝[<] 1)
        (𝓝 (ENNReal.ofReal (Real.log (1 / ρ) / (2 * π)))) :=
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hcont.tendsto).mono_left
        nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hρ1] with R hR
    exact Koebe.modulus_ge_of_conformal hψd hψinj hψimg hρ hR.1 hR.2 subset_rfl

/-- **Uniformization of the rings `V ∖ E_ρ` by a Riemann map.** For a simply connected open
`V ⊊ ℂ` and `z₀ ∈ V` there is a conformal bijection `φ : V → 𝔻` with `φ z₀ = 0` and holomorphic
inverse `ψ` such that for every `ρ ∈ (0,1)` the ring `A = V ∖ ψ(B̄(0, ρ))` has loop width
`W(A) = log(1/ρ)/2π`, and `z ↦ φ(z)/ρ` maps `A` injectively onto `{1 < |w| < exp(2π W(A))}`. -/
theorem exists_ring_uniformization {V : Set ℂ} (hV : IsOpen V) (hsc : IsSimplyConnected V)
    (hne : V ≠ univ) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    ∃ φ ψ : ℂ → ℂ, DifferentiableOn ℂ φ V ∧ InjOn φ V ∧ φ '' V = ball 0 1 ∧ φ z₀ = 0 ∧
      DifferentiableOn ℂ ψ (ball 0 1) ∧ LeftInvOn ψ φ V ∧ RightInvOn ψ φ (ball 0 1) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ < 1 →
        extWidth volume (loopFamily (V \ ψ '' closedBall 0 ρ) (ψ '' closedBall 0 ρ) V) =
          ENNReal.ofReal (Real.log (1 / ρ) / (2 * π)) ∧
        (fun z => φ z / ρ) '' (V \ ψ '' closedBall 0 ρ) =
          {w : ℂ | 1 < ‖w‖ ∧ ‖w‖ < Real.exp (2 * π * (Real.log (1 / ρ) / (2 * π)))} := by
  obtain ⟨φ, ψ, hc, hφ0, -, hψd, hφimg, hψimg⟩ := exists_conformalDiscChart hV hsc hne hz₀
  refine ⟨φ, ψ, hc.differentiableOn, hc.injOn, hφimg, hφ0, hψd, fun z hz => hc.left_inv z hz,
    fun w hw => hc.right_inv w hw, fun ρ hρ hρ1 => ⟨extWidth_eq_of_conformalDiscChart hc hψd
      hψimg hρ hρ1, ?_⟩⟩
  have hexp : Real.exp (2 * π * (Real.log (1 / ρ) / (2 * π))) = 1 / ρ := by
    rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0), Real.exp_log (by positivity)]
  rw [hexp]
  ext w
  simp only [mem_image, Set.mem_sdiff, mem_ofPred_eq]
  constructor
  · rintro ⟨z, ⟨hzV, hzE⟩, rfl⟩
    have hφz : ‖φ z‖ < 1 := mem_ball_zero_iff.1 (hc.mapsTo hzV)
    have hgt : ρ < ‖φ z‖ := by
      by_contra hle
      exact hzE ((hc.mem_image_closedBall_iff hρ1 hzV).2 (not_lt.1 hle))
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact ⟨by rw [lt_div_iff₀ hρ]; linarith, by rw [div_lt_div_iff_of_pos_right hρ]; exact hφz⟩
  · rintro ⟨h1, h2⟩
    have hρC : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    have hn : ‖(ρ : ℂ) * w‖ = ρ * ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have hu : (ρ : ℂ) * w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hn]
      rw [lt_div_iff₀ hρ] at h2
      linarith
    refine ⟨ψ ((ρ : ℂ) * w), ⟨hc.mapsTo_inv hu, fun hmem => ?_⟩, ?_⟩
    · have := (hc.mem_image_closedBall_iff hρ1 (hc.mapsTo_inv hu)).1 hmem
      rw [hc.right_inv _ hu, hn] at this
      nlinarith
    · rw [hc.right_inv _ hu]
      field_simp

end MLC.Foundations.Glue
