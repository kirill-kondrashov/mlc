import Mlc.Foundations.FNewCollar
import Mlc.Foundations.FKoebeCollar
import Mlc.Foundations.FRiemMap
import Mlc.Foundations.FRiemEquiv

/-!
# Collars from a modulus bound in simply connected domains (register entry R59)

This file combines three libraries:

* `MLC.Foundations.Riem.riemann_mapping` (the Riemann mapping theorem, Koebe's extremal proof):
  a simply connected open `V ⊊ ℂ` has, for every `z₀ ∈ V`, a holomorphic bijection `F : V → 𝔻`
  with `F z₀ = 0`, `F' z₀ > 0` and holomorphic inverse;
* `MLC.Foundations.New.ConformalDiscChart.subset_image_closedBall` (an elementary Grötzsch-type
  bound transported by a conformal chart): if `mod(V ∖ E) ≥ m₀ > 0` and `φ z₀ = 0` with `z₀ ∈ E`,
  then `|φ| ≤ 1 - exp(-2π/m₀)` on `E`;
* `MLC.Foundations.Koebe.isCollar_of_conformal`: a conformal map `ψ : 𝔻 → V` with
  `E ⊆ ψ(B̄(0, ρ))` is a collar chart `IsCollar E V 1 ρ R` for every `ρ < R < 1`.

Here `mod(V ∖ E)` is the modulus of the repository: the extremal width
`extWidth volume (loopFamily (V \ E) E V)` of the `C¹` loops in `V ∖ E` that separate `E` from
`ℂ ∖ V` (equal to `log(R/r)/2π` on round annuli, `MLC.Research.extWidth_loopFamily_round_open`).

**Theorem `collar_of_modulus_ge` (R59).** Let `V ⊊ ℂ` be open and simply connected, `E ⊆ V`,
`z₀ ∈ E`, and `mod(V ∖ E) ≥ m₀ > 0`. There is a conformal bijection `φ : V → 𝔻` with
`φ z₀ = 0`, `φ' z₀ > 0` and holomorphic inverse `ψ`, such that

  `φ(E) ⊆ B̄(0, ρ(m₀))`, `ρ(m₀) = 1 - exp(-2π/m₀) ∈ (0, 1)`,

and `E` has a collar of dilatation `1` and modulus `log(R/ρ(m₀))/2π` in `V` for every
`ρ(m₀) < R < 1` (the chart is `ψ` itself). `R59` restates it with the hypotheses of the register
(a full compact continuum `E`); compactness and fullness are not used.

The radius `ρ(m₀)` is explicit and depends on `m₀` only; it is larger than the sharp radius
`μ_G⁻¹(m₀)` of the Grötzsch extremal problem (which is not formalized here).
-/

namespace MLC.Foundations.Glue

open Set Metric MeasureTheory Real MLC.Research

/-- The explicit collar radius `ρ(m₀) = 1 - exp(-2π/m₀)` of the elementary Grötzsch-type bound. -/
noncomputable def collarRadius (m₀ : ℝ) : ℝ := 1 - Real.exp (-(2 * π / m₀))

theorem collarRadius_lt_one (m₀ : ℝ) : collarRadius m₀ < 1 :=
  New.collar_radius_lt_one m₀

theorem collarRadius_pos {m₀ : ℝ} (hm₀ : 0 < m₀) : 0 < collarRadius m₀ := by
  have h : Real.exp (-(2 * π / m₀)) < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < 2 * π / m₀ := by positivity
    linarith)
  unfold collarRadius
  linarith

/-- The radius `ρ(m₀)` is antitone in `m₀`. -/
theorem collarRadius_anti {m₀ m₁ : ℝ} (hm₀ : 0 < m₀) (h : m₀ ≤ m₁) :
    collarRadius m₁ ≤ collarRadius m₀ := by
  unfold collarRadius
  have : 2 * π / m₁ ≤ 2 * π / m₀ := div_le_div_of_nonneg_left (by positivity) hm₀ h
  have := Real.exp_le_exp.2 (neg_le_neg this)
  linarith

/-- **A conformal disc chart from the Riemann mapping theorem.** For a simply connected open
`V ⊊ ℂ` and `z₀ ∈ V` there is a `ConformalDiscChart V φ ψ` (in the sense of agent `new`) with
`φ z₀ = 0`, `φ' z₀ > 0`, `φ(V) = 𝔻`, `ψ(𝔻) = V` and `ψ` holomorphic. The values of `φ` off `V`
are set to `0` so that `φ` is measurable on `ℂ`. -/
theorem exists_conformalDiscChart {V : Set ℂ} (hV : IsOpen V) (hsc : IsSimplyConnected V)
    (hne : V ≠ univ) {z₀ : ℂ} (hz₀ : z₀ ∈ V) :
    ∃ φ ψ : ℂ → ℂ, New.ConformalDiscChart V φ ψ ∧ φ z₀ = 0 ∧ (∃ r : ℝ, 0 < r ∧ deriv φ z₀ = r) ∧
      DifferentiableOn ℂ ψ (ball 0 1) ∧ φ '' V = ball 0 1 ∧ ψ '' ball 0 1 = V := by
  classical
  obtain ⟨F, hFd, hFi, hFimg, hFa, ⟨r, hr, hFr⟩, G, hGd, hGm, hGl, hGr⟩ :=
    Riem.riemann_mapping hV hsc hne hz₀
  set φ : ℂ → ℂ := V.piecewise F fun _ => 0 with hφ
  have heq : EqOn φ F V := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hderiv : ∀ z ∈ V, deriv φ z = deriv F z := fun z hz =>
    (heq.eventuallyEq_of_mem (hV.mem_nhds hz)).deriv_eq
  have hφimg : φ '' V = ball 0 1 := by rw [heq.image_eq, hFimg]
  have hchart : New.ConformalDiscChart V φ G :=
    { isOpen := hV
      differentiableOn := hFd.congr heq
      deriv_ne := fun z hz => by
        rw [hderiv z hz]; exact Riem.deriv_ne_zero_of_injOn hV hFd hFi hz
      mapsTo := fun z hz => hφimg ▸ mem_image_of_mem φ hz
      mapsTo_inv := hGm
      continuousOn_inv := hGd.continuousOn
      left_inv := fun z hz => by rw [heq hz]; exact hGl hz
      right_inv := fun w hw => by rw [heq (hGm hw)]; exact hGr hw
      measurable := ContinuousOn.measurable_piecewise hFd.continuousOn continuousOn_const
        hV.measurableSet }
  refine ⟨φ, G, hchart, by rw [heq hz₀, hFa], ⟨r, hr, by rw [hderiv z₀ hz₀, hFr]⟩, hGd, hφimg, ?_⟩
  apply Subset.antisymm (image_subset_iff.2 hGm)
  intro z hz
  exact ⟨φ z, hchart.mapsTo hz, hchart.left_inv z hz⟩

/-- **Register entry R59: collar from a modulus bound, simply connected targets.** Let `V ⊊ ℂ` be
open and simply connected, `E ⊆ V` with `z₀ ∈ E`, and let the modulus of `V ∖ E` (the extremal
width of the separating `C¹` loops) be at least `m₀ > 0`. Then there is a conformal bijection
`φ : V → 𝔻` (holomorphic, injective, onto, `φ z₀ = 0`, `φ' z₀ > 0`, holomorphic inverse `ψ`) with
`φ(E) ⊆ B̄(0, ρ(m₀))`, and `E` has a collar `IsCollar E V 1 ρ(m₀) R` (dilatation `1`, modulus
`log(R/ρ(m₀))/2π`) for every `ρ(m₀) < R < 1`. -/
theorem collar_of_modulus_ge {V E : Set ℂ} (hV : IsOpen V) (hsc : IsSimplyConnected V)
    (hne : V ≠ univ) (hEV : E ⊆ V) {z₀ : ℂ} (hz₀ : z₀ ∈ E) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hmod : ENNReal.ofReal m₀ ≤ extWidth volume (loopFamily (V \ E) E V)) :
    ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ V ∧ InjOn φ V ∧ φ '' V = ball 0 1 ∧ φ z₀ = 0 ∧
      (∃ r : ℝ, 0 < r ∧ deriv φ z₀ = r) ∧ φ '' E ⊆ closedBall 0 (collarRadius m₀) ∧
      ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ LeftInvOn ψ φ V ∧
        RightInvOn ψ φ (ball 0 1) ∧ E ⊆ ψ '' closedBall 0 (collarRadius m₀) ∧
        ∀ R, collarRadius m₀ < R → R < 1 → IsCollar E V 1 (collarRadius m₀) R := by
  obtain ⟨φ, ψ, hc, hφ0, hder, hψd, hφimg, hψimg⟩ :=
    exists_conformalDiscChart hV hsc hne (hEV hz₀)
  have hsub : E ⊆ ψ '' closedBall 0 (collarRadius m₀) :=
    hc.subset_image_closedBall hEV hz₀ hφ0 hm₀ hmod
  have hψinj : InjOn ψ (ball 0 1) := fun u hu w hw h => by
    rw [← hc.right_inv u hu, h, hc.right_inv w hw]
  refine ⟨φ, hc.differentiableOn, hc.injOn, hφimg, hφ0, hder, ?_, ψ, hψd,
    fun z hz => hc.left_inv z hz, fun w hw => hc.right_inv w hw, hsub, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact mem_closedBall_zero_iff.2 (hc.norm_le_of_modulus_ge hEV hz₀ hφ0 hm₀ hmod z hz)
  · intro R hR hR1
    exact Koebe.isCollar_of_conformal hψd hψinj hψimg (collarRadius_pos hm₀) hR hR1 hsub

/-- **R59 with the hypotheses of the register**: `E` a full compact continuum in a simply connected
proper open set `V` (compactness and fullness are not needed by the proof). -/
theorem R59 {V E : Set ℂ} (hV : IsOpen V) (hsc : IsSimplyConnected V) (hne : V ≠ univ)
    (hEV : E ⊆ V) (_hEc : IsCompact E) (hEconn : IsConnected E) (_hEfull : IsConnected Eᶜ)
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hmod : ENNReal.ofReal m₀ ≤ extWidth volume (loopFamily (V \ E) E V)) :
    collarRadius m₀ < 1 ∧ ∃ φ : ℂ → ℂ, DifferentiableOn ℂ φ V ∧ InjOn φ V ∧ φ '' V = ball 0 1 ∧
      φ '' E ⊆ closedBall 0 (collarRadius m₀) ∧
      ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 1) ∧ LeftInvOn ψ φ V ∧
        RightInvOn ψ φ (ball 0 1) ∧
        ∀ R, collarRadius m₀ < R → R < 1 → IsCollar E V 1 (collarRadius m₀) R := by
  obtain ⟨z₀, hz₀⟩ := hEconn.nonempty
  obtain ⟨φ, h1, h2, h3, -, -, h4, ψ, h5, h6, h7, -, h8⟩ :=
    collar_of_modulus_ge hV hsc hne hEV hz₀ hm₀ hmod
  exact ⟨collarRadius_lt_one m₀, φ, h1, h2, h3, h4, ψ, h5, h6, h7, h8⟩

/-- **The modulus lower bound returned by the collar** (consistency check of the composite): under
the hypotheses of `collar_of_modulus_ge`, `mod(V ∖ E) ≥ log(R/ρ(m₀))/2π` for every
`ρ(m₀) < R < 1`. -/
theorem modulus_ge_of_collar {V E : Set ℂ} (hV : IsOpen V) (hsc : IsSimplyConnected V)
    (hne : V ≠ univ) (hEV : E ⊆ V) {z₀ : ℂ} (hz₀ : z₀ ∈ E) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hmod : ENNReal.ofReal m₀ ≤ extWidth volume (loopFamily (V \ E) E V)) {R : ℝ}
    (hR : collarRadius m₀ < R) (hR1 : R < 1) :
    ENNReal.ofReal (Real.log (R / collarRadius m₀) / (2 * π)) ≤
      extWidth volume (loopFamily (V \ E) E V) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hcol⟩ :=
    collar_of_modulus_ge hV hsc hne hEV hz₀ hm₀ hmod
  simpa using (hcol R hR hR1).ofReal_le_extWidth

/-- Non-vacuity of `collar_of_modulus_ge`: the unit disc is a simply connected proper open set,
and the closed disc `B̄(0, ρ)`, `0 < ρ < 1`, has `mod(𝔻 ∖ B̄(0, ρ)) ≥ log(1/ρ)/2π > 0`. -/
theorem collar_of_modulus_ge_nonvacuous {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    IsOpen (ball (0 : ℂ) 1) ∧ IsSimplyConnected (ball (0 : ℂ) 1) ∧ ball (0 : ℂ) 1 ≠ univ ∧
      closedBall (0 : ℂ) ρ ⊆ ball 0 1 ∧ 0 < Real.log (1 / ρ) / (2 * π) ∧
      ENNReal.ofReal (Real.log (1 / ρ) / (2 * π)) ≤
        extWidth volume (loopFamily (ball 0 1 \ closedBall 0 ρ) (closedBall 0 ρ) (ball 0 1)) := by
  refine ⟨isOpen_ball, ?_, ?_, closedBall_subset_ball hρ1,
    div_pos (Real.log_pos (by rw [lt_div_iff₀ hρ]; linarith)) (by positivity),
    New.extWidth_round_example hρ hρ1⟩
  · exact Riem.isSimplyConnected_of_isConformalOntoDisc isOpen_ball Riem.isConformalOntoDisc_id
  · intro h
    have : (1 : ℂ) ∈ ball (0 : ℂ) 1 := h ▸ mem_univ _
    simp at this

end MLC.Foundations.Glue
