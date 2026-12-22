import Mlc.Research.Wave.WTCCaratheodory
/-!
# Balls of complex normed spaces are Carathéodory hyperbolic

Avila–Lyubich (arXiv:1005.4828, Lemma 3.1): the unit ball `ℬ(1)` of a complex Banach space is
Carathéodory hyperbolic, with `d_{ℬ₁}(x, 0) = ‖x‖`. This module proves the statement for a ball of
radius `ρ > 0` in any complex normed space, for the path-holomorphic structure of
`WTCCaratheodory.lean` (`domainStructure`): `cara_ball_zero : d_{B_ρ}(x, 0) = ‖x‖ / ρ`.

* `cara_ball_zero_ge`: `≥`, from the Hahn–Banach theorem: a functional `g` of norm at most `1` with
  `g x = ‖x‖` gives the path-holomorphic function `y ↦ g y / ρ` into the disc.
* `cara_ball_zero_le`: `≤`, from the Schwarz–Pick lemma applied to the holomorphic path
  `λ ↦ ρ λ x/‖x‖` of the ball.
* `cara_disc_radius`: for `E = ℂ` and `ρ > 1`, `d_{𝔻_ρ}(0, 1) = 1/ρ`, the quantity of the smallness
  estimate of Avila–Lyubich (Lemma 5.2).

So the Carathéodory pseudo-metric is not degenerate on balls: it is a metric there.
-/

namespace MLC.Research.WTC

open Metric Set Complex MLC.Research.ContractionModel

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- `d_{B_ρ}(x, 0) ≥ ‖x‖/ρ`, by Hahn–Banach. -/
theorem cara_ball_zero_ge {ρ : ℝ} (hρ : 0 < ρ) (x : ball (0 : E) ρ) :
    ‖(x : E)‖ / ρ ≤ cara (domainStructure (ball (0 : E) ρ)) x ⟨0, mem_ball_self hρ⟩ := by
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector'' ℂ (x : E)
  have hφ : IsHolDisc (domainStructure (ball (0 : E) ρ))
      (fun y : ball (0 : E) ρ => g (y : E) / (ρ : ℂ)) := by
    refine ⟨fun y => ?_, fun γ hγ => ?_⟩
    · have hy : ‖(y : E)‖ < ρ := mem_ball_zero_iff.mp y.2
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_one hρ]
      calc ‖g (y : E)‖ ≤ ‖g‖ * ‖(y : E)‖ := g.le_opNorm _
        _ ≤ 1 * ‖(y : E)‖ := mul_le_mul_of_nonneg_right hg1 (norm_nonneg _)
        _ < ρ := by rw [one_mul]; exact hy
    · have hγ' : DifferentiableOn ℂ (fun z => (γ z : E)) unitDisc := hγ
      exact (g.differentiable.comp_differentiableOn hγ').div_const _
  have h := le_cara (domainStructure (ball (0 : E) ρ)) hφ x ⟨0, mem_ball_self hρ⟩
  have h0 : g (((⟨0, mem_ball_self hρ⟩ : ball (0 : E) ρ)) : E) = 0 := map_zero g
  simp only [h0, zero_div, ph_zero_right, hgx] at h
  simpa [abs_of_pos hρ] using h

/-- `d_{B_ρ}(x, 0) ≤ ‖x‖/ρ`, by the Schwarz–Pick lemma along the path `λ ↦ ρ λ x/‖x‖`. -/
theorem cara_ball_zero_le {ρ : ℝ} (hρ : 0 < ρ) (x : ball (0 : E) ρ) :
    cara (domainStructure (ball (0 : E) ρ)) x ⟨0, mem_ball_self hρ⟩ ≤ ‖(x : E)‖ / ρ := by
  classical
  refine cara_le _ fun φ hφ => ?_
  by_cases hx0 : (x : E) = 0
  · have hxx : x = ⟨0, mem_ball_self hρ⟩ := Subtype.ext hx0
    rw [hxx, ph_self]
    simp
  have hxn : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hx0
  have hxρ : ‖(x : E)‖ < ρ := mem_ball_zero_iff.mp x.2
  set v : E := (((‖(x : E)‖ : ℝ) : ℂ))⁻¹ • (x : E) with hv
  have hvn : ‖v‖ = 1 := by
    rw [hv, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxn]
    field_simp
  have hmem : ∀ z ∈ unitDisc, ‖((ρ : ℂ) * z) • v‖ < ρ := by
    intro z hz
    rw [norm_smul, hvn, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
    have : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    nlinarith
  let γ : ℂ → ball (0 : E) ρ := fun z =>
    if h : z ∈ unitDisc then ⟨((ρ : ℂ) * z) • v, mem_ball_zero_iff.mpr (hmem z h)⟩
    else ⟨0, mem_ball_self hρ⟩
  have hγeq : ∀ (z : ℂ) (hz : z ∈ unitDisc),
      γ z = ⟨((ρ : ℂ) * z) • v, mem_ball_zero_iff.mpr (hmem z hz)⟩ := fun z hz => dite_eq_left hz
  have hγpath : γ ∈ (domainStructure (ball (0 : E) ρ)).paths := by
    show DifferentiableOn ℂ (fun z => (γ z : E)) unitDisc
    have h1 : DifferentiableOn ℂ (fun z : ℂ => ((ρ : ℂ) * z) • v) unitDisc :=
      (differentiableOn_id.const_mul (ρ : ℂ)).smul_const v
    refine h1.congr fun z hz => ?_
    rw [hγeq z hz]
  have hd : DifferentiableOn ℂ (φ ∘ γ) unitDisc := hφ.2 γ hγpath
  have hmaps : MapsTo (φ ∘ γ) unitDisc unitDisc := fun z _ => mem_ball_zero_iff.mpr (hφ.1 _)
  set w : ℂ := ((‖(x : E)‖ / ρ : ℝ) : ℂ) with hw
  have hwnorm : ‖w‖ = ‖(x : E)‖ / ρ := by
    rw [hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hwn : ‖w‖ < 1 := by rw [hwnorm, div_lt_one hρ]; exact hxρ
  have hwmem : w ∈ unitDisc := mem_ball_zero_iff.mpr hwn
  have hγw : γ w = x := by
    rw [hγeq w hwmem]
    apply Subtype.ext
    show ((ρ : ℂ) * w) • v = (x : E)
    rw [hv, smul_smul]
    have : ((ρ : ℂ) * w) * (((‖(x : E)‖ : ℝ) : ℂ))⁻¹ = 1 := by
      rw [hw]
      have hxc : (((‖(x : E)‖ : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hxn.ne'
      have hρc : ((ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
      push_cast
      field_simp
    rw [this, one_smul]
  have hγ0 : γ 0 = ⟨0, mem_ball_self hρ⟩ := by
    rw [hγeq 0 (mem_ball_self one_pos)]
    apply Subtype.ext
    simp
  have h := ph_le_of_mapsTo hd hmaps (z := 0) (w := w) (by simp) hwn
  have h2 : ph (φ x) (φ ⟨0, mem_ball_self hρ⟩) ≤ ph w 0 := by
    simpa [Function.comp, hγw, hγ0] using h
  rw [ph_zero_right, hwnorm] at h2
  exact h2

/-- **Balls of complex normed spaces are Carathéodory hyperbolic**: `d_{B_ρ}(x, 0) = ‖x‖/ρ`
(Avila–Lyubich Lemma 3.1 for `ρ = 1`). -/
theorem cara_ball_zero {ρ : ℝ} (hρ : 0 < ρ) (x : ball (0 : E) ρ) :
    cara (domainStructure (ball (0 : E) ρ)) x ⟨0, mem_ball_self hρ⟩ = ‖(x : E)‖ / ρ :=
  le_antisymm (cara_ball_zero_le hρ x) (cara_ball_zero_ge hρ x)

/-- **The quantity of the smallness estimate**: in the disc of radius `ρ > 1` the Carathéodory
distance between `0` and `1` is `1/ρ` (Avila–Lyubich, proof of Lemma 5.2: `d_{𝔻_ρ}(0, 1) = ρ^{-1}`). -/
theorem cara_disc_radius {ρ : ℝ} (hρ : 1 < ρ) :
    cara (domainStructure (ball (0 : ℂ) ρ)) ⟨1, by simpa using hρ⟩
      ⟨0, mem_ball_self (lt_trans one_pos hρ)⟩ = 1 / ρ := by
  have h := cara_ball_zero (E := ℂ) (lt_trans one_pos hρ) ⟨1, by simpa using hρ⟩
  simpa using h

end

end MLC.Research.WTC
