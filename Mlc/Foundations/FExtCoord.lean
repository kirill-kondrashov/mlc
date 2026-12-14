import Mlc.Foundations.FDynRays

/-!
# Exterior coordinates: the abstract setting of the ray separation theorem

`IsExtCoord G ψ`: `ψ` is a conformal embedding of `{|w| > 1}` whose image avoids `{G = 0}`, where
`G : ℂ → ℝ` is continuous, with `G (ψ w) = log |w|` and `ψ w / w → 1` at `∞`. This is the common
structure of the inverse Böttcher coordinate `ψ_c` of the dynamical plane (`G` the Green function
`g_c`, `IsInvBottcher.toExt`) and of the inverse Riemann map `ψ_M` of the exterior of the
Mandelbrot set (`G = greenM`). The separation of the exterior sectors by two rays landing at one
point (`FDynRaySep`) only uses this structure, so it applies to both planes.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

structure IsExtCoord (G : ℂ → ℝ) (ψ : ℂ → ℂ) : Prop where
  cont : Continuous G
  diff : DifferentiableOn ℂ ψ {w : ℂ | 1 < ‖w‖}
  green : ∀ w : ℂ, 1 < ‖w‖ → G (ψ w) = Real.log ‖w‖
  inj : Set.InjOn ψ {w : ℂ | 1 < ‖w‖}
  asymp : ∀ ε : ℝ, 0 < ε → ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → ‖ψ w / w - 1‖ < ε

theorem IsInvBottcher.toExt {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) :
    IsExtCoord (green_function c) ψ :=
  ⟨continuous_green_function c, h.diff, h.green, h.inj, h.asymp⟩

variable {G : ℂ → ℝ} {ψ : ℂ → ℂ}

/-- The potential along a ray is the radius parameter. -/
lemma IsExtCoord.green_extRay (h : IsExtCoord G ψ) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    G (extRay ψ θ s) = s := by
  unfold extRay
  rw [h.green _ (one_lt_norm_exp_ray hs), norm_exp_ray, Real.log_exp]

lemma IsExtCoord.extRay_continuousOn (h : IsExtCoord G ψ) (θ : ℝ) :
    ContinuousOn (extRay ψ θ) (Ioi 0) :=
  h.diff.continuousOn.comp
    (by fun_prop : Continuous fun s : ℝ =>
      Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ))).continuousOn
    (fun s hs => one_lt_norm_exp_ray hs)

/-- A landing point of a ray has potential `0`. -/
lemma IsExtCoord.landing_green (h : IsExtCoord G ψ) {θ : ℝ} {z : ℂ}
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) : G z = 0 := by
  have h1 : Tendsto (fun s => G (extRay ψ θ s)) (𝓝[>] 0) (𝓝 (G z)) :=
    (h.cont.tendsto z).comp hz
  have h2 : Tendsto (fun s : ℝ => G (extRay ψ θ s)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h.green_extRay θ (show (0 : ℝ) < s from hs)).symm
  exact tendsto_nhds_unique h1 h2

end

end MLC.Quadratic
