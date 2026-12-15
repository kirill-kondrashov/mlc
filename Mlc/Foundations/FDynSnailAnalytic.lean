import Mathlib

/-!
# The Snail Lemma, analytic half

Milnor, *Dynamics in one complex variable*, Lemma 13.2/13.3: if a path `p(t) → 0` satisfies
`g(p(t)) = p(t+1)` then the multiplier `λ = g'(0)` is `|λ| < 1` or `λ = 1`. The proof builds a bounded
open set `V` containing a disc around `0`, with `g(V) ⊆ V` and all orbits in `V` converging to `0`
(the topological half, in the logarithmic coordinate: the component of a half-plane minus the path),
and then concludes by a Schwarz-type argument. This file is that last step
(`norm_deriv_lt_one_of_orbits_tendsto`): `(g^n)'(0) = g'(0)^n` is a Cauchy integral over a circle of
`g^n`, uniformly bounded by `R` and tending to `0` pointwise, hence tends to `0` by dominated
convergence; so `|g'(0)| < 1`.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real

namespace MLC.Quadratic

noncomputable section

section SnailAnalytic

variable {g : ℂ → ℂ} {V : Set ℂ}

lemma differentiableOn_iterate (hg : DifferentiableOn ℂ g V) (hmaps : MapsTo g V V) (n : ℕ) :
    DifferentiableOn ℂ (g^[n]) V := by
  induction n with
  | zero => exact differentiableOn_id
  | succ n ih =>
    rw [Function.iterate_succ]
    exact ih.comp hg hmaps

lemma hasDerivAt_iterate_fixed (hV : IsOpen V) (hg : DifferentiableOn ℂ g V) (h0V : (0 : ℂ) ∈ V)
    (h0 : g 0 = 0) (n : ℕ) : HasDerivAt (g^[n]) ((deriv g 0) ^ n) 0 := by
  have hgd : HasDerivAt g (deriv g 0) 0 :=
    ((hg.differentiableAt (hV.mem_nhds h0V))).hasDerivAt
  induction n with
  | zero => simpa using hasDerivAt_id (0 : ℂ)
  | succ n ih =>
    rw [Function.iterate_succ', pow_succ']
    have hfix : g^[n] 0 = 0 := Function.iterate_fixed h0 n
    have hgd' : HasDerivAt g (deriv g 0) (g^[n] 0) := by rw [hfix]; exact hgd
    exact hgd'.comp 0 ih

/-- **The analytic half of the Snail Lemma (Schwarz-type argument).** Let `g` be holomorphic on a
bounded open set `V` mapped into itself, with a fixed point `0` and a closed disc `closedBall 0 r ⊆ V`
all of whose points have orbits converging to `0`. Then `|g'(0)| < 1`.

Proof: `(g^n)'(0) = g'(0)^n`; by the Cauchy formula on the circle `|w| = r` it is an integral of
`g^n(w)/w²`, the integrand is bounded by `R/r²` and tends to `0` pointwise, so the integral tends to
`0` by dominated convergence. -/
theorem norm_deriv_lt_one_of_orbits_tendsto (hV : IsOpen V) (hg : DifferentiableOn ℂ g V)
    (hmaps : MapsTo g V V) {R r : ℝ} (hr : 0 < r) (hbd : ∀ w ∈ V, ‖w‖ ≤ R)
    (hball : closedBall (0 : ℂ) r ⊆ V) (h0 : g 0 = 0)
    (hconv : ∀ w ∈ closedBall (0 : ℂ) r, Tendsto (fun n => g^[n] w) atTop (𝓝 0)) :
    ‖deriv g 0‖ < 1 := by
  have h0V : (0 : ℂ) ∈ V := hball (mem_closedBall_self hr.le)
  have hcauchy : ∀ n : ℕ, (deriv g 0) ^ n =
      (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, r), ((z - 0) ^ 2)⁻¹ • (g^[n] z) := by
    intro n
    rw [Complex.two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable hV hball
      (differentiableOn_iterate hg hmaps n) (mem_ball_self hr)]
    exact (hasDerivAt_iterate_fixed hV hg h0V h0 n).deriv.symm
  have hlim : Tendsto (fun n : ℕ => ∮ z in C(0, r), ((z - 0) ^ 2)⁻¹ • (g^[n] z)) atTop (𝓝 0) := by
    simp only [circleIntegral]
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (a := 0) (b := 2 * π) (l := atTop)
      (F := fun (n : ℕ) (θ : ℝ) => deriv (circleMap 0 r) θ •
        (((circleMap 0 r θ - 0) ^ 2)⁻¹ • g^[n] (circleMap 0 r θ)))
      (f := fun _ => (0 : ℂ)) (bound := fun _ => r * ((r ^ 2)⁻¹ * R)) ?_ ?_ ?_ ?_
    · simpa using this
    · refine Eventually.of_forall fun n => ?_
      have hc : ContinuousOn (g^[n]) (closedBall 0 r) :=
        (differentiableOn_iterate hg hmaps n).continuousOn.mono hball
      have h1 : Continuous fun θ : ℝ => g^[n] (circleMap 0 r θ) := by
        refine hc.comp_continuous (continuous_circleMap 0 r) fun θ => ?_
        exact sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ)
      have h2 : Continuous fun θ : ℝ => ((circleMap 0 r θ - 0) ^ 2)⁻¹ := by
        refine Continuous.inv₀ ((continuous_circleMap 0 r).sub continuous_const |>.pow 2) fun θ => ?_
        simp only [sub_zero]
        exact pow_ne_zero 2 (circleMap_ne_center hr.ne' )
      have h3 : Continuous fun θ : ℝ => deriv (circleMap 0 r) θ := by
        simp only [deriv_circleMap]
        exact ((continuous_circleMap 0 r).mul continuous_const)
      exact (h3.smul (h2.smul h1)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun θ _ => ?_
      have hmem : circleMap 0 r θ ∈ V := hball (sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ))
      have hgn : g^[n] (circleMap 0 r θ) ∈ V := by
        have := hmaps.iterate n hmem
        exact this
      simp only [deriv_circleMap, norm_smul, norm_mul, sub_zero, norm_inv, norm_pow,
        norm_circleMap_zero, abs_of_pos hr, Complex.norm_I, mul_one]
      have := hbd _ hgn
      gcongr
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun θ _ => ?_
      have hmem : circleMap 0 r θ ∈ closedBall (0 : ℂ) r :=
        sphere_subset_closedBall (circleMap_mem_sphere 0 hr.le θ)
      have := (hconv _ hmem).const_smul (deriv (circleMap 0 r) θ • ((circleMap 0 r θ - 0) ^ 2)⁻¹)
      simpa [smul_eq_mul, mul_assoc] using this
  have hpow : Tendsto (fun n : ℕ => (deriv g 0) ^ n) atTop (𝓝 0) := by
    simp_rw [hcauchy]
    simpa using hlim.const_smul ((2 * π * I : ℂ)⁻¹)
  have hnorm : Tendsto (fun n : ℕ => ‖deriv g 0‖ ^ n) atTop (𝓝 0) := by
    simpa [norm_pow] using hpow.norm
  exact (tendsto_pow_atTop_nhds_zero_iff.1 hnorm |> fun h => by
    simpa [abs_of_nonneg (norm_nonneg _)] using h)

end SnailAnalytic

end

end MLC.Quadratic
