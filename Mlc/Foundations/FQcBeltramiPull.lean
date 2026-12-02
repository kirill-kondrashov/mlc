import Mlc.Foundations.FQcBeltrami
import Mlc.Foundations.FQcLift
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.Completeness

/-!
# Beltrami coefficients: pull-back by holomorphic maps, and the Neumann step

* `dPart_comp_mulCLM`, `dbarPart_comp_mulCLM`: precomposing a real-linear map with the
  multiplication by `c` multiplies `∂` by `c` and `∂̄` by `c̄`.
* **`beltrami_comp_holomorphic`**: for `p` holomorphic at `z` with `p'(z) ≠ 0` and `h` real
  differentiable at `p z`, `μ_{h ∘ p}(z) = μ_h(p z) · conj(p'(z)) / p'(z)`; hence
  `|μ_{h ∘ p}(z)| = |μ_h(p z)|` (`norm_beltrami_comp_holomorphic`): the pull-back of a Beltrami
  coefficient by a holomorphic map preserves its modulus (Ahlfors, ch. V, §A; the pointwise
  identity behind the invariance of the spread Beltrami field, Douady–Hubbard).
* **`neumann_step`**: in a Banach space, if `‖M‖ ‖S‖ < 1` then `h = Σₙ (M S)ⁿ v` converges, solves
  `h = v + M (S h)`, and is the unique solution. With `E = L^p`, `M` the multiplication by `μ`
  (`‖M‖ ≤ ‖μ‖_∞`) and `S` the Beurling transform, this is the Neumann series of the measurable
  Riemann mapping theorem (Ahlfors, ch. V, §B); the `L^p` bound of the Beurling transform is not
  formalized here.
-/

namespace MLC.Foundations.Qc

open Complex ComplexConjugate MLC.Research

noncomputable section

lemma dPart_wirtingerCLM (a b : ℂ) : dPart (wirtingerCLM a b) = a := by
  simp only [dPart, wirtingerCLM_apply, map_one, conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma dbarPart_wirtingerCLM (a b : ℂ) : dbarPart (wirtingerCLM a b) = b := by
  simp only [dbarPart, wirtingerCLM_apply, map_one, conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma wirtingerCLM_comp_mulCLM (a b c : ℂ) :
    (wirtingerCLM a b).comp (mulCLM c) = wirtingerCLM (a * c) (b * conj c) := by
  ext1 z
  simp only [ContinuousLinearMap.comp_apply, mulCLM_apply, wirtingerCLM_apply, map_mul]
  ring

lemma dPart_comp_mulCLM (A : ℂ →L[ℝ] ℂ) (c : ℂ) : dPart (A.comp (mulCLM c)) = dPart A * c := by
  conv_lhs => rw [eq_wirtinger A]
  rw [wirtingerCLM_comp_mulCLM, dPart_wirtingerCLM]

lemma dbarPart_comp_mulCLM (A : ℂ →L[ℝ] ℂ) (c : ℂ) :
    dbarPart (A.comp (mulCLM c)) = dbarPart A * conj c := by
  conv_lhs => rw [eq_wirtinger A]
  rw [wirtingerCLM_comp_mulCLM, dbarPart_wirtingerCLM]

/-- **Pull-back of a Beltrami coefficient by a holomorphic map**:
`μ_{h ∘ p}(z) = μ_h(p z) · conj(p'(z)) / p'(z)`. -/
theorem beltrami_comp_holomorphic {h p : ℂ → ℂ} {z : ℂ} (hp : DifferentiableAt ℂ p z)
    (hp' : deriv p z ≠ 0) (hh : DifferentiableAt ℝ h (p z)) :
    beltrami (h ∘ p) z = beltrami h (p z) * (conj (deriv p z) / deriv p z) := by
  have hD : fderiv ℝ (h ∘ p) z = (fderiv ℝ h (p z)).comp (mulCLM (deriv p z)) := by
    rw [fderiv_comp z hh (hp.restrictScalars ℝ), fderiv_eq_mulCLM hp]
  unfold beltrami dzbar dz
  rw [hD, dPart_comp_mulCLM, dbarPart_comp_mulCLM]
  by_cases h0 : dPart (fderiv ℝ h (p z)) = 0
  · simp [h0]
  · field_simp

/-- **The pull-back by a holomorphic map preserves `|μ|`.** -/
theorem norm_beltrami_comp_holomorphic {h p : ℂ → ℂ} {z : ℂ} (hp : DifferentiableAt ℂ p z)
    (hp' : deriv p z ≠ 0) (hh : DifferentiableAt ℝ h (p z)) :
    ‖beltrami (h ∘ p) z‖ = ‖beltrami h (p z)‖ := by
  rw [beltrami_comp_holomorphic hp hp' hh, norm_mul, norm_div, Complex.norm_conj,
    div_self (norm_ne_zero_iff.2 hp'), mul_one]

/-! ### The Neumann step -/

/-- **The Neumann step**: in a Banach space `E`, if `‖M‖ · ‖S‖ < 1`, then the series
`Σₙ (M S)ⁿ v` converges to a solution of `h = v + M (S h)`, and the solution is unique. -/
theorem neumann_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (M S : E →L[ℂ] E) (hMS : ‖M‖ * ‖S‖ < 1) (v : E) :
    HasSum (fun n => ((M.comp S) ^ n) v) ((∑' n, (M.comp S) ^ n) v) ∧
      (∑' n, (M.comp S) ^ n) v = v + M (S ((∑' n, (M.comp S) ^ n) v)) ∧
      ∀ h : E, h = v + M (S h) → h = (∑' n, (M.comp S) ^ n) v := by
  set T := M.comp S with hTdef
  have hT : ‖T‖ < 1 := (ContinuousLinearMap.opNorm_comp_le M S).trans_lt hMS
  have hs : Summable fun n => T ^ n := summable_geometric_of_norm_lt_one hT
  have h1 := mul_neg_geom_series T hT
  have h2 := geom_series_mul_neg T hT
  refine ⟨?_, ?_, fun h hh => ?_⟩
  · simpa using hs.hasSum.mapL (ContinuousLinearMap.apply ℂ E v)
  · have := congrArg (fun A : E →L[ℂ] E => A v) h1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      ContinuousLinearMap.mul_apply] at this
    rw [hTdef, ContinuousLinearMap.comp_apply] at this
    rw [add_comm]
    exact eq_add_of_sub_eq' this
  · have hv : v = (1 - T) h := by
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, hTdef,
        ContinuousLinearMap.comp_apply]
      conv_rhs => rw [hh]
      abel_nf
      rw [← hh]
      abel
    have := congrArg (fun A : E →L[ℂ] E => A h) h2
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply] at this
    rw [hv, this]

end

end MLC.Foundations.Qc
