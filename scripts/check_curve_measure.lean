import Mlc.Foundations.FQcCurve
import Mlc.Research.DivergentNest
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap

/-! Check the length comparison on a circle and on a traversal that stops at the seam. -/

open MLC.Foundations.Qc MLC.Research MeasureTheory Set Real ENNReal

noncomputable section

private lemma circle_injOn {s : ℝ} (hs : 0 < s) : InjOn (circleLoop s) (Ico 0 1) := by
  have hangle (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : 2 * π * t - π ∈ Ico (-π) π := by
    constructor <;> nlinarith [ht.1, ht.2, Real.pi_pos]
  intro a ha b hb hab
  have h := injOn_circleMap_of_abs_sub_le' (c := 0) hs.ne' (by linarith : π - -π ≤ 2 * π)
  have he := h (hangle a ha) (hangle b hb) (by simpa only [circleMap_zero, circleLoop_eq] using hab)
  nlinarith [Real.pi_pos]

example {s : ℝ} (hs : 0 < s) : curveMeasure (circleLoop s) = circleCurve s :=
  (curveMeasure_eq_loopMeasure_of_injOn (isLoop_circleLoop s) (circle_injOn hs)).trans
    (loopMeasure_circleLoop hs)

example {s : ℝ} (hs : 0 < s) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z in trace (circleLoop s), ρ z ∂μH[1] =
      ∫⁻ t in Ioc (0 : ℝ) 1, ρ (circleLoop s t) * ENNReal.ofReal (2 * π * s) := by
  simpa only [norm_deriv_circleLoop hs] using
    lintegral_trace_eq_of_injOn (isLoop_circleLoop s) (circle_injOn hs) hρ

private def phase (t : ℝ) : ℝ := t - sin (2 * π * t) / (2 * π)

private lemma phase_deriv (t : ℝ) : HasDerivAt phase (1 - cos (2 * π * t)) t := by
  have hd := (hasDerivAt_id t).sub (((hasDerivAt_id t).const_mul (2 * π)).sin.div_const (2 * π))
  convert hd using 1
  simp [Real.pi_ne_zero]

private lemma phase_smooth : ContDiff ℝ 1 phase := by unfold phase; fun_prop

private lemma phase_strictMono : StrictMonoOn phase (Icc 0 1) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1) phase_smooth.continuous.continuousOn
    (fun t _ => (phase_deriv t).hasDerivWithinAt)
  intro t ht
  rw [interior_Icc] at ht
  have hpos := mul_pos Real.two_pi_pos ht.1
  have hlt : 2 * π * t < 2 * π := mul_lt_of_lt_one_right Real.two_pi_pos ht.2
  exact sub_pos.mpr ((cos_le_one _).lt_of_ne fun he =>
    hpos.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith) hlt).mp he))

private lemma stopped_loop : IsLoop (circleLoop 1 ∘ phase) := by
  refine ⟨(isLoop_circleLoop 1).1.comp phase_smooth, fun t => ?_⟩
  have h : phase (t + 1) = phase t + 1 := by simp [phase, mul_add, sub_add_eq_add_sub]
  simpa only [Function.comp_apply, h] using (isLoop_circleLoop 1).2 (phase t)

example : deriv (circleLoop 1 ∘ phase) 0 = 0 ∧
    curveMeasure (circleLoop 1 ∘ phase) = loopMeasure (circleLoop 1 ∘ phase) := by
  have hzero : phase 0 = 0 := by simp [phase]
  have hone : phase 1 = 1 := by simp [phase]
  constructor
  · simpa using (((isLoop_circleLoop 1).hasDerivAt (phase 0)).scomp 0 (phase_deriv 0)).deriv
  · apply curveMeasure_eq_loopMeasure_of_injOn stopped_loop
    refine (circle_injOn zero_lt_one).comp (phase_strictMono.injOn.mono Ico_subset_Icc_self) ?_
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    exact ⟨hzero ▸ phase_strictMono.monotoneOn (left_mem_Icc.mpr zero_le_one) ht' ht.1,
      hone ▸ phase_strictMono ht' (right_mem_Icc.mpr zero_le_one) ht.2⟩

#print axioms MLC.Foundations.Qc.lintegral_norm_deriv_le_hausdorffMeasure_image
#print axioms MLC.Foundations.Qc.curveMeasure_eq_loopMeasure_of_injOn
#print axioms MLC.Foundations.Qc.lintegral_trace_eq_of_injOn
