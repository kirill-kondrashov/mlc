import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Isometry

/-!
# A connected set of zero capacity is a point

* `sq_re_sub_le_energy`: if a `C¹` function `u` is `1` on a connected set `E` and `0` off the disc `|z| ≤ r`, then for `a, b ∈ E`
  `(Re b - Re a)² ≤ π r² ∫ ‖∇u‖²`.
* `subsingleton_of_small_energy`: if there are such functions with arbitrarily small energy (one `r` for all of them), `E` has at most one point.

By hand: the classical length-area argument, on the vertical lines that meet `E`. It ends the transfer to the parameter plane
(`docs/plans/yoccoz_theorem_proof.md`).
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {u : ℂ → ℝ} {E : Set ℂ} {r : ℝ}

/-- On a vertical line through a point where `u = 1`, the integral of `‖∇u‖` is at least `1`. -/
lemma one_le_integral_line (hu : ContDiff ℝ 1 u) (h0 : ∀ z, r < ‖z‖ → u z = 0) {z : ℂ} (hz : u z = 1)
    (hi : Integrable fun y : ℝ => ‖fderiv ℝ u (z.re + y * I)‖) : 1 ≤ ∫ y : ℝ, ‖fderiv ℝ u (z.re + y * I)‖ := by
  set T : ℝ := max z.im (|r| + 1)
  have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => u (z.re + y * I)) (fderiv ℝ u (z.re + y * I) I) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => (z.re + y * I : ℂ)) I y := by
      simpa using ((hasDerivAt_id y).ofReal_comp.mul_const I).const_add (z.re : ℂ)
    exact ((hu.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt y h1
  have hc : Continuous fun y : ℝ => fderiv ℝ u (z.re + y * I) I :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have hT : u (z.re + T * I) = 0 := h0 _ (by
    have h1 : T ≤ ‖(z.re + T * I : ℂ)‖ := by simpa using (le_abs_self _).trans (abs_im_le_norm (z.re + T * I : ℂ))
    linarith [le_max_right z.im (|r| + 1), le_abs_self r])
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z.im) (b := T) (fun y _ => hd y) (hc.intervalIntegrable _ _)
  rw [hT, re_add_im, hz] at key
  calc (1 : ℝ) = ‖∫ y in z.im..T, fderiv ℝ u (z.re + y * I) I‖ := by rw [key]; norm_num
    _ ≤ ∫ y in z.im..T, ‖fderiv ℝ u (z.re + y * I) I‖ := intervalIntegral.norm_integral_le_integral_norm (le_max_left _ _)
    _ ≤ ∫ y in z.im..T, ‖fderiv ℝ u (z.re + y * I)‖ := by
        refine intervalIntegral.integral_mono_on (le_max_left _ _) (hc.norm.intervalIntegrable _ _) hi.intervalIntegrable fun y _ => ?_
        simpa using (fderiv ℝ u (z.re + y * I)).le_opNorm I
    _ ≤ ∫ y : ℝ, ‖fderiv ℝ u (z.re + y * I)‖ := by
        rw [intervalIntegral.integral_of_le (le_max_left _ _)]
        exact setIntegral_le_integral hi (Eventually.of_forall fun _ => norm_nonneg _)

/-- **The width of a connected set is bounded by the energy.** -/
theorem sq_re_sub_le_energy (hu : ContDiff ℝ 1 u) (hr : 0 < r) (h0 : ∀ z, r < ‖z‖ → u z = 0) (hE : IsPreconnected E) (h1 : ∀ z ∈ E, u z = 1)
    {a b : ℂ} (ha : a ∈ E) (hb : b ∈ E) (hab : a.re ≤ b.re) : (b.re - a.re) ^ 2 ≤ π * r ^ 2 * ∫ z, ‖fderiv ℝ u z‖ ^ 2 := by
  set g : ℂ → ℝ := fun z => ‖fderiv ℝ u z‖
  have gc : Continuous g := (hu.continuous_fderiv one_ne_zero).norm
  have g0 : ∀ z, z ∉ closedBall (0 : ℂ) r → g z = 0 := fun z hz => by
    have : u =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with y hy
      exact h0 y (by simpa using hy)
    simp only [g, this.fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]
  have gs : HasCompactSupport g := HasCompactSupport.intro (isCompact_closedBall 0 r) g0
  have gi : Integrable g := gc.integrable_of_hasCompactSupport gs
  have gi2 : Integrable fun z => g z ^ 2 := (gc.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 r) fun z hz => by simp [g0 z hz])
  -- Fubini
  have mp := Complex.volume_preserving_equiv_real_prod.symm
  have gi' : Integrable (fun p : ℝ × ℝ => g (p.1 + p.2 * I)) (volume.prod volume) := by
    have := (mp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 gi
    refine this.congr (Eventually.of_forall fun p => ?_)
    exact congrArg g (Complex.ext (by simp) (by simp))
  have hF : ∫ z, g z = ∫ x : ℝ, ∫ y : ℝ, g (x + y * I) := by
    rw [← integral_prod (fun p : ℝ × ℝ => g (p.1 + p.2 * I)) gi', ← mp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    exact congrArg g (Complex.ext (by simp) (by simp))
  have hline : ∀ x : ℝ, Integrable fun y : ℝ => g (x + y * I) := fun x => by
    refine (gc.comp (by fun_prop : Continuous fun y : ℝ => (x + y * I : ℂ))).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := -r) (b := r)) fun y hy => g0 _ fun h => hy ?_)
    have h2 : |y| ≤ r := by simpa using (abs_im_le_norm (x + y * I : ℂ)).trans (by simpa using h)
    exact abs_le.1 h2
  have hw : b.re - a.re ≤ ∫ z, g z := by
    rw [hF]
    calc b.re - a.re = ∫ _ in Icc a.re b.re, (1 : ℝ) := by simp [hab]
      _ ≤ ∫ x in Icc a.re b.re, ∫ y : ℝ, g (x + y * I) := by
          refine setIntegral_mono_on (by simp) gi'.integral_prod_left.integrableOn measurableSet_Icc fun x hx => ?_
          obtain ⟨z, hz, rfl⟩ := (hE.image _ continuous_re.continuousOn).Icc_subset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb) hx
          exact one_le_integral_line hu h0 (h1 z hz) (hline z.re)
      _ ≤ ∫ x : ℝ, ∫ y : ℝ, g (x + y * I) :=
          setIntegral_le_integral gi'.integral_prod_left (Eventually.of_forall fun x => integral_nonneg fun y => norm_nonneg _)
  -- Cauchy-Schwarz on the disc
  have hA : volume.real (closedBall (0 : ℂ) r) = π * r ^ 2 := by
    rw [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]
    simp [mul_comm]
  have hS : ∀ t : ℝ, 2 * t * ∫ z, g z ≤ t ^ 2 * (π * r ^ 2) + ∫ z, g z ^ 2 := fun t => by
    have i1 : Integrable ((closedBall (0 : ℂ) r).indicator fun _ => t ^ 2) :=
      (integrable_indicator_iff isClosed_closedBall.measurableSet).2 (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
    have e1 : ∫ z, (closedBall (0 : ℂ) r).indicator (fun _ => t ^ 2) z = t ^ 2 * (π * r ^ 2) := by
      rw [integral_indicator isClosed_closedBall.measurableSet, setIntegral_const, hA, smul_eq_mul, mul_comm]
    rw [← e1, ← integral_add i1 gi2, ← integral_const_mul]
    refine integral_mono (gi.const_mul _) (i1.add gi2) fun z => ?_
    by_cases hz : z ∈ closedBall (0 : ℂ) r
    · simp only [indicator_of_mem hz]; nlinarith [sq_nonneg (t - g z)]
    · simp [indicator_of_notMem hz, g0 z hz]
  have hfin : (∫ z, g z) ^ 2 ≤ π * r ^ 2 * ∫ z, g z ^ 2 := by
    have hP : 0 < π * r ^ 2 := by positivity
    have h2 := hS ((∫ z, g z) / (π * r ^ 2))
    have e2 : ((∫ z, g z) / (π * r ^ 2)) ^ 2 * (π * r ^ 2) = (∫ z, g z) ^ 2 / (π * r ^ 2) := by field_simp
    have e3 : 2 * ((∫ z, g z) / (π * r ^ 2)) * ∫ z, g z = 2 * ((∫ z, g z) ^ 2 / (π * r ^ 2)) := by ring
    rw [e2, e3] at h2
    have h3 : (∫ z, g z) ^ 2 / (π * r ^ 2) ≤ ∫ z, g z ^ 2 := by linarith
    rwa [div_le_iff₀ hP, mul_comm] at h3
  exact (pow_le_pow_left₀ (by linarith) hw 2).trans hfin

/-- **A connected set with functions of arbitrarily small energy is a point.** -/
theorem subsingleton_of_small_energy (hr : 0 < r) (hE : IsPreconnected E)
    (h : ∀ ε > 0, ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ z, r < ‖z‖ → u z = 0) ∧ (∀ z ∈ E, u z = 1) ∧ ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ ε) :
    E.Subsingleton := by
  -- all points of a connected set with such functions have one real part
  have key : ∀ F : Set ℂ, IsPreconnected F →
      (∀ ε > 0, ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ z, r < ‖z‖ → u z = 0) ∧ (∀ z ∈ F, u z = 1) ∧ ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ ε) →
      ∀ a ∈ F, ∀ b ∈ F, ¬ a.re < b.re := fun F hF hF' a ha b hb hab => by
    have hd : 0 < (b.re - a.re) ^ 2 := pow_pos (by linarith) 2
    have hP : 0 < π * r ^ 2 + 1 := by positivity
    obtain ⟨u, h1, h2, h3, h4⟩ := hF' ((b.re - a.re) ^ 2 / (2 * (π * r ^ 2 + 1))) (by positivity)
    have h5 := sq_re_sub_le_energy h1 hr h2 hF h3 ha hb hab.le
    have h6 : π * r ^ 2 * ∫ z, ‖fderiv ℝ u z‖ ^ 2 ≤ (π * r ^ 2 + 1) * ((b.re - a.re) ^ 2 / (2 * (π * r ^ 2 + 1))) :=
      mul_le_mul (by linarith) h4 (integral_nonneg fun _ => sq_nonneg _) hP.le
    have e : (π * r ^ 2 + 1) * ((b.re - a.re) ^ 2 / (2 * (π * r ^ 2 + 1))) = (b.re - a.re) ^ 2 / 2 := by field_simp
    linarith
  -- the turned set
  have hturn := key ((fun z => I * z) '' E) (hE.image _ (by fun_prop)) fun ε hε => by
    obtain ⟨u, h1, h2, h3, h4⟩ := h ε hε
    let L : ℂ ≃ₗᵢ[ℝ] ℂ := rotation ⟨-I, mem_sphere_zero_iff_norm.2 (by simp)⟩
    have hL : ∀ z, L z = -I * z := fun z => rfl
    refine ⟨fun z => u (L z), h1.comp L.contDiff, fun z hz => h2 _ (by rwa [L.norm_map]), ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      have : L (I * z) = z := by rw [hL, ← mul_assoc]; simp
      simp only [this, h3 z hz]
    · have e : ∀ z, ‖fderiv ℝ (fun z => u (L z)) z‖ = ‖fderiv ℝ u (L z)‖ := fun z => by
        have := L.toContinuousLinearEquiv.comp_right_fderiv (f := u) (x := z)
        have h5 : fderiv ℝ (fun z => u (L z)) z = (fderiv ℝ u (L z)).comp (L.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ) := this
        rw [h5]
        exact ContinuousLinearMap.opNorm_comp_linearIsometryEquiv _ L
      simp only [e]
      rw [L.measurePreserving.integral_comp L.toHomeomorph.measurableEmbedding (fun z => ‖fderiv ℝ u z‖ ^ 2)]
      exact h4
  intro a ha b hb
  refine Complex.ext (le_antisymm (not_lt.1 (key E hE h b hb a ha)) (not_lt.1 (key E hE h a ha b hb))) ?_
  have h1 := hturn _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  have h2 := hturn _ ⟨b, hb, rfl⟩ _ ⟨a, ha, rfl⟩
  simp at h1 h2
  exact le_antisymm h1 h2

end

end MLC.Quadratic
