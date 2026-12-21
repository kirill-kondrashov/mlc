import Mlc.Foundations.FDynRayExtension
import Mlc.Foundations.FDynCurveSep

/-!
# An exterior coordinate of `f_c` for every `c`, normalized at the critical level

For `c ∉ M` the inverse Böttcher coordinate `ψ_c = psiU c` is only defined on `{|w| > e^{G_c(0)}}`. Scaling
by `e = e^{G_c(0)}` gives an exterior coordinate in the sense of `IsExtCoord`:
`ψᴺ(w) = ψ_c(e w)/e`, with potential `Gᴺ(z) = G_c(e z) − G_c(0)` (`isExtCoord_psiN`). Its rays are the rays of
`f_c` above the critical level, scaled by `1/e` (`extRay_psiN`).

* `differentiableOn_psiU`, `green_psiU`, `psiU_asymp`: the properties of `ψ_c` used in
  `isInvBottcher_psiU`, for every `c`;
* `isExtCoord_psiN`, `extRay_psiN`.

No improvement on the literature.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

theorem differentiableOn_psiU (c : ℂ) : DifferentiableOn ℂ (psiU c) (Omc c) := by
  have hgood := goodLog_choice c
  have hd : DifferentiableOn ℂ (bottcherU c (LogChoice c)) (Uc c) :=
    bottcherU_differentiableOn hgood.1.eq_log hgood.1.diff
  have h := MLC.Foundations.Riem.differentiableOn_invFunOn (isOpen_Uc c) hd hgood.2.1
  have himg : bottcherU c (LogChoice c) '' Uc c = Omc c :=
    Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact bottcherU_mem_Omc hgood.1 hz) hgood.2.2
  rw [himg] at h
  exact h

theorem green_psiU {w : ℂ} (hw : w ∈ Omc c) : green_function c (psiU c w) = Real.log ‖w‖ := by
  have hgood := goodLog_choice c
  obtain ⟨hz, hΦ⟩ := psiU_mem hw
  have h1 := log_norm_bottcherU hgood.1 hz
  rw [hΦ] at h1
  exact h1.symm

theorem psiU_asymp (c : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → ‖psiU c w / w - 1‖ < ε := by
  have hgood := goodLog_choice c
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (farRadius c)).bddAbove_image
    (continuous_green_function c).continuousOn
  refine ⟨max (max (Real.exp B + 1) (3 * ‖c‖ / ε + 1)) (Real.exp (green_function c 0) + 1),
    fun w hw => ?_⟩
  have hw1 : Real.exp B + 1 < ‖w‖ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hw
  have hw2 : 3 * ‖c‖ / ε + 1 < ‖w‖ :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hw
  have hw3 : Real.exp (green_function c 0) + 1 < ‖w‖ := lt_of_le_of_lt (le_max_right _ _) hw
  have hwpos : 1 < ‖w‖ := by linarith [Real.exp_pos B]
  have hwO : w ∈ Omc c := by show Real.exp (green_function c 0) < ‖w‖; linarith
  obtain ⟨hz, hΦ⟩ := psiU_mem hwO
  have hG : green_function c (psiU c w) = Real.log ‖w‖ := green_psiU hwO
  have hfar : farRadius c < ‖psiU c w‖ := by
    by_contra hle
    have hmem : psiU c w ∈ closedBall (0 : ℂ) (farRadius c) := by
      rw [mem_closedBall, dist_zero_right]; exact not_lt.1 hle
    have h1 : green_function c (psiU c w) ≤ B := hB ⟨_, hmem, rfl⟩
    have h2 : B < Real.log ‖w‖ := (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith)
    linarith
  have hz1 : 1 ≤ ‖psiU c w‖ := by
    have := le_max_left (48 * (1 + ‖c‖)) (Real.exp (green_function c 0) + 1)
    have h3 : 48 * (1 + ‖c‖) ≤ farRadius c := le_max_left _ _
    nlinarith [norm_nonneg c]
  have hbw : bottcherU c (LogChoice c) (psiU c w) = bottcher c (psiU c w) :=
    bottcherU_eq_bottcher hgood.1.eq_log hfar
  have hd := norm_bottcher_sub_le (c := c) (far_subset_dom hfar)
  rw [← hbw, hΦ] at hd
  have hw0 : 0 < ‖w‖ := by linarith
  have hwne : w ≠ 0 := norm_pos_iff.1 hw0
  have heq : psiU c w / w - 1 = (psiU c w - w) / w := by field_simp
  rw [heq, norm_div, div_lt_iff₀ hw0]
  have h4 : ‖psiU c w - w‖ = ‖w - psiU c w‖ := norm_sub_rev _ _
  have h5 : 3 * ‖c‖ / ‖psiU c w‖ ≤ 3 * ‖c‖ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg c]
  have h6 : 3 * ‖c‖ < ε * ‖w‖ := by
    have := (div_lt_iff₀ hε).1 (by linarith : 3 * ‖c‖ / ε < ‖w‖)
    linarith
  linarith

/-- The scale `e^{G_c(0)}` of the critical level. -/
def eG (c : ℂ) : ℝ := Real.exp (green_function c 0)

lemma eG_pos (c : ℂ) : 0 < eG c := Real.exp_pos _

lemma eG_ne (c : ℂ) : (eG c : ℂ) ≠ 0 := by exact_mod_cast (eG_pos c).ne'

/-- The normalized inverse Böttcher coordinate `ψᴺ(w) = ψ_c(e w)/e`. -/
def psiN (c : ℂ) (w : ℂ) : ℂ := psiU c ((eG c : ℂ) * w) / (eG c : ℂ)

/-- The normalized potential `Gᴺ(z) = G_c(e z) − G_c(0)`. -/
def greenN (c : ℂ) (z : ℂ) : ℝ := green_function c ((eG c : ℂ) * z) - green_function c 0

lemma greenN_div (c z : ℂ) : greenN c (z / (eG c : ℂ)) = green_function c z - green_function c 0 := by
  unfold greenN
  rw [mul_div_cancel₀ _ (eG_ne c)]

lemma mem_Omc_mul {w : ℂ} (hw : 1 < ‖w‖) : (eG c : ℂ) * w ∈ Omc c := by
  show Real.exp (green_function c 0) < ‖(eG c : ℂ) * w‖
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (eG_pos c)]
  unfold eG
  have := Real.exp_pos (green_function c 0)
  nlinarith

/-- **The normalized coordinate is an exterior coordinate**, for every `c`. -/
theorem isExtCoord_psiN (c : ℂ) : IsExtCoord (greenN c) (psiN c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_green_function c).comp (continuous_const.mul continuous_id)).sub
      continuous_const
  · have h1 : DifferentiableOn ℂ (fun w : ℂ => psiU c ((eG c : ℂ) * w)) {w : ℂ | 1 < ‖w‖} :=
      (differentiableOn_psiU c).comp (differentiable_id.const_mul _).differentiableOn
        (fun w hw => mem_Omc_mul hw)
    exact h1.div_const _
  · intro w hw
    unfold greenN psiN
    rw [mul_div_cancel₀ _ (eG_ne c), green_psiU (mem_Omc_mul hw), norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (eG_pos c), Real.log_mul (eG_pos c).ne'
      (by linarith [norm_nonneg w] : ‖w‖ ≠ 0)]
    unfold eG
    rw [Real.log_exp]; ring
  · intro w hw w' hw' h
    unfold psiN at h
    have h1 : psiU c ((eG c : ℂ) * w) = psiU c ((eG c : ℂ) * w') := by
      have := congrArg (fun x => x * (eG c : ℂ)) h
      simpa [div_mul_cancel₀ _ (eG_ne c)] using this
    have h2 := psiU_injOn (mem_Omc_mul hw) (mem_Omc_mul hw') h1
    exact mul_left_cancel₀ (eG_ne c) h2
  · intro ε hε
    obtain ⟨R', hR'⟩ := psiU_asymp c hε
    refine ⟨R' / eG c, fun w hw => ?_⟩
    have hw' : R' < ‖(eG c : ℂ) * w‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (eG_pos c)]
      rw [div_lt_iff₀ (eG_pos c)] at hw
      linarith
    have := hR' _ hw'
    have e : psiN c w / w = psiU c ((eG c : ℂ) * w) / ((eG c : ℂ) * w) := by
      unfold psiN; rw [div_div]
    rwa [e]

/-- The rays of the normalized coordinate are the rays of `f_c`, scaled. -/
lemma extRay_psiN (c : ℂ) (θ s : ℝ) :
    extRay (psiN c) θ s = dynRay c θ (eG c * Real.exp s) / (eG c : ℂ) := by
  unfold extRay psiN dynRay paraRayPt
  congr 2
  push_cast
  rw [Complex.exp_add, ← Complex.ofReal_exp]
  ring

end

end MLC.Quadratic
