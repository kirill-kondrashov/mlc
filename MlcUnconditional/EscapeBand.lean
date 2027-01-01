import Mlc.Foundations.FCaraMandelbrot
import TauCeti.Analysis.Complex.HolomorphicFunctions.Lp.Estimates
import TauCeti.Analysis.Complex.Conformal.Area

/-!
# The external logarithmic coordinate and its area on one band

The angles in this file are in radians. All estimates are in the open
exterior and do not assume any boundary extension of the parameter map.
-/

open Set Metric MeasureTheory Complex
open scoped Real

namespace MLC.Necklace

open MLC.Quadratic

noncomputable section

def extZ (w : ℂ) := psiM (Complex.exp w)

def extBand (h : ℝ) : Set ℂ := {x | h / 4 < greenM x ∧ greenM x < 2 * h}

def bandArea (h : ℝ) := volume.real (extBand h)

def bandConstant (L : ℝ) := 4 * (1 + 2 * L) / Real.sqrt π

lemma greenM_extZ {w : ℂ} (hw : 0 < w.re) : greenM (extZ w) = w.re := by
  obtain ⟨hm,he⟩ := psiM_mem (w := Complex.exp w) (by rwa [Complex.norm_exp, Real.one_lt_exp_iff])
  apply Real.exp_injective
  rw [extZ, ← norm_phiMExt hm, he, Complex.norm_exp]

lemma diff_extZ {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ extZ w := by
  have he : 1 < ‖Complex.exp w‖ := by rwa [Complex.norm_exp, Real.one_lt_exp_iff]
  exact (differentiableOn_psiM.differentiableAt
    ((isOpen_lt continuous_const continuous_norm).mem_nhds he)).comp w (Complex.differentiable_exp w)

lemma inj_extZ_ball {w : ℂ} {r : ℝ} (hr : r ≤ π) (hw : r ≤ w.re) :
    InjOn extZ (ball w r) := by
  have aux : ∀ z ∈ ball w r, 1 < ‖Complex.exp z‖ ∧
      -π < (z - w).im ∧ (z - w).im ≤ π := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    have h1 := abs_lt.mp ((abs_re_le_norm (z-w)).trans_lt hz)
    have h2 := abs_lt.mp ((abs_im_le_norm (z-w)).trans_lt hz)
    rw [sub_re] at h1
    rw [norm_exp, Real.one_lt_exp_iff]
    exact ⟨by linarith, by linarith, by linarith⟩
  intro z hz u hu e
  have h := psiM_injOn (aux z hz).1 (aux u hu).1 e
  apply sub_left_injective (b := w)
  exact exp_inj_of_neg_pi_lt_of_le_pi (aux z hz).2.1 (aux z hz).2.2
    (aux u hu).2.1 (aux u hu).2.2 (by rw [Complex.exp_sub, Complex.exp_sub, h])

theorem deriv_extZ_band {h : ℝ} (hp : 0 < h) (hh : h ≤ 1) {w : ℂ}
    (hlo : h/2 ≤ w.re) (hhi : w.re ≤ h) :
    ‖deriv extZ w‖ ≤ 4 * Real.sqrt (bandArea h) / (Real.sqrt π * h) := by
  let U : TopologicalSpace.Opens ℂ := ⟨{z | 0 < z.re}, isOpen_lt continuous_const continuous_re⟩
  have hf : DifferentiableOn ℂ extZ U := fun _ hz => (diff_extZ hz).differentiableWithinAt
  have hz : ∀ z ∈ closedBall w (h/4), h / 4 ≤ z.re ∧ z.re < 2*h := by
    intro z hzw
    rw [mem_closedBall, dist_eq_norm] at hzw
    have hb := abs_le.mp ((abs_re_le_norm (z-w)).trans hzw)
    rw [sub_re] at hb
    constructor <;> linarith
  have hs : closedBall w (h/4) ⊆ U := fun z hzw => show 0 < z.re from
    lt_of_lt_of_le (by positivity) (hz z hzw).1
  have him : extZ '' (ball w (h/4)) ⊆ extBand h := by
    rintro _ ⟨z,hzw,rfl⟩
    have hz' := hz z (ball_subset_closedBall hzw)
    rw [mem_ball,dist_eq_norm] at hzw
    have hl := abs_lt.mp ((abs_re_le_norm (z-w)).trans_lt hzw)
    rw [sub_re] at hl
    unfold extBand
    simp only [mem_ofPred_eq, greenM_extZ (w := z) (by linarith)]
    exact ⟨by linarith,hz'.2⟩
  have ha := TauCeti.HolomorphicFunctions.norm_le_ball_integral
    (U := U) ((hf.deriv U.isOpen).pow 2) (by positivity : 0 < h/4) hs
  simp only [Pi.pow_apply, norm_pow] at ha
  have hi := TauCeti.integral_norm_deriv_sq_eq_toReal_volume_image
    (f := extZ) (fun z hz => diff_extZ (hs (ball_subset_closedBall hz)))
    measurableSet_ball.nullMeasurableSet
    (inj_extZ_ball (w := w) (r := h/4) (by linarith [Real.pi_gt_three]) (by linarith))
  rw [hi] at ha
  have hm : volume.real (extZ '' ball w (h/4)) ≤ bandArea h :=
    measureReal_mono him (measure_ne_top_of_subset (fun z h => h.2.le)
      (isCompact_sublevel_greenM (2*h)).measure_lt_top.ne)
  have he : volume.real (ball (0 : ℂ) (h/4)) = (h/4)^2 * π := by
    rw [measureReal_def, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ h/4)]
    rfl
  rw [he, inv_mul_eq_div] at ha
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt (show 0 ≤ bandArea h from measureReal_nonneg)]
  refine (ha.trans (div_le_div_of_nonneg_right hm (by positivity))).trans_eq ?_
  field_simp

def bandBox (h L y : ℝ) : Set ℂ :=
  {z | h/2 ≤ z.re ∧ z.re ≤ h ∧ y - L*h ≤ z.im ∧ z.im ≤ y+L*h}

lemma convex_bandBox (h L y : ℝ) : Convex ℝ (bandBox h L y) := by
  intro u hu v hv a b ha hb hab
  obtain ⟨hu₁,hu₂,hu₃,hu₄⟩ := hu
  obtain ⟨hv₁,hv₂,hv₃,hv₄⟩ := hv
  simp only [bandBox, mem_ofPred_eq, add_re, smul_re, add_im, smul_im, smul_eq_mul]
  have e (x : ℝ) : a*x+b*x=x := by rw [← add_mul, hab, one_mul]
  exact ⟨(e _).ge.trans (add_le_add (mul_le_mul_of_nonneg_left hu₁ ha)
    (mul_le_mul_of_nonneg_left hv₁ hb)),
    (add_le_add (mul_le_mul_of_nonneg_left hu₂ ha)
      (mul_le_mul_of_nonneg_left hv₂ hb)).trans (e _).le,
    (e _).ge.trans (add_le_add (mul_le_mul_of_nonneg_left hu₃ ha)
      (mul_le_mul_of_nonneg_left hv₃ hb)),
    (add_le_add (mul_le_mul_of_nonneg_left hu₄ ha)
      (mul_le_mul_of_nonneg_left hv₄ hb)).trans (e _).le⟩

lemma dist_extZ_band {h : ℝ} (hp : 0 < h) (hh : h ≤ 1) {u v : ℂ}
    (hu : h/2 ≤ u.re ∧ u.re ≤ h) (hv : h/2 ≤ v.re ∧ v.re ≤ h) :
    dist (extZ u) (extZ v) ≤ 4 * Real.sqrt (bandArea h) / (Real.sqrt π * h) *
      (|u.re - v.re| + |u.im - v.im|) := by
  let L := |u.im - v.im| / h
  have he : L*h = |u.im - v.im| := div_mul_cancel₀ _ hp.ne'
  have hu' : u ∈ bandBox h L v.im := by
    refine ⟨hu.1,hu.2,?_,?_⟩ <;> rw [he] <;> linarith [abs_le.mp (le_refl |u.im - v.im|)]
  have hv' : v ∈ bandBox h L v.im := by
    refine ⟨hv.1,hv.2,?_,?_⟩ <;> rw [he] <;> linarith [abs_nonneg (u.im - v.im)]
  rw [dist_eq_norm]
  refine (Convex.norm_image_sub_le_of_norm_deriv_le (s := bandBox h L v.im)
    (fun z hz => diff_extZ (lt_of_lt_of_le (by positivity : 0 < h/2) hz.1))
    (fun z hz => deriv_extZ_band hp hh hz.1 hz.2.1)
    (convex_bandBox h L v.im) hv' hu').trans ?_
  exact mul_le_mul_of_nonneg_left (norm_le_abs_re_add_abs_im (u-v)) (by positivity)

theorem diam_extZ_band {h L : ℝ} (hp : 0 < h) (hh : h ≤ 1) (hL : 0 ≤ L) (y : ℝ) :
    Metric.diam (extZ '' bandBox h L y) ≤ bandConstant L * Real.sqrt (bandArea h) := by
  unfold bandConstant
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨u,⟨a,b,c,d⟩,rfl⟩ _ ⟨v,⟨e,f,g,i⟩,rfl⟩
  apply (dist_extZ_band hp hh (u := u) (v := v) ⟨a,b⟩ ⟨e,f⟩).trans
  have hre : |u.re - v.re| ≤ h := abs_le.mpr ⟨by linarith, by linarith⟩
  have him : |u.im - v.im| ≤ 2*L*h := abs_le.mpr ⟨by linarith, by linarith⟩
  refine (mul_le_mul_of_nonneg_left (add_le_add hre him) (by positivity :
    0 ≤ 4 * Real.sqrt (bandArea h) / (Real.sqrt π * h))).trans_eq ?_
  field_simp

end
end MLC.Necklace
