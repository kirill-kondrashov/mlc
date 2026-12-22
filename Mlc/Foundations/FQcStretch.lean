import Mlc.Foundations.FQcGrotzsch
import Mlc.Foundations.FQcSmooth
/-!
# The affine stretch: Grötzsch's bound is attained

The real-linear stretch `S_{s,t}(x + i y) = s x + i t y` (`s, t > 0`) has `‖DS‖ = max s t` and
`det DS = s t`, hence dilatation `max (s/t) (t/s)` (`qcEmbedding_stretch`), and it is
`max (s/t) (t/s)`-quasiconformal on the plane (`isQCOn_stretch`, through
`IsQCOn.of_qcEmbedding`). It carries the rectangle `[0, a] × [0, b]` onto `[0, a'] × [0, b']`
side to side for `s = a'/a`, `t = b'/b`, with constant `max (m'/m) (m/m')`
(`m = b/a`, `m' = b'/a'`). Together with `grotzsch_rect_max` this solves **Grötzsch's extremal
problem** (`grotzsch_extremal`): the least constant of a quasiconformal map between the two
rectangles that respects the sides is `max (m'/m) (m/m')`, attained by the stretch (Ahlfors,
*Lectures on quasiconformal mappings*, ch. I, §A).
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research Complex

noncomputable section

/-- The stretch `x + i y ↦ s x + i t y` as a real-linear map. -/
def stretchCLM (s t : ℝ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight (s : ℂ) + imCLM.smulRight ((t : ℂ) * I)

@[simp] lemma stretchCLM_re (s t : ℝ) (z : ℂ) : (stretchCLM s t z).re = s * z.re := by
  simp [stretchCLM, mul_comm]

@[simp] lemma stretchCLM_im (s t : ℝ) (z : ℂ) : (stretchCLM s t z).im = t * z.im := by
  simp [stretchCLM, mul_comm]

lemma stretchCLM_comp {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (z : ℂ) :
    stretchCLM s⁻¹ t⁻¹ (stretchCLM s t z) = z := by
  apply Complex.ext <;> simp [hs, ht]

lemma det_stretchCLM (s t : ℝ) : (stretchCLM s t).det = s * t := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, coe_basisOneI_repr, coe_basisOneI]

lemma norm_stretchCLM_le {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : ‖stretchCLM s t‖ ≤ max s t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (hs.le.trans (le_max_left _ _)) fun z => ?_
  have hM : 0 ≤ max s t := hs.le.trans (le_max_left _ _)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))
    two_ne_zero).1 ?_
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    stretchCLM_re, stretchCLM_im]
  have h1 : s ^ 2 ≤ max s t ^ 2 := pow_le_pow_left₀ hs.le (le_max_left _ _) 2
  have h2 : t ^ 2 ≤ max s t ^ 2 := pow_le_pow_left₀ ht.le (le_max_right _ _) 2
  nlinarith [mul_self_nonneg z.re, mul_self_nonneg z.im]

lemma max_sq_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    max s t ^ 2 = max (s / t) (t / s) * (s * t) := by
  rcases le_total s t with h | h
  · rw [max_eq_right h, max_eq_right ((div_le_div_iff₀ ht hs).2 (by nlinarith))]
    field_simp
  · rw [max_eq_left h, max_eq_left ((div_le_div_iff₀ hs ht).2 (by nlinarith))]
    field_simp

/-- **The stretch has dilatation `max (s/t) (t/s)`.** -/
theorem qcEmbedding_stretch {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    QcEmbedding univ (stretchCLM s t) (max (s / t) (t / s)) where
  isOpen := isOpen_univ
  contDiffOn := (stretchCLM s t).contDiff.contDiffOn
  injOn := fun z _ w _ h => by
    rw [← stretchCLM_comp hs.ne' ht.ne' z, ← stretchCLM_comp hs.ne' ht.ne' w, h]
  det_ne z _ := by
    rw [ContinuousLinearMap.fderiv, det_stretchCLM]; positivity
  dilatation z _ := by
    rw [ContinuousLinearMap.fderiv, det_stretchCLM, abs_of_pos (mul_pos hs ht), ← max_sq_eq hs ht]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_stretchCLM_le hs ht) 2

/-- The constant `max (s/t) (t/s)` as a non-negative real. -/
def stretchConst (s t : ℝ) : ℝ≥0 := Real.toNNReal (max (s / t) (t / s))

lemma coe_stretchConst {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    (stretchConst s t : ℝ) = max (s / t) (t / s) :=
  Real.coe_toNNReal _ ((div_pos hs ht).le.trans (le_max_left _ _))

/-- **The stretch is `max (s/t) (t/s)`-quasiconformal on the plane.** -/
theorem isQCOn_stretch {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    IsQCOn univ univ (stretchCLM s t) (stretchCLM s⁻¹ t⁻¹) (stretchConst s t) := by
  have hK : 0 < stretchConst s t :=
    Real.toNNReal_pos.2 ((div_pos hs ht).trans_le (le_max_left _ _))
  refine IsQCOn.of_qcEmbedding hK (by rw [coe_stretchConst hs ht]; exact qcEmbedding_stretch hs ht) ?_ (mapsTo_univ _ _)
    (mapsTo_univ _ _) (fun z _ => stretchCLM_comp hs.ne' ht.ne' z) (fun w _ => ?_)
  · have h := qcEmbedding_stretch (inv_pos.2 hs) (inv_pos.2 ht)
    have he : max (s⁻¹ / t⁻¹) (t⁻¹ / s⁻¹) = max (s / t) (t / s) := by
      rw [max_comm]; congr 1 <;> field_simp
    rw [he] at h
    rw [coe_stretchConst hs ht]
    exact h
  · have := stretchCLM_comp (inv_ne_zero hs.ne') (inv_ne_zero ht.ne') w
    rwa [inv_inv, inv_inv] at this

lemma stretch_image_eq {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (P : ℂ → Prop) :
    stretchCLM s t '' {z | P z} = {w | P (stretchCLM s⁻¹ t⁻¹ w)} := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa [mem_ofPred_eq, stretchCLM_comp hs.ne' ht.ne'] using hz
  · intro hw
    refine ⟨stretchCLM s⁻¹ t⁻¹ w, hw, ?_⟩
    have := stretchCLM_comp (inv_ne_zero hs.ne') (inv_ne_zero ht.ne') w
    rwa [inv_inv, inv_inv] at this

lemma inv_mul_mem_Icc {s a x : ℝ} (hs : 0 < s) (_ha : 0 < a) :
    s⁻¹ * x ∈ Icc 0 a ↔ x ∈ Icc 0 (s * a) := by
  simp only [mem_Icc]
  constructor
  · rintro ⟨h0, h1⟩
    constructor
    · have := mul_nonneg hs.le h0
      rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
    · have := mul_le_mul_of_nonneg_left h1 hs.le
      rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at this
  · rintro ⟨h0, h1⟩
    exact ⟨mul_nonneg (inv_nonneg.2 hs.le) h0, by
      rw [inv_mul_le_iff₀ hs]; exact h1⟩

lemma stretch_image_closedRect {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t) :
    stretchCLM s t '' closedRect 0 a 0 b = closedRect 0 (s * a) 0 (t * b) := by
  have := stretch_image_eq hs ht (fun z => z.re ∈ Icc 0 a ∧ z.im ∈ Icc 0 b)
  rw [closedRect, this, closedRect]
  ext w
  simp only [mem_ofPred_eq, stretchCLM_re, stretchCLM_im, inv_mul_mem_Icc hs ha,
    inv_mul_mem_Icc ht hb]

lemma stretch_image_leftSide {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s) (ht : 0 < t) :
    stretchCLM s t '' leftSide 0 a 0 b = leftSide 0 (s * a) 0 (t * b) := by
  have := stretch_image_eq hs ht (fun z => z ∈ closedRect 0 a 0 b ∧ z.re = 0)
  rw [leftSide, this, leftSide]
  ext w
  simp only [closedRect, mem_ofPred_eq, stretchCLM_re, stretchCLM_im, inv_mul_mem_Icc hs ha,
    inv_mul_mem_Icc ht hb, mul_eq_zero, inv_eq_zero, hs.ne', false_or]

lemma stretch_image_rightSide {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 < s)
    (ht : 0 < t) :
    stretchCLM s t '' rightSide 0 a 0 b = rightSide 0 (s * a) 0 (t * b) := by
  have := stretch_image_eq hs ht (fun z => z ∈ closedRect 0 a 0 b ∧ z.re = a)
  rw [rightSide, this, rightSide]
  ext w
  simp only [closedRect, mem_ofPred_eq, stretchCLM_re, stretchCLM_im, inv_mul_mem_Icc hs ha,
    inv_mul_mem_Icc ht hb]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← h2, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [h2, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]

/-- **Grötzsch's extremal problem for rectangles.** Let `m = b/a` and `m' = b'/a'` be the moduli
of the rectangles `R = [0, a] × [0, b]` and `R' = [0, a'] × [0, b']`. (i) Every
`K`-quasiconformal map of an open set containing `R` that takes `R` onto `R'` and the vertical sides
to the vertical sides has `max (m'/m) (m/m') ≤ K`. (ii) The stretch `x + i y ↦ (a'/a) x + i (b'/b) y`
is such a map, with constant exactly `max (m'/m) (m/m')`. -/
theorem grotzsch_extremal {a b a' b' : ℝ} (ha : 0 < a) (hb : 0 < b) (ha' : 0 < a')
    (hb' : 0 < b') :
    (∀ (U V : Set ℂ) (f g : ℂ → ℂ) (K : ℝ≥0), IsQCOn U V f g K → closedRect 0 a 0 b ⊆ U →
      f '' closedRect 0 a 0 b = closedRect 0 a' 0 b' →
      f '' leftSide 0 a 0 b = leftSide 0 a' 0 b' →
      f '' rightSide 0 a 0 b = rightSide 0 a' 0 b' →
      max ((b' / a') / (b / a)) ((b / a) / (b' / a')) ≤ K) ∧
    (IsQCOn univ univ (stretchCLM (a' / a) (b' / b)) (stretchCLM (a' / a)⁻¹ (b' / b)⁻¹)
        (stretchConst (a' / a) (b' / b)) ∧
      stretchCLM (a' / a) (b' / b) '' closedRect 0 a 0 b = closedRect 0 a' 0 b' ∧
      stretchCLM (a' / a) (b' / b) '' leftSide 0 a 0 b = leftSide 0 a' 0 b' ∧
      stretchCLM (a' / a) (b' / b) '' rightSide 0 a 0 b = rightSide 0 a' 0 b' ∧
      (stretchConst (a' / a) (b' / b) : ℝ) = max ((b' / a') / (b / a)) ((b / a) / (b' / a'))) := by
  have hs : 0 < a' / a := div_pos ha' ha
  have ht : 0 < b' / b := div_pos hb' hb
  have hsa : a' / a * a = a' := by field_simp
  have htb : b' / b * b = b' := by field_simp
  refine ⟨fun U V f g K h hR hfR hfl hfr => ?_, isQCOn_stretch hs ht, ?_, ?_, ?_, ?_⟩
  · have := grotzsch_rect_max h ha hb ha' hb' hR hfR hfl hfr
    simpa using this
  · rw [stretch_image_closedRect ha hb hs ht, hsa, htb]
  · rw [stretch_image_leftSide ha hb hs ht, hsa, htb]
  · rw [stretch_image_rightSide ha hb hs ht, hsa, htb]
  · rw [coe_stretchConst hs ht, max_comm]
    congr 1 <;> field_simp

end

end MLC.Foundations.Qc
