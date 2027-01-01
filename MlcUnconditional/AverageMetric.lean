import MlcUnconditional.CurveLength

/-!
# A continuous metric from an admissible one

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

`ρ` is a Borel metric of finite area, `Y` an open set, `rad Y z` a quarter of the distance of `z` to the complement of `Y`. `avg ρ Y z` is the mean value of `ρ` in the disc of this radius around `z`.

* `avg_sq_le`: it is bounded near every point of `Y`; **`area_avg_le`**: its area is at most three times that of `ρ`.
* **`exists_shifted_curve`**: a curve in `Y` with its ends outside has a curve beside it, with the same ends, that is for `ρ` not longer than `5 / 4` times the curve for the averaged metric.
-/

open Set Filter Topology Metric Complex MeasureTheory intervalIntegral
open scoped ENNReal

namespace MLC.Waves

noncomputable section

variable {Y : Set ℂ} {ρ : ℂ → ℝ≥0∞} {T : ℝ} {γ : ℝ → ℂ} {v : ℝ → ℝ}

/-- A quarter of the distance to the complement. -/
def rad (Y : Set ℂ) (z : ℂ) : ℝ := infDist z Yᶜ / 4

lemma rad_nonneg (z : ℂ) : 0 ≤ rad Y z := div_nonneg infDist_nonneg (by norm_num)

lemma rad_le (z w : ℂ) : rad Y z ≤ rad Y w + dist z w / 4 := by
  have := infDist_le_infDist_add_dist (s := Yᶜ) (x := z) (y := w)
  unfold rad; linarith

lemma continuous_rad : Continuous (rad Y) := (continuous_infDist_pt _).div_const _

lemma rad_pos (hY : IsOpen Y) (hYn : Yᶜ.Nonempty) {z : ℂ} (hz : z ∈ Y) : 0 < rad Y z := by
  have := (hY.isClosed_compl.notMem_iff_infDist_pos hYn).1 (show z ∉ Yᶜ from fun h => h hz)
  unfold rad; linarith

lemma rad_eq_zero {z : ℂ} (hz : z ∉ Y) : rad Y z = 0 := by rw [rad, infDist_zero_of_mem (show z ∈ Yᶜ from hz), zero_div]

/-- The shift of a point stays in the domain. -/
lemma shift_mem (hY : IsOpen Y) (hYn : Yᶜ.Nonempty) {z w : ℂ} (hz : z ∈ Y) (hw : ‖w‖ < 1) : z + rad Y z * w ∈ Y := by
  by_contra h
  have h1 := infDist_le_dist_of_mem (x := z) (show z + rad Y z * w ∈ Yᶜ from h)
  have h2 : dist z (z + rad Y z * w) = rad Y z * ‖w‖ := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (rad_nonneg z)]
  have h3 := rad_pos hY hYn hz
  rw [h2] at h1
  have h4 : infDist z Yᶜ = 4 * rad Y z := by unfold rad; ring
  nlinarith [norm_nonneg w]

/-- The averaged metric, over the unit disc. -/
def avg (ρ : ℂ → ℝ≥0∞) (Y : Set ℂ) (z : ℂ) : ℝ≥0∞ := (∫⁻ w in ball (0 : ℂ) 1, ρ (z + rad Y z * w)) / volume (ball (0 : ℂ) 1)

/-- **A shifted curve.** -/
theorem exists_shifted_curve (hY : IsOpen Y) (hYn : Yᶜ.Nonempty) (hρ : Measurable ρ) (hT : 0 ≤ T) (hγc : ContinuousOn γ (Icc 0 T)) (hv : IntervalIntegrable v volume 0 T) (hγ : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (γ a) (γ b) ≤ ∫ t in a..b, v t) (hm : MapsTo γ (Ioo 0 T) Y) :
    ∃ γ' : ℝ → ℂ, ContinuousOn γ' (Icc 0 T) ∧ (∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (γ' a) (γ' b) ≤ ∫ t in a..b, 5 / 4 * v t) ∧ MapsTo γ' (Ioo 0 T) Y ∧ (γ 0 ∉ Y → γ' 0 = γ 0) ∧ (γ T ∉ Y → γ' T = γ T) ∧
      ∫⁻ t in Ioc 0 T, ρ (γ' t) * ENNReal.ofReal (5 / 4 * v t) ≤ ENNReal.ofReal (5 / 4) * ∫⁻ t in Ioc 0 T, avg ρ Y (γ t) * ENNReal.ofReal (v t) := by
  classical
  -- a continuous extension of the curve, and a measurable speed
  set γ₁ : ℝ → ℂ := IccExtend hT ((Icc 0 T).domRestrict γ) with hγ₁
  have hc : Continuous γ₁ := (continuousOn_iff_continuous_domRestrict.1 hγc).Icc_extend'
  have he : ∀ t ∈ Icc 0 T, γ₁ t = γ t := fun t ht => IccExtend_of_mem hT _ ht
  have hvm : AEMeasurable (fun t => ENNReal.ofReal (v t)) (volume.restrict (Ioc 0 T)) := hv.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hB : volume (ball (0 : ℂ) 1) ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hB' : volume (ball (0 : ℂ) 1) ≠ ⊤ := measure_ball_lt_top.ne
  -- the mean value of the lengths of the shifted curves
  set F : ℂ → ℝ≥0∞ := fun w => ∫⁻ t in Ioc 0 T, ρ (γ₁ t + rad Y (γ₁ t) * w) * ENNReal.ofReal (v t) with hF
  have hmeas : Measurable fun x : ℂ × ℝ => ρ (γ₁ x.2 + rad Y (γ₁ x.2) * x.1) := hρ.comp (by
    have := continuous_rad (Y := Y)
    fun_prop)
  have hmean : ∫⁻ w in ball (0 : ℂ) 1, F w = volume (ball (0 : ℂ) 1) * ∫⁻ t in Ioc 0 T, avg ρ Y (γ t) * ENNReal.ofReal (v t) := by
    rw [hF, lintegral_lintegral_swap ((hmeas.aemeasurable).mul (hvm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)), ← lintegral_const_mul' _ _ hB']
    refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    show ∫⁻ w in ball (0 : ℂ) 1, ρ (γ₁ t + rad Y (γ₁ t) * w) * ENNReal.ofReal (v t) = _
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, avg, he t (Ioc_subset_Icc_self ht), ← mul_assoc, ENNReal.mul_div_cancel hB hB']
  obtain ⟨w, hw, hwF⟩ : ∃ w ∈ ball (0 : ℂ) 1, F w ≤ ∫⁻ t in Ioc 0 T, avg ρ Y (γ t) * ENNReal.ofReal (v t) := by
    have hFm : AEMeasurable F (volume.restrict (ball (0 : ℂ) 1)) := ((hmeas.aemeasurable).mul (hvm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).lintegral_prod_right'
    obtain ⟨w, hw, h1⟩ := exists_le_setLAverage hB hB' hFm
    refine ⟨w, hw, h1.trans (le_of_eq ?_)⟩
    rw [setLAverage_eq, hmean, mul_comm, ENNReal.mul_div_cancel_right hB hB']
  have hw1 : ‖w‖ < 1 := by simpa using hw
  refine ⟨fun t => γ t + rad Y (γ t) * w, hγc.add (((continuous_ofReal.comp continuous_rad).comp_continuousOn hγc).mul continuousOn_const), fun a ha b hb hab => ?_, fun t ht => shift_mem hY hYn (hm ht) hw1, fun h => by simp [rad_eq_zero h], fun h => by simp [rad_eq_zero h], ?_⟩
  · rw [intervalIntegral.integral_const_mul]
    have h1 := hγ a ha b hb hab
    have h2 : dist (γ a + rad Y (γ a) * w) (γ b + rad Y (γ b) * w) ≤ dist (γ a) (γ b) + dist (γ a) (γ b) / 4 := by
      refine (dist_add_add_le _ _ _ _).trans (add_le_add le_rfl ?_)
      rw [dist_eq_norm, ← sub_mul, norm_mul, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have h3 : |rad Y (γ a) - rad Y (γ b)| ≤ dist (γ a) (γ b) / 4 := by
        have h4 := rad_le (Y := Y) (γ a) (γ b)
        have h5 := rad_le (Y := Y) (γ b) (γ a)
        rw [dist_comm] at h5
        rw [abs_le]; constructor <;> linarith
      calc _ ≤ dist (γ a) (γ b) / 4 * 1 := mul_le_mul h3 hw1.le (norm_nonneg _) (by positivity)
        _ = _ := mul_one _
    linarith
  · have h1 : ∀ t, ENNReal.ofReal (5 / 4 * v t) = ENNReal.ofReal (5 / 4) * ENNReal.ofReal (v t) := fun t => ENNReal.ofReal_mul (by norm_num)
    calc _ = ENNReal.ofReal (5 / 4) * F w := by
          rw [hF, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
          show ρ (γ t + rad Y (γ t) * w) * ENNReal.ofReal (5 / 4 * v t) = ENNReal.ofReal (5 / 4) * (ρ (γ₁ t + rad Y (γ₁ t) * w) * ENNReal.ofReal (v t))
          rw [he t (Ioc_subset_Icc_self ht), h1]; ring
      _ ≤ _ := by gcongr

/-! ### The area -/

lemma volume_ball_scale (z : ℂ) {r : ℝ} (hr : 0 ≤ r) : volume (ball z r) = ENNReal.ofReal (r ^ 2) * volume (ball (0 : ℂ) 1) := by
  rw [Complex.volume_ball, Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_pow hr]

/-- The mean value over the disc around the point. -/
lemma avg_eq (hρ : Measurable ρ) {z : ℂ} (hz : 0 < rad Y z) : avg ρ Y z = (∫⁻ y in ball z (rad Y z), ρ y) / volume (ball z (rad Y z)) := by
  set r := rad Y z with hr
  have hr2 : ENNReal.ofReal (r ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hmap : (volume : Measure ℂ).map (fun w : ℂ => z + (r : ℂ) * w) = (ENNReal.ofReal (r ^ 2))⁻¹ • volume := by
    have h1 := Measure.map_addHaar_smul (volume : Measure ℂ) hz.ne'
    rw [Complex.finrank_real_complex, abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)] at h1
    have h2 : (fun w : ℂ => z + (r : ℂ) * w) = (fun w => z + w) ∘ fun w : ℂ => r • w := by ext w; simp
    rw [h2, ← Measure.map_map (measurable_const_add z) (measurable_const_smul r), h1, Measure.map_smul, map_add_left_eq_self]
    exact (measurable_const_add z).aemeasurable
  have h3 : ∫⁻ w in ball (0 : ℂ) 1, ρ (z + r * w) = (ENNReal.ofReal (r ^ 2))⁻¹ * ∫⁻ y in ball z r, ρ y := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball, ← smul_eq_mul, ← lintegral_smul_measure, ← hmap, lintegral_map (hρ.indicator measurableSet_ball) (by fun_prop)]
    refine lintegral_congr fun w => ?_
    have h4 : z + (r : ℂ) * w ∈ ball z r ↔ w ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, mem_ball, dist_zero_right, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz.le]
      exact mul_lt_iff_lt_one_right hz
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hw, indicator_of_mem (h4.2 hw)]
    · rw [indicator_of_notMem hw, indicator_of_notMem fun h => hw (h4.1 h)]
  rw [avg, ← hr, h3, volume_ball_scale z hz.le, ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (.inl hr2) (.inl ENNReal.ofReal_ne_top)]
  ring

/-- Cauchy and Schwarz for a mean value. -/
lemma sq_setLIntegral_le {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (S : Set ℂ) : (∫⁻ y in S, ρ y) ^ 2 ≤ volume S * ∫⁻ y in S, ρ y ^ 2 := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two hρ.aemeasurable (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, one_mul] at h
  have h2 : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  calc (∫⁻ y in S, ρ y) ^ 2 ≤ ((∫⁻ y in S, ρ y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * volume S ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, h2, h2, mul_comm]; congr 1; exact lintegral_congr fun y => by norm_cast

/-- **The averaged metric is bounded by the area near the point.** -/
lemma avg_sq_le (hρ : Measurable ρ) {z : ℂ} (hz : 0 < rad Y z) : avg ρ Y z ^ 2 ≤ (∫⁻ y in ball z (rad Y z), ρ y ^ 2) / volume (ball z (rad Y z)) := by
  have hB : volume (ball z (rad Y z)) ≠ 0 := (measure_ball_pos volume z hz).ne'
  have hB' : volume (ball z (rad Y z)) ≠ ⊤ := measure_ball_lt_top.ne
  rw [avg_eq hρ hz, ENNReal.div_eq_inv_mul, mul_pow]
  refine (mul_le_mul_right (sq_setLIntegral_le hρ _) _).trans (le_of_eq ?_)
  rw [pow_two, ← mul_assoc, mul_assoc _ _ (volume (ball z (rad Y z))), ENNReal.inv_mul_cancel hB hB', mul_one, ENNReal.div_eq_inv_mul]

/-- **The area of the averaged metric.** -/
theorem area_avg_le (hY : IsOpen Y) (hYn : Yᶜ.Nonempty) (hρ : Measurable ρ) : ∫⁻ z in Y, avg ρ Y z ^ 2 ≤ 3 * ∫⁻ y, ρ y ^ 2 := by
  have hYm := hY.measurableSet
  set V := volume (ball (0 : ℂ) 1) with hV
  have hV0 : V ≠ 0 := (measure_ball_pos volume 0 one_pos).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  have hrc : Continuous (rad Y) := continuous_rad
  set G : ℂ → ℂ → ℝ≥0∞ := fun z y => {q : ℂ × ℂ | dist q.2 q.1 < rad Y q.1}.indicator (fun q => ρ q.2 ^ 2 * (volume (ball q.1 (rad Y q.1)))⁻¹) (z, y) with hG
  have hS : MeasurableSet {q : ℂ × ℂ | dist q.2 q.1 < rad Y q.1} := (isOpen_lt (by fun_prop) (hrc.comp continuous_fst)).measurableSet
  have hvolm : Measurable fun q : ℂ × ℂ => volume (ball q.1 (rad Y q.1)) := by
    have : (fun q : ℂ × ℂ => volume (ball q.1 (rad Y q.1))) = fun q => ENNReal.ofReal (rad Y q.1 ^ 2) * V := funext fun q => volume_ball_scale _ (rad_nonneg _)
    rw [this]; fun_prop
  have hGm : Measurable (Function.uncurry G) := ((hρ.comp measurable_snd).pow_const 2 |>.mul hvolm.inv).indicator hS
  have h1 : ∫⁻ z in Y, avg ρ Y z ^ 2 ≤ ∫⁻ z in Y, ∫⁻ y, G z y := by
    refine setLIntegral_mono' hYm fun z hz => (avg_sq_le hρ (rad_pos hY hYn hz)).trans (le_of_eq ?_)
    rw [ENNReal.div_eq_inv_mul, ← lintegral_const_mul _ (hρ.pow_const 2), ← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ ball z (rad Y z)
    · rw [indicator_of_mem hy, hG]; dsimp only; rw [indicator_of_mem (show (z, y) ∈ {q : ℂ × ℂ | dist q.2 q.1 < rad Y q.1} from hy), mul_comm]
    · rw [indicator_of_notMem hy, hG]; dsimp only; rw [indicator_of_notMem (show (z, y) ∉ {q : ℂ × ℂ | dist q.2 q.1 < rad Y q.1} from hy)]
  refine h1.trans ?_
  rw [lintegral_lintegral_swap hGm.aemeasurable, ← lintegral_const_mul _ (hρ.pow_const 2)]
  refine lintegral_mono fun y => ?_
  -- the discs that contain `y`
  set r := rad Y y with hr
  have hpt : ∀ z, G z y ≤ (ball y (4 / 3 * r)).indicator (fun _ => ρ y ^ 2 * (ENNReal.ofReal ((4 / 5 * r) ^ 2) * V)⁻¹) z := fun z => by
    by_cases h : dist y z < rad Y z
    · have h2 := rad_le (Y := Y) z y
      have h3 := rad_le (Y := Y) y z
      rw [dist_comm] at h2
      have h4 : z ∈ ball y (4 / 3 * r) := by rw [mem_ball, dist_comm]; rw [← hr] at h2; linarith
      rw [indicator_of_mem h4, hG]; dsimp only
      rw [indicator_of_mem (show (z, y) ∈ {q : ℂ × ℂ | dist q.2 q.1 < rad Y q.1} from h)]
      show ρ y ^ 2 * (volume (ball z (rad Y z)))⁻¹ ≤ _
      rw [volume_ball_scale z (rad_nonneg z)]
      have h5 : 4 / 5 * r ≤ rad Y z := by rw [← hr] at h3; linarith
      have h6 : 0 ≤ 4 / 5 * r := mul_nonneg (by norm_num) (rad_nonneg y)
      gcongr
    · rw [hG]; dsimp only
      rw [indicator_of_notMem (show (z, y) ∉ {q : ℂ × ℂ | dist q.2 q.1 < rad Y q.1} from h)]; exact zero_le
  refine (setLIntegral_le_lintegral _ _).trans ((lintegral_mono hpt).trans ?_)
  rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
  rcases eq_or_lt_of_le (rad_nonneg (Y := Y) y) with h0 | h0
  · rw [← hr] at h0; rw [← h0, mul_zero (4 / 3 : ℝ), ball_zero, measure_empty, mul_zero]; exact zero_le
  rw [volume_ball_scale y (by positivity), mul_assoc, mul_comm (3 : ℝ≥0∞)]
  gcongr
  rw [← hr] at h0
  have e1 : ENNReal.ofReal ((4 / 5 * r) ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [← hV, ← ENNReal.div_eq_inv_mul, ENNReal.mul_div_mul_right _ _ hV0 hVt, ← ENNReal.ofReal_div_of_pos (by positivity)]
  have e2 : (4 / 3 * r) ^ 2 / (4 / 5 * r) ^ 2 = 25 / 9 := by field_simp; norm_num
  rw [e2]
  calc ENNReal.ofReal (25 / 9) ≤ ENNReal.ofReal 3 := ENNReal.ofReal_le_ofReal (by norm_num)
    _ = 3 := by norm_num

end

end MLC.Waves
