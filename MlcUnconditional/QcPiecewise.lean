import MlcUnconditional.QcGluing

/-!
# Homeomorphisms that are smooth off finitely many lines

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on the strip. No code of Kurik, no result of Jaswal.

* **`isQCAnalytic_of_off_lines`**: a homeomorphism of the plane that is `C¹` off finitely many horizontal lines, with `|∂̄h| ≤ k |∂h|` there and `∂h ≠ 0`, `k < 1`, is quasiconformal, with a coefficient of norm at most `k`.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped ENNReal

namespace MLC.Qc

noncomputable section

/-- The square of the norm of the derivative and the Jacobian. -/
lemma normSq_le_det {h : ℂ → ℂ} {z : ℂ} {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hle : ‖dzbar h z‖ ≤ k * ‖dz h z‖) (v : ℂ) (hv : ‖v‖ = 1) : ‖fderiv ℝ h z v‖ ^ 2 ≤ (1 + k) / (1 - k) * |(fderiv ℝ h z).det| := by
  have h1 : ‖fderiv ℝ h z v‖ ≤ (1 + k) * ‖dz h z‖ := by
    rw [fderiv_apply_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, hv, mul_one, mul_one]; linarith
  have h2 : (1 - k ^ 2) * ‖dz h z‖ ^ 2 ≤ |(fderiv ℝ h z).det| := by
    rw [det_fderiv_eq_wirtinger]
    refine le_trans ?_ (le_abs_self _)
    have := mul_self_le_mul_self (norm_nonneg _) hle
    nlinarith
  have h3 : 0 < 1 - k := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h3]
  calc ‖fderiv ℝ h z v‖ ^ 2 * (1 - k) ≤ ((1 + k) * ‖dz h z‖) ^ 2 * (1 - k) := by gcongr
    _ = (1 + k) * ((1 - k ^ 2) * ‖dz h z‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

/-- The slices of a locally integrable function are integrable on intervals. -/
lemma ae_slice {g : ℂ → ℂ} (hg : LocallyIntegrable g) : (∀ᵐ x : ℝ, ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => g ⟨x, y⟩) volume a b) ∧ ∀ᵐ y : ℝ, ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => g ⟨x, y⟩) volume a b := by
  set B : ℕ → Set ℂ := fun n => {z | |z.re| ≤ n ∧ |z.im| ≤ n} with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => ((isClosed_le (Complex.continuous_re.abs) continuous_const).inter (isClosed_le (Complex.continuous_im.abs) continuous_const)).measurableSet
  have hBb : ∀ n, B n ⊆ Metric.closedBall 0 (2 * n) := fun n z hz => by
    rw [mem_closedBall_zero_iff]
    have := Complex.norm_le_abs_re_add_abs_im z
    linarith [hz.1, hz.2]
  have hi : ∀ n, Integrable (fun p : ℝ × ℝ => (B n).indicator g ⟨p.1, p.2⟩) (volume.prod volume) := fun n => by
    have h1 : Integrable ((B n).indicator g) := (((hg.integrableOn_isCompact (isCompact_closedBall 0 (2 * n))).mono_set (hBb n))).integrable_indicator (hBm n)
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp h1.aestronglyMeasurable).2 h1
  have key : ∀ {l : ℝ → ℂ} {n : ℕ} {a b : ℝ}, Integrable (fun t => (B n).indicator g (l t)) → (∀ t ∈ uIoc a b, l t ∈ B n) → IntervalIntegrable (fun t => g (l t)) volume a b := fun {l n a b} h1 h2 => by
    rw [intervalIntegrable_iff]
    exact h1.integrableOn.congr_fun (fun t ht => indicator_of_mem (h2 t ht) g) measurableSet_uIoc
  have hb : ∀ {a b t : ℝ} {n : ℕ}, |a| ≤ n → |b| ≤ n → t ∈ uIoc a b → |t| ≤ n := fun {a b t n} ha hb ht => by
    have ht' := uIoc_subset_uIcc ht
    rw [abs_le] at ha hb ⊢
    rw [mem_uIcc] at ht'
    rcases ht' with h | h <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, h.1, h.2]
  constructor
  · filter_upwards [ae_all_iff.2 fun n => (hi n).prod_right_ae] with x hx a b
    obtain ⟨n, hn⟩ := exists_nat_ge (max |x| (max |a| |b|))
    exact key (l := fun y => ⟨x, y⟩) (hx n) fun t ht => ⟨(le_max_left _ _).trans hn, hb (((le_max_left _ _).trans (le_max_right _ _)).trans hn) (((le_max_right _ _).trans (le_max_right _ _)).trans hn) ht⟩
  · filter_upwards [ae_all_iff.2 fun n => (hi n).prod_left_ae] with y hy a b
    obtain ⟨n, hn⟩ := exists_nat_ge (max |y| (max |a| |b|))
    exact key (l := fun x => ⟨x, y⟩) (hy n) fun t ht => ⟨hb (((le_max_left _ _).trans (le_max_right _ _)).trans hn) (((le_max_right _ _).trans (le_max_right _ _)).trans hn) ht, (le_max_left _ _).trans hn⟩

/-- A continuous function on the line with an integrable derivative off a countable set is absolutely continuous. -/
lemma ac_of_hasDerivAt {l l' : ℝ → ℂ} (hl : Continuous l) {F : Set ℝ} (hF : F.Countable) (hd : ∀ t ∉ F, HasDerivAt l (l' t) t) (hi : ∀ a b, IntervalIntegrable l' volume a b) (a b : ℝ) : AbsolutelyContinuousOnInterval l a b := by
  have hinc : ∀ s t, s ≤ t → ‖l t - l s‖ ≤ ∫ x in s..t, ‖l' x‖ := fun s t hst => by
    rw [← integral_eq_of_hasDerivAt_off_countable l l' hF hl.continuousOn (fun x hx => hd x hx.2) (hi s t)]
    exact intervalIntegral.norm_integral_le_integral_norm hst
  have key : ∀ {φ : ℂ → ℝ}, (∀ x y, |φ x - φ y| ≤ ‖x - y‖) → ∀ a b, AbsolutelyContinuousOnInterval (fun t => φ (l t)) a b := fun {φ} hφ a b => by
    have h1 : ∀ {a b : ℝ}, a ≤ b → AbsolutelyContinuousOnInterval (fun t => φ (l t)) a b := fun hab => absolutelyContinuousOnInterval_of_increment_le_integral hab (fun x => norm_nonneg (l' x)) (fun u v => (hi u v).norm) fun x y _ hxy _ => (hφ _ _).trans (hinc x y hxy)
    rcases le_total a b with hab | hab
    · exact h1 hab
    · exact (h1 hab).symm
  exact absolutelyContinuousOnInterval_of_re_im (key (φ := Complex.re) (fun x y => by rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _) a b) (key (φ := Complex.im) (fun x y => by rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _) a b)

/-- **The energy.** The derivative of a homeomorphism with a bounded dilatation is locally square integrable, because the Jacobian is integrable. -/
lemma memLpLocOn_fderiv {h : ℂ → ℂ} (hh : IsHomeomorph h) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) {L : Set ℂ} (hLm : MeasurableSet L) (hL0 : volume L = 0) (hd : ∀ z ∉ L, DifferentiableAt ℝ h z ∧ ‖dzbar h z‖ ≤ k * ‖dz h z‖) (v : ℂ) (hv : ‖v‖ = 1) : MemLpLocOn (fun z => fderiv ℝ h z v) 2 univ := fun K _ hK => by
  have hm : Measurable fun z => fderiv ℝ h z v := measurable_fderiv_apply_const ℝ h v
  have hKm : MeasurableSet (K \ L) := hK.measurableSet.diff hLm
  have e1 : ∫⁻ z in K \ L, ENNReal.ofReal |(fderiv ℝ h z).det| = volume (h '' (K \ L)) := lintegral_abs_det_fderiv_eq_addHaar_image volume hKm (fun z hz => ((hd z hz.2).1.hasFDerivAt).hasFDerivWithinAt) hh.injective.injOn
  have e2 : volume (h '' (K \ L)) < ⊤ := (measure_mono (image_mono sdiff_subset)).trans_lt (hK.image hh.continuous).measure_lt_top
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) hm.aestronglyMeasurable]
  have e3 : ∫⁻ z in K, ‖fderiv ℝ h z v‖ₑ ^ (2 : ℝ≥0∞).toReal ≤ ENNReal.ofReal ((1 + k) / (1 - k)) * ∫⁻ z in K \ L, ENNReal.ofReal |(fderiv ℝ h z).det| := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have e4 : ∫⁻ z in K, ‖fderiv ℝ h z v‖ₑ ^ (2 : ℝ≥0∞).toReal = ∫⁻ z in K \ L, ‖fderiv ℝ h z v‖ₑ ^ (2 : ℝ≥0∞).toReal := by
      rw [Measure.restrict_congr_set (diff_null_ae_eq_self hL0)]
    rw [e4]
    refine setLIntegral_mono' hKm fun z hz => ?_
    rw [← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith)), ← ofReal_norm, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := normSq_le_det hk0 hk (hd z hz.2).2 v hv
    exact_mod_cast this
  exact e3.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (e1 ▸ e2))

/-- **Smooth off finitely many lines.** -/
theorem isQCAnalytic_of_off_lines {h : ℂ → ℂ} (hh : IsHomeomorph h) {F : Set ℝ} (hF : F.Finite) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hd : ∀ z : ℂ, z.im ∉ F → DifferentiableAt ℝ h z ∧ dz h z ≠ 0 ∧ ‖dzbar h z‖ ≤ k * ‖dz h z‖) :
    ∃ b : BeltramiCoeff, IsQCAnalytic h b ∧ b.normInf ≤ k := by
  have ch := hh.continuous
  set L : Set ℂ := Complex.im ⁻¹' F with hL
  have hLm : MeasurableSet L := hF.measurableSet.preimage Complex.measurable_im
  have hL0 : volume L = 0 := by
    have h1 := Complex.volume_preserving_equiv_real_prod.measure_preimage (s := (univ : Set ℝ) ×ˢ F) (MeasurableSet.univ.prod hF.measurableSet).nullMeasurableSet
    have h2 : L = Complex.measurableEquivRealProd ⁻¹' ((univ : Set ℝ) ×ˢ F) := by ext z; simp [hL, Complex.measurableEquivRealProd]
    rw [h2, h1, Measure.volume_eq_prod, Measure.prod_prod, hF.measure_zero, mul_zero]
  have hae : ∀ᵐ z, z ∉ L := measure_eq_zero_iff_ae_notMem.1 hL0
  have hdiff : ∀ᵐ z, DifferentiableAt ℝ h z := hae.mono fun z hz => (hd z hz).1
  have mem : ∀ v : ℂ, ‖v‖ = 1 → MemLpLocOn (fun z => fderiv ℝ h z v) 2 univ := memLpLocOn_fderiv hh hk0 hk hLm hL0 fun z hz => ⟨(hd z hz).1, (hd z hz).2.2⟩
  have mx := mem 1 (by simp)
  have my := mem Complex.I (by simp)
  have li : ∀ {g : ℂ → ℂ}, MemLpLocOn g 2 univ → LocallyIntegrable g := fun hg => locallyIntegrableOn_univ.1 (locallyIntegrableOn_of_memLpLocOn (p := 2) (by norm_num) (by rw [ENNReal.ofReal_ofNat]; exact hg))
  -- the slices
  have ex : ∀ y : ℝ, (fun x : ℝ => (⟨x, y⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + y * Complex.I := fun y => funext fun x => by apply Complex.ext <;> simp
  have ey : ∀ x : ℝ, (fun y : ℝ => (⟨x, y⟩ : ℂ)) = fun y : ℝ => (x : ℂ) + y * Complex.I := fun x => funext fun y => by apply Complex.ext <;> simp
  have dx : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => (⟨t, y⟩ : ℂ)) 1 x := fun x y => by
    rw [ex]; simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y : ℂ) * Complex.I)
  have dy : ∀ x y : ℝ, HasDerivAt (fun t : ℝ => (⟨x, t⟩ : ℂ)) Complex.I y := fun x y => by
    rw [ey]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const Complex.I).const_add (x : ℂ)
  have acx : ∀ᵐ y : ℝ, ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun x : ℝ => h ⟨x, y⟩) a b := by
    filter_upwards [(ae_slice (li mx)).2, measure_eq_zero_iff_ae_notMem.1 (hF.measure_zero volume)] with y hy hyF a b
    refine ac_of_hasDerivAt (l' := fun x => fderiv ℝ h ⟨x, y⟩ 1) (F := ∅) (ch.comp (by show Continuous fun x : ℝ => (⟨x, y⟩ : ℂ); rw [ex]; fun_prop)) countable_empty (fun t _ => ?_) hy a b
    exact (hd ⟨t, y⟩ hyF).1.hasFDerivAt.comp_hasDerivAt t (dx t y)
  have acy : ∀ᵐ x : ℝ, ∀ a b : ℝ, AbsolutelyContinuousOnInterval (fun y : ℝ => h ⟨x, y⟩) a b := by
    filter_upwards [(ae_slice (li my)).1] with x hx a b
    refine ac_of_hasDerivAt (l' := fun y => fderiv ℝ h ⟨x, y⟩ Complex.I) (ch.comp (by show Continuous fun y : ℝ => (⟨x, y⟩ : ℂ); rw [ey]; fun_prop)) hF.countable (fun t ht => ?_) hx a b
    exact (hd ⟨x, t⟩ ht).1.hasFDerivAt.comp_hasDerivAt t (dy x t)
  have hwg := hasWeakGradient_of_aeSliceAC ch hdiff (li mx) (li my) acx acy
  -- the coefficient
  have m1 : ∀ v, Measurable fun z => fderiv ℝ h z v := fun v => measurable_fderiv_apply_const ℝ h v
  have mz : Measurable (dz h) := by unfold dz; exact measurable_const.mul ((m1 _).sub (measurable_const.mul (m1 _)))
  have mzb : Measurable (dzbar h) := by unfold dzbar; exact measurable_const.mul ((m1 _).add (measurable_const.mul (m1 _)))
  have hbd : ∀ᵐ z, ‖dzbar h z / dz h z‖ ≤ k := hae.mono fun z hz => by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (hd z hz).2.1)]; exact (hd z hz).2.2
  have hess : eLpNormEssSup (fun z => dzbar h z / dz h z) volume ≤ ENNReal.ofReal k := eLpNormEssSup_le_of_ae_bound hbd
  refine ⟨⟨fun z => dzbar h z / dz h z, mzb.div mz, hess.trans_lt (by rwa [ENNReal.ofReal_lt_one])⟩, ⟨⟨hh, hae.mono fun z hz => ?_⟩, memW12loc_of_continuous_weakGradient ch hwg mx my, hae.mono fun z hz => (div_mul_cancel₀ _ (hd z hz).2.1).symm⟩, ENNReal.toReal_le_of_le_ofReal hk0 hess⟩
  obtain ⟨-, h1, h2⟩ := hd z hz
  have h3 : 0 < ‖dz h z‖ := norm_pos_iff.2 h1
  rw [det_fderiv_eq_wirtinger]
  have h4 : ‖dzbar h z‖ < ‖dz h z‖ := h2.trans_lt (by nlinarith)
  nlinarith [norm_nonneg (dzbar h z)]

end

end MLC.Qc
