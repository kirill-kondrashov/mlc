import MlcUnconditional.WaveCovering
import MlcUnconditional.CoveringLemma

/-!
# The width of a ring and the energy of a cut-off function

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal, and no quasiconformal maps in the statement.

* `inv_le_lintegral`, `energy_line`, `energy_ge_of_strip`: a function that is `0` near one side of a strip of height `h` and `1` near the other has energy at least `1 / h` over one period.
* **`inv_height_le_energy`**: let the ring `𝔻 ∖ H` have a strip of height `h` as its cover (`exists_strip`). Every smooth function that is `1` near `H` and has its support in a compact part of `𝔻` has energy at least `1 / h`, the width of the ring.

Together with `mul_height_le` this bounds the widths of annular covers by the energies of `LevelGrowth.lean`; the rings of the levels are not yet written in this form.
-/

open Set Filter Topology Metric MeasureTheory Complex
open scoped Real ENNReal

namespace MLC.Waves

variable {r h : ℝ} {H : Set ℂ} {ψ : ℂ → ℂ} {v : ℂ → ℝ}

/-- A function that grows from `0` to `1` on an interval has a derivative with a square of integral at least the inverse of the length. -/
theorem inv_le_lintegral {g f : ℝ → ℝ} {h y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy : y₁ < y₂) (hy₂ : y₂ < h) (hg : ∀ y ∈ Icc y₁ y₂, ∃ g', HasDerivAt g g' y ∧ |g'| ≤ f y) (h0 : g y₁ = 0) (h1 : g y₂ = 1) (hf : ContinuousOn f (Icc y₁ y₂)) :
    ENNReal.ofReal (1 / h) ≤ ∫⁻ y in Ioo 0 h, ENNReal.ofReal (f y ^ 2) := by
  set L := y₂ - y₁ with hL
  have hL0 : 0 < L := sub_pos.mpr hy
  have hLh : L ≤ h := by linarith
  have hfi : IntegrableOn (fun y => f y ^ 2) (Icc y₁ y₂) := (hf.pow 2).integrableOn_Icc
  -- the function `g - ∫ (L f² / 2 + 1 / (2 L))` does not increase
  have hle : g y₂ - g y₁ ≤ ∫ y in y₁..y₂, (L / 2 * f y ^ 2 + 1 / (2 * L)) := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g' := fun y => deriv g y) hy.le (fun y hy' => ?_) (fun y hy' => ?_) ?_ fun y hy' => ?_
    · obtain ⟨g', hg', -⟩ := hg y hy'
      exact hg'.continuousAt.continuousWithinAt
    · obtain ⟨g', hg', -⟩ := hg y (Ioo_subset_Icc_self hy')
      rw [hg'.deriv]; exact hg'.hasDerivWithinAt
    · exact (hfi.const_mul _).add (integrableOn_const (by simp))
    · obtain ⟨g', hg', hb⟩ := hg y (Ioo_subset_Icc_self hy')
      rw [hg'.deriv]
      refine (le_abs_self _).trans (hb.trans ?_)
      have h2 : L / 2 * f y ^ 2 + 1 / (2 * L) - f y = (L * f y - 1) ^ 2 / (2 * L) := by field_simp; ring
      have h3 : 0 ≤ (L * f y - 1) ^ 2 / (2 * L) := by positivity
      linarith
  have hi : IntervalIntegrable (fun y => f y ^ 2) volume y₁ y₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hy.le).mpr hfi
  rw [h0, h1, intervalIntegral.integral_add (hi.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, ← hL] at hle
  have h4 : 1 / h ≤ ∫ y in y₁..y₂, f y ^ 2 := by
    have e : L * (1 / (2 * L)) = 1 / 2 := by field_simp
    rw [e] at hle
    refine (one_div_le_one_div_of_le hL0 hLh).trans ?_
    rw [div_le_iff₀ hL0]
    linarith
  refine (ENNReal.ofReal_le_ofReal h4).trans ?_
  rw [intervalIntegral.integral_of_le hy.le, ofReal_integral_eq_lintegral_ofReal (hfi.mono_set Ioc_subset_Icc_self) (Eventually.of_forall fun y => sq_nonneg _)]
  exact lintegral_mono_set fun y hy' => ⟨hy₁.trans hy'.1, hy'.2.trans_lt hy₂⟩

theorem hasDerivAt_comp_curve {u : ℂ → ℝ} (hu : Differentiable ℝ u) {p : ℝ → ℂ} {p' : ℂ} {y : ℝ} (hp : HasDerivAt p p' y) : HasDerivAt (fun y => u (p y)) (fderiv ℝ u (p y) p') y :=
  (hu (p y)).hasFDerivAt.comp_hasDerivAt y hp

theorem hasDerivAt_comp_line {Q : ℂ → ℂ} {p : ℝ → ℂ} {p' q' : ℂ} {y : ℝ} (hQ : HasDerivAt Q q' (p y)) (hp : HasDerivAt p p' y) : HasDerivAt (fun y => Q (p y)) (q' * p') y :=
  hQ.comp y hp

/-- The energy on one vertical line of a strip. -/
theorem energy_line {P : ℂ → ℂ} {d : ℝ} (hPd : DifferentiableOn ℂ P (strip h)) (hv : ContDiff ℝ 1 v) (hd0 : 0 < d) (hdh : d ≤ h / 2)
    (hbot : ∀ w ∈ strip h, w.im < d → v (P w) = 0) (htop : ∀ w ∈ strip h, h - d < w.im → v (P w) = 1) (x : ℝ) :
    ENNReal.ofReal (1 / h) ≤ ∫⁻ y in Ioo 0 h, ENNReal.ofReal ((‖fderiv ℝ v (P (x + y * I))‖ * ‖deriv P (x + y * I)‖) ^ 2) := by
  have him : ∀ y : ℝ, (x + y * I : ℂ).im = y := fun y => by simp
  have hw : ∀ y ∈ Icc (d / 2) (h - d / 2), (x + y * I : ℂ) ∈ strip h := fun y hy =>
    ⟨by rw [him]; linarith [hy.1], by rw [him]; linarith [hy.2]⟩
  have hso := isOpen_strip h
  have hcl : ContinuousOn (fun y : ℝ => (x + y * I : ℂ)) (Icc (d / 2) (h - d / 2)) := by fun_prop
  have hP1 : ContinuousOn (fun y : ℝ => P (x + y * I)) (Icc (d / 2) (h - d / 2)) := hPd.continuousOn.comp hcl hw
  have hP2 : ContinuousOn (fun y : ℝ => deriv P (x + y * I)) (Icc (d / 2) (h - d / 2)) := (hPd.deriv hso).continuousOn.comp hcl hw
  have hP3 : ContinuousOn (fun y : ℝ => fderiv ℝ v (P (x + y * I))) (Icc (d / 2) (h - d / 2)) := (hv.continuous_fderiv one_ne_zero).comp_continuousOn hP1
  have hy : d / 2 < h - d / 2 := by linarith
  have hd : ∀ y ∈ Icc (d / 2) (h - d / 2), ∃ g', HasDerivAt (fun y : ℝ => v (P (x + y * I))) g' y ∧ |g'| ≤ ‖fderiv ℝ v (P (x + y * I))‖ * ‖deriv P (x + y * I)‖ := by
    intro y hy
    have a1 : HasDerivAt P (deriv P (x + y * I)) (x + y * I) := (hPd.differentiableAt (hso.mem_nhds (hw y hy))).hasDerivAt
    have a2 : HasDerivAt (fun y : ℝ => (x + y * I : ℂ)) I y := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ)
    have a3 : HasDerivAt (fun y : ℝ => P (x + y * I)) (deriv P (x + y * I) * I) y := hasDerivAt_comp_line a1 a2
    have a4 : HasDerivAt (fun y : ℝ => v (P (x + y * I))) (fderiv ℝ v (P (x + y * I)) (deriv P (x + y * I) * I)) y := hasDerivAt_comp_curve (hv.differentiable one_ne_zero) a3
    refine ⟨_, a4, ((fderiv ℝ v (P (x + y * I))).le_opNorm _).trans ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one]
  exact inv_le_lintegral (half_pos hd0) hy (by linarith) hd (hbot _ (hw _ (left_mem_Icc.mpr hy.le)) (by rw [him]; linarith)) (htop _ (hw _ (right_mem_Icc.mpr hy.le)) (by rw [him]; linarith)) (hP3.norm.mul hP2.norm)

/-- The energy over one period of a strip. -/
theorem energy_ge_of_strip {P : ℂ → ℂ} {d : ℝ} (hPd : DifferentiableOn ℂ P (strip h)) (hinj : ∀ y : ℂ, {z : ℂ | z ∈ Ioo (0 : ℝ) 1 ×ℂ Ioo 0 h ∧ P z = y}.encard ≤ (1 : ℕ)) (hv : ContDiff ℝ 1 v) (hd0 : 0 < d) (hdh : d ≤ h / 2)
    (hbot : ∀ w ∈ strip h, w.im < d → v (P w) = 0) (htop : ∀ w ∈ strip h, h - d < w.im → v (P w) = 1) : ENNReal.ofReal (1 / h) ≤ Covering.energy v := by
  set A : Set ℂ := Ioo (0 : ℝ) 1 ×ℂ Ioo 0 h with hA
  have hAs : A ⊆ strip h := fun w hw => hw.2
  have hAo : IsOpen A := isOpen_Ioo.reProdIm isOpen_Ioo
  set G : ℂ → ℝ≥0∞ := fun y => ENNReal.ofReal (‖fderiv ℝ v y‖ ^ 2) with hG
  have hdv := hv.continuous_fderiv one_ne_zero
  have hGm : Measurable G := (hdv.norm.pow 2).measurable.ennreal_ofReal
  have hen := Covering.lintegral_deriv_sq_mul_le hAo (hPd.mono hAs) hinj hGm
  rw [Nat.cast_one, one_mul] at hen
  refine le_trans ?_ hen
  -- the integral as an iterated one
  set F : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖deriv P z‖ ^ 2 * G (P z) with hF
  have hFm : AEMeasurable F (volume.restrict A) :=
    ((measurable_deriv P).norm.ennreal_ofReal.pow_const 2).aemeasurable.mul (hGm.comp_aemeasurable ((hPd.mono hAs).continuousOn.aemeasurable hAo.measurableSet))
  have hmp := Complex.volume_preserving_equiv_real_prod.symm
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' A = Ioo (0 : ℝ) 1 ×ˢ Ioo 0 h := by
    ext q
    simp [hA, Complex.mem_reProdIm, Complex.measurableEquivRealProd]
  have e1 : ∫⁻ w in A, F w = ∫⁻ q in Ioo (0 : ℝ) 1 ×ˢ Ioo 0 h, F (Complex.measurableEquivRealProd.symm q) := by
    rw [← hpre]
    exact (hmp.setLIntegral_comp_preimage_emb Complex.measurableEquivRealProd.symm.measurableEmbedding F A).symm
  have hFm' : AEMeasurable (fun q => F (Complex.measurableEquivRealProd.symm q)) ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo 0 h))) := by
    rw [Measure.prod_restrict, ← hpre]
    exact hFm.comp_quasiMeasurePreserving ((hmp.restrict_preimage hAo.measurableSet).quasiMeasurePreserving)
  change _ ≤ ∫⁻ w in A, F w
  rw [e1, show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl, ← Measure.prod_restrict, lintegral_prod _ hFm']
  have hline : ∀ x ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / h) ≤ ∫⁻ y in Ioo 0 h, F (Complex.measurableEquivRealProd.symm (x, y)) := by
    intro x _
    refine (energy_line hPd hv hd0 hdh hbot htop x).trans (le_of_eq (lintegral_congr fun y => ?_))
    have e : Complex.measurableEquivRealProd.symm (x, y) = x + y * I := by
      apply Complex.ext <;> simp [Complex.measurableEquivRealProd]
    simp only [hF, hG, e]
    rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_comm, ENNReal.ofReal_pow (norm_nonneg (deriv P _))]
  calc ENNReal.ofReal (1 / h) = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / h) := by simp
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hline

/-- **The width of a ring is at most the energy of every cut-off function.** The ring is `𝔻 ∖ H`, its cover is a strip of height `h`, and its width is `1 / h`. -/
theorem inv_height_le_energy (N : InnerSet r H) (hψ : DifferentiableOn ℂ ψ (cover H)) (hb : BijOn ψ (cover H) (strip h)) (h1 : ∀ z ∈ cover H, ψ (z + 1) = ψ z + 1) (hv : ContDiff ℝ 1 v)
    (hvH : ∀ᶠ z in 𝓝ˢ H, v z = 1) (hvs : tsupport v ⊆ ball 0 1) : ENNReal.ofReal (1 / h) ≤ Covering.energy v := by
  have hpi := Real.two_pi_pos
  have hHc : IsCompact H := Metric.isCompact_of_isClosed_isBounded N.closed (isBounded_ball.subset N.sub)
  have hne : H.Nonempty := ⟨0, N.ball (mem_closedBall_self N.pos.le)⟩
  have hco : IsOpen (cover H) := isOpen_cover N
  -- the inverse of the coordinate
  set Ψ := Function.invFunOn ψ (cover H) with hΨ
  have hΨd : DifferentiableOn ℂ Ψ (strip h) := by rw [← hb.image_eq]; exact hψ.invFunOn hco hb.injOn
  have hΨm : ∀ w ∈ strip h, Ψ w ∈ cover H := fun w hw => Function.invFunOn_mem (hb.surjOn hw)
  have hψΨ : ∀ w ∈ strip h, ψ (Ψ w) = w := fun w hw => Function.invFunOn_eq (hb.surjOn hw)
  have hΨψ : ∀ z ∈ cover H, Ψ (ψ z) = z := fun z hz => hb.injOn.leftInvOn_invFunOn hz
  set P : ℂ → ℂ := fun w => exp (2 * π * I * Ψ w) with hP
  have hPd : DifferentiableOn ℂ P (strip h) := (hΨd.const_mul _).cexp
  -- the ends
  obtain ⟨ρ, hρ, hρ1⟩ : ∃ ρ > 0, ∀ t, infDist t H < ρ → v t = 1 := by
    obtain ⟨O, hO, hHO, hO1⟩ := eventually_nhdsSet_iff_exists.mp hvH
    obtain ⟨ρ, hρ, hρ2⟩ := hHc.exists_thickening_subset_open hO hHO
    exact ⟨ρ, hρ, fun t ht => hO1 t (hρ2 ((mem_thickening_iff_infDist_lt hne).2 ht))⟩
  obtain ⟨m, hm0, hm1, hm⟩ : ∃ m : ℝ, 0 < m ∧ m < 1 ∧ ∀ t, v t ≠ 0 → ‖t‖ ≤ m := by
    obtain ⟨m, hm, hm'⟩ := exists_lt_subset_ball (isClosed_tsupport v) hvs
    refine ⟨max m (1 / 2), by positivity, max_lt hm (by norm_num), fun t ht => ?_⟩
    exact (mem_ball_zero_iff.mp (hm' (subset_tsupport v ht))).le.trans (le_max_left _ _)
  have hh : 0 < h := by
    obtain ⟨z, hz⟩ : (cover H).Nonempty := by
      obtain ⟨η, hη, hlow⟩ := exists_low N hψ hb h1 one_pos
      exact ⟨_, (hlow ((η / 2 : ℝ) * I) (by simpa using hη) (by simpa using hη)).1⟩
    have := hb.mapsTo hz
    exact this.1.trans this.2
  obtain ⟨ρ', hρ', hhigh⟩ := exists_high N hψ hb h1 (half_pos hh) (half_lt_self hh)
  obtain ⟨η₁, hη₁, hlow⟩ := exists_low N hψ hb h1 (half_pos hh)
  set η₀ : ℝ := -Real.log m / (2 * π) with hη₀
  have hη₀p : 0 < η₀ := div_pos (neg_pos.mpr (Real.log_neg hm0 hm1)) hpi
  obtain ⟨c, hc, hbd⟩ := exists_height_bounds N hψ hb h1 (lt_min hρ hρ') (lt_min hη₀p hη₁)
  have hPc : ∀ w ∈ strip h, exp (2 * π * I * Ψ w) = P w := fun _ _ => rfl
  have hbot : ∀ w ∈ strip h, w.im < min c (h / 2) → v (P w) = 0 := by
    intro w hw hwc
    have hz := hΨm w hw
    by_contra h0
    have h2 := hm _ h0
    rw [hP, norm_exp_two_pi, ← Real.le_log_iff_exp_le hm0] at h2
    have h3 : η₀ ≤ (Ψ w).im := by rw [hη₀, div_le_iff₀ hpi]; linarith
    by_cases h7 : infDist (exp (2 * π * I * Ψ w)) H < min ρ ρ'
    · have := hhigh _ hz (h7.trans_le (min_le_right _ _))
      rw [hψΨ w hw] at this
      linarith [min_le_right c (h / 2)]
    · have := (hbd _ hz (not_lt.mp h7) ((min_le_left _ _).trans h3)).1
      rw [hψΨ w hw] at this
      linarith [min_le_left c (h / 2)]
  have htop : ∀ w ∈ strip h, h - min c (h / 2) < w.im → v (P w) = 1 := by
    intro w hw hwc
    have hz := hΨm w hw
    by_cases h5 : infDist (exp (2 * π * I * Ψ w)) H < min ρ ρ'
    · exact hρ1 _ (h5.trans_le (min_le_left _ _))
    · exfalso
      by_cases h6 : (Ψ w).im < η₁
      · have := (hlow _ (cover_im_pos hz) h6).2
        rw [hψΨ w hw] at this
        linarith [min_le_right c (h / 2)]
      · have := (hbd _ hz (not_lt.mp h5) ((min_le_right _ _).trans (not_lt.mp h6))).2
        rw [hψΨ w hw] at this
        linarith [min_le_left c (h / 2)]
  set d := min c (h / 2) with hd
  have hd0 : 0 < d := lt_min hc (half_pos hh)
  have hdh : d ≤ h / 2 := min_le_right _ _
  -- one period
  set A : Set ℂ := Ioo (0 : ℝ) 1 ×ℂ Ioo 0 h with hA
  have hAs : A ⊆ strip h := fun w hw => hw.2
  have hAo : IsOpen A := isOpen_Ioo.reProdIm isOpen_Ioo
  have hinj : ∀ y : ℂ, {z : ℂ | z ∈ A ∧ P z = y}.encard ≤ (1 : ℕ) := by
    intro y
    rw [Nat.cast_one, Set.encard_le_one_iff]
    rintro a b ⟨ha, ha'⟩ ⟨hb1, hb'⟩
    have h2 : exp (2 * π * I * Ψ a) = exp (2 * π * I * Ψ b) := ha'.trans hb'.symm
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
    have h3 : Ψ a = Ψ b + n := by
      have h4 : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      apply mul_left_cancel₀ h4
      rw [hn]; ring
    have h4 : a = b + n := by
      rw [← hψΨ a (hAs ha), h3, strip_add_int h1 (hΨm b (hAs hb1)), hψΨ b (hAs hb1)]
    have h5 := congrArg Complex.re h4
    simp only [add_re, intCast_re] at h5
    have h6 : (n : ℝ) < 1 := by linarith [ha.1.2, hb1.1.1]
    have h7 : (-1 : ℝ) < n := by linarith [ha.1.1, hb1.1.2]
    have h8 : n = 0 := by
      have a1 : n < 1 := by exact_mod_cast h6
      have a2 : -1 < n := by exact_mod_cast h7
      omega
    rw [h4, h8]; simp
  exact energy_ge_of_strip hPd hinj hv (lt_min hc (half_pos hh)) (min_le_right _ _) hbot htop

end MLC.Waves
