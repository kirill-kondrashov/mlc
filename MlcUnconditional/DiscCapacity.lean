import MlcUnconditional.BushDiscs
import MlcUnconditional.Amplification

/-!
# The capacity of a bush in its disc

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Its capacity". No code of Kurik, no result of Jaswal.

* `stepPt`: a smooth function of the angle in the half plane, `1` near the positive half line and `0` for the angles from `π / 4`. `exists_step_bound`: its gradient at `z` is at most `A / |z|`.
* `polar_bound`: the integral of `(A / |z|) ^ 2` over a fundamental domain of the dilation by `l`.
* **`cap_bushDisc_le`**: with an absolute constant `A`: the capacity of the hole in its disc is at most `A log l`.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Covering

noncomputable section

/-- A smooth function of the angle. -/
def stepPt (z : ℂ) : ℝ := Real.smoothTransition (z.re / z.im - 1)

lemma stepPt_dil {c : ℝ} (hc : 0 < c) (z : ℂ) : stepPt (c * z) = stepPt z := by
  rw [stepPt, stepPt, re_ofReal_mul, im_ofReal_mul, mul_div_mul_left _ _ hc.ne']

lemma one_mem : (1 + I) ∈ upper := by show 0 < (1 + I).im; simp

lemma two_mem : (2 + I) ∈ upper := by show 0 < (2 + I).im; simp

lemma stepPt_zero {z : ℂ} (hz : z ∈ upper) (h : arg (1 + I) ≤ arg z) : stepPt z = 0 := by
  have h1 := cot_le_of_arg_le one_mem hz h
  simp only [add_re, one_re, I_re, add_im, one_im, I_im, add_zero, zero_add, div_one] at h1
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

lemma stepPt_one {z : ℂ} (hz : z ∈ upper) (h : arg z ≤ arg (2 + I)) : stepPt z = 1 := by
  have h1 := cot_le_of_arg_le hz two_mem h
  simp only [add_re, re_ofNat, I_re, add_im, im_ofNat, I_im, add_zero, zero_add, div_one] at h1
  exact Real.smoothTransition.one_of_one_le (by linarith)

lemma contDiffAt_quot {z : ℂ} (hz : z ∈ upper) : ContDiffAt ℝ 1 (fun z : ℂ => z.re / z.im - 1) z := by
  have hz' : 0 < z.im := hz
  exact ((reCLM.contDiff.contDiffAt).div imCLM.contDiff.contDiffAt hz'.ne').sub contDiffAt_const

lemma contDiffAt_stepPt {z : ℂ} (hz : z ∈ upper) : ContDiffAt ℝ 1 stepPt z :=
  (Real.smoothTransition.contDiff (n := 1)).contDiffAt.comp z (contDiffAt_quot hz)

/-- **The gradient of the function of the angle.** -/
theorem exists_step_bound : ∃ A : ℝ, 0 < A ∧ ∀ z ∈ upper, ‖fderiv ℝ stepPt z‖ ≤ A / ‖z‖ := by
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff (n := 1)
  have hdc : Continuous (deriv Real.smoothTransition) := hσ.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hdc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hoff : ∀ t : ℝ, t ∉ Icc (0 : ℝ) 1 → deriv Real.smoothTransition t = 0 := fun t ht => by
    rcases lt_or_ge t 0 with h | h
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by filter_upwards [Iio_mem_nhds h] with s hs using Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
    · have h1 : 1 < t := not_le.1 fun h' => ht ⟨h, h'⟩
      have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by filter_upwards [Ioi_mem_nhds h1] with s hs using Real.smoothTransition.one_of_one_le (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
  refine ⟨9 * M + 1, by positivity, fun z hz => ?_⟩
  have hz' : 0 < z.im := hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (slitPlane_ne_zero (upper_subset_slit hz))
  set t := z.re / z.im - 1 with ht
  have h1 : HasFDerivAt (fun z : ℂ => z.re / z.im - 1) (fderiv ℝ (fun z : ℂ => z.re / z.im - 1) z) z := ((contDiffAt_quot hz).differentiableAt one_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt stepPt (deriv Real.smoothTransition t • fderiv ℝ (fun z : ℂ => z.re / z.im - 1) z) z := ((hσ.differentiable one_ne_zero t).hasDerivAt).comp_hasFDerivAt z h1
  rw [h2.fderiv, norm_smul]
  by_cases htI : t ∈ Icc (0 : ℝ) 1
  · have hre : 0 ≤ z.re ∧ z.re ≤ 2 * z.im := by
      have e : z.re = (t + 1) * z.im := by rw [ht]; field_simp; ring
      rw [e]; exact ⟨mul_nonneg (by linarith [htI.1]) hz'.le, by nlinarith [htI.2]⟩
    have h3 : HasFDerivAt (fun z : ℂ => z.re / z.im - 1) (z.im⁻¹ • reCLM - (z.re / z.im ^ 2) • imCLM) z := by
      have a1 : HasFDerivAt (fun z : ℂ => z.re) reCLM z := reCLM.hasFDerivAt
      have a2 : HasFDerivAt (fun z : ℂ => z.im) imCLM z := imCLM.hasFDerivAt
      have a3 : HasFDerivAt (fun z : ℂ => (z.im)⁻¹) (-(z.im ^ 2)⁻¹ • imCLM) z := (hasDerivAt_inv hz'.ne').comp_hasFDerivAt z a2
      have a4 := (a1.mul a3).sub_const 1
      refine a4.congr_fderiv ?_
      ext v
      simp [div_eq_mul_inv]; ring
    rw [h3.fderiv]
    have h4 : ‖z.im⁻¹ • reCLM - (z.re / z.im ^ 2) • imCLM‖ ≤ 3 / z.im := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, reCLM_norm, imCLM_norm, mul_one, mul_one, Real.norm_of_nonneg (inv_nonneg.2 hz'.le), Real.norm_of_nonneg (div_nonneg hre.1 (by positivity))]
      have h5 : z.re / z.im ^ 2 ≤ 2 / z.im := by
        rw [div_le_div_iff₀ (by positivity) hz']; nlinarith [hre.2]
      calc z.im⁻¹ + z.re / z.im ^ 2 ≤ z.im⁻¹ + 2 / z.im := by gcongr
        _ = 3 / z.im := by field_simp; norm_num
    have h5 : ‖z‖ ≤ 3 * z.im := (norm_le_abs_re_add_abs_im z).trans (by rw [abs_of_nonneg hre.1, abs_of_pos hz']; linarith [hre.2])
    have h6 : 3 / z.im ≤ 9 / ‖z‖ := by rw [div_le_div_iff₀ hz' hz0]; linarith
    calc ‖deriv Real.smoothTransition t‖ * ‖z.im⁻¹ • reCLM - (z.re / z.im ^ 2) • imCLM‖ ≤ M * (9 / ‖z‖) := mul_le_mul (hM t htI) (h4.trans h6) (norm_nonneg _) hM0
      _ = 9 * M / ‖z‖ := by ring
      _ ≤ (9 * M + 1) / ‖z‖ := by gcongr; linarith
  · rw [hoff t htI, norm_zero, zero_mul]; positivity

/-- **The integral over a fundamental domain.** -/
lemma polar_bound {l A : ℝ} (hl : 1 < l) : ∫⁻ z in {z : ℂ | ‖z‖ ∈ Ico 1 l}, ENNReal.ofReal ((A / ‖z‖) ^ 2) ≤ ENNReal.ofReal (2 * Real.pi * A ^ 2 * Real.log l) := by
  have hpi := Real.pi_pos
  have hm : MeasurableSet {z : ℂ | ‖z‖ ∈ Ico 1 l} := measurable_norm measurableSet_Ico
  rw [← lintegral_indicator hm, ← Complex.lintegral_comp_polarCoord_symm]
  set W : Set (ℝ × ℝ) := Ico 1 l ×ˢ Ioo (-Real.pi) Real.pi with hW
  have hWm : MeasurableSet W := measurableSet_Ico.prod measurableSet_Ioo
  have h1 : ∀ p ∈ polarCoord.target, ENNReal.ofReal p.1 • {z : ℂ | ‖z‖ ∈ Ico 1 l}.indicator (fun z => ENNReal.ofReal ((A / ‖z‖) ^ 2)) (Complex.polarCoord.symm p) ≤ W.indicator (fun p => ENNReal.ofReal (A ^ 2) * (ENNReal.ofReal p.1)⁻¹) p := fun p hp => by
    rw [polarCoord_target] at hp
    have hp0 : (0 : ℝ) < p.1 := hp.1
    have hn : ‖Complex.polarCoord.symm p‖ = p.1 := by rw [polar_eq, norm_rayPt hp0]
    have hiff : Complex.polarCoord.symm p ∈ {z : ℂ | ‖z‖ ∈ Ico 1 l} ↔ p.1 ∈ Ico 1 l := by rw [mem_ofPred_eq, hn]
    by_cases h : p.1 ∈ Ico 1 l
    · rw [indicator_of_mem (hiff.2 h), indicator_of_mem (show p ∈ W from ⟨h, hp.2⟩), hn, smul_eq_mul, ← ENNReal.ofReal_mul hp0.le, ← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_mul (sq_nonneg A)]
      refine le_of_eq (congrArg _ ?_)
      field_simp
    · rw [indicator_of_notMem fun h' => h (hiff.1 h'), smul_zero]; exact zero_le
  refine (setLIntegral_mono' polarCoord.open_target.measurableSet h1).trans ((setLIntegral_le_lintegral _ _).trans ?_)
  have hinv : Measurable fun p : ℝ × ℝ => (ENNReal.ofReal p.1)⁻¹ := measurable_fst.ennreal_ofReal.inv
  rw [lintegral_indicator hWm, lintegral_const_mul _ hinv, Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hinv.aemeasurable]
  simp only [setLIntegral_const, Real.volume_Ioo]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, lintegral_inv_Ico hl, ← ENNReal.ofReal_mul (Real.log_pos hl).le, ← ENNReal.ofReal_mul (sq_nonneg A)]
  exact le_of_eq (congrArg _ (by ring))

variable {P₁ : ℂ → ℂ} {Y C : Set ℂ} {l : ℝ}

/-- **The support of the test function is closed.** -/
lemma isClosed_sector_image (hP : IsDiscCov P₁ (ball 0 1) Y) (hl : RingEnd (P₁ ∘ uncayley) Y C l) (hC : IsCompact C) (hCn : C.Nonempty) {β : ℝ} (hβ : β < Real.pi) : IsClosed (C ∪ (P₁ ∘ uncayley) '' {z | z ∈ upper ∧ arg z ≤ β}) := by
  have hl0 : 0 < l := one_pos.trans hl.one_lt
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  have hyC : y ∉ C := fun h => hy (.inl h)
  have hd : 0 < infDist y C := (hC.isClosed.notMem_iff_infDist_pos hCn).1 hyC
  obtain ⟨θ, hθ, h1⟩ := exists_low_near hl (half_pos hd)
  -- the middle part is compact
  set N : Set ℂ := (fun p : ℝ × ℝ => rayPt p.1 p.2) '' (Icc 1 l ×ˢ Icc θ β) with hN
  have hNu : N ⊆ upper := by
    rintro _ ⟨p, hp, rfl⟩; exact rayPt_mem (one_pos.trans_le hp.1.1) ⟨hθ.trans_le hp.2.1, hp.2.2.trans_lt hβ⟩
  have hNc : IsCompact N := (isCompact_Icc.prod isCompact_Icc).image (by unfold rayPt; fun_prop)
  have hRN : IsCompact ((P₁ ∘ uncayley) '' N) := hNc.image_of_continuousOn (hP.halfPlane.1.continuousOn.mono hNu)
  have hyN : y ∉ (P₁ ∘ uncayley) '' N := by
    rintro ⟨z, ⟨p, hp, rfl⟩, e⟩
    have hp2 : p.2 ∈ Ioo 0 Real.pi := ⟨hθ.trans_le hp.2.1, hp.2.2.trans_lt hβ⟩
    have hp1 : 0 < p.1 := one_pos.trans_le hp.1.1
    exact hy (.inr ⟨_, ⟨rayPt_mem hp1 hp2, by rw [arg_rayPt hp1 hp2]; exact hp.2.2⟩, e⟩)
  have h2 : ∀ᶠ w in 𝓝 y, infDist y C / 2 < infDist w C := (continuous_infDist_pt C).continuousAt.eventually (lt_mem_nhds (by linarith))
  filter_upwards [hRN.isClosed.isOpen_compl.mem_nhds hyN, h2] with w hw hw2
  rintro (h | ⟨z, ⟨hz, hza⟩, rfl⟩)
  · rw [infDist_zero_of_mem h] at hw2; linarith
  · rcases lt_or_ge (arg z) θ with h | h
    · linarith [h1 z hz h]
    · -- move `z` into the fundamental domain
      have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (slitPlane_ne_zero (upper_subset_slit hz))
      obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hz0 hl.one_lt
      have hln : 0 < l ^ n := zpow_pos hl0 n
      refine hw ⟨((l ^ (-n) : ℝ) : ℂ) * z, ⟨(l ^ (-n) * ‖z‖, arg z), ⟨⟨?_, ?_⟩, h, hza⟩, ?_⟩, dil_zpow hl (-n) hz⟩
      · show 1 ≤ l ^ (-n) * ‖z‖
        rw [zpow_neg, inv_mul_eq_div, le_div_iff₀ hln, one_mul]; exact hn1
      · show l ^ (-n) * ‖z‖ ≤ l
        rw [zpow_neg, inv_mul_eq_div, div_le_iff₀ hln]
        rw [zpow_add_one₀ hl0.ne'] at hn2; linarith
      · show rayPt (l ^ (-n) * ‖z‖) (arg z) = _
        have e := rayPt_norm_arg z
        nth_rw 3 [← e]
        rw [rayPt, rayPt]; push_cast; ring

/-- **The capacity of a hole in its disc.** -/
theorem cap_bushDisc_le : ∃ A : ℝ, 0 < A ∧ ∀ {P₁ : ℂ → ℂ} {Y C : Set ℂ} {l : ℝ}, IsDiscCov P₁ (ball 0 1) Y → RingEnd (P₁ ∘ uncayley) Y C l → IsOpen (C ∪ Y) → Disjoint C Y → Bornology.IsBounded Y → IsCompact C → C.Nonempty →
    (∀ z ∈ quad, ∀ w ∈ quad, (P₁ ∘ uncayley) z = (P₁ ∘ uncayley) w → ∃ c : ℝ, 0 < c ∧ w = c * z ∧ ∀ y ∈ upper, (P₁ ∘ uncayley) (c * y) = (P₁ ∘ uncayley) y) → IsGen (P₁ ∘ uncayley) l →
    cap C (bushDisc (P₁ ∘ uncayley) C (Real.pi / 2)) ≤ ENNReal.ofReal (A * Real.log l) := by
  classical
  obtain ⟨A, hA, hstep⟩ := exists_step_bound
  refine ⟨2 * Real.pi * A ^ 2, by positivity, fun {P₁ Y C l} hP hl hO hCY hYb hC hCn hinj hgen => ?_⟩
  have hpi := Real.pi_pos
  set R := P₁ ∘ uncayley with hR
  have hRd : DifferentiableOn ℂ R upper := hP.halfPlane.1
  have hRm : MapsTo R upper Y := hP.halfPlane.2.1
  have hql : quad = low (Real.pi / 2) := quad_eq
  set B := bushDisc R C (Real.pi / 2) with hB
  have hqu : quad ⊆ upper := fun z hz => hz.1
  set β := arg (1 + I) with hβ
  have hβq : β < Real.pi / 2 := by
    have : (1 + I) ∈ quad := ⟨one_mem, by simp⟩
    rw [hql] at this; exact this.2
  -- the test function
  set h : ℂ → ℝ := fun y => if y ∈ C then 1 else if e : ∃ z ∈ quad, R z = y then stepPt e.choose else 0 with hh
  have h1 : ∀ y ∈ C, h y = 1 := fun y hy => by simp only [hh]; rw [ite_eq_left hy]
  have hnC : ∀ z ∈ upper, R z ∉ C := fun z hz hc => disjoint_left.1 hCY hc (hRm hz)
  have h2 : ∀ z ∈ quad, h (R z) = stepPt z := fun z hz => by
    have e : ∃ w ∈ quad, R w = R z := ⟨z, hz, rfl⟩
    have e2 : h (R z) = stepPt e.choose := by simp only [hh]; rw [ite_eq_right (hnC z hz.1), dite_eq_left e]
    obtain ⟨c, hc, e3, -⟩ := hinj z hz _ e.choose_spec.1 e.choose_spec.2.symm
    rw [e2, e3, stepPt_dil hc]
  have h3 : ∀ y ∉ B, h y = 0 := fun y hy => by
    simp only [hh]
    rw [ite_eq_right fun hc => hy (.inl hc), dite_eq_right]
    rintro ⟨z, hz, rfl⟩; exact hy (.inr ⟨z, hql ▸ hz, rfl⟩)
  -- its support
  set T := C ∪ R '' {z | z ∈ upper ∧ arg z ≤ β} with hT
  have hTc : IsClosed T := isClosed_sector_image hP hl hC hCn (by linarith)
  have hTB : T ⊆ B := union_subset_union_right _ (image_mono fun z hz => ⟨hz.1, hz.2.trans_lt hβq⟩)
  have h4 : ∀ y ∉ T, h y = 0 := fun y hy => by
    by_cases hyB : y ∈ B
    · rcases hyB with hc | ⟨z, hz, rfl⟩
      · exact absurd (.inl hc) hy
      · rw [h2 z (hql ▸ hz)]
        exact stepPt_zero hz.1 (le_of_not_ge fun h5 => hy (.inr ⟨z, ⟨hz.1, h5⟩, rfl⟩))
    · exact h3 y hyB
  have hsupp : tsupport h ⊆ T := closure_minimal (fun y hy => by_contra fun h5 => hy (h4 y h5)) hTc
  -- near the hole it is constant
  have hγ : 0 < arg (2 + I) := (arg_mem two_mem).1
  have hγq : arg (2 + I) < Real.pi / 2 := by
    have : (2 + I) ∈ quad := ⟨two_mem, by simp⟩
    rw [hql] at this; exact this.2
  have h5 : ∀ y ∈ C, h =ᶠ[𝓝 y] fun _ => 1 := fun y hy => by
    filter_upwards [(isOpen_bushDisc hP hl hO hγ).mem_nhds (.inl hy)] with w hw
    rcases hw with hw | ⟨z, hz, rfl⟩
    · exact h1 w hw
    · rw [h2 z (hql ▸ ⟨hz.1, hz.2.trans hγq⟩)]; exact stepPt_one hz.1 hz.2.le
  -- near the other points of the disc
  have h6 : ∀ z ∈ quad, ContDiffAt ℝ 1 h (R z) := fun z hz => by
    have a2 : HasStrictDerivAt R (deriv R z) z := ((hRd.analyticOnNhd isOpen_upper) z hz.1).hasStrictDerivAt
    have a0 : deriv R z ≠ 0 := hP.halfPlane.2.2.1 z hz.1
    have a3 : (a2.localInverse R _ z a0) (R z) = z := (a2.eventually_left_inverse a0).self_of_nhds
    have a4 := a2.eventually_right_inverse a0
    have a5 := (a2.to_localInverse a0).hasDerivAt.differentiableAt.continuousAt
    have a6 : ∀ᶠ w in 𝓝 (R z), a2.localInverse R _ z a0 w ∈ quad := a5.eventually (by rw [a3]; exact isOpen_quad.mem_nhds hz)
    have a7 : ∀ᶠ w in 𝓝 (R z), DifferentiableAt ℂ (a2.localInverse R _ z a0) w := by
      have b1 : ∀ᶠ w in 𝓝 (R z), a2.localInverse R _ z a0 w ∈ quad ∧ R (a2.localInverse R _ z a0 w) = w := a6.and a4
      have b2 : ∀ᶠ x in 𝓝 z, a2.localInverse R _ z a0 (R x) = x := a2.eventually_left_inverse a0
      have b3 : ∀ᶠ w in 𝓝 (R z), ∀ᶠ x in 𝓝 (a2.localInverse R _ z a0 w), a2.localInverse R _ z a0 (R x) = x := a5.eventually (by rw [a3]; exact b2.eventually_nhds)
      filter_upwards [b1.and b3, a4.eventually_nhds] with w ⟨⟨c1, c2⟩, c3⟩ c4
      have c5 : HasStrictDerivAt R (deriv R (a2.localInverse R _ z a0 w)) (a2.localInverse R _ z a0 w) := ((hRd.analyticOnNhd isOpen_upper) _ c1.1).hasStrictDerivAt
      have c6 := c5.to_local_left_inverse (hP.halfPlane.2.2.1 _ c1.1) c3
      rw [c2] at c6; exact c6.hasDerivAt.differentiableAt
    have a8 : ContDiffAt ℂ 1 (a2.localInverse R _ z a0) (R z) := by
      obtain ⟨V, hV, hVo, hVm⟩ := _root_.eventually_nhds_iff.1 a7
      exact ((DifferentiableOn.analyticOnNhd (fun w hw => (hV w hw).differentiableWithinAt) hVo) _ hVm).contDiffAt
    have a9 : ContDiffAt ℝ 1 (stepPt ∘ a2.localInverse R _ z a0) (R z) := ContDiffAt.comp (R z) (by rw [a3]; exact contDiffAt_stepPt hz.1) (a8.restrict_scalars ℝ)
    refine a9.congr_of_eventuallyEq ?_
    filter_upwards [a4, a6] with w hw hw'
    show h w = stepPt (a2.localInverse R _ z a0 w)
    rw [← h2 _ hw', hw]
  have hsmooth : ContDiff ℝ 1 h := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ T
    · rcases hTB hy with hc | ⟨z, hz, rfl⟩
      · exact contDiffAt_const.congr_of_eventuallyEq (h5 y hc)
      · exact h6 z (hql ▸ hz)
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hTc.isOpen_compl.mem_nhds hy] with w hw using h4 w hw
  have hTb : Bornology.IsBounded T := (hC.isBounded.union hYb).subset (union_subset_union_right _ (by rintro _ ⟨z, hz, rfl⟩; exact hRm hz.1))
  have htest : TestIn B h := by
    refine ⟨hsmooth, (isCompact_of_isClosed_isBounded hTc hTb).of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hTB, fun y => ?_, fun y => ?_⟩
    · simp only [hh]; split_ifs
      exacts [zero_le_one, Real.smoothTransition.nonneg _, le_rfl]
    · simp only [hh]; split_ifs
      exacts [le_rfl, Real.smoothTransition.le_one _, zero_le_one]
  refine (cap_le htest h1).trans ?_
  -- the energy is in the image of a fundamental domain
  set S : Set ℂ := {z | z ∈ quad ∧ ‖z‖ ∈ Ico 1 l} with hS
  have hSm : MeasurableSet S := isOpen_quad.measurableSet.inter (measurable_norm measurableSet_Ico)
  have hSu : S ⊆ upper := fun z hz => hz.1.1
  have hSi : InjOn R S := fun z hz w hw e => by
    obtain ⟨c, hc, e1, e2⟩ := hinj w hw.1 z hz.1 e.symm
    exact eq_of_dil hl.one_lt hgen hz.2 hw.2 hc e1 e2
  have hl0 : 0 < l := one_pos.trans hl.one_lt
  have hRS : R '' quad = R '' S := by
    refine Subset.antisymm ?_ (image_mono fun z hz => hz.1)
    rintro _ ⟨z, hz, rfl⟩
    have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (slitPlane_ne_zero (upper_subset_slit hz.1))
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hz0 hl.one_lt
    have hln : 0 < l ^ n := zpow_pos hl0 n
    have hln' : 0 < l ^ (-n) := zpow_pos hl0 _
    refine ⟨((l ^ (-n) : ℝ) : ℂ) * z, ⟨dil_quad hln' hz, ?_⟩, dil_zpow hl (-n) hz.1⟩
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hln'.le, zpow_neg, inv_mul_eq_div]
    refine ⟨by rw [le_div_iff₀ hln, one_mul]; exact hn1, ?_⟩
    rw [div_lt_iff₀ hln]; rw [zpow_add_one₀ hl0.ne'] at hn2; linarith
  have hzero : ∀ y ∉ R '' S, fderiv ℝ h y = 0 := fun y hy => by
    by_cases hyT : y ∈ T
    · rcases hTB hyT with hc | ⟨z, hz, rfl⟩
      · rw [(h5 y hc).fderiv_eq]; simp
      · exact absurd (hRS ▸ ⟨z, hql ▸ hz, rfl⟩) hy
    · have : h =ᶠ[𝓝 y] fun _ => 0 := by filter_upwards [hTc.isOpen_compl.mem_nhds hyT] with w hw using h4 w hw
      rw [this.fderiv_eq]; simp
  have hRSm : MeasurableSet (R '' S) := hRS ▸ (isOpen_cover_image hP isOpen_quad hqu).measurableSet
  have e1 : energy h = ∫⁻ y in R '' S, ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2) := by
    rw [energy, ← lintegral_indicator hRSm]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ R '' S
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, hzero y hy]; simp
  rw [e1, ← lintegral_area isOpen_upper hRd hSm hSu hSi fun y => ENNReal.ofReal (‖fderiv ℝ h y‖ ^ 2)]
  refine le_trans (setLIntegral_mono' hSm fun z hz => ?_) ((lintegral_mono_set (show S ⊆ {z : ℂ | ‖z‖ ∈ Ico 1 l} from fun z hz => hz.2)).trans (polar_bound hl.one_lt))
  -- the chain rule
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
  refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (le_trans ?_ (hstep z hz.1.1)) 2)
  set d := deriv R z with hd
  have hd0 : d ≠ 0 := hP.halfPlane.2.2.1 z hz.1.1
  have b1 : HasFDerivAt R ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ) z := ((hRd.differentiableAt (isOpen_upper.mem_nhds hz.1.1)).hasDerivAt.hasFDerivAt).restrictScalars ℝ
  have b2 : HasFDerivAt stepPt ((fderiv ℝ h (R z)).comp ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ)) z := by
    have b3 := ((hsmooth.differentiable one_ne_zero (R z)).hasFDerivAt).comp z b1
    refine b3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_quad.mem_nhds hz.1] with w hw using (h2 w hw).symm
  rw [b2.fderiv, ← le_div_iff₀' (norm_pos_iff.2 hd0)]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have b4 : fderiv ℝ h (R z) v = ((fderiv ℝ h (R z)).comp ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ)) (v / d) := by
    show _ = fderiv ℝ h (R z) ((v / d) • d)
    rw [smul_eq_mul, div_mul_cancel₀ _ hd0]
  rw [b4]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
  rw [norm_div]; ring

end

end MLC.Waves
