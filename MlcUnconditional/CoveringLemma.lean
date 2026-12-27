import MlcUnconditional.CoveringHardy
import MlcUnconditional.CoveringArea
import MlcUnconditional.CoveringRing

/-!
# The Covering Lemma for rational self-maps of the half plane

Step 4 and the assembly of `docs/plans/covering_lemma.md`, after K. Drach (arXiv:2611.17326). Nothing of the external project is imported.

Let `f z = a z + b - ∑ c_j / (z - ξ_j)` with `n` poles, a self-map of the upper half plane of degree `≤ n + 1`. Let `Λ ⊆ Λ'` be sets in the half plane, `Λ` connected and `Λ'` open, and let `f` take every value at most `d` times on `Λ'`. Let `v` and `β` be test functions that are `1` on `f(Λ)`, such that the support of `β` has a compact
preimage in `Λ'` (`β` belongs to the pair `f(Λ) ⊆ f(Λ')`, and `v` to the pair of `f(Λ)` and the half plane).

* **`exists_test`**: some test function `h` that is `1` on `Λ` has `E(h) ≤ C (1 + d √((E(v) + E(β)) (E(v) + (n+1)²)))`, with an absolute constant `C`.
* **`covering`**: so if the least energy `X` for `Λ` is large with respect to `n`, and `E(v) ≤ E(β) ≤ X / η`, then `X ≤ C d² E(v) / η`. The degree of the whole map is not in this bound: only the local degree `d`.

The proof. In place of the maximum principle the function `u = (β v) ∘ f` on `Λ'`, and `0` elsewhere, is used. Its energy is at most `2 d (E(v) + E(β))`. The set `{u > 1/2}` is mapped into `{v > 1/2}`, which has a small hyperbolic area by Hardy's inequality, so it has itself a small area (`area_le_of_multiplicity`). By Cauchy and Schwarz the levels of `u`
are short in the mean, and `exists_ring` applies.
-/

open Set Filter Topology MeasureTheory Complex
open scoped ENNReal

namespace MLC.Covering

/-- The energy of a function. -/
noncomputable def energy (h : ℂ → ℝ) : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ h z‖ ^ 2)

/-- The change of variables for a holomorphic map that takes every value at most `d` times. -/
lemma lintegral_deriv_sq_mul_le {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {d : ℕ} (hd : ∀ w : ℂ, {z : ℂ | z ∈ U ∧ f z = w}.encard ≤ d)
    {G : ℂ → ℝ≥0∞} (hG : Measurable G) : ∫⁻ z in U, ENNReal.ofReal ‖deriv f z‖ ^ 2 * G (f z) ≤ d * ∫⁻ w, G w := by
  have h := MLC.Foundations.Form.areaMultiplicity_of_fibre_bound hU hf hd
  set J : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖deriv f z‖ ^ 2 with hJ
  have hJm : Measurable J := (measurable_deriv f).norm.ennreal_ofReal.pow_const 2
  have hae : AEMeasurable f (volume.restrict U) := hf.continuousOn.aemeasurable hU.measurableSet
  have hae' : AEMeasurable f ((volume.restrict U).withDensity J) := hae.mono_ac (withDensity_absolutelyContinuous _ _)
  calc ∫⁻ z in U, J z * G (f z) = ∫⁻ z, G (f z) ∂((volume.restrict U).withDensity J) := (lintegral_withDensity_eq_lintegral_mul₀ hJm.aemeasurable (hG.comp_aemeasurable hae)).symm
    _ = ∫⁻ w, G w ∂(((volume.restrict U).withDensity J).map f) := (lintegral_map' hG.aemeasurable hae').symm
    _ ≤ ∫⁻ w, G w ∂((d : ℝ≥0∞) • volume) := lintegral_mono' h le_rfl
    _ = d * ∫⁻ w, G w := by rw [lintegral_smul_measure, smul_eq_mul]

section Pull

variable {U : Set ℂ} {f : ℂ → ℂ} {w : ℂ → ℝ}

/-- The function `w ∘ f` on `U`, and `0` elsewhere. -/
noncomputable def pull (U : Set ℂ) (f : ℂ → ℂ) (w : ℂ → ℝ) : ℂ → ℝ := U.indicator (w ∘ f)

lemma pull_of_mem {z : ℂ} (hz : z ∈ U) : pull U f w z = w (f z) := indicator_of_mem hz _

lemma support_pull_subset : Function.support (pull U f w) ⊆ U ∩ f ⁻¹' tsupport w := fun z hz => by
  have h1 : z ∈ U := by_contra fun h => hz (indicator_of_notMem h _)
  exact ⟨h1, subset_tsupport _ (show w (f z) ≠ 0 by rw [← pull_of_mem (w := w) h1]; exact hz)⟩

lemma tsupport_pull_subset (hK : IsCompact (U ∩ f ⁻¹' tsupport w)) : tsupport (pull U f w) ⊆ U ∩ f ⁻¹' tsupport w := closure_minimal support_pull_subset hK.isClosed

lemma pull_local (hU : IsOpen U) (hK : IsCompact (U ∩ f ⁻¹' tsupport w)) (z : ℂ) : (z ∈ U ∧ pull U f w =ᶠ[𝓝 z] w ∘ f) ∨ (z ∉ U ∧ pull U f w =ᶠ[𝓝 z] fun _ => 0) := by
  by_cases hz : z ∈ U
  · exact .inl ⟨hz, by filter_upwards [hU.mem_nhds hz] with y hy using pull_of_mem hy⟩
  · refine .inr ⟨hz, ?_⟩
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz h.1] with y hy
    exact by_contra fun h => hy (support_pull_subset h)

lemma contDiff_pull (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hw : ContDiff ℝ 1 w) (hK : IsCompact (U ∩ f ⁻¹' tsupport w)) : ContDiff ℝ 1 (pull U f w) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases pull_local hU hK z with ⟨hz, h⟩ | ⟨-, h⟩
  · exact (hw.contDiffAt.comp z ((hf.analyticAt (hU.mem_nhds hz)).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq h
  · exact contDiffAt_const.congr_of_eventuallyEq h

lemma norm_fderiv_pull_le (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hw : ContDiff ℝ 1 w) (hK : IsCompact (U ∩ f ⁻¹' tsupport w)) {z : ℂ} (hz : z ∈ U) :
    ‖fderiv ℝ (pull U f w) z‖ ≤ ‖fderiv ℝ w (f z)‖ * ‖deriv f z‖ := by
  rcases pull_local hU hK z with ⟨-, h⟩ | ⟨h, -⟩
  swap
  · exact (h hz).elim
  have h1 : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds hz)
  have h2 : HasFDerivAt f ((fderiv ℂ f z).restrictScalars ℝ) z := h1.hasFDerivAt.restrictScalars ℝ
  rw [h.fderiv_eq, ((hw.differentiable one_ne_zero (f z)).hasFDerivAt.comp z h2).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (le_of_eq ?_)
  rw [ContinuousLinearMap.norm_restrictScalars, norm_deriv_eq_norm_fderiv]

/-- **The energy of the pullback.** -/
lemma energy_pull_le (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hw : ContDiff ℝ 1 w) (hK : IsCompact (U ∩ f ⁻¹' tsupport w)) {d : ℕ}
    (hd : ∀ y : ℂ, {z : ℂ | z ∈ U ∧ f z = y}.encard ≤ d) : energy (pull U f w) ≤ d * energy w := by
  have hm : Measurable fun y => ENNReal.ofReal (‖fderiv ℝ w y‖ ^ 2) := ((hw.continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal
  refine le_trans ?_ (lintegral_deriv_sq_mul_le hU hf hd hm)
  rw [energy, ← lintegral_indicator hU.measurableSet]
  refine lintegral_mono fun z => ?_
  by_cases hz : z ∈ U
  · rw [indicator_of_mem hz, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ (‖fderiv ℝ w (f z)‖ * ‖deriv f z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_pull_le hU hf hw hK hz) 2
      _ = _ := by ring
  · rcases pull_local hU hK z with ⟨h, -⟩ | ⟨-, h⟩
    · exact (hz h).elim
    · rw [h.fderiv_eq]; simp

end Pull

/-- The energy of a product of two functions with values in `[0, 1]`. -/
lemma energy_mul_le {v β : ℂ → ℝ} (hv : Test v) (hβ : Test β) : energy (fun z => β z * v z) ≤ 2 * (energy v + energy β) := by
  have hm : ∀ {g : ℂ → ℝ}, Test g → Measurable fun y => ENNReal.ofReal (‖fderiv ℝ g y‖ ^ 2) := fun hg =>
    ((hg.smooth.continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal
  rw [energy, energy, energy, ← lintegral_add_left (hm hv), ← lintegral_const_mul 2 (by exact (hm hv).add (hm hβ))]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ‖fderiv ℝ (fun z => β z * v z) z‖ ≤ ‖fderiv ℝ v z‖ + ‖fderiv ℝ β z‖ := by
    rw [fderiv_fun_mul (hβ.smooth.differentiable one_ne_zero z) (hv.smooth.differentiable one_ne_zero z)]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg (hβ.nonneg z)]; exact mul_le_of_le_one_left (norm_nonneg _) (hβ.le_one z)
    · rw [norm_smul, Real.norm_of_nonneg (hv.nonneg z)]; exact mul_le_of_le_one_left (norm_nonneg _) (hv.le_one z)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2, sq_nonneg (‖fderiv ℝ v z‖ - ‖fderiv ℝ β z‖)]

/-- **Cauchy and Schwarz for the length of the levels.** -/
lemma lengthInt_sq_le {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (a b : ℝ) (hS : {z | u z ∈ Ioo a b} ⊆ {z | 0 < z.im}) :
    lengthInt u a b ^ 2 ≤ energy u * ∫⁻ z in {z | u z ∈ Ioo a b}, ENNReal.ofReal (1 / z.im ^ 2) := by
  set S : Set ℂ := {z | u z ∈ Ioo a b} with hSd
  have hSm : MeasurableSet S := hu.continuous.measurable measurableSet_Ioo
  have m1 : Measurable fun z => ENNReal.ofReal ‖fderiv ℝ u z‖ := (hu.continuous_fderiv one_ne_zero).norm.measurable.ennreal_ofReal
  have m2 : Measurable fun z : ℂ => ENNReal.ofReal (1 / z.im) := (measurable_const.div Complex.measurable_im).ennreal_ofReal
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two m1.aemeasurable m2.aemeasurable
  have e1 : ∫⁻ z in S, ENNReal.ofReal ‖fderiv ℝ u z‖ ^ (2 : ℝ) ≤ energy u := by
    refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr fun z => ?_))
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]
  have e2 : ∫⁻ z in S, ENNReal.ofReal (1 / z.im) ^ (2 : ℝ) = ∫⁻ z in S, ENNReal.ofReal (1 / z.im ^ 2) := by
    refine setLIntegral_congr_fun hSm fun z hz => ?_
    have hz : 0 < z.im := hS hz
    show ENNReal.ofReal (1 / z.im) ^ (2 : ℝ) = ENNReal.ofReal (1 / z.im ^ 2)
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), one_div_pow]
  have e3 : lengthInt u a b = ∫⁻ z in S, ((fun z => ENNReal.ofReal ‖fderiv ℝ u z‖) * fun z : ℂ => ENNReal.ofReal (1 / z.im)) z := by
    refine lintegral_congr fun z => ?_
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (norm_nonneg _), mul_one_div]
  rw [e2] at h1
  rw [e3]
  refine (pow_le_pow_left₀ zero_le h1 2).trans ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
  exact mul_le_mul_left e1 _

/-- **A test function for `Λ` from two test functions for its image.** -/
theorem exists_test : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ι : Type) [Fintype ι] (a b : ℝ) (c ξ : ι → ℝ) (_ : 0 ≤ a) (_ : ∀ j, 0 ≤ c j) (_ : 0 < a + ∑ j, c j) (Λ Λ' : Set ℂ) (d : ℕ) (v β : ℂ → ℝ),
    IsPreconnected Λ → Λ.Nonempty → Λ ⊆ Λ' → IsOpen Λ' → Λ' ⊆ {z | 0 < z.im} → (∀ w : ℂ, {z : ℂ | z ∈ Λ' ∧ ratMap a b c ξ z = w}.encard ≤ d) →
    Test v → Test β → (∀ z ∈ Λ, v (ratMap a b c ξ z) = 1) → (∀ z ∈ Λ, β (ratMap a b c ξ z) = 1) → IsCompact (Λ' ∩ ratMap a b c ξ ⁻¹' tsupport β) →
    ∃ h : ℂ → ℝ, Test h ∧ (∀ z ∈ Λ, h z = 1) ∧ energy h ≤ C * (1 + d * ((energy v + energy β) * (energy v + (Fintype.card ι + 1) ^ 2)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, H⟩ := exists_ring
  refine ⟨C * 12, ENNReal.mul_ne_top hC (by norm_num), fun ι _ a b c ξ ha hc hne Λ Λ' d v β hΛ hΛn hΛΛ hΛo hΛu hd hv hβ hv1 hβ1 hK => ?_⟩
  set f := ratMap a b c ξ with hf
  have hfd : DifferentiableOn ℂ f Λ' := (differentiableOn_ratMap ha hc).mono hΛu
  set w : ℂ → ℝ := fun z => β z * v z with hw
  have hwd : ContDiff ℝ 1 w := hβ.smooth.mul hv.smooth
  have hwβ : tsupport w ⊆ tsupport β := closure_mono fun z hz h => hz (by show β z * v z = 0; rw [h, zero_mul])
  have hKw : IsCompact (Λ' ∩ f ⁻¹' tsupport w) := by
    have e : Λ' ∩ f ⁻¹' tsupport w = (Λ' ∩ f ⁻¹' tsupport β) ∩ f ⁻¹' tsupport w := by
      ext z
      simp only [mem_inter_iff, mem_preimage]
      exact ⟨fun h => ⟨⟨h.1, hwβ h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [e]
    exact hK.of_isClosed_subset ((hfd.continuousOn.mono inter_subset_left).preimage_isClosed_of_isClosed hK.isClosed (isClosed_tsupport w)) inter_subset_left
  set u := pull Λ' f w with hu
  have hud : ContDiff ℝ 1 u := contDiff_pull hΛo hfd hwd hKw
  have hus := tsupport_pull_subset hKw
  have hd1 : (1 : ℝ≥0∞) ≤ d := by
    obtain ⟨z, hz⟩ := hΛn
    have h0 : {y : ℂ | y ∈ Λ' ∧ f y = f z}.Nonempty := ⟨z, hΛΛ hz, rfl⟩
    have h1 : (1 : ℕ∞) ≤ d := (one_le_encard_iff_nonempty.2 h0).trans (hd (f z))
    exact_mod_cast h1
  obtain ⟨h, h1, h2, h3⟩ := H u hud (hKw.of_isClosed_subset (isClosed_tsupport u) hus) (hus.trans (inter_subset_left.trans hΛu)) (1 / 2) 1 (by norm_num) (by norm_num) Λ hΛ hΛn fun z hz => by
    rw [hu, pull_of_mem (hΛΛ hz)]; show 1 ≤ β (f z) * v (f z); rw [hβ1 z hz, hv1 z hz, one_mul]
  refine ⟨h, h1, h2, h3.trans ?_⟩
  -- the set between the levels
  set S : Set ℂ := {z | u z ∈ Ioo (1 / 2 : ℝ) 1} with hS
  have hSΛ : S ⊆ Λ' := fun z hz => by_contra fun hz' => by
    have h4 : u z = 0 := indicator_of_notMem hz' _
    have h5 : 1 / 2 < u z := hz.1
    linarith
  have hSF : MapsTo f S {y | 1 / 2 ≤ v y} := fun z hz => by
    have h5 : 1 / 2 < u z := hz.1
    rw [hu, pull_of_mem (hSΛ hz)] at h5
    have h6 : 1 / 2 < β (f z) * v (f z) := h5
    show 1 / 2 ≤ v (f z)
    nlinarith [hβ.le_one (f z), hv.nonneg (f z)]
  set N : ℝ≥0∞ := (Fintype.card ι + 1) ^ 2 with hN
  have hev : ENNReal.ofReal (4 / (1 / 2 : ℝ) ^ 2 * ∫ z, ‖fderiv ℝ v z‖ ^ 2) = 16 * energy v := by
    rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal (integrable_energy hv.smooth hv.compact) (Eventually.of_forall fun z => by positivity)]
    norm_num [energy]
  have harea : ∫⁻ z in S, ENNReal.ofReal (1 / z.im ^ 2) ≤ 16 * d * (energy v + N) := by
    refine (area_le_of_multiplicity (b := b) (ξ := ξ) ha hc hne hΛo hΛu hd (hud.continuous.measurable measurableSet_Ioo) hSΛ
      (isClosed_le continuous_const hv.smooth.continuous).measurableSet hSF).trans ?_
    have h7 := area_le_energy hv.smooth hv.compact hv.upper (t := 1 / 2) (by norm_num)
    rw [hev] at h7
    have h8 : ENNReal.ofReal (2 * Real.pi) ≤ 16 := by
      rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num]
      exact ENNReal.ofReal_le_ofReal (by linarith [Real.pi_lt_four])
    calc _ ≤ d * (16 * energy v) + N * 16 := by gcongr
      _ ≤ d * (16 * energy v) + N * 16 * d := add_le_add le_rfl (le_mul_of_one_le_right zero_le hd1)
      _ = _ := by ring
  have hen : energy u ≤ d * (2 * (energy v + energy β)) := (energy_pull_le hΛo hfd hwd hKw hd).trans (by gcongr; exact energy_mul_le hv hβ)
  set R : ℝ≥0∞ := (energy v + energy β) * (energy v + N) with hR
  have hL : lengthInt u (1 / 2) 1 ≤ 6 * (d * R ^ (1 / 2 : ℝ)) := by
    have h9 : lengthInt u (1 / 2) 1 ^ 2 ≤ (6 * (d * R ^ (1 / 2 : ℝ))) ^ 2 := by
      have e : (6 * (d * R ^ (1 / 2 : ℝ))) ^ 2 = 36 * d ^ 2 * R := by
        rw [mul_pow, mul_pow, ← ENNReal.rpow_natCast (R ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul]; norm_num; ring
      rw [e]
      refine (lengthInt_sq_le hud _ _ (hSΛ.trans hΛu)).trans ?_
      calc _ ≤ d * (2 * (energy v + energy β)) * (16 * d * (energy v + N)) := by gcongr
        _ = 32 * (d ^ 2 * R) := by rw [hR]; ring
        _ ≤ 36 * (d ^ 2 * R) := by gcongr; norm_num
        _ = _ := by ring
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h9
  have e5 : ENNReal.ofReal (1 - 1 / 2) = 2⁻¹ := by
    rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  rw [e5, div_eq_mul_inv, inv_inv, mul_assoc C]
  gcongr
  calc 1 + lengthInt u (1 / 2) 1 * 2 ≤ 1 + 6 * (d * R ^ (1 / 2 : ℝ)) * 2 := by gcongr
    _ = 1 + 12 * (d * R ^ (1 / 2 : ℝ)) := by ring
    _ ≤ 12 + 12 * (d * R ^ (1 / 2 : ℝ)) := by gcongr; norm_num
    _ = _ := by ring

/-- **The Covering Lemma** for the maps `ratMap`. If every test function that is `1` on `Λ` has energy at least `X`, `E(v) ≤ E(β) ≤ X / η`, and `X` is large with respect to the number of the poles, then `X ≤ C d² E(v) / η`. -/
theorem covering : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (a b : ℝ) (c ξ : ι → ℝ) (_ : 0 ≤ a) (_ : ∀ j, 0 ≤ c j) (_ : 0 < a + ∑ j, c j) (Λ Λ' : Set ℂ) (d : ℕ) (v β : ℂ → ℝ) (X V B η : ℝ),
    IsPreconnected Λ → Λ.Nonempty → Λ ⊆ Λ' → IsOpen Λ' → Λ' ⊆ {z | 0 < z.im} → (∀ w : ℂ, {z : ℂ | z ∈ Λ' ∧ ratMap a b c ξ z = w}.encard ≤ d) →
    Test v → Test β → (∀ z ∈ Λ, v (ratMap a b c ξ z) = 1) → (∀ z ∈ Λ, β (ratMap a b c ξ z) = 1) → IsCompact (Λ' ∩ ratMap a b c ξ ⁻¹' tsupport β) →
    (∀ h : ℂ → ℝ, Test h → (∀ z ∈ Λ, h z = 1) → ENNReal.ofReal X ≤ energy h) → 0 ≤ V → energy v = ENNReal.ofReal V → energy β = ENNReal.ofReal B → V ≤ B → 0 < η → B ≤ X / η →
    C ≤ X → C * d ^ 2 * (Fintype.card ι + 1) ^ 2 / η ≤ X → X ≤ C * d ^ 2 * V / η := by
  obtain ⟨C₀, hC₀, H⟩ := exists_test
  set K : ℝ := C₀.toReal + 1 with hK
  have hK1 : 1 ≤ K := by have := ENNReal.toReal_nonneg (a := C₀); linarith
  refine ⟨16 * K ^ 2, by positivity, fun ι _ a b c ξ ha hc hne Λ Λ' d v β X V B η hΛ hΛn hΛΛ hΛo hΛu hd hv hβ hv1 hβ1 hKc hX hV hVe hBe hVB hη hBX hX1 hX2 => ?_⟩
  obtain ⟨h, h1, h2, h3⟩ := H ι a b c ξ ha hc hne Λ Λ' d v β hΛ hΛn hΛΛ hΛo hΛu hd hv hβ hv1 hβ1 hKc
  have hX0 : 0 < X := lt_of_lt_of_le (by positivity) hX1
  have hB : 0 ≤ B := hV.trans hVB
  set N : ℝ := (Fintype.card ι + 1) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set R : ℝ := (V + B) * (V + N) with hR
  have hR0 : 0 ≤ R := mul_nonneg (by linarith) (by linarith)
  -- the inequality in real numbers
  have key : X ≤ K * (1 + d * √R) := by
    have h4 := (hX h h1 h2).trans h3
    have e1 : ((energy v + energy β) * (energy v + (Fintype.card ι + 1) ^ 2)) ^ (1 / 2 : ℝ) = ENNReal.ofReal √R := by
      have e : ((Fintype.card ι : ℝ≥0∞) + 1) ^ 2 = ENNReal.ofReal N := by
        rw [hN, ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [e, hVe, hBe, ← ENNReal.ofReal_add hV hB, ← ENNReal.ofReal_add hV hN0, ← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_rpow_of_nonneg hR0 (by norm_num), Real.sqrt_eq_rpow]
    have e2 : C₀ ≤ ENNReal.ofReal K := by rw [← ENNReal.ofReal_toReal hC₀]; exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [e1, ← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)] at h4
    have h5 := h4.trans (mul_le_mul_left e2 _)
    rwa [← ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h5
  have h6 : X ≤ 2 * K * d * √R := by nlinarith
  have h7 : X ^ 2 ≤ 4 * K ^ 2 * d ^ 2 * R := by
    calc X ^ 2 ≤ (2 * K * d * √R) ^ 2 := pow_le_pow_left₀ hX0.le h6 2
      _ = 4 * K ^ 2 * d ^ 2 * √R ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hR0]
  have h8 : R ≤ 2 * (X / η) * (V + N) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have h9 : X ^ 2 ≤ X * (8 * K ^ 2 * d ^ 2 * (V + N) / η) := by
    calc X ^ 2 ≤ 4 * K ^ 2 * d ^ 2 * R := h7
      _ ≤ 4 * K ^ 2 * d ^ 2 * (2 * (X / η) * (V + N)) := mul_le_mul_of_nonneg_left h8 (by positivity)
      _ = _ := by ring
  have h10 : X ≤ 8 * K ^ 2 * d ^ 2 * (V + N) / η := by nlinarith
  have e3 : 8 * K ^ 2 * d ^ 2 * (V + N) / η = (16 * K ^ 2 * d ^ 2 * V / η) / 2 + (16 * K ^ 2 * d ^ 2 * N / η) / 2 := by ring
  linarith

end MLC.Covering
