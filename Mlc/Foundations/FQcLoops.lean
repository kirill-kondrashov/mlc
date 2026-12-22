import Mlc.Foundations.FQcAnnulus
import Mlc.Foundations.FQcSmooth
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Separating curves: the loop width of a ring and its quasi-invariance

For a closed set `G` and `E, F ⊆ G`, `sepFamily G E F` is the family of the simple curves in `G`
whose trace meets the trace of every curve of `Δ(E, F; G)`: the curves that separate `E` from `F`
in `G` (Ahlfors's conjugate family, *Conformal invariants*, ch. 4, §4-5; for a ring it contains the
simple loops that go around the hole). Since it is defined from `Δ(E, F; G)` alone:

* **`IsQCOn.modulus_sepFamily_image_le`**, `IsQCOn.modulus_sepFamily_le_image`: a
  `K`-quasiconformal map changes the modulus (the extremal width of the separating curves) by at most
  the factor `K` in both directions, for every ring `(G, E, F)` in its domain; no smoothing is
  needed for the geometric definition of quasiconformality.
* **`modulus_sepFamily_annulus`**: for the closed round annulus the separating curves have modulus
  `log (R/r) / 2π`, the classical modulus. Lower bound: the circles `|z| = s`, whose length measures
  are at most the repository's `circleCurve s`; upper bound: the metric `1/|z|`, since every
  separating curve meets every radial segment, so `arg` maps it onto `(-π, π)` and its `1/|z|`-length
  is at least `2π` (`two_pi_le_rhoLength`).
* **`modulus_sepFamily_conformal_image`**: for a conformal map `φ` of a neighbourhood of the closed
  annulus, the separating curves of `φ(A)` have modulus `log (R/r)/2π` (conformal invariance).
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research Real

noncomputable section

/-- The simple curves of `G` that meet every curve of `Δ(E, F; G)`. -/
def sepFamily (G E F : Set ℂ) : Set (ℝ → ℂ) :=
  {γ | IsSimpleCurve γ ∧ trace γ ⊆ G ∧ ∀ δ ∈ joinFamily G E F, (trace γ ∩ trace δ).Nonempty}

namespace IsQCOn

variable {U V : Set ℂ} {f g : ℂ → ℂ} {K : ℝ≥0}

/-- A homeomorphism carries a curve of `Δ(E, F; G)` to a curve of `Δ(fE, fF; fG)`. -/
lemma comp_mem_joinFamily (h : IsQCOn U V f g K) {G E F : Set ℂ} (hG : G ⊆ U) {δ : ℝ → ℂ}
    (hδ : δ ∈ joinFamily G E F) : f ∘ δ ∈ joinFamily (f '' G) (f '' E) (f '' F) := by
  obtain ⟨⟨hc, hinj⟩, hT, ⟨a, ha, haE⟩, ⟨b, hb, hbF⟩⟩ := hδ
  refine ⟨⟨h.continuousOn.comp hc fun t ht => hG (hT ⟨t, ht, rfl⟩), fun s hs t ht hst => hinj hs ht
    ?_⟩, ?_, ⟨f a, ?_, mem_image_of_mem f haE⟩, ⟨f b, ?_, mem_image_of_mem f hbF⟩⟩
  · have := congrArg g hst
    simp only [Function.comp_apply] at this
    rwa [h.left_inv _ (hG (hT ⟨s, Ico_subset_Icc_self hs, rfl⟩)),
      h.left_inv _ (hG (hT ⟨t, Ico_subset_Icc_self ht, rfl⟩))] at this
  · rw [trace_comp]; exact image_mono hT
  · rw [trace_comp]; exact mem_image_of_mem f ha
  · rw [trace_comp]; exact mem_image_of_mem f hb

/-- **Quasi-invariance of the width of separating curves**: if `f` maps `G ⊆ U`, `E`, `F` onto
`G'`, `E'`, `F'`, then `M(sep(E', F'; G')) ≤ K · M(sep(E, F; G))`. -/
theorem modulus_sepFamily_image_le (h : IsQCOn U V f g K) {G E F G' E' F' : Set ℂ}
    (hG : G ⊆ U) (hfG : f '' G = G') (hfE : f '' E = E') (hfF : f '' F = F') :
    modulus (sepFamily G' E' F') ≤ K * modulus (sepFamily G E F) := by
  have hG'V : G' ⊆ V := hfG ▸ (image_mono hG).trans (mapsTo_iff_image_subset.1 h.mapsTo)
  have hgG' : g '' G' = G := h.image_inv_of_image hG hfG
  refine le_trans ?_ (h.modulus_image_le _ fun γ hγ => hγ.2.1.trans hG)
  refine modulus_le_of_eqOn fun γ' hγ' => ⟨f ∘ (g ∘ γ'), ⟨g ∘ γ', ?_, rfl⟩, fun t ht => ?_⟩
  · obtain ⟨⟨hc, hinj⟩, hT, hmeet⟩ := hγ'
    have hTV : ∀ t ∈ Icc (0 : ℝ) 1, γ' t ∈ V := fun t ht => hG'V (hT ⟨t, ht, rfl⟩)
    refine ⟨⟨h.continuousOn_inv.comp hc hTV, fun s hs t ht hst => hinj hs ht ?_⟩, ?_, ?_⟩
    · have := congrArg f hst
      simp only [Function.comp_apply] at this
      rwa [h.right_inv _ (hTV s (Ico_subset_Icc_self hs)),
        h.right_inv _ (hTV t (Ico_subset_Icc_self ht))] at this
    · rw [trace_comp, ← hgG']
      exact image_mono hT
    · intro δ hδ
      have hfδ := h.comp_mem_joinFamily (hδ.2.1.trans hG |> fun _ => hG) hδ
      rw [hfG, hfE, hfF] at hfδ
      obtain ⟨w, hw, hw'⟩ := hmeet _ hfδ
      rw [trace_comp] at hw'
      obtain ⟨z, hz, rfl⟩ := hw'
      refine ⟨z, ?_, hz⟩
      rw [trace_comp]
      exact ⟨f z, hw, h.left_inv z (hG (hδ.2.1 hz))⟩
  · simp only [Function.comp_apply]
    exact (h.right_inv _ (hG'V (hγ'.2.1 ⟨t, ht, rfl⟩))).symm

/-- The other half: `M(sep(E, F; G)) ≤ K · M(sep(E', F'; G'))`. -/
theorem modulus_sepFamily_le_image (h : IsQCOn U V f g K) {G E F G' E' F' : Set ℂ}
    (hG : G ⊆ U) (hEG : E ⊆ G) (hFG : F ⊆ G) (hfG : f '' G = G') (hfE : f '' E = E')
    (hfF : f '' F = F') :
    modulus (sepFamily G E F) ≤ K * modulus (sepFamily G' E' F') := by
  have hG'V : G' ⊆ V := hfG ▸ (image_mono hG).trans (mapsTo_iff_image_subset.1 h.mapsTo)
  exact h.symm.modulus_sepFamily_image_le hG'V (h.image_inv_of_image hG hfG)
    (h.image_inv_of_image (hEG.trans hG) hfE) (h.image_inv_of_image (hFG.trans hG) hfF)

end IsQCOn

/-! ### The argument -/

lemma contDiffOn_arg : ContDiffOn ℝ 1 (fun z : ℂ => Complex.arg z) Complex.slitPlane := by
  intro z hz
  have h1 : ContDiffAt ℝ 1 Complex.log z := (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have h2 : ContDiffAt ℝ 1 (fun z => (Complex.log z).im) z :=
    Complex.imCLM.contDiff.contDiffAt.comp z h1
  simp only [Complex.log_im] at h2
  exact h2.contDiffWithinAt

lemma norm_fderiv_arg_le {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ‖fderiv ℝ (fun z : ℂ => Complex.arg z) z‖ ≤ ‖z‖⁻¹ := by
  have hlog : DifferentiableAt ℂ Complex.log z := (Complex.hasDerivAt_log hz).differentiableAt
  have hfun : (fun z : ℂ => Complex.arg z) = fun z => Complex.imCLM (Complex.log z) := by
    funext w; simp [Complex.log_im]
  rw [hfun, fderiv_fun_comp z Complex.imCLM.differentiableAt (hlog.restrictScalars ℝ),
    ContinuousLinearMap.fderiv, fderiv_eq_mulCLM hlog, (Complex.hasStrictDerivAt_log hz).hasDerivAt.deriv]
  calc ‖Complex.imCLM.comp (mulCLM z⁻¹)‖ ≤ ‖Complex.imCLM‖ * ‖mulCLM z⁻¹‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖z‖⁻¹ := by rw [Complex.imCLM_norm, norm_mulCLM, one_mul, norm_inv]

lemma arg_pol {s θ : ℝ} (hs : 0 < s) (hθ : θ ∈ Ioc (-π) π) : Complex.arg (pol (s, θ)) = θ := by
  rw [pol, Complex.arg_real_mul _ hs]
  exact_mod_cast Complex.arg_cos_add_sin_mul_I hθ

/-! ### Separating curves of the round annulus -/

/-- The metric `1/|z|` on the closed annulus `r ≤ |z| ≤ R`. -/
def closedAnnulusMetric (r R : ℝ) : ℂ → ℝ≥0∞ :=
  (closedAnnulus r R).indicator fun z => ENNReal.ofReal ‖z‖⁻¹

lemma measurable_closedAnnulusMetric (r R : ℝ) : Measurable (closedAnnulusMetric r R) :=
  (ENNReal.measurable_ofReal.comp measurable_norm.inv).indicator
    (isClosed_closedAnnulus r R).measurableSet

lemma rhoArea_closedAnnulusMetric {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    rhoArea volume (closedAnnulusMetric r R) =
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (R / r)) := by
  rw [← rhoArea_annulusMetric hr hrR]
  unfold rhoArea
  refine lintegral_congr_ae ?_
  have hnull : volume (sphere (0 : ℂ) r) = 0 := Measure.addHaar_sphere volume 0 r
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with z hz
  rw [mem_sphere_zero_iff_norm] at hz
  simp only [closedAnnulusMetric, annulusMetric, Set.indicator, closedAnnulus, mem_ofPred_eq]
  by_cases h : r < ‖z‖ ∧ ‖z‖ ≤ R
  · rw [ite_eq_left h]
    exact congrArg (· ^ 2) (ite_eq_left ⟨h.1.le, h.2⟩)
  · rw [ite_eq_right h]
    exact congrArg (· ^ 2) (ite_eq_right fun h1 => h ⟨lt_of_le_of_ne h1.1 (Ne.symm hz), h1.2⟩)

/-- **Every separating curve has `1/|z|`-length at least `2π`.** -/
theorem two_pi_le_rhoLength {r R : ℝ} (hr : 0 < r) (hrR : r < R) {γ : ℝ → ℂ}
    (hγ : γ ∈ sepFamily (closedAnnulus r R) (sphere 0 r) (sphere 0 R))
    (hfin : μH[1] (trace γ) ≠ ⊤) :
    ENNReal.ofReal (2 * π) ≤ ∫⁻ z in trace γ, closedAnnulusMetric r R z ∂μH[1] := by
  obtain ⟨⟨hc, -⟩, hT, hmeet⟩ := hγ
  set T := trace γ
  have hTm : MeasurableSet T := measurableSet_trace hc
  have hSm : MeasurableSet Complex.slitPlane := Complex.isOpen_slitPlane.measurableSet
  have hsub : Ioo (-π) π ⊆ (fun z : ℂ => Complex.arg z) '' (T ∩ Complex.slitPlane) := by
    intro θ hθ
    obtain ⟨w, hwT, hwδ⟩ := hmeet _ (radialSeg_mem hr hrR θ).1
    rw [trace_radialSeg hrR] at hwδ
    obtain ⟨s, hs, rfl⟩ := hwδ
    have hs0 : 0 < s := hr.trans_le hs.1
    have harg := arg_pol hs0 ⟨hθ.1, hθ.2.le⟩
    refine ⟨pol (s, θ), ⟨hwT, ?_⟩, harg⟩
    rw [Complex.mem_slitPlane_iff_arg, harg]
    refine ⟨hθ.2.ne, fun h0 => ?_⟩
    have := norm_pol hs0.le θ
    rw [h0, norm_zero] at this
    exact hs0.ne this
  have hcore := hausdorffMeasure_image_le_lintegral Complex.isOpen_slitPlane contDiffOn_arg
    (hTm.inter hSm) inter_subset_right
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  calc ENNReal.ofReal (2 * π) = μH[1] (Ioo (-π) π) := by
        rw [hausdorffMeasure_real, Real.volume_Ioo]; ring_nf
    _ ≤ μH[1] ((fun z : ℂ => Complex.arg z) '' (T ∩ Complex.slitPlane)) := measure_mono hsub
    _ ≤ ∫⁻ z in T ∩ Complex.slitPlane,
          ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => Complex.arg z) z‖ ∂μH[1] := hcore
    _ ≤ ∫⁻ z in T ∩ Complex.slitPlane, closedAnnulusMetric r R z ∂μH[1] := by
        refine setLIntegral_mono' (hTm.inter hSm) fun z hz => ?_
        rw [closedAnnulusMetric, Set.indicator_of_mem (hT hz.1)]
        exact ENNReal.ofReal_le_ofReal (norm_fderiv_arg_le hz.2)
    _ ≤ ∫⁻ z in T, closedAnnulusMetric r R z ∂μH[1] :=
        lintegral_mono_set inter_subset_left

/-- The circle `|z| = s`, run through once from the angle `π` to `-π`. -/
def circleLoop' (s : ℝ) (t : ℝ) : ℂ := pol (s, π - 2 * π * t)

lemma trace_circleLoop' {s : ℝ} (hs : 0 < s) : trace (circleLoop' s) = sphere 0 s := by
  ext w
  constructor
  · rintro ⟨t, -, rfl⟩
    rw [mem_sphere_zero_iff_norm, circleLoop', norm_pol hs.le]
  · intro hw
    rw [mem_sphere_zero_iff_norm] at hw
    refine ⟨(π - Complex.arg w) / (2 * π), ⟨?_, ?_⟩, ?_⟩
    · have := Complex.arg_le_pi w
      have := Real.pi_pos
      exact div_nonneg (by linarith) (by positivity)
    · have := Complex.neg_pi_lt_arg w
      rw [div_le_one (by positivity)]
      linarith
    · have hpi : π - 2 * π * ((π - Complex.arg w) / (2 * π)) = Complex.arg w := by
        field_simp; ring
      rw [circleLoop', hpi, pol, ← hw]
      exact_mod_cast Complex.norm_mul_cos_add_sin_mul_I w

lemma hasDerivAt_pol_right (s θ : ℝ) :
    HasDerivAt (fun θ : ℝ => pol (s, θ)) (pol (s, θ + π / 2)) θ := by
  have hc : HasDerivAt (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ)) ((-Real.sin θ : ℝ) : ℂ) θ :=
    (Real.hasDerivAt_cos θ).ofReal_comp
  have hs : HasDerivAt (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ)) ((Real.cos θ : ℝ) : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have h := ((hc.add (hs.mul_const Complex.I)).const_mul (s : ℂ))
  unfold pol
  convert h using 1
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- The length measure of the circle is at most the repository's `circleCurve`. -/
lemma curveMeasure_circleLoop'_le {s : ℝ} (hs : 0 < s) :
    curveMeasure (circleLoop' s) ≤ circleCurve s := by
  have hF : ContDiff ℝ 1 fun θ : ℝ => pol (s, θ) := by
    have : (fun θ : ℝ => pol (s, θ)) = fun θ => (s : ℂ) * (Complex.ofRealCLM (Real.cos θ) +
        Complex.ofRealCLM (Real.sin θ) * Complex.I) := by
      funext θ; simp [pol]
    rw [this]
    exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).add
      ((Complex.ofRealCLM.contDiff.comp Real.contDiff_sin).mul contDiff_const))
  have hsph : sphere (0 : ℂ) s ⊆ (fun θ : ℝ => pol (s, θ)) '' Ioo (-π) π ∪ {pol (s, π)} := by
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    rcases (Complex.arg_le_pi w).lt_or_eq with h | h
    · left
      refine ⟨Complex.arg w, ⟨Complex.neg_pi_lt_arg w, h⟩, ?_⟩
      simp only [pol]
      rw [← hw]
      exact_mod_cast Complex.norm_mul_cos_add_sin_mul_I w
    · right
      rw [mem_singleton_iff, ← h]
      simp only [pol]
      rw [← hw]
      exact_mod_cast (Complex.norm_mul_cos_add_sin_mul_I w).symm
  have hcore := restrict_image_le_map_withDensity (E := ℝ) (F := ℂ) isOpen_univ hF.contDiffOn
    hF.continuous.measurable (measurableSet_Ioo (a := -π) (b := π)) (subset_univ _)
    (by rw [hausdorffMeasure_real, Real.volume_Ioo]; exact ofReal_ne_top)
  have hdens : ∀ θ, ENNReal.ofReal ‖fderiv ℝ (fun θ : ℝ => pol (s, θ)) θ‖ = ENNReal.ofReal s := by
    intro θ
    rw [← norm_deriv_eq_norm_fderiv, (hasDerivAt_pol_right s θ).deriv, norm_pol hs.le]
  have hae : AEMeasurable (fun θ : ℝ => pol (s, θ)) (volume.restrict (Ioo (-π) π)) :=
    (measurable_pol_right s).aemeasurable
  simp only [hdens, hausdorffMeasure_real, withDensity_const, Measure.map_smul _ hae] at hcore
  have := Measure.nullSingletonClass_hausdorff ℂ one_pos
  calc curveMeasure (circleLoop' s) = μH[1].restrict (sphere 0 s) := by
        rw [curveMeasure, trace_circleLoop' hs]
    _ ≤ μH[1].restrict ((fun θ : ℝ => pol (s, θ)) '' Ioo (-π) π ∪ {pol (s, π)}) :=
        Measure.restrict_mono hsph le_rfl
    _ ≤ μH[1].restrict ((fun θ : ℝ => pol (s, θ)) '' Ioo (-π) π) +
          μH[1].restrict {pol (s, π)} := Measure.restrict_union_le _ _
    _ = μH[1].restrict ((fun θ : ℝ => pol (s, θ)) '' Ioo (-π) π) := by
        rw [Measure.restrict_eq_zero.2 (measure_singleton _), add_zero]
    _ ≤ circleCurve s := hcore

lemma circleLoop'_mem {r R s : ℝ} (hr : 0 < r) (hs : s ∈ Ioc r R) :
    circleLoop' s ∈ sepFamily (closedAnnulus r R) (sphere 0 r) (sphere 0 R) ∧
      IsRectifiable (circleLoop' s) := by
  have hs0 : 0 < s := hr.trans hs.1
  have hsimple : IsSimpleCurve (circleLoop' s) := by
    refine ⟨(continuous_pol.comp (continuous_const.prodMk (by fun_prop))).continuousOn,
      fun a ha b hb hab => ?_⟩
    have hθ : ∀ t ∈ Ico (0 : ℝ) 1, π - 2 * π * t ∈ Ioc (-π) π := fun t ht => by
      have := Real.pi_pos
      constructor <;> nlinarith [ht.1, ht.2]
    have h1 := congrArg Complex.arg hab
    simp only [circleLoop'] at h1
    rw [arg_pol hs0 (hθ a ha), arg_pol hs0 (hθ b hb)] at h1
    have := Real.pi_pos
    nlinarith
  refine ⟨⟨hsimple, ?_, fun δ hδ => ?_⟩, hsimple, ?_⟩
  · rw [trace_circleLoop' hs0]
    intro w hw
    rw [mem_sphere_zero_iff_norm] at hw
    exact ⟨hw ▸ hs.1.le, hw ▸ hs.2⟩
  · obtain ⟨⟨hc, -⟩, hT, ⟨a, ha, haE⟩, ⟨b, hb, hbF⟩⟩ := hδ
    rw [mem_sphere_zero_iff_norm] at haE hbF
    have hconn : IsPreconnected ((fun z : ℂ => ‖z‖) '' trace δ) :=
      (isConnected_trace hc).isPreconnected.image _ continuous_norm.continuousOn
    have := hconn.Icc_subset (mem_image_of_mem (fun z : ℂ => ‖z‖) ha)
      (mem_image_of_mem (fun z : ℂ => ‖z‖) hb)
    rw [haE, hbF] at this
    obtain ⟨w, hw, hws⟩ := this ⟨hs.1.le, hs.2⟩
    refine ⟨w, ?_, hw⟩
    rw [trace_circleLoop' hs0, mem_sphere_zero_iff_norm]
    exact hws
  · have h := curveMeasure_circleLoop'_le hs0
    have h1 : μH[1] (trace (circleLoop' s)) = curveMeasure (circleLoop' s) univ := by
      rw [curveMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [h1]
    refine ne_top_of_le_ne_top ?_ (Measure.le_iff'.1 h univ)
    rw [circleCurve, smul_apply, Measure.map_apply (measurable_pol_right s)
      MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Real.volume_Ioo, smul_eq_mul]
    exact mul_ne_top ofReal_ne_top ofReal_ne_top

/-- **The loop modulus of the round annulus**: the separating curves of `r ≤ |z| ≤ R` have
modulus `log (R/r) / 2π`. -/
theorem modulus_sepFamily_annulus {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    modulus (sepFamily (closedAnnulus r R) (sphere 0 r) (sphere 0 R)) =
      ENNReal.ofReal (Real.log (R / r) / (2 * π)) := by
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  set Λ := curveMeasure '' {γ | γ ∈ sepFamily (closedAnnulus r R) (sphere 0 r) (sphere 0 R) ∧
    IsRectifiable γ} with hΛ
  have hlow : ENNReal.ofReal (2 * π / Real.log (R / r)) ≤ extLength volume Λ := by
    have harea := rhoArea_closedAnnulusMetric hr hrR.le
    refine le_trans ?_ (ratio_le_extLength (measurable_closedAnnulusMetric r R) ?_)
    · have hmin : ENNReal.ofReal (2 * π) ≤ minLength (closedAnnulusMetric r R) Λ := by
        refine le_minLength fun μ hμ => ?_
        obtain ⟨γ, ⟨hγ, hrect⟩, rfl⟩ := hμ
        exact two_pi_le_rhoLength hr hrR hγ hrect.2
      rw [harea]
      calc ENNReal.ofReal (2 * π / Real.log (R / r))
          = ENNReal.ofReal (2 * π) ^ 2 /
              (ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (R / r))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
              ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            field_simp
        _ ≤ minLength (closedAnnulusMetric r R) Λ ^ 2 /
              (ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (R / r))) := by gcongr
    · rw [harea]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hup : extLength volume Λ ≤ ENNReal.ofReal (2 * π / Real.log (R / r)) := by
    rw [← extLength_circleFamily hr hrR]
    refine extLength_mono fun μ hμ => ?_
    obtain ⟨s, hs, rfl⟩ := hμ
    exact ⟨_, ⟨circleLoop' s, circleLoop'_mem hr hs, rfl⟩,
      curveMeasure_circleLoop'_le (hr.trans hs.1)⟩
  have heq := le_antisymm hup hlow
  unfold modulus extWidth
  rw [← hΛ, heq, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp

/-- **Conformal invariance of the loop modulus of an annulus**: if `φ` is a holomorphic bijection
of an open set `U ⊇ {r ≤ |z| ≤ R}` onto `V` with holomorphic inverse, the separating curves of the
ring `φ(A)` (between `φ(|z| = r)` and `φ(|z| = R)`) have modulus `log (R/r) / 2π`. -/
theorem modulus_sepFamily_conformal_image {U V : Set ℂ} {φ ψ : ℂ → ℂ} (hU : IsOpen U)
    (hV : IsOpen V) (hφ : DifferentiableOn ℂ φ U) (hψ : DifferentiableOn ℂ ψ V)
    (hφm : MapsTo φ U V) (hψm : MapsTo ψ V U) (hψφ : ∀ z ∈ U, ψ (φ z) = z)
    (hφψ : ∀ w ∈ V, φ (ψ w) = w) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hA : closedAnnulus r R ⊆ U) :
    modulus (sepFamily (φ '' closedAnnulus r R) (φ '' sphere 0 r) (φ '' sphere 0 R)) =
      ENNReal.ofReal (Real.log (R / r) / (2 * π)) := by
  have h := IsQCOn.of_holomorphic hU hV hφ hψ hφm hψm hψφ hφψ
  have hin : sphere (0 : ℂ) r ⊆ closedAnnulus r R := fun z hz =>
    ⟨(mem_sphere_zero_iff_norm.1 hz).ge, (mem_sphere_zero_iff_norm.1 hz).le.trans hrR.le⟩
  have hout : sphere (0 : ℂ) R ⊆ closedAnnulus r R := fun z hz =>
    ⟨hrR.le.trans (mem_sphere_zero_iff_norm.1 hz).ge, (mem_sphere_zero_iff_norm.1 hz).le⟩
  have h1 := h.modulus_sepFamily_image_le (E := sphere 0 r) (F := sphere 0 R) hA rfl rfl rfl
  have h2 := h.modulus_sepFamily_le_image (G' := φ '' closedAnnulus r R) hA hin hout rfl rfl rfl
  rw [ENNReal.coe_one, one_mul] at h1 h2
  rw [← modulus_sepFamily_annulus hr hrR]
  exact le_antisymm h1 h2

end

end MLC.Foundations.Qc
