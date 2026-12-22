import Mlc.Foundations.FQcGrotzsch
import Mlc.Research.AnnulusModulus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The modulus of a round annulus and its quasiconformal distortion

For `0 < r < R`, the family `Δ(|z| = r, |z| = R; r ≤ |z| ≤ R)` of the simple curves of the closed
annulus that join its boundary circles has modulus `2π / log (R/r)` (`modulus_annulusFamily`;
Ahlfors, *Lectures on quasiconformal mappings*, ch. I, §D; Väisälä, Ex. 7.5).

* Lower bound for the extremal length: the metric `1/|z|` of `Mlc/Research/AnnulusModulus.lean`
  (area `2π log (R/r)`); every curve of the family has `ρ`-length at least `log (R/r)`, because
  `z ↦ log |z|` stretches lengths by at most `1/|z|` (`hausdorffMeasure_image_le_lintegral`) and maps
  the connected trace onto a set containing `[log r, log R]` (`log_le_rhoLength_annulusMetric`).
* Upper bound: the radial segments, whose length measures are the curves `radialCurve` of the
  repository, where their extremal length `log (R/r) / 2π` is computed.

**Quasiconformal distortion of annuli** (`qc_annulus`): a `K`-quasiconformal map that takes the
closed annulus `A = {r ≤ |z| ≤ R}` onto `A' = {r' ≤ |z| ≤ R'}`, inner circle to inner circle and
outer circle to outer circle, satisfies `mod A / K ≤ mod A' ≤ K mod A` with
`mod A = log (R/r) / 2π`.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research Real

noncomputable section

/-- The closed round annulus `r ≤ |z| ≤ R`. -/
def closedAnnulus (r R : ℝ) : Set ℂ := {z | r ≤ ‖z‖ ∧ ‖z‖ ≤ R}

/-- The simple curves of the closed annulus that join its two boundary circles. -/
def annulusFamily (r R : ℝ) : Set (ℝ → ℂ) :=
  joinFamily (closedAnnulus r R) (sphere 0 r) (sphere 0 R)

lemma isClosed_closedAnnulus (r R : ℝ) : IsClosed (closedAnnulus r R) :=
  (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

/-- `log |z|` is `C¹` away from the origin. -/
lemma contDiffOn_logNorm : ContDiffOn ℝ 1 (fun z : ℂ => Real.log ‖z‖) {0}ᶜ := fun z hz =>
  ((contDiffAt_norm ℝ (by simpa using hz)).log (norm_ne_zero_iff.2 (by simpa using hz))).contDiffWithinAt

/-- The derivative of `log |z|` has norm at most `1/|z|`. -/
lemma norm_fderiv_logNorm_le {z : ℂ} (hz : z ≠ 0) :
    ‖fderiv ℝ (fun z : ℂ => Real.log ‖z‖) z‖ ≤ ‖z‖⁻¹ := by
  have hd : DifferentiableAt ℝ (fun w : ℂ => ‖w‖) z :=
    (contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero
  have h := hd.hasFDerivAt.log (norm_ne_zero_iff.2 hz)
  rw [h.fderiv, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (norm_pos_iff.2 hz))]
  have h1 : ‖fderiv ℝ (fun w : ℂ => ‖w‖) z‖ ≤ (1 : ℝ≥0) :=
    norm_fderiv_le_of_lipschitz ℝ (f := fun w : ℂ => ‖w‖) (by exact lipschitzWith_one_norm (E := ℂ))
  calc ‖z‖⁻¹ * ‖fderiv ℝ (fun w : ℂ => ‖w‖) z‖ ≤ ‖z‖⁻¹ * 1 := by
        gcongr; exact_mod_cast h1
    _ = ‖z‖⁻¹ := mul_one _

/-- **Every curve joining the boundary circles has `ρ`-length at least `log (R/r)`** for the
metric `1/|z|` of the annulus. -/
theorem log_le_rhoLength_annulusMetric {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) {γ : ℝ → ℂ}
    (hγ : γ ∈ annulusFamily r R) (hfin : μH[1] (trace γ) ≠ ⊤) :
    ENNReal.ofReal (Real.log (R / r)) ≤ ∫⁻ z in trace γ, annulusMetric r R z ∂μH[1] := by
  obtain ⟨⟨hc, -⟩, hT, ⟨a, ha, haE⟩, ⟨b, hb, hbF⟩⟩ := hγ
  set T := trace γ
  set L : ℂ → ℝ := fun z => Real.log ‖z‖ with hL
  set A' : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ ≤ R} with hA'
  have hA'm : MeasurableSet A' :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_le measurable_norm measurable_const)
  have hTm : MeasurableSet T := measurableSet_trace hc
  have hT0 : T ⊆ {0}ᶜ := fun z hz hz0 => by
    have := (hT hz).1
    rw [mem_singleton_iff.1 hz0, norm_zero] at this
    linarith
  rw [mem_sphere_zero_iff_norm] at haE hbF
  -- the image of the trace under `log |z|` contains `[log r, log R]`
  have hconn : IsPreconnected (L '' T) :=
    (isConnected_trace hc).isPreconnected.image _ fun z hz =>
      (contDiffOn_logNorm.continuousOn z (hT0 hz)).mono hT0 |>.mono (subset_refl _)
  have hsub : Icc (Real.log r) (Real.log R) ⊆ L '' T := by
    have := hconn.Icc_subset (mem_image_of_mem L ha) (mem_image_of_mem L hb)
    simpa [hL, haE, hbF] using this
  have hcover : L '' T ⊆ L '' (T ∩ A') ∪ {Real.log r} := by
    rintro _ ⟨z, hz, rfl⟩
    rcases (hT hz).1.eq_or_lt with h | h
    · right; simp [hL, ← h]
    · left; exact ⟨z, ⟨hz, h, (hT hz).2⟩, rfl⟩
  have hcore := hausdorffMeasure_image_le_lintegral isOpen_compl_singleton contDiffOn_logNorm
    (hTm.inter hA'm) (inter_subset_left.trans hT0)
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_left))
  have hlog : Real.log (R / r) = Real.log R - Real.log r :=
    Real.log_div (by linarith) hr.ne'
  calc ENNReal.ofReal (Real.log (R / r)) = μH[1] (Icc (Real.log r) (Real.log R)) := by
        rw [hausdorffMeasure_real, Real.volume_Icc, hlog]
    _ ≤ μH[1] (L '' (T ∩ A') ∪ {Real.log r}) := measure_mono (hsub.trans hcover)
    _ ≤ μH[1] (L '' (T ∩ A')) + μH[1] ({Real.log r} : Set ℝ) := measure_union_le _ _
    _ = μH[1] (L '' (T ∩ A')) := by rw [hausdorffMeasure_real, measure_singleton, add_zero]
    _ ≤ ∫⁻ z in T ∩ A', ENNReal.ofReal ‖fderiv ℝ L z‖ ∂μH[1] := hcore
    _ ≤ ∫⁻ z in T ∩ A', ENNReal.ofReal ‖z‖⁻¹ ∂μH[1] := by
        refine setLIntegral_mono' (hTm.inter hA'm) fun z hz => ENNReal.ofReal_le_ofReal ?_
        exact norm_fderiv_logNorm_le (by simpa using hT0 hz.1)
    _ = ∫⁻ z in T, annulusMetric r R z ∂μH[1] := by
        have : annulusMetric r R = A'.indicator fun z => ENNReal.ofReal ‖z‖⁻¹ := by
          funext z
          simp only [annulusMetric, Set.indicator, hA', mem_ofPred_eq]
        rw [this, lintegral_indicator hA'm, Measure.restrict_restrict hA'm, inter_comm]

/-- The radial segment `t ↦ (r + t (R - r)) e^{iθ}`. -/
def radialSeg (r R θ : ℝ) (t : ℝ) : ℂ := pol (r + t * (R - r), θ)

lemma isometry_pol_left (θ : ℝ) : Isometry fun s : ℝ => pol (s, θ) := by
  refine Isometry.of_dist_eq fun a b => ?_
  have hu : ‖pol (1, θ)‖ = 1 := norm_pol zero_le_one θ
  have : pol (a, θ) - pol (b, θ) = ((a - b : ℝ) : ℂ) * pol (1, θ) := by
    simp only [pol]; push_cast; ring
  rw [Complex.dist_eq, this, norm_mul, hu, mul_one, Complex.norm_real, Real.dist_eq,
    Real.norm_eq_abs]

lemma trace_radialSeg {r R : ℝ} (hrR : r < R) (θ : ℝ) :
    trace (radialSeg r R θ) = (fun s : ℝ => pol (s, θ)) '' Icc r R := by
  have hw : 0 < R - r := sub_pos.2 hrR
  ext z
  simp only [trace, radialSeg, mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨r + t * (R - r), ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨s, ⟨h0, h1⟩, rfl⟩
    refine ⟨(s - r) / (R - r), ⟨div_nonneg (by linarith) hw.le, ?_⟩, ?_⟩
    · rw [div_le_one hw]; linarith
    · congr 2
      field_simp
      ring

lemma curveMeasure_radialSeg {r R : ℝ} (hrR : r < R) (θ : ℝ) :
    curveMeasure (radialSeg r R θ) = radialCurve r R θ := by
  have hm : Measurable fun s : ℝ => pol (s, θ) := measurable_pol_left θ
  ext S hS
  rw [curveMeasure, Measure.restrict_apply hS, radialCurve, Measure.map_apply hm hS,
    Measure.restrict_apply (hm hS), trace_radialSeg hrR, inter_comm, ← image_inter_preimage,
    (isometry_pol_left θ).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    inter_comm]
  exact measure_congr (ae_eq_set_inter (by rfl) Ioc_ae_eq_Icc.symm)

lemma radialSeg_mem {r R : ℝ} (hr : 0 < r) (hrR : r < R) (θ : ℝ) :
    radialSeg r R θ ∈ annulusFamily r R ∧ IsRectifiable (radialSeg r R θ) := by
  have hw : 0 < R - r := sub_pos.2 hrR
  have hsimple : IsSimpleCurve (radialSeg r R θ) := by
    refine ⟨?_, fun s _ t _ hst => ?_⟩
    · exact (continuous_pol.comp (by fun_prop : Continuous fun t : ℝ =>
        (r + t * (R - r), θ))).continuousOn
    · have := (isometry_pol_left θ).injective hst
      have h2 : s * (R - r) = t * (R - r) := by linarith
      exact mul_right_cancel₀ hw.ne' h2
  refine ⟨⟨hsimple, ?_, ?_, ?_⟩, hsimple, ?_⟩
  · rw [trace_radialSeg hrR]
    rintro _ ⟨s, ⟨h0, h1⟩, rfl⟩
    rw [closedAnnulus, mem_ofPred_eq, norm_pol (hr.le.trans h0)]
    exact ⟨h0, h1⟩
  · refine ⟨radialSeg r R θ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩
    rw [mem_sphere_zero_iff_norm, radialSeg, zero_mul, add_zero, norm_pol hr.le]
  · refine ⟨radialSeg r R θ 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_⟩
    rw [mem_sphere_zero_iff_norm, radialSeg, one_mul, add_sub_cancel, norm_pol (hr.trans hrR).le]
  · rw [trace_radialSeg hrR, (isometry_pol_left θ).hausdorffMeasure_image (Or.inl zero_le_one),
      hausdorffMeasure_real, Real.volume_Icc]
    exact ofReal_ne_top

/-- **The modulus of the round annulus**: the simple curves of `r ≤ |z| ≤ R` that join its boundary
circles have modulus `2π / log (R/r)`. -/
theorem modulus_annulusFamily {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    modulus (annulusFamily r R) = ENNReal.ofReal (2 * π / Real.log (R / r)) := by
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  set Λ := curveMeasure '' {γ | γ ∈ annulusFamily r R ∧ IsRectifiable γ} with hΛ
  have hlow : ENNReal.ofReal (Real.log (R / r) / (2 * π)) ≤ extLength volume Λ := by
    have harea := rhoArea_annulusMetric hr hrR.le
    refine le_trans ?_ (ratio_le_extLength (measurable_annulusMetric r R) ?_)
    · have hmin : ENNReal.ofReal (Real.log (R / r)) ≤ minLength (annulusMetric r R) Λ := by
        refine le_minLength fun μ hμ => ?_
        obtain ⟨γ, ⟨hγ, hrect⟩, rfl⟩ := hμ
        exact log_le_rhoLength_annulusMetric hr hrR.le hγ hrect.2
      rw [harea]
      calc ENNReal.ofReal (Real.log (R / r) / (2 * π))
          = ENNReal.ofReal (Real.log (R / r)) ^ 2 /
              (ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (R / r))) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow hlog.le,
              ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            field_simp
        _ ≤ minLength (annulusMetric r R) Λ ^ 2 /
              (ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (R / r))) := by gcongr
    · rw [harea]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hup : extLength volume Λ ≤ ENNReal.ofReal (Real.log (R / r) / (2 * π)) := by
    rw [← extLength_radialFamily hr hrR]
    refine extLength_mono fun μ hμ => ?_
    obtain ⟨θ, rfl⟩ := hμ
    exact ⟨_, ⟨radialSeg r R θ, radialSeg_mem hr hrR θ, rfl⟩, (curveMeasure_radialSeg hrR θ).le⟩
  have heq := le_antisymm hup hlow
  unfold modulus extWidth
  rw [← hΛ, heq, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp

/-- **Quasiconformal distortion of round annuli.** A `K`-quasiconformal map that takes the closed
annulus `r ≤ |z| ≤ R` onto `r' ≤ |z| ≤ R'`, the inner circle onto the inner circle and the outer
circle onto the outer circle, satisfies `log (R/r) ≤ K log (R'/r')` and
`log (R'/r') ≤ K log (R/r)`: `mod A / K ≤ mod (f A) ≤ K mod A`. -/
theorem qc_annulus {U V : Set ℂ} {f g : ℂ → ℂ} {K : ℝ≥0} (h : IsQCOn U V f g K)
    {r R r' R' : ℝ} (hr : 0 < r) (hrR : r < R) (hr' : 0 < r') (hrR' : r' < R')
    (hA : closedAnnulus r R ⊆ U) (hfA : f '' closedAnnulus r R = closedAnnulus r' R')
    (hfin : f '' sphere 0 r = sphere 0 r') (hfout : f '' sphere 0 R = sphere 0 R') :
    Real.log (R / r) ≤ K * Real.log (R' / r') ∧ Real.log (R' / r') ≤ K * Real.log (R / r) := by
  have hL : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  have hL' : 0 < Real.log (R' / r') := Real.log_pos ((one_lt_div hr').2 hrR')
  have hin : sphere (0 : ℂ) r ⊆ U := fun z hz =>
    hA ⟨(mem_sphere_zero_iff_norm.1 hz).ge, (mem_sphere_zero_iff_norm.1 hz).le.trans hrR.le⟩
  have hout : sphere (0 : ℂ) R ⊆ U := fun z hz =>
    hA ⟨hrR.le.trans (mem_sphere_zero_iff_norm.1 hz).ge, (mem_sphere_zero_iff_norm.1 hz).le⟩
  have h1 := h.modulus_joinFamily_image_le hA hin hout hfA hfin hfout
  have h2 := h.modulus_joinFamily_le_image hA hin hout hfA hfin hfout
  change modulus (annulusFamily _ _) ≤ _ * modulus (annulusFamily _ _) at h1 h2
  rw [modulus_annulusFamily hr hrR, modulus_annulusFamily hr' hrR'] at h1 h2
  rw [ofReal_le_coe_mul_ofReal_iff (by positivity)] at h1 h2
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have key : ∀ {L L' : ℝ}, 0 < L → 0 < L' → 2 * π / L' ≤ K * (2 * π / L) → L ≤ K * L' := by
    intro L L' hL hL' hle
    have h3 := mul_le_mul_of_nonneg_right hle (mul_pos hL hL').le
    have e1 : 2 * π / L' * (L * L') = 2 * π * L := by field_simp
    have e2 : K * (2 * π / L) * (L * L') = 2 * π * (K * L') := by field_simp
    rw [e1, e2] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  exact ⟨key hL hL' h1, key hL' hL h2⟩

end

end MLC.Foundations.Qc
