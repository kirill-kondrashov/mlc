import MlcUnconditional.ExpLift
import MlcUnconditional.QcLocal
import MlcUnconditional.JoinTools

/-!
# Quasiconformality near a point

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "All levels", the bookkeeping of the dilatation. No code of Kurik, no result of Jaswal.

* `QcAt k T z`: near `z` the map `T` agrees with a quasiconformal map of the plane, and its dilatation there is at most `k`.
* `QcAt.comp`, `QcAt.mono`, `qcAt_of_holo`, `qcAt_of_qc`.
* **`geometric_of_qcAt`**: a homeomorphism of the plane that has this property at every point is quasiconformal.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped ComplexConjugate

namespace MLC.Qc

noncomputable section

/-- **Quasiconformality near a point.** -/
def QcAt (k : ℝ) (T : ℂ → ℂ) (z : ℂ) : Prop :=
  ∃ (g : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic g b ∧ T =ᶠ[𝓝 z] g ∧ ∃ U ∈ 𝓝 z, ∀ᵐ w, w ∈ U → ‖dzbar g w‖ ≤ k * ‖dz g w‖

lemma QcAt.congr {k : ℝ} {T T' : ℂ → ℂ} {z : ℂ} (h : QcAt k T z) (e : T' =ᶠ[𝓝 z] T) : QcAt k T' z := by
  obtain ⟨g, b, h1, h2, h3⟩ := h; exact ⟨g, b, h1, e.trans h2, h3⟩

lemma QcAt.mono {k k' : ℝ} {T : ℂ → ℂ} {z : ℂ} (h : QcAt k T z) (hk : k ≤ k') : QcAt k' T z := by
  obtain ⟨g, b, h1, h2, U, hU, h3⟩ := h
  exact ⟨g, b, h1, h2, U, hU, h3.mono fun w hw hwU => (hw hwU).trans (by gcongr)⟩

lemma QcAt.continuousAt {k : ℝ} {T : ℂ → ℂ} {z : ℂ} (h : QcAt k T z) : ContinuousAt T z := by
  obtain ⟨g, b, h1, h2, -⟩ := h; exact h1.1.1.continuous.continuousAt.congr h2.symm

lemma qcAt_of_qc {k : ℝ} (hk : 0 ≤ k) {T : ℂ → ℂ} {b : BeltramiCoeff} (h : IsQCAnalytic T b) (hb : b.normInf ≤ k) (z : ℂ) : QcAt k T z := by
  refine ⟨T, b, h, .rfl, univ, univ_mem, ?_⟩
  filter_upwards [h.2.2, ae_norm_le hk hb] with w h1 h2 _
  rw [h1, norm_mul]; gcongr

lemma qcAt_of_geometric {Q : ℝ} {T : ℂ → ℂ} (h : IsQCGeometric T Q) (z : ℂ) : QcAt ((Q - 1) / (Q + 1)) T z := by
  obtain ⟨b, h1, h2⟩ := isQCAnalytic_of_isQCGeometric h.1 h
  exact qcAt_of_qc (div_nonneg (by linarith [h.1]) (by linarith [h.1])) h2 h1 z

lemma qcAt_of_holo {T : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ T z) (hd : deriv T z ≠ 0) : QcAt 0 T z := by
  obtain ⟨H, b, h1, h2⟩ := exists_global_holo h hd
  obtain ⟨U, hU, hTU⟩ := h.exists_mem_nhds_analyticOnNhd
  obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 (inter_mem hU h2)
  refine ⟨H, b, h1, h2.symm, V, hVo.mem_nhds hzV, .of_forall fun w hw => ?_⟩
  have e : H =ᶠ[𝓝 w] T := by filter_upwards [hVo.mem_nhds hw] with u hu using (hV hu).2
  have d : DifferentiableAt ℂ H w := (hTU w (hV hw).1).differentiableAt.congr_of_eventuallyEq e
  have h3 : dzbar H w = 0 := (dz_of_hasFDerivAt (a := deriv H w) (b := 0) (d.hasDerivAt.hasFDerivAt.restrictScalars ℝ) fun v => by simp [mul_comm]).2
  rw [h3, norm_zero, zero_mul]

/-- The dilatation of a composition at a point. -/
lemma dil_comp {F H : ℂ → ℂ} {k k' : ℝ} {z : ℂ} (hk0 : 0 ≤ k) (hk : k < 1) (hk0' : 0 ≤ k') (hk' : k' < 1) (dF : DifferentiableAt ℝ F (H z)) (dH : DifferentiableAt ℝ H z) (nF : dz F (H z) ≠ 0) (nH : dz H z ≠ 0) (lF : ‖dzbar F (H z)‖ ≤ k' * ‖dz F (H z)‖) (lH : ‖dzbar H z‖ ≤ k * ‖dz H z‖) :
    ‖dzbar (F ∘ H) z‖ ≤ compBound k k' * ‖dz (F ∘ H) z‖ := by
  obtain ⟨c1, c2⟩ := dz_comp dF dH
  set p := dz F (H z) with hp
  set ν := dzbar F (H z) / p with hν
  have hν' : dzbar F (H z) = p * ν := (mul_div_cancel₀ _ nF).symm
  have hνk : ‖ν‖ ≤ k' := by rw [hν, norm_div, div_le_iff₀ (norm_pos_iff.mpr nF)]; exact lF
  obtain ⟨h1, h2⟩ := one_sub_normSq_pull nH lH hk0 hk (hνk.trans_lt hk')
  rw [hν'] at c1 c2
  have e1 : dz (F ∘ H) z = p * (dz H z + ν * conj (dzbar H z)) := by rw [c1]; ring
  have e2 : dzbar (F ∘ H) z = p * (dzbar H z + ν * conj (dz H z)) := by rw [c2]; ring
  have hne : dz (F ∘ H) z ≠ 0 := by rw [e1]; exact mul_ne_zero nF h1
  rw [← div_le_iff₀ (norm_pos_iff.mpr hne), ← norm_div, e1, e2, mul_div_mul_left _ _ nF]
  refine Real.le_sqrt_of_sq_le ?_
  have h3 : 0 ≤ (1 - k ^ 2) / 4 := by nlinarith
  have h4 : 1 - k' ^ 2 ≤ 1 - ‖ν‖ ^ 2 := by nlinarith [norm_nonneg ν]
  nlinarith [mul_le_mul_of_nonneg_left h4 h3]

lemma dz_ne_of_det {f : ℂ → ℂ} {z : ℂ} (h : 0 < (fderiv ℝ f z).det) : dz f z ≠ 0 := fun h0 => by
  rw [det_fderiv_eq_wirtinger, h0, norm_zero] at h
  nlinarith [sq_nonneg ‖dzbar f z‖]

/-- A property that holds almost everywhere holds at the images of almost all points. -/
lemma ae_image {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) {P : ℂ → Prop} (hP : ∀ᵐ z, P z) : ∀ᵐ w, P (f w) := by
  have h1 := geometric hf
  have h2 := isQCGeometric_inv_of_isQCGeometric h1
  obtain ⟨b', -, h3⟩ := isQCAnalytic_of_isQCGeometric h1.1 h2
  exact ae_of_ae_inverse h3 (g := f) (fun w => (h1.2.1.isHomeomorph.homeomorph f).symm_apply_apply w) hP

/-- **The composition.** -/
theorem QcAt.comp {k k' : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hk0' : 0 ≤ k') (hk' : k' < 1) {T S : ℂ → ℂ} {z : ℂ} (hS : QcAt k' S (T z)) (hT : QcAt k T z) : QcAt (compBound k k') (S ∘ T) z := by
  have cT := hT.continuousAt
  obtain ⟨g, b, h1, h2, U, hU, h3⟩ := hT
  obtain ⟨g', b', h1', h2', U', hU', h3'⟩ := hS
  have g1 := (geometric h1').comp (geometric h1)
  obtain ⟨β, -, hβ⟩ := isQCAnalytic_of_isQCGeometric g1.1 g1
  have ez : g z = T z := h2.eq_of_nhds.symm
  refine ⟨g' ∘ g, β, hβ, ?_, U ∩ g ⁻¹' U', inter_mem hU (h1.1.1.continuous.continuousAt.preimage_mem_nhds (by rw [ez]; exact hU')), ?_⟩
  · filter_upwards [h2, cT.eventually h2'] with w a1 a2
    show S (T w) = g' (g w)
    rw [a2, a1]
  · have a1 := IsQCAnalytic.ae_differentiableAt h1
    have a2 := ae_image h1 ((IsQCAnalytic.ae_differentiableAt h1').and (h1'.1.2.and h3'))
    filter_upwards [a1, h1.1.2, h3, a2] with w b1 b2 b3 ⟨b4, b5, b6⟩ hw
    exact dil_comp hk0 hk hk0' hk' b4 b1 (dz_ne_of_det b5) (dz_ne_of_det b2) (b6 hw.2) (b3 hw.1)

/-- **A homeomorphism that is quasiconformal near every point is quasiconformal.** -/
theorem geometric_of_qcAt {T : ℂ → ℂ} (hT : IsHomeomorph T) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (h : ∀ z, QcAt k T z) : IsQCGeometric T ((1 + k) / (1 - k)) := by
  obtain ⟨b, h1, h2⟩ := isQCAnalytic_of_local hT hk0 hk (fun z => by
    obtain ⟨g, b, h1, h2, -⟩ := h z
    obtain ⟨U, hU, hUo, hzU⟩ := mem_nhds_iff.1 h2
    exact ⟨U, hUo, hzU, g, b, h1, fun w hw => hU hw⟩) (ae_of_local fun z => by
      obtain ⟨g, b, h1, h2, U, hU, h3⟩ := h z
      obtain ⟨V, hV, hVo, hzV⟩ := mem_nhds_iff.1 h2
      refine ⟨U ∩ V, inter_mem hU (hVo.mem_nhds hzV), h3.mono fun w hw hwU => ?_⟩
      have e : T =ᶠ[𝓝 w] g := by filter_upwards [hVo.mem_nhds hwU.2] with u hu using hV hu
      have e1 : fderiv ℝ T w = fderiv ℝ g w := e.fderiv_eq
      have e2 : dzbar T w = dzbar g w ∧ dz T w = dz g w := by constructor <;> simp [dz, dzbar, e1]
      rw [e2.1, e2.2]; exact hw hwU.1)
  exact geometric_of_normInf hk0 hk h1 h2

end

end MLC.Qc
