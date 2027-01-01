import MlcUnconditional.QcPiecewise
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Quasiconformality is a local property

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the joining of two conjugacies. The statement is known; the proof is by a partition of unity for the weak derivatives. No code of Kurik, no result of Jaswal.

* `hasWeakDirDeriv_of_local`: a weak derivative near every point is a weak derivative in the plane.
* **`isQCAnalytic_of_local`**: a homeomorphism of the plane that near every point agrees with some quasiconformal map of the plane, and whose dilatation is at most `k < 1` almost everywhere, is quasiconformal with a coefficient of norm at most `k`.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped ENNReal Manifold ContDiff

namespace MLC.Qc

noncomputable section

/-- **Weak derivatives are local.** -/
theorem hasWeakDirDeriv_of_local {v : ℂ} {g f : ℂ → ℂ} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g) {U : ℂ → Set ℂ} (hU : ∀ z, IsOpen (U z)) (hzU : ∀ z, z ∈ U z) (h : ∀ z, HasWeakDirDeriv v g f (U z)) : HasWeakDirDeriv v g f univ := by
  intro φ hφ hφc _
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (s := (univ : Set ℂ)) isClosed_univ U hU fun z _ => mem_iUnion.2 ⟨z, hzU z⟩
  have hfin : {i | (Function.support (ρ i) ∩ tsupport φ).Nonempty}.Finite := ρ.locallyFinite.finite_nonempty_inter_compact hφc
  set I := hfin.toFinset with hI
  have hρs : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => (ρ i).contMDiff.contDiff
  -- the sum of the products
  have hsum : φ = fun z => ∑ i ∈ I, ρ i z * φ z := funext fun z => by
    by_cases hz : z ∈ tsupport φ
    · have h1 : ∑ i ∈ I, ρ i z = 1 := by
        rw [← ρ.sum_eq_one (mem_univ z), finsum_eq_sum_of_support_subset]
        intro i hi
        rw [Finset.mem_coe, hI, Finite.mem_toFinset]
        exact ⟨z, hi, hz⟩
      rw [← Finset.sum_mul, h1, one_mul]
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [h0]
  have hψ : ∀ i, ContDiff ℝ ∞ fun z => ρ i z * φ z := fun i => (hρs i).mul hφ
  have hψc : ∀ i, HasCompactSupport fun z => ρ i z * φ z := fun i => hφc.mul_left
  have hψs : ∀ i, tsupport (fun z => ρ i z * φ z) ⊆ U i := fun i => (closure_mono (fun z hz => left_ne_zero_of_mul hz)).trans (hρ i)
  have key : ∀ i, ∫ z, (fderiv ℝ (fun z => ρ i z * φ z) z) v • f z = -∫ z, (ρ i z * φ z) • g z := fun i => h i _ (hψ i) (hψc i) (hψs i)
  have hd : ∀ z, fderiv ℝ φ z v = ∑ i ∈ I, fderiv ℝ (fun z => ρ i z * φ z) z v := fun z => by
    conv_lhs => rw [hsum]
    rw [fderiv_fun_sum fun i _ => ((hψ i).differentiable (by simp)) z]
    simp [ContinuousLinearMap.sum_apply]
  have i1 : ∀ i, Integrable fun z => (fderiv ℝ (fun z => ρ i z * φ z) z) v • f z := fun i => hf.integrable_smul_left_of_hasCompactSupport (((hψ i).continuous_fderiv (by simp)).clm_apply continuous_const) ((hψc i).fderiv_apply (𝕜 := ℝ) v)
  have i2 : ∀ i, Integrable fun z => (ρ i z * φ z) • g z := fun i => hg.integrable_smul_left_of_hasCompactSupport (hψ i).continuous (hψc i)
  calc ∫ z, (fderiv ℝ φ z) v • f z = ∫ z, ∑ i ∈ I, (fderiv ℝ (fun z => ρ i z * φ z) z) v • f z := by
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [hd, Finset.sum_smul]
    _ = ∑ i ∈ I, ∫ z, (fderiv ℝ (fun z => ρ i z * φ z) z) v • f z := integral_finsetSum _ fun i _ => i1 i
    _ = -∑ i ∈ I, ∫ z, (ρ i z * φ z) • g z := by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => key i
    _ = -∫ z, ∑ i ∈ I, (ρ i z * φ z) • g z := by rw [integral_finsetSum _ fun i _ => i2 i]
    _ = -∫ z, φ z • g z := by
        congr 1
        refine integral_congr_ae (.of_forall fun z => ?_)
        simp only [← Finset.sum_smul]
        rw [← congrFun hsum z]

/-- **Quasiconformality is local.** -/
theorem isQCAnalytic_of_local {h : ℂ → ℂ} (hh : IsHomeomorph h) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hloc : ∀ z, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∃ (g : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic g b ∧ EqOn h g U) (hle : ∀ᵐ z, ‖dzbar h z‖ ≤ k * ‖dz h z‖) :
    ∃ b : BeltramiCoeff, IsQCAnalytic h b ∧ b.normInf ≤ k := by
  have ch := hh.continuous
  choose U hU hzU g β hg he using hloc
  -- properties that hold almost everywhere near every point hold almost everywhere
  have glob : ∀ {P : ℂ → Prop}, (∀ z, ∀ᵐ w, w ∈ U z → P w) → ∀ᵐ w, P w := fun {P} hP => by
    refine ae_iff.2 (measure_null_of_locally_null _ fun z _ => ⟨U z ∩ {w | ¬ P w}, ?_, ?_⟩)
    · rw [inter_comm]; exact inter_mem_nhdsWithin _ ((hU z).mem_nhds (hzU z))
    · refine measure_mono_null (fun w hw => ?_) (ae_iff.1 (hP z))
      exact fun h' => hw.2 (h' hw.1)
  have hev : ∀ z, ∀ w ∈ U z, h =ᶠ[𝓝 w] g z := fun z w hw => by
    filter_upwards [(hU z).mem_nhds hw] with x hx using he z hx
  have hfd : ∀ z, ∀ w ∈ U z, fderiv ℝ h w = fderiv ℝ (g z) w := fun z w hw => (hev z w hw).fderiv_eq
  have hdiff : ∀ᵐ w, DifferentiableAt ℝ h w := glob fun z => by
    filter_upwards [IsQCAnalytic.ae_differentiableAt (hg z)] with w hw hwU using hw.congr_of_eventuallyEq (hev z w hwU)
  have hdet : ∀ᵐ w, 0 < (fderiv ℝ h w).det := glob fun z => by
    filter_upwards [(hg z).1.2] with w hw hwU
    rw [hfd z w hwU]; exact hw
  -- the energy
  obtain ⟨L, hL, hLm, hL0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hdiff.and hle))
  have mem := memLpLocOn_fderiv hh hk0 hk hLm hL0 fun z hz => not_not.1 fun h' => hz (hL h')
  have mx := mem 1 (by simp)
  have my := mem Complex.I (by simp)
  have li : ∀ {g : ℂ → ℂ}, MemLpLocOn g 2 univ → LocallyIntegrable g := fun hg => locallyIntegrableOn_univ.1 (locallyIntegrableOn_of_memLpLocOn (p := 2) (by norm_num) (by rw [ENNReal.ofReal_ofNat]; exact hg))
  -- the weak derivatives
  have weak : ∀ v : ℂ, v = 1 ∨ v = Complex.I → HasWeakDirDeriv v (fun z => fderiv ℝ h z v) h univ := fun v hv => by
    have hlv : LocallyIntegrable fun z => fderiv ℝ h z v := by rcases hv with rfl | rfl; exacts [li mx, li my]
    refine hasWeakDirDeriv_of_local ch.locallyIntegrable hlv hU hzU fun z φ hφ hφc hφU => ?_
    obtain ⟨-, gx, gy, ⟨w1, w2⟩, m1, m2⟩ := (hg z).2.1
    have hgc := (hg z).1.1.continuous
    obtain ⟨G, hG, hGm⟩ : ∃ G, HasWeakDirDeriv v G (g z) univ ∧ MemLpLocOn G 2 univ := by rcases hv with rfl | rfl; exacts [⟨gx, w1, m1⟩, ⟨gy, w2, m2⟩]
    have e1 := fderiv_ae_eq_weakDirDeriv hG (locallyIntegrableOn_univ.2 (li hGm)) (IsQCAnalytic.ae_differentiableAt (hg z)) hv hgc.locallyIntegrable
    have h1 := hG φ hφ hφc (subset_univ _)
    have e2 : ∫ w, (fderiv ℝ φ w) v • h w = ∫ w, (fderiv ℝ φ w) v • g z w := by
      refine integral_congr_ae (.of_forall fun w => ?_)
      by_cases hw : w ∈ tsupport φ
      · simp only [he z (hφU hw)]
      · have : fderiv ℝ φ w = 0 := by
          have h3 : w ∉ tsupport (fderiv ℝ φ) := fun h4 => hw (tsupport_fderiv_subset ℝ h4)
          exact image_eq_zero_of_notMem_tsupport h3
        simp [this]
    have e3 : ∫ w, φ w • fderiv ℝ h w v = ∫ w, φ w • G w := by
      refine integral_congr_ae ?_
      filter_upwards [e1] with w hw
      by_cases hwt : w ∈ tsupport φ
      · simp only [hfd z w (hφU hwt), hw]
      · simp [image_eq_zero_of_notMem_tsupport hwt]
    rw [e2, h1, e3]
  have hwg : HasWeakGradient (fun z => fderiv ℝ h z 1) (fun z => fderiv ℝ h z Complex.I) h univ := ⟨weak 1 (.inl rfl), weak Complex.I (.inr rfl)⟩
  -- the coefficient
  have hne : ∀ᵐ z, dz h z ≠ 0 := by
    filter_upwards [hdet] with z hz h0
    rw [det_fderiv_eq_wirtinger, h0, norm_zero] at hz
    nlinarith [sq_nonneg ‖dzbar h z‖]
  have m1 : ∀ v, Measurable fun z => fderiv ℝ h z v := fun v => measurable_fderiv_apply_const ℝ h v
  have mz : Measurable (dz h) := by unfold dz; exact measurable_const.mul ((m1 _).sub (measurable_const.mul (m1 _)))
  have mzb : Measurable (dzbar h) := by unfold dzbar; exact measurable_const.mul ((m1 _).add (measurable_const.mul (m1 _)))
  have hbd : ∀ᵐ z, ‖dzbar h z / dz h z‖ ≤ k := by
    filter_upwards [hle, hne] with z a b
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 b)]; exact a
  have hess : eLpNormEssSup (fun z => dzbar h z / dz h z) volume ≤ ENNReal.ofReal k := eLpNormEssSup_le_of_ae_bound hbd
  exact ⟨⟨fun z => dzbar h z / dz h z, mzb.div mz, hess.trans_lt (by rwa [ENNReal.ofReal_lt_one])⟩, ⟨⟨hh, hdet⟩, memW12loc_of_continuous_weakGradient ch hwg mx my, hne.mono fun z hz => (div_mul_cancel₀ _ hz).symm⟩, ENNReal.toReal_le_of_le_ofReal hk0 hess⟩

end

end MLC.Qc
