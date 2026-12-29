import MlcUnconditional.ExpLift
import MlcUnconditional.QcQuasisym

/-!
# Conjugation on both sides of a quasiconformal map

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the joining of two conjugacies. No code of Kurik, no result of Jaswal.

* **`isQCAnalytic_conj`**: if `f` is quasiconformal with the coefficient `μ`, so is `z ↦ conj (f (conj z))`, with the coefficient `conj (μ (conj z))`.
* `isQCAnalytic_translate`: the coefficient of `z ↦ f (z + c)` is the translated one.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped ComplexConjugate ENNReal

namespace MLC.Qc

noncomputable section

lemma measurePreserving_conj : MeasurePreserving (conj : ℂ → ℂ) volume volume := Complex.conjLIE.measurePreserving

lemma measurableEmbedding_conj : MeasurableEmbedding (conj : ℂ → ℂ) := Complex.conjLIE.toHomeomorph.measurableEmbedding

lemma ae_conj {P : ℂ → Prop} (hP : ∀ᵐ w, P w) : ∀ᵐ w, P (conj w) := measurePreserving_conj.quasiMeasurePreserving.ae (p := P) hP

/-- Weak derivatives after conjugation on both sides. -/
lemma hasWeakDirDeriv_conj {f g : ℂ → ℂ} {v : ℂ} (h : HasWeakDirDeriv (conj v) g f univ) : HasWeakDirDeriv v (fun z => conj (g (conj z))) (fun z => conj (f (conj z))) univ := by
  intro φ hφ hφc _
  set ψ : ℂ → ℝ := fun z => φ (conj z) with hψ
  have hψs : ContDiff ℝ (⊤ : ℕ∞) ψ := hφ.comp Complex.conjCLE.contDiff
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph Complex.conjLIE.toHomeomorph
  have h1 := h ψ hψs hψc (subset_univ _)
  have hd : ∀ z, fderiv ℝ ψ z (conj v) = fderiv ℝ φ (conj z) v := fun z => by
    have h2 : HasFDerivAt ψ ((fderiv ℝ φ (conj z)).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := HasFDerivAt.comp (g := φ) (f := conj) z ((hφ.differentiable (by simp)) (conj z)).hasFDerivAt Complex.conjCLE.hasFDerivAt
    rw [h2.fderiv]; simp
  have e1 : ∫ z, (fderiv ℝ φ z) v • conj (f (conj z)) = conj (∫ z, (fderiv ℝ ψ z) (conj v) • f z) := by
    rw [← integral_conj, ← measurePreserving_conj.integral_comp measurableEmbedding_conj]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hd, Complex.conj_conj, Complex.real_smul, map_mul, Complex.conj_ofReal]
  have e2 : ∫ z, φ z • conj (g (conj z)) = conj (∫ z, ψ z • g z) := by
    rw [← integral_conj, ← measurePreserving_conj.integral_comp measurableEmbedding_conj]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hψ, Complex.conj_conj, Complex.real_smul, map_mul, Complex.conj_ofReal]
  rw [e1, e2, h1, map_neg]

lemma memLpLocOn_conj {g : ℂ → ℂ} (h : MemLpLocOn g 2 univ) : MemLpLocOn (fun z => conj (g (conj z))) 2 univ := by
  have h1 : MemLpLocOn (fun z => g (conj z)) 2 univ := fun K _ hK => by
    have h2 := h (conj '' K) (subset_univ _) (hK.image Complex.continuous_conj)
    have h3 : MeasurePreserving (conj : ℂ → ℂ) (volume.restrict K) (volume.restrict (conj '' K)) := by
      have := measurePreserving_conj.restrict_preimage (s := conj '' K) (hK.image Complex.continuous_conj).measurableSet
      rwa [preimage_image_eq K (starRingEnd ℂ).injective] at this
    exact h2.comp_measurePreserving h3
  intro K hK hKc
  have := h1 K hK hKc
  exact (memLp_norm_iff (this.aestronglyMeasurable.star)).1 (by simpa using (memLp_norm_iff this.aestronglyMeasurable).2 this)

/-- **Conjugation on both sides.** -/
theorem isQCAnalytic_conj {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) : IsHomeomorph (fun z => conj (f (conj z))) ∧ (∀ᵐ z, 0 < (fderiv ℝ (fun z => conj (f (conj z))) z).det) ∧ MemW12loc (fun z => conj (f (conj z))) ∧ ∀ᵐ z, dzbar (fun z => conj (f (conj z))) z = conj (b.μ (conj z)) * dz (fun z => conj (f (conj z))) z := by
  have hh : IsHomeomorph fun z => conj (f (conj z)) := (Complex.conjLIE.toHomeomorph.isHomeomorph.comp hf.1.1).comp Complex.conjLIE.toHomeomorph.isHomeomorph
  obtain ⟨-, gx, gy, ⟨w1, w2⟩, m1, m2⟩ := hf.2.1
  refine ⟨hh, ?_, ?_, ?_⟩
  · filter_upwards [ae_conj (IsQCAnalytic.ae_differentiableAt hf), ae_conj hf.1.2] with z a1 a2
    obtain ⟨-, b1, b2⟩ := dz_conj_conj a1
    rw [det_fderiv_eq_wirtinger] at a2 ⊢
    rw [b1, b2, RCLike.norm_conj, RCLike.norm_conj]; exact a2
  · have h1 : HasWeakDirDeriv 1 (fun z => conj (gx (conj z))) (fun z => conj (f (conj z))) univ := hasWeakDirDeriv_conj (by rwa [map_one])
    have h2 : HasWeakDirDeriv Complex.I (fun z => conj ((-gy) (conj z))) (fun z => conj (f (conj z))) univ := hasWeakDirDeriv_conj (by
      rw [Complex.conj_I]
      have := HasWeakDirDeriv.dir_smul (-1) w2
      show HasWeakDirDeriv (-Complex.I) (fun z => -gy z) f univ
      simpa using this)
    exact memW12loc_of_continuous_weakGradient hh.continuous ⟨h1, h2⟩ (memLpLocOn_conj m1) (memLpLocOn_conj fun K hK hKc => (m2 K hK hKc).neg)
  · filter_upwards [ae_conj (IsQCAnalytic.ae_differentiableAt hf), ae_conj hf.2.2] with z a1 a2
    obtain ⟨-, b1, b2⟩ := dz_conj_conj a1
    rw [b1, b2, a2, map_mul]

/-- **Translations.** -/
theorem isQCAnalytic_translate {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) (c : ℂ) : IsHomeomorph (fun z => f (z + c)) ∧ (∀ᵐ z, 0 < (fderiv ℝ (fun z => f (z + c)) z).det) ∧ MemW12loc (fun z => f (z + c)) ∧ ∀ᵐ z, dzbar (fun z => f (z + c)) z = b.μ (z + c) * dz (fun z => f (z + c)) z := by
  have h1 := isQCGeometric_affine_affine (geometric hf) one_ne_zero one_ne_zero c 0
  have e : (fun z => 1 * f (1 * z + c) + 0) = fun z => f (z + c) := funext fun z => by rw [one_mul, one_mul, add_zero]
  rw [e] at h1
  obtain ⟨b', -, h2⟩ := isQCAnalytic_of_isQCGeometric h1.1 h1
  refine ⟨h2.1.1, h2.1.2, h2.2.1, ?_⟩
  filter_upwards [ae_translate hf.2.2 c] with z hz
  rw [dz, dzbar, fderiv_comp_add_right]; exact hz

end

end MLC.Qc
