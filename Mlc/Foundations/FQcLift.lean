import Mlc.Foundations.FQcSmooth
/-!
# Lifting a map of bounded dilatation through holomorphic maps

If `p` is holomorphic with non-vanishing derivative and `h̃` is a `C¹` lift of `h` through `p`
(`p ∘ h̃ = h ∘ p`), then the derivatives are conjugate by complex multiplications,
`p'(h̃ z) · Dh̃(z) = Dh(p z) · p'(z)`, and complex multiplications do not change the ratio
`‖A‖² / |det A|`. Hence (`qcEmbedding_lift`) a `C¹` lift of a `C¹` embedding of dilatation at most
`K` has dilatation at most `K`: pulling a conjugacy back through holomorphic maps (for example
`z ↦ z^d` away from `0`, or the maps `f`, `g` of the pullback argument `h_{n+1} = g⁻¹ ∘ h_n ∘ f`)
does not increase its dilatation (`IsQCOn.of_lift`, `qcEmbedding_of_lift_seq`). The existence of
the lift (covering space theory) is not part of these statements; the lift is data.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research

noncomputable section

lemma mulCLM_comp_mulCLM (a b : ℂ) : (mulCLM a).comp (mulCLM b) = mulCLM (a * b) := by
  ext1 z; simp [mulCLM]; ring

lemma mulCLM_one : mulCLM 1 = ContinuousLinearMap.id ℝ ℂ := by
  ext1 z; simp [mulCLM]

lemma mulCLM_apply (a z : ℂ) : mulCLM a z = a * z := by simp [mulCLM, mul_comm]

lemma norm_mulCLM_comp (c : ℂ) (A : ℂ →L[ℝ] ℂ) : ‖(mulCLM c).comp A‖ = ‖c‖ * ‖A‖ := by
  have : (mulCLM c).comp A = c • A := by ext1 z; simp [mulCLM_apply]
  rw [this, norm_smul]

lemma norm_comp_mulCLM (A : ℂ →L[ℝ] ℂ) {c : ℂ} (hc : c ≠ 0) :
    ‖A.comp (mulCLM c)‖ = ‖A‖ * ‖c‖ := by
  refine le_antisymm ((ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [norm_mulCLM])) ?_
  have hA : A = (A.comp (mulCLM c)).comp (mulCLM c⁻¹) := by
    rw [ContinuousLinearMap.comp_assoc, mulCLM_comp_mulCLM, mul_inv_cancel₀ hc, mulCLM_one,
      ContinuousLinearMap.comp_id]
  have h1 : ‖A‖ ≤ ‖A.comp (mulCLM c)‖ * ‖c‖⁻¹ := by
    conv_lhs => rw [hA]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_mulCLM, norm_inv]
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  calc ‖A‖ * ‖c‖ ≤ ‖A.comp (mulCLM c)‖ * ‖c‖⁻¹ * ‖c‖ := by gcongr
    _ = ‖A.comp (mulCLM c)‖ := by field_simp

lemma det_comp' (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det := by
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ContinuousLinearMap.det]
  exact LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)

/-- **Conjugating by complex multiplications preserves the dilatation bound.** If
`c · B = A · b` with `c, b ≠ 0` and `‖A‖² ≤ K |det A|`, then `‖B‖² ≤ K |det B|` and `det B ≠ 0`
when `det A ≠ 0`. -/
lemma dilatation_of_conj {A B : ℂ →L[ℝ] ℂ} {b c : ℂ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hconj : (mulCLM c).comp B = A.comp (mulCLM b)) {K : ℝ} (hA : ‖A‖ ^ 2 ≤ K * |A.det|) :
    ‖B‖ ^ 2 ≤ K * |B.det| ∧ (A.det ≠ 0 → B.det ≠ 0) := by
  have hB : B = (mulCLM c⁻¹).comp (A.comp (mulCLM b)) := by
    rw [← hconj, ← ContinuousLinearMap.comp_assoc, mulCLM_comp_mulCLM, inv_mul_cancel₀ hc,
      mulCLM_one, ContinuousLinearMap.id_comp]
  have hn : ‖B‖ = ‖c‖⁻¹ * (‖A‖ * ‖b‖) := by
    rw [hB, norm_mulCLM_comp, norm_comp_mulCLM _ hb, norm_inv]
  have hd : B.det = ‖c⁻¹‖ ^ 2 * (A.det * ‖b‖ ^ 2) := by
    rw [hB, det_comp', det_comp', det_mulCLM, det_mulCLM]
  have hc' : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  refine ⟨?_, fun h0 => ?_⟩
  · rw [hn, hd]
    simp only [abs_mul, abs_pow, abs_norm, norm_inv, abs_inv]
    calc (‖c‖⁻¹ * (‖A‖ * ‖b‖)) ^ 2 = (‖c‖⁻¹ ^ 2 * ‖b‖ ^ 2) * ‖A‖ ^ 2 := by ring
      _ ≤ (‖c‖⁻¹ ^ 2 * ‖b‖ ^ 2) * (K * |A.det|) := by gcongr
      _ = K * (‖c‖⁻¹ ^ 2 * (|A.det| * ‖b‖ ^ 2)) := by ring
  · rw [hd]
    have : ‖c⁻¹‖ ≠ 0 := by rw [norm_inv]; positivity
    exact mul_ne_zero (pow_ne_zero 2 this) (mul_ne_zero h0 (pow_ne_zero 2 hb'.ne'))

/-- **A `C¹` lift through holomorphic maps keeps the dilatation bound.** Let `h` be a `C¹`
embedding of `Ω'` with dilatation at most `K`, let `p₁`, `p₂` be holomorphic with non-vanishing
derivatives on open sets `P₁ ⊇ Ω` and `P₂`, and let `h̃` be an injective `C¹` map of the open set
`Ω` into `P₂` with `p₂ (h̃ z) = h (p₁ z)` on `Ω` and `p₁(Ω) ⊆ Ω'`. Then `h̃` is a `C¹` embedding of
`Ω` with dilatation at most `K`. -/
theorem qcEmbedding_lift {Ω Ω' P₁ P₂ : Set ℂ} {h hl p₁ p₂ : ℂ → ℂ} {K : ℝ}
    (hh : QcEmbedding Ω' h K) (hP₁ : IsOpen P₁) (hP₂ : IsOpen P₂)
    (hp₁ : DifferentiableOn ℂ p₁ P₁) (hp₂ : DifferentiableOn ℂ p₂ P₂)
    (hp₁' : ∀ z ∈ P₁, deriv p₁ z ≠ 0) (hp₂' : ∀ z ∈ P₂, deriv p₂ z ≠ 0)
    (hΩ : IsOpen Ω) (hΩP : Ω ⊆ P₁) (hpΩ : MapsTo p₁ Ω Ω') (hlΩ : MapsTo hl Ω P₂)
    (hlc : ContDiffOn ℝ 1 hl Ω) (hinj : InjOn hl Ω) (hconj : ∀ z ∈ Ω, p₂ (hl z) = h (p₁ z)) :
    QcEmbedding Ω hl K := by
  have key : ∀ z ∈ Ω, ‖fderiv ℝ hl z‖ ^ 2 ≤ K * |(fderiv ℝ hl z).det| ∧
      (fderiv ℝ hl z).det ≠ 0 := by
    intro z hz
    have hpz : DifferentiableAt ℂ p₁ z := hp₁.differentiableAt (hP₁.mem_nhds (hΩP hz))
    have hplz : DifferentiableAt ℂ p₂ (hl z) := hp₂.differentiableAt (hP₂.mem_nhds (hlΩ hz))
    have hlz : DifferentiableAt ℝ hl z :=
      (hlc.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
    have hhz : DifferentiableAt ℝ h (p₁ z) := hh.differentiableAt (hpΩ hz)
    have heq : (p₂ ∘ hl) =ᶠ[𝓝 z] (h ∘ p₁) :=
      Filter.eventually_of_mem (hΩ.mem_nhds hz) fun w hw => hconj w hw
    have h1 : fderiv ℝ (p₂ ∘ hl) z = (mulCLM (deriv p₂ (hl z))).comp (fderiv ℝ hl z) := by
      rw [fderiv_comp z (hplz.restrictScalars ℝ) hlz, fderiv_eq_mulCLM hplz]
    have h2 : fderiv ℝ (h ∘ p₁) z = (fderiv ℝ h (p₁ z)).comp (mulCLM (deriv p₁ z)) := by
      rw [fderiv_comp z hhz (hpz.restrictScalars ℝ), fderiv_eq_mulCLM hpz]
    have hc : (mulCLM (deriv p₂ (hl z))).comp (fderiv ℝ hl z) =
        (fderiv ℝ h (p₁ z)).comp (mulCLM (deriv p₁ z)) := by
      rw [← h1, ← h2, heq.fderiv_eq]
    obtain ⟨hd, hne⟩ := dilatation_of_conj (hp₁' z (hΩP hz)) (hp₂' _ (hlΩ hz)) hc
      (hh.dilatation _ (hpΩ hz))
    exact ⟨hd, hne (hh.det_ne _ (hpΩ hz))⟩
  exact ⟨hΩ, hlc, hinj, fun z hz => (key z hz).2, fun z hz => (key z hz).1⟩

/-- **Lifts of a `K`-quasiconformal `C¹` conjugacy are `K`-quasiconformal**: if `h` and `h⁻¹` are
`C¹` embeddings of dilatation at most `K`, and `h̃ : Ω₁ → Ω₂` with inverse `g̃` are `C¹` lifts
through holomorphic maps `p₁`, `p₂` with non-vanishing derivatives (`p₂ ∘ h̃ = h ∘ p₁`,
`p₁ ∘ g̃ = h⁻¹ ∘ p₂`), then `h̃` is `K`-quasiconformal. -/
theorem IsQCOn.of_lift {Ω₁ Ω₂ Ω'₁ Ω'₂ P₁ P₂ : Set ℂ} {h hi hl gl p₁ p₂ : ℂ → ℂ} {K : ℝ≥0}
    (hK : 0 < K) (hh : QcEmbedding Ω'₁ h K) (hhi : QcEmbedding Ω'₂ hi K)
    (hP₁ : IsOpen P₁) (hP₂ : IsOpen P₂) (hp₁ : DifferentiableOn ℂ p₁ P₁)
    (hp₂ : DifferentiableOn ℂ p₂ P₂) (hp₁' : ∀ z ∈ P₁, deriv p₁ z ≠ 0)
    (hp₂' : ∀ z ∈ P₂, deriv p₂ z ≠ 0) (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) (hΩ₁P : Ω₁ ⊆ P₁)
    (hΩ₂P : Ω₂ ⊆ P₂) (hp₁Ω : MapsTo p₁ Ω₁ Ω'₁) (hp₂Ω : MapsTo p₂ Ω₂ Ω'₂)
    (hlm : MapsTo hl Ω₁ Ω₂) (hgm : MapsTo gl Ω₂ Ω₁) (hgl : ∀ z ∈ Ω₁, gl (hl z) = z)
    (hlg : ∀ w ∈ Ω₂, hl (gl w) = w) (hlc : ContDiffOn ℝ 1 hl Ω₁) (hgc : ContDiffOn ℝ 1 gl Ω₂)
    (hconj₁ : ∀ z ∈ Ω₁, p₂ (hl z) = h (p₁ z)) (hconj₂ : ∀ w ∈ Ω₂, p₁ (gl w) = hi (p₂ w)) :
    IsQCOn Ω₁ Ω₂ hl gl K := by
  have hinj₁ : InjOn hl Ω₁ := fun z hz w hw hzw => by rw [← hgl z hz, ← hgl w hw, hzw]
  have hinj₂ : InjOn gl Ω₂ := fun z hz w hw hzw => by rw [← hlg z hz, ← hlg w hw, hzw]
  exact IsQCOn.of_qcEmbedding hK
    (qcEmbedding_lift hh hP₁ hP₂ hp₁ hp₂ hp₁' hp₂' hΩ₁ hΩ₁P hp₁Ω (fun z hz => hΩ₂P (hlm hz)) hlc hinj₁
      hconj₁)
    (qcEmbedding_lift hhi hP₂ hP₁ hp₂ hp₁ hp₂' hp₁' hΩ₂ hΩ₂P hp₂Ω (fun z hz => hΩ₁P (hgm hz)) hgc hinj₂
      hconj₂)
    hlm hgm hgl hlg

/-- **Dilatation along a pullback sequence**: if each `h (n+1)` is a `C¹` lift of `h n` through
holomorphic maps with non-vanishing derivatives, then every `h n` has dilatation at most the
dilatation `K` of `h 0`: `K(h_n) ≤ K(h_0)`. -/
theorem qcEmbedding_of_lift_seq {Ω P₁ P₂ : ℕ → Set ℂ} {h p₁ p₂ : ℕ → ℂ → ℂ} {K : ℝ}
    (h0 : QcEmbedding (Ω 0) (h 0) K) (hP₁ : ∀ n, IsOpen (P₁ n)) (hP₂ : ∀ n, IsOpen (P₂ n))
    (hp₁ : ∀ n, DifferentiableOn ℂ (p₁ n) (P₁ n)) (hp₂ : ∀ n, DifferentiableOn ℂ (p₂ n) (P₂ n))
    (hp₁' : ∀ n, ∀ z ∈ P₁ n, deriv (p₁ n) z ≠ 0) (hp₂' : ∀ n, ∀ z ∈ P₂ n, deriv (p₂ n) z ≠ 0)
    (hΩ : ∀ n, IsOpen (Ω n)) (hΩP : ∀ n, Ω (n + 1) ⊆ P₁ n)
    (hpΩ : ∀ n, MapsTo (p₁ n) (Ω (n + 1)) (Ω n)) (hlΩ : ∀ n, MapsTo (h (n + 1)) (Ω (n + 1)) (P₂ n))
    (hlc : ∀ n, ContDiffOn ℝ 1 (h (n + 1)) (Ω (n + 1))) (hinj : ∀ n, InjOn (h (n + 1)) (Ω (n + 1)))
    (hconj : ∀ n, ∀ z ∈ Ω (n + 1), p₂ n (h (n + 1) z) = h n (p₁ n z)) (n : ℕ) :
    QcEmbedding (Ω n) (h n) K := by
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact qcEmbedding_lift ih (hP₁ n) (hP₂ n) (hp₁ n) (hp₂ n) (hp₁' n) (hp₂' n) (hΩ (n + 1)) (hΩP n) (hpΩ n)
      (hlΩ n) (hlc n) (hinj n) (hconj n)

end

end MLC.Foundations.Qc
