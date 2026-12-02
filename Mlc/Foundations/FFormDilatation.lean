import Mlc.Research.QuasiInvariance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The dilatation of a real-linear map of the plane

Every `ℝ`-linear map `L : ℂ → ℂ` is `L z = a z + b z̄` with the Wirtinger coefficients
`a = ∂L = (L 1 - i L i)/2` and `b = ∂̄L = (L 1 + i L i)/2` (Ahlfors, *Lectures on quasiconformal
mappings*, Ch. I.A). This file proves the elementary linear algebra behind the analytic definition
of the maximal dilatation:

* `realLinear_opNorm`: the operator norm of `z ↦ a z + b z̄` is `|a| + |b|`;
* `realLinear_det`: its determinant is `|a|² - |b|²`;
* `dilatation_eq`: for `|b| < |a|`, `‖A‖² / |det A| = (|a| + |b|)/(|a| - |b|) = (1 + |μ|)/(1 - |μ|)`
  with `μ = b / a`;
* `sq_opNorm_le_iff_beltrami`: for an orientation-preserving map (`det > 0`) and `K ≥ 0`,
  `‖L‖² ≤ K |det L|` iff `|μ_L| ≤ (K - 1)/(K + 1)`;
* `qcEmbedding_iff_beltrami`: hence `QcEmbedding Ω φ K` of `Mlc/Research/QuasiInvariance.lean`
  (a `C¹` embedding with `‖Dφ‖² ≤ K |det Dφ|`), for orientation-preserving `φ`, says exactly that the
  Beltrami coefficient `μ_φ = ∂̄φ / ∂φ` satisfies `|μ_φ| ≤ (K - 1)/(K + 1)` on `Ω`.

The orientation hypothesis is needed: `QcEmbedding` only bounds `|det|`, so an anticonformal map
(`φ = conj`, `μ = ∞`) is a `QcEmbedding` with `K = 1` (`qcEmbedding_conj`); for such maps the
statement holds for `conj ∘ φ`, whose Beltrami coefficient is `1/μ̄`.
-/

namespace MLC.Foundations.Form

open Complex ComplexConjugate

noncomputable section

/-- The real-linear map `z ↦ a z + b z̄`. -/
def realLinear (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

@[simp] lemma realLinear_apply (a b z : ℂ) : realLinear a b z = a * z + b * conj z := by
  simp [realLinear]

/-- The Wirtinger derivative `∂L = (L 1 - i L i)/2` of a real-linear map. -/
def wirtingerZ (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - I * L I) / 2

/-- The Wirtinger derivative `∂̄L = (L 1 + i L i)/2` of a real-linear map. -/
def wirtingerZbar (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + I * L I) / 2

/-- Every real-linear map of `ℂ` is `z ↦ (∂L) z + (∂̄L) z̄`. -/
theorem eq_realLinear (L : ℂ →L[ℝ] ℂ) : L = realLinear (wirtingerZ L) (wirtingerZbar L) := by
  ext1 z
  have hz : z = (z.re : ℝ) • (1 : ℂ) + (z.im : ℝ) • I := by
    apply Complex.ext <;> simp
  have hL : L z = (z.re : ℂ) * L 1 + (z.im : ℂ) * L I := by
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  rw [hL, realLinear_apply, wirtingerZ, wirtingerZbar]
  conv_rhs => rw [hz]
  apply Complex.ext <;> simp <;> ring

/-- The coefficients of `z ↦ a z + b z̄` are its Wirtinger derivatives. -/
theorem wirtinger_realLinear (a b : ℂ) :
    wirtingerZ (realLinear a b) = a ∧ wirtingerZbar (realLinear a b) = b := by
  constructor <;>
  · simp only [wirtingerZ, wirtingerZbar, realLinear_apply, map_one, Complex.conj_I]
    apply Complex.ext <;> simp <;> ring

/-- The upper bound `‖a z + b z̄‖ ≤ (|a| + |b|) |z|`. -/
lemma norm_realLinear_apply_le (a b z : ℂ) : ‖realLinear a b z‖ ≤ (‖a‖ + ‖b‖) * ‖z‖ := by
  rw [realLinear_apply]
  calc ‖a * z + b * conj z‖ ≤ ‖a * z‖ + ‖b * conj z‖ := norm_add_le _ _
    _ = (‖a‖ + ‖b‖) * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]; ring

/-- A unit vector on which `z ↦ a z + b z̄` attains `|a| + |b|`. -/
lemma exists_unit_norm_realLinear (a b : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖realLinear a b z‖ = ‖a‖ + ‖b‖ := by
  by_cases ha : a = 0
  · refine ⟨1, by simp, ?_⟩
    simp [ha]
  by_cases hb : b = 0
  · refine ⟨1, by simp, ?_⟩
    simp [hb]
  have ha' : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
  set u : ℂ := (‖a‖ : ℂ) * b / ((‖b‖ : ℂ) * a) with hu
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq u (by norm_num : 0 < 2)
  have hnu : ‖u‖ = 1 := by
    rw [hu, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos ha', abs_of_pos hb']
    field_simp
  have hnz : ‖z‖ = 1 := by
    have h2 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz, hnu]
    have h0 : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  refine ⟨z, hnz, ?_⟩
  have hzz : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnz]; simp
  have hau : a * u + b = ((‖a‖ / ‖b‖ : ℝ) + 1 : ℝ) * b := by
    have hbC : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb'.ne'
    rw [hu]
    push_cast
    field_simp
  have key : z * realLinear a b z = ((‖a‖ / ‖b‖ : ℝ) + 1 : ℝ) * b := by
    rw [realLinear_apply, ← hau, ← hz]
    linear_combination b * hzz
  have := congrArg norm key
  rw [norm_mul, hnz, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at this
  rw [this]
  field_simp

/-- **The operator norm of `z ↦ a z + b z̄` is `|a| + |b|`.** -/
theorem realLinear_opNorm (a b : ℂ) : ‖realLinear a b‖ = ‖a‖ + ‖b‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (norm_realLinear_apply_le a b)
  · obtain ⟨z, hz, hnorm⟩ := exists_unit_norm_realLinear a b
    have := (realLinear a b).le_opNorm z
    rw [hz, mul_one, hnorm] at this
    exact this

/-- **The determinant of `z ↦ a z + b z̄` is `|a|² - |b|²`.** -/
theorem realLinear_det (a b : ℂ) :
    (realLinear a b).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr,
    ContinuousLinearMap.coe_coe, realLinear_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, Complex.conj_I]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  ring

/-- The determinant of the Wirtinger decomposition. -/
theorem det_eq_wirtinger (L : ℂ →L[ℝ] ℂ) :
    L.det = ‖wirtingerZ L‖ ^ 2 - ‖wirtingerZbar L‖ ^ 2 := by
  conv_lhs => rw [eq_realLinear L]
  exact realLinear_det _ _

/-- The operator norm of the Wirtinger decomposition. -/
theorem opNorm_eq_wirtinger (L : ℂ →L[ℝ] ℂ) : ‖L‖ = ‖wirtingerZ L‖ + ‖wirtingerZbar L‖ := by
  conv_lhs => rw [eq_realLinear L]
  exact realLinear_opNorm _ _

/-- The dilatation is at least `1`: `|det L| ≤ ‖L‖²` for every real-linear map. -/
theorem abs_det_le_sq_opNorm (L : ℂ →L[ℝ] ℂ) : |L.det| ≤ ‖L‖ ^ 2 := by
  rw [det_eq_wirtinger, opNorm_eq_wirtinger]
  have h1 := norm_nonneg (wirtingerZ L)
  have h2 := norm_nonneg (wirtingerZbar L)
  rw [abs_le]
  constructor <;> nlinarith

/-- **The dilatation of `z ↦ a z + b z̄`.** For `|b| < |a|`,
`‖A‖² / |det A| = (|a| + |b|)/(|a| - |b|) = (1 + |μ|)/(1 - |μ|)` with `μ = b / a`. -/
theorem dilatation_eq {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    ‖realLinear a b‖ ^ 2 / |(realLinear a b).det| = (‖a‖ + ‖b‖) / (‖a‖ - ‖b‖) ∧
    ‖realLinear a b‖ ^ 2 / |(realLinear a b).det| = (1 + ‖b / a‖) / (1 - ‖b / a‖) := by
  have hb := norm_nonneg b
  have ha : 0 < ‖a‖ := lt_of_le_of_lt hb h
  have ha0 : a ≠ 0 := norm_pos_iff.1 ha
  have hdet : 0 < ‖a‖ ^ 2 - ‖b‖ ^ 2 := by nlinarith
  have hsub : 0 < ‖a‖ - ‖b‖ := by linarith
  have e1 : ‖realLinear a b‖ ^ 2 / |(realLinear a b).det| = (‖a‖ + ‖b‖) / (‖a‖ - ‖b‖) := by
    rw [realLinear_opNorm, realLinear_det, abs_of_pos hdet]
    rw [div_eq_div_iff hdet.ne' hsub.ne']
    ring
  refine ⟨e1, ?_⟩
  rw [e1, norm_div]
  field_simp

/-- The Beltrami coefficient `μ_L = ∂̄L / ∂L` of a real-linear map. -/
def beltramiCoeff (L : ℂ →L[ℝ] ℂ) : ℂ := wirtingerZbar L / wirtingerZ L

/-- **Pointwise dilatation bound and Beltrami coefficient.** For an orientation-preserving
real-linear map (`det L > 0`) and `K ≥ 0`: `‖L‖² ≤ K |det L|` iff `|μ_L| ≤ (K - 1)/(K + 1)`. -/
theorem sq_opNorm_le_iff_beltrami {L : ℂ →L[ℝ] ℂ} (hdet : 0 < L.det) {K : ℝ} (hK : 0 ≤ K) :
    ‖L‖ ^ 2 ≤ K * |L.det| ↔ ‖beltramiCoeff L‖ ≤ (K - 1) / (K + 1) := by
  rw [abs_of_pos hdet]
  have hd := hdet
  rw [det_eq_wirtinger] at hd
  rw [opNorm_eq_wirtinger, det_eq_wirtinger, beltramiCoeff, norm_div]
  set a := ‖wirtingerZ L‖
  set b := ‖wirtingerZbar L‖
  have hb : 0 ≤ b := norm_nonneg _
  have hab : b < a := by
    by_contra hc; push_neg at hc
    nlinarith [norm_nonneg (wirtingerZ L)]
  have ha : 0 < a := lt_of_le_of_lt hb hab
  have hK1 : 0 < K + 1 := by linarith
  rw [div_le_div_iff₀ ha hK1]
  constructor
  · intro h
    have h' : (a + b) * (a + b) ≤ K * (a - b) * (a + b) := by nlinarith
    have h'' : a + b ≤ K * (a - b) := le_of_mul_le_mul_right h' (by linarith)
    nlinarith
  · intro h
    have h'' : a + b ≤ K * (a - b) := by nlinarith
    nlinarith

/-- The Beltrami coefficient `μ_φ(z) = ∂̄φ(z) / ∂φ(z)` of a real-differentiable map. -/
def beltrami (φ : ℂ → ℂ) (z : ℂ) : ℂ := beltramiCoeff (fderiv ℝ φ z)

/-- **`QcEmbedding` is the analytic definition of `K`-quasiconformality for orientation-preserving
`C¹` embeddings**: `QcEmbedding Ω φ K` iff `φ` is a `C¹` injective map on the open set `Ω` whose
Beltrami coefficient satisfies `|μ_φ| ≤ (K - 1)/(K + 1)` everywhere on `Ω`. -/
theorem qcEmbedding_iff_beltrami {Ω : Set ℂ} {φ : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (horient : ∀ z ∈ Ω, 0 < (fderiv ℝ φ z).det) :
    MLC.Research.QcEmbedding Ω φ K ↔
      IsOpen Ω ∧ ContDiffOn ℝ 1 φ Ω ∧ Set.InjOn φ Ω ∧
        ∀ z ∈ Ω, ‖beltrami φ z‖ ≤ (K - 1) / (K + 1) := by
  constructor
  · intro h
    exact ⟨h.isOpen, h.contDiffOn, h.injOn, fun z hz =>
      (sq_opNorm_le_iff_beltrami (horient z hz) hK).1 (h.dilatation z hz)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, fun z hz => (horient z hz).ne',
      fun z hz => (sq_opNorm_le_iff_beltrami (horient z hz) hK).2 (h4 z hz)⟩

/-- Non-vacuity: the identity is a `QcEmbedding` with `K = 1` and Beltrami coefficient `0`. -/
theorem beltrami_id (z : ℂ) : beltrami id z = 0 := by
  have h : fderiv ℝ (id : ℂ → ℂ) z = realLinear 1 0 := by
    rw [fderiv_id]; ext1 w; simp
  rw [beltrami, h, beltramiCoeff, (wirtinger_realLinear 1 0).2]
  simp

/-- The orientation hypothesis cannot be dropped: complex conjugation is a `QcEmbedding` of the
plane with `K = 1`, while its Wirtinger derivative `∂φ` vanishes (its "Beltrami coefficient" is
`b / 0`, infinite in the usual reading). -/
theorem qcEmbedding_conj :
    MLC.Research.QcEmbedding Set.univ (fun z => conj z) 1 ∧
      wirtingerZ (fderiv ℝ (fun z : ℂ => conj z) 0) = 0 := by
  have hD : ∀ z, fderiv ℝ (fun z : ℂ => conj z) z = realLinear 0 1 := by
    intro z
    have : (fun z : ℂ => conj z) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
      ext1 w; simp
    rw [this, ContinuousLinearMap.fderiv]
    ext1 w; simp
  refine ⟨⟨isOpen_univ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · have : (fun z : ℂ => conj z) = (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by ext1 w; simp
    rw [this]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.contDiffOn
  · intro x _ y _ h; simpa using congrArg conj h
  · intro z _; rw [hD, realLinear_det]; norm_num
  · intro z _; rw [hD, realLinear_opNorm, realLinear_det]; norm_num
  · rw [hD, (wirtinger_realLinear 0 1).1]

end

end MLC.Foundations.Form
