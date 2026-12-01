import Mlc.Research.QuasiInvariance
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Real-linear maps of the plane: Wirtinger form, norm, determinant and dilatation

Every real-linear map `L : ℂ → ℂ` is `z ↦ a z + b z̄` with `a = ∂L = (L 1 - i L i)/2` and
`b = ∂̄L = (L 1 + i L i)/2` (`eq_wirtinger`). For `A z = a z + b z̄`:

* `norm_wirtingerCLM`: `‖A‖ = |a| + |b|` (the larger singular value);
* `det_wirtingerCLM`: `det A = |a|² - |b|²`;
* **`dilatation_wirtingerCLM`**: if `|b| < |a|`, `‖A‖² / |det A| = (|a| + |b|)/(|a| - |b|) =
  (1 + |μ|)/(1 - |μ|)` with `μ = b/a`, the Beltrami coefficient (Ahlfors, *Lectures on
  quasiconformal mappings*, ch. I, §A);
* `norm_sq_le_iff_beltrami`: for such `A`, `‖A‖² ≤ K |det A|` iff `|μ| ≤ (K - 1)/(K + 1)`.

For a map `f` differentiable at `z` this defines `∂f`, `∂̄f` and the Beltrami coefficient
`μ_f = ∂̄f / ∂f` (`dz`, `dzbar`, `beltrami`), and `QcEmbedding.norm_beltrami_le` shows that an
orientation-preserving `QcEmbedding Ω φ K` of the repository has `|μ_φ| ≤ (K-1)/(K+1)` on `Ω`: the
repository's dilatation condition is the pointwise analytic condition of quasiconformality for `C¹`
maps. The Sobolev (`W^{1,2}_loc`, almost-everywhere) form of the analytic definition is not
formalized.
-/

namespace MLC.Foundations.Qc

open Complex ComplexConjugate MLC.Research

noncomputable section

/-- The real-linear map `z ↦ a z + b z̄`. -/
def wirtingerCLM (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (conjCLE : ℂ →L[ℝ] ℂ)

@[simp] lemma wirtingerCLM_apply (a b z : ℂ) : wirtingerCLM a b z = a * z + b * conj z := by
  simp [wirtingerCLM]

/-- `∂L = (L 1 - i L i) / 2`. -/
def dPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 - I * L I) / 2

/-- `∂̄L = (L 1 + i L i) / 2`. -/
def dbarPart (L : ℂ →L[ℝ] ℂ) : ℂ := (L 1 + I * L I) / 2

/-- **Wirtinger form**: every real-linear map of the plane is `z ↦ ∂L z + ∂̄L z̄`. -/
theorem eq_wirtinger (L : ℂ →L[ℝ] ℂ) : L = wirtingerCLM (dPart L) (dbarPart L) := by
  ext1 z
  have hz : z = (z.re : ℂ) * 1 + (z.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hL : L z = z.re * L 1 + z.im * L I := by
    conv_lhs => rw [hz]
    rw [map_add, ← Complex.real_smul, ← Complex.real_smul, map_smul, map_smul,
      Complex.real_smul, Complex.real_smul]
  rw [hL, wirtingerCLM_apply, dPart, dbarPart]
  conv_rhs => rw [hz]
  simp only [map_add, map_mul, conj_ofReal, map_one, conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

lemma norm_wirtingerCLM_apply_le (a b z : ℂ) : ‖wirtingerCLM a b z‖ ≤ (‖a‖ + ‖b‖) * ‖z‖ := by
  rw [wirtingerCLM_apply]
  calc ‖a * z + b * conj z‖ ≤ ‖a * z‖ + ‖b * conj z‖ := norm_add_le _ _
    _ = (‖a‖ + ‖b‖) * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]; ring

/-- A unit vector on which `z ↦ a z + b z̄` attains `|a| + |b|`. -/
lemma exists_norm_wirtinger_eq (a b : ℂ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ‖wirtingerCLM a b z‖ = ‖a‖ + ‖b‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨1, by simp, by simp⟩
  rcases eq_or_ne b 0 with rfl | hb
  · exact ⟨1, by simp, by simp⟩
  have hna : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 ha
  have hnb : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  set w : ℂ := b * conj a / (‖b‖ * ‖a‖) with hw
  have hwn : ‖w‖ = 1 := by
    rw [hw, norm_div, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_norm, abs_norm]
    exact div_self (mul_ne_zero (norm_ne_zero_iff.2 hb) (norm_ne_zero_iff.2 ha))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w two_pos
  have hzn : ‖z‖ = 1 := by
    have : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz, hwn]
    nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := by rintro rfl; simp at hzn
  have hconj : conj z = z / w := by
    have h1 : z * conj z = 1 := by
      rw [mul_conj', hzn]; simp
    rw [← hz, eq_div_iff (pow_ne_zero 2 hz0)]
    linear_combination z * h1
  have hval : wirtingerCLM a b z = a * z * (1 + ‖b‖ / ‖a‖) := by
    rw [wirtingerCLM_apply, hconj, hw]
    have hca : conj a ≠ 0 := (map_ne_zero _).2 ha
    have hnorm : (‖a‖ : ℂ) ^ 2 = a * conj a := by rw [mul_conj']
    field_simp
    linear_combination (‖b‖ : ℂ) * hnorm
  refine ⟨z, hzn, ?_⟩
  rw [hval, norm_mul, norm_mul, hzn, mul_one]
  have : (1 + (‖b‖ : ℂ) / ‖a‖) = ((1 + ‖b‖ / ‖a‖ : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  field_simp

/-- **The norm of `z ↦ a z + b z̄` is `|a| + |b|`.** -/
theorem norm_wirtingerCLM (a b : ℂ) : ‖wirtingerCLM a b‖ = ‖a‖ + ‖b‖ := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_wirtingerCLM_apply_le a b)) ?_
  obtain ⟨z, hz, hval⟩ := exists_norm_wirtinger_eq a b
  have := (wirtingerCLM a b).le_opNorm z
  rwa [hval, hz, mul_one] at this

/-- **The determinant of `z ↦ a z + b z̄` is `|a|² - |b|²`.** -/
theorem det_wirtingerCLM (a b : ℂ) : (wirtingerCLM a b).det = ‖a‖ ^ 2 - ‖b‖ ^ 2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, coe_basisOneI_repr, coe_basisOneI]
  simp [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **The dilatation of a real-linear map**: for `|b| < |a|`,
`‖A‖² / |det A| = (|a| + |b|)/(|a| - |b|) = (1 + |μ|)/(1 - |μ|)`, `μ = b/a`. -/
theorem dilatation_wirtingerCLM {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    ‖wirtingerCLM a b‖ ^ 2 / |(wirtingerCLM a b).det| = (‖a‖ + ‖b‖) / (‖a‖ - ‖b‖) ∧
      (‖a‖ + ‖b‖) / (‖a‖ - ‖b‖) = (1 + ‖b / a‖) / (1 - ‖b / a‖) := by
  have hb := norm_nonneg b
  have ha : 0 < ‖a‖ := hb.trans_lt h
  have hd : 0 < ‖a‖ - ‖b‖ := sub_pos.2 h
  rw [norm_wirtingerCLM, det_wirtingerCLM, norm_div]
  constructor
  · have hpos : 0 < ‖a‖ ^ 2 - ‖b‖ ^ 2 := by nlinarith
    rw [abs_of_pos hpos, div_eq_div_iff hpos.ne' hd.ne']
    ring
  · field_simp

/-- **The repository's dilatation condition in terms of the Beltrami coefficient**: for
`|b| < |a|` and `K ≥ 1`, `‖A‖² ≤ K |det A|` iff `|b/a| ≤ (K - 1)/(K + 1)`. -/
theorem norm_sq_le_iff_beltrami {a b : ℂ} (h : ‖b‖ < ‖a‖) {K : ℝ} (hK : 0 < K) :
    ‖wirtingerCLM a b‖ ^ 2 ≤ K * |(wirtingerCLM a b).det| ↔ ‖b / a‖ ≤ (K - 1) / (K + 1) := by
  have hb := norm_nonneg b
  have ha : 0 < ‖a‖ := hb.trans_lt h
  rw [norm_wirtingerCLM, det_wirtingerCLM, norm_div, abs_of_pos (by nlinarith),
    div_le_div_iff₀ ha (by linarith)]
  constructor
  · intro h1
    have h2 : (‖a‖ + ‖b‖) * (‖a‖ + ‖b‖) ≤ K * ((‖a‖ + ‖b‖) * (‖a‖ - ‖b‖)) := by nlinarith
    have h3 : ‖a‖ + ‖b‖ ≤ K * (‖a‖ - ‖b‖) := by
      have hp : 0 < ‖a‖ + ‖b‖ := by linarith
      nlinarith
    nlinarith
  · intro h1
    have hp : 0 ≤ ‖a‖ + ‖b‖ := by linarith
    have h3 : ‖a‖ + ‖b‖ ≤ K * (‖a‖ - ‖b‖) := by nlinarith
    nlinarith

/-! ### Complex derivatives and the Beltrami coefficient of a map -/

/-- The complex derivative `∂f = (f_x - i f_y)/2`. -/
def dz (f : ℂ → ℂ) (z : ℂ) : ℂ := dPart (fderiv ℝ f z)

/-- The anti-complex derivative `∂̄f = (f_x + i f_y)/2`. -/
def dzbar (f : ℂ → ℂ) (z : ℂ) : ℂ := dbarPart (fderiv ℝ f z)

/-- The Beltrami coefficient `μ_f = ∂̄f / ∂f`. -/
def beltrami (f : ℂ → ℂ) (z : ℂ) : ℂ := dzbar f z / dz f z

/-- Non-vacuity: a holomorphic map has `∂̄f = 0` and `∂f = f'`. -/
lemma dzbar_eq_zero_of_holomorphic {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dzbar f z = 0 ∧ dz f z = deriv f z := by
  have h : fderiv ℝ f z = (deriv f z) • ContinuousLinearMap.id ℝ ℂ := by
    ext1 w
    rw [(hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv]
    simp [mul_comm]
  unfold dzbar dz dbarPart dPart
  rw [h]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
  constructor
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring

/-- **A `C¹` embedding of dilatation at most `K` has `|μ| ≤ (K-1)/(K+1)`** at every point where
it preserves orientation (`|∂̄φ| < |∂φ|`). -/
theorem QcEmbedding.norm_beltrami_le {Ω : Set ℂ} {φ : ℂ → ℂ} {K : ℝ} (h : QcEmbedding Ω φ K)
    (hK : 0 < K) {z : ℂ} (hz : z ∈ Ω) (hor : ‖dzbar φ z‖ < ‖dz φ z‖) :
    ‖beltrami φ z‖ ≤ (K - 1) / (K + 1) := by
  have hd := h.dilatation z hz
  rw [eq_wirtinger (fderiv ℝ φ z)] at hd
  exact (norm_sq_le_iff_beltrami hor hK).1 hd

end

end MLC.Foundations.Qc
