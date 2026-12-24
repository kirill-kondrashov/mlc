import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# The energy of a weighted mean of functions with disjoint gradients

**`energy_mean`**: let the gradients of the functions `V_k`, `k ∈ J`, have disjoint supports where `η ≠ 0`, and let their energies be at most `C D_k`. The
mean of the `V_k` with the weights `1/D_k`, times `η`, has the energy at most `2 ε + 2 C / ∑ 1/D_k`, if `η` has the energy at most `ε`.

Part of `docs/plans/yoccoz_theorem.md`, step Y6. By hand: elementary (the parallel law).
-/

open Filter Topology Set Metric MeasureTheory

namespace MLC.Quadratic

noncomputable section

/-- The pointwise bound. -/
lemma norm_sq_mean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {J : Finset ℕ} {w : ℕ → ℝ} {x : ℕ → F} {e : F} {t ψ S : ℝ}
    (ht : |t| ≤ 1) (hψ : |ψ| ≤ 1) (hsep : t ≠ 0 → ∀ k ∈ J, ∀ l ∈ J, k ≠ l → x k = 0 ∨ x l = 0) :
    ‖t • (S • ∑ k ∈ J, w k • x k) + ψ • e‖ ^ 2 ≤ 2 * ‖e‖ ^ 2 + 2 * ∑ k ∈ J, (S * w k) ^ 2 * ‖x k‖ ^ 2 := by
  set X := S • ∑ k ∈ J, w k • x k with hX
  have hsum0 : 0 ≤ ∑ k ∈ J, (S * w k) ^ 2 * ‖x k‖ ^ 2 := Finset.sum_nonneg fun k _ => by positivity
  have h1 : ‖t • X‖ ^ 2 ≤ ∑ k ∈ J, (S * w k) ^ 2 * ‖x k‖ ^ 2 := by
    by_cases h0 : t = 0
    · rw [h0, zero_smul, norm_zero]; simpa using hsum0
    by_cases hall : ∀ k ∈ J, x k = 0
    · have : X = 0 := by rw [hX, Finset.sum_eq_zero fun k hk => by rw [hall k hk, smul_zero], smul_zero]
      rw [this, smul_zero, norm_zero]; simpa using hsum0
    push Not at hall
    obtain ⟨k, hk, hne⟩ := hall
    have hoth : ∀ l ∈ J, l ≠ k → x l = 0 := fun l hl hlk => (hsep h0 k hk l hl hlk.symm).resolve_left hne
    have e1 : X = (S * w k) • x k := by
      rw [hX, Finset.sum_eq_single k (fun l hl hlk => by rw [hoth l hl hlk, smul_zero]) (fun h => (h hk).elim), smul_smul]
    have e2 : ∑ l ∈ J, (S * w l) ^ 2 * ‖x l‖ ^ 2 = (S * w k) ^ 2 * ‖x k‖ ^ 2 :=
      Finset.sum_eq_single k (fun l hl hlk => by rw [hoth l hl hlk, norm_zero]; ring) (fun h => (h hk).elim)
    rw [e2, e1, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs (S * w k)]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (abs_nonneg _) ht)
  have h2 : ‖ψ • e‖ ^ 2 ≤ ‖e‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hψ) 2
  have h4 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (t • X) (ψ • e)) 2
  nlinarith [sq_nonneg (‖t • X‖ - ‖ψ • e‖)]

/-- The integral of the pointwise bound. -/
lemma integral_mean_le {J : Finset ℕ} {g e : ℂ → ℝ} {v : ℕ → ℂ → ℝ} {w : ℕ → ℝ} {I : ℕ → ℝ} {ε : ℝ} (hg0 : ∀ z, 0 ≤ g z)
    (hgm : AEStronglyMeasurable g) (he : Integrable e) (hv : ∀ k ∈ J, Integrable (v k)) (hw : ∀ k, 0 ≤ w k)
    (h : ∀ z, g z ≤ 2 * e z + 2 * ∑ k ∈ J, w k * v k z) (heε : ∫ z, e z ≤ ε) (hvI : ∀ k ∈ J, ∫ z, v k z ≤ I k) :
    ∫ z, g z ≤ 2 * ε + 2 * ∑ k ∈ J, w k * I k := by
  have h2 : Integrable fun z => ∑ k ∈ J, w k * v k z := integrable_finsetSum _ fun k hk => (hv k hk).const_mul _
  have hi : Integrable fun z => 2 * e z + 2 * ∑ k ∈ J, w k * v k z := (he.const_mul 2).add (h2.const_mul 2)
  have hgi : Integrable g := hi.mono' hgm (Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hg0 z)]; exact h z)
  have e1 : ∫ z, (2 * e z + 2 * ∑ k ∈ J, w k * v k z) = 2 * (∫ z, e z) + 2 * ∑ k ∈ J, w k * ∫ z, v k z := by
    rw [integral_add (he.const_mul 2) (h2.const_mul 2), integral_const_mul, integral_const_mul,
      integral_finsetSum _ fun k hk => (hv k hk).const_mul _]
    simp only [integral_const_mul]
  refine (integral_mono hgi hi h).trans (e1.le.trans ?_)
  have h3 : ∑ k ∈ J, w k * ∫ z, v k z ≤ ∑ k ∈ J, w k * I k := Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hvI k hk) (hw k)
  linarith

/-- The weighted mean, times `η`. -/
def meanFn (J : Finset ℕ) (D : ℕ → ℝ) (η : ℂ → ℝ) (V : ℕ → ℂ → ℝ) (z : ℂ) : ℝ :=
  η z * ((∑ k ∈ J, (D k)⁻¹)⁻¹ * ∑ k ∈ J, (D k)⁻¹ * V k z)

variable {J : Finset ℕ} {η : ℂ → ℝ} {V : ℕ → ℂ → ℝ} {D : ℕ → ℝ} {C ε : ℝ}

lemma contDiff_meanFn (hη : ContDiff ℝ 1 η) (hV : ∀ k ∈ J, ContDiff ℝ 1 (V k)) : ContDiff ℝ 1 (meanFn J D η V) :=
  hη.mul (contDiff_const.mul (ContDiff.sum fun k hk => contDiff_const.mul (hV k hk)))

lemma fderiv_meanFn (hη : ContDiff ℝ 1 η) (hV : ∀ k ∈ J, ContDiff ℝ 1 (V k)) (z : ℂ) : fderiv ℝ (meanFn J D η V) z =
    η z • ((∑ k ∈ J, (D k)⁻¹)⁻¹ • ∑ k ∈ J, (D k)⁻¹ • fderiv ℝ (V k) z) + ((∑ k ∈ J, (D k)⁻¹)⁻¹ * ∑ k ∈ J, (D k)⁻¹ * V k z) • fderiv ℝ η z := by
  have h1 : HasFDerivAt (fun z => (∑ k ∈ J, (D k)⁻¹)⁻¹ * ∑ k ∈ J, (D k)⁻¹ * V k z)
      ((∑ k ∈ J, (D k)⁻¹)⁻¹ • ∑ k ∈ J, (D k)⁻¹ • fderiv ℝ (V k) z) z :=
    (HasFDerivAt.fun_sum fun k hk => (((hV k hk).differentiable one_ne_zero z).hasFDerivAt).const_mul (D k)⁻¹).const_mul _
  exact ((hη.differentiable one_ne_zero z).hasFDerivAt.mul h1).fderiv

/-- **The energy of a weighted mean.** -/
theorem energy_mean (hD : ∀ k ∈ J, 0 < D k) (hη : ContDiff ℝ 1 η) (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) (hηi : Integrable fun z => ‖fderiv ℝ η z‖ ^ 2)
    (hηε : ∫ z, ‖fderiv ℝ η z‖ ^ 2 ≤ ε) (hV : ∀ k ∈ J, ContDiff ℝ 1 (V k)) (hV01 : ∀ k ∈ J, ∀ z, 0 ≤ V k z ∧ V k z ≤ 1)
    (hVi : ∀ k ∈ J, Integrable fun z => ‖fderiv ℝ (V k) z‖ ^ 2) (hVC : ∀ k ∈ J, ∫ z, ‖fderiv ℝ (V k) z‖ ^ 2 ≤ C * D k)
    (hsep : ∀ z, η z ≠ 0 → ∀ k ∈ J, ∀ l ∈ J, k ≠ l → fderiv ℝ (V k) z = 0 ∨ fderiv ℝ (V l) z = 0) (hS : 0 < ∑ k ∈ J, (D k)⁻¹) :
    ∫ z, ‖fderiv ℝ (meanFn J D η V) z‖ ^ 2 ≤ 2 * ε + 2 * C / ∑ k ∈ J, (D k)⁻¹ := by
  set S := ∑ k ∈ J, (D k)⁻¹ with hSdef
  have hΨ01 : ∀ z, |S⁻¹ * ∑ k ∈ J, (D k)⁻¹ * V k z| ≤ 1 := fun z => by
    have h0 : 0 ≤ ∑ k ∈ J, (D k)⁻¹ * V k z := Finset.sum_nonneg fun k hk => mul_nonneg (inv_pos.2 (hD k hk)).le (hV01 k hk z).1
    have h1 : ∑ k ∈ J, (D k)⁻¹ * V k z ≤ S := Finset.sum_le_sum fun k hk => mul_le_of_le_one_right (inv_pos.2 (hD k hk)).le (hV01 k hk z).2
    rw [abs_of_nonneg (mul_nonneg (inv_pos.2 hS).le h0), inv_mul_le_iff₀ hS, mul_one]; exact h1
  have key := integral_mean_le (J := J) (g := fun z => ‖fderiv ℝ (meanFn J D η V) z‖ ^ 2) (e := fun z => ‖fderiv ℝ η z‖ ^ 2)
    (v := fun k z => ‖fderiv ℝ (V k) z‖ ^ 2) (w := fun k => (S⁻¹ * (D k)⁻¹) ^ 2) (I := fun k => C * D k) (fun z => by positivity)
    (((contDiff_meanFn hη hV).continuous_fderiv one_ne_zero).norm.pow 2).aestronglyMeasurable hηi hVi (fun k => by positivity) (fun z => by
      show ‖fderiv ℝ (meanFn J D η V) z‖ ^ 2 ≤ _
      rw [fderiv_meanFn hη hV]
      exact norm_sq_mean (by rw [abs_of_nonneg (hη01 z).1]; exact (hη01 z).2) (hΨ01 z) (hsep z)) hηε hVC
  refine key.trans (le_of_eq ?_)
  have h1 : ∑ k ∈ J, (S⁻¹ * (D k)⁻¹) ^ 2 * (C * D k) = C / S := by
    have h2 : ∀ k ∈ J, (S⁻¹ * (D k)⁻¹) ^ 2 * (C * D k) = S⁻¹ ^ 2 * C * (D k)⁻¹ := fun k hk => by
      have := (hD k hk).ne'; field_simp
    rw [Finset.sum_congr rfl h2, ← Finset.mul_sum, ← hSdef]; field_simp
  rw [h1]; ring

end

end MLC.Quadratic
