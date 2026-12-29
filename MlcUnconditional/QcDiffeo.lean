import MlcUnconditional.InvariantCoefficient
import Mlc.Foundations.FKoebeConformal
import Mlc.Foundations.FKoebeQuarter
import TauCeti.Analysis.Complex.Conformal.LocalDegree
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Diffeomorphisms of the plane with bounded dilatation, and the extension of univalent maps

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal. That the extension of `φ⁻¹ ∘ ψ` to the plane gives the straightening is an idea of the notes of the external project (**[K]**, `Straightening-proof.md`, 3.1, there with the theorems of Slodkowski and Bers-Royden); the extension here is by an explicit formula.

* `IsDiffeo H k`: `H` is a `C¹` diffeomorphism of the plane that keeps the orientation, with `|∂̄H| ≤ k |∂H|`; compositions, inverses.
* `exists_shrink`: a radial diffeomorphism that is `t ↦ l t` on the unit disc and the identity for `|t| ≥ ρ`.
* **`exists_extension`**: a univalent map of the disc of radius `R > 1` agrees on the unit disc with a diffeomorphism of the plane that is affine outside every disc `|w| < r` that contains the image, and its dilatation is bounded by a constant that depends only on `R`.
-/

open MeasureTheory Set Filter Topology NoWanderingDomains
open scoped ComplexConjugate

namespace MLC.Qc

/-- A `C¹` diffeomorphism of the plane with positive Jacobian and dilatation bounded by `k`. -/
structure IsDiffeo (H : ℂ → ℂ) (k : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 H
  homeo : IsHomeomorph H
  nonneg : 0 ≤ k
  lt_one : k < 1
  ne : ∀ z, dz H z ≠ 0
  le : ∀ z, ‖dzbar H z‖ ≤ k * ‖dz H z‖

theorem det_pos_of_le {H : ℂ → ℂ} {k : ℝ} {z : ℂ} (hk : k < 1) (hne : dz H z ≠ 0) (hle : ‖dzbar H z‖ ≤ k * ‖dz H z‖) : 0 < (fderiv ℝ H z).det := by
  have h1 : 0 < ‖dz H z‖ := norm_pos_iff.mpr hne
  have h2 : ‖dzbar H z‖ < ‖dz H z‖ := hle.trans_lt (by nlinarith)
  rw [det_fderiv_eq_wirtinger]
  nlinarith [norm_nonneg (dzbar H z)]

theorem IsDiffeo.det_pos {H : ℂ → ℂ} {k : ℝ} (h : IsDiffeo H k) (z : ℂ) : 0 < (fderiv ℝ H z).det := det_pos_of_le h.lt_one (h.ne z) (h.le z)

/-- A bijective `C¹` map without critical points is a homeomorphism. -/
theorem isDiffeo_of_bijective {H : ℂ → ℂ} {k : ℝ} (hH : ContDiff ℝ 1 H) (hb : Function.Bijective H) (h0 : 0 ≤ k) (h1 : k < 1) (hne : ∀ z, dz H z ≠ 0) (hle : ∀ z, ‖dzbar H z‖ ≤ k * ‖dz H z‖) : IsDiffeo H k := by
  refine ⟨hH, ⟨hH.continuous, ?_, hb⟩, h0, h1, hne, hle⟩
  refine IsOpenMap.of_nhds_le fun z => ?_
  have hd := (det_pos_of_le h1 (hne z) (hle z)).ne'
  have hs : HasStrictFDerivAt H (fderiv ℝ H z) z := hH.contDiffAt.hasStrictFDerivAt (hH.differentiable one_ne_zero z).hasFDerivAt one_ne_zero
  refine (HasStrictFDerivAt.map_nhds_eq_of_equiv (f' := (fderiv ℝ H z).toContinuousLinearEquivOfDetNeZero hd) ?_).ge
  rwa [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]

/-- The bound for a composition. -/
noncomputable def compBound (k k' : ℝ) : ℝ := √(1 - (1 - k ^ 2) / 4 * (1 - k' ^ 2))

theorem compBound_lt {k k' : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) (h0' : 0 ≤ k') (h1' : k' < 1) : compBound k k' < 1 := by
  rw [compBound, Real.sqrt_lt' one_pos]
  have a : 0 < 1 - k ^ 2 := by nlinarith
  have b : 0 < 1 - k' ^ 2 := by nlinarith
  nlinarith [mul_pos a b]

theorem IsDiffeo.comp {F H : ℂ → ℂ} {k k' : ℝ} (hF : IsDiffeo F k') (hH : IsDiffeo H k) : IsDiffeo (F ∘ H) (compBound k k') := by
  have key : ∀ z, dz (F ∘ H) z ≠ 0 ∧ ‖dzbar (F ∘ H) z‖ ≤ compBound k k' * ‖dz (F ∘ H) z‖ := by
    intro z
    obtain ⟨c1, c2⟩ := dz_comp (hF.contDiff.differentiable one_ne_zero (H z)) (hH.contDiff.differentiable one_ne_zero z)
    set p := dz F (H z) with hp
    have hp0 : p ≠ 0 := hF.ne _
    set ν := dzbar F (H z) / p with hν
    have hν' : dzbar F (H z) = p * ν := (mul_div_cancel₀ _ hp0).symm
    have hνk : ‖ν‖ ≤ k' := by rw [hν, norm_div, div_le_iff₀ (norm_pos_iff.mpr hp0)]; exact hF.le _
    obtain ⟨h1, h2⟩ := one_sub_normSq_pull (hH.ne z) (hH.le z) hH.nonneg hH.lt_one (hνk.trans_lt hF.lt_one)
    rw [hν'] at c1 c2
    have e1 : dz (F ∘ H) z = p * (dz H z + ν * conj (dzbar H z)) := by rw [c1]; ring
    have e2 : dzbar (F ∘ H) z = p * (dzbar H z + ν * conj (dz H z)) := by rw [c2]; ring
    have hne : dz (F ∘ H) z ≠ 0 := by rw [e1]; exact mul_ne_zero hp0 h1
    refine ⟨hne, ?_⟩
    rw [← div_le_iff₀ (norm_pos_iff.mpr hne), ← norm_div, e1, e2, mul_div_mul_left _ _ hp0]
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : 0 ≤ (1 - k ^ 2) / 4 := by nlinarith [hH.nonneg, hH.lt_one]
    have h4 : 1 - k' ^ 2 ≤ 1 - ‖ν‖ ^ 2 := by nlinarith [norm_nonneg ν]
    nlinarith [mul_le_mul_of_nonneg_left h4 h3]
  exact ⟨hF.contDiff.comp hH.contDiff, hF.homeo.comp hH.homeo, Real.sqrt_nonneg _, compBound_lt hH.nonneg hH.lt_one hF.nonneg hF.lt_one, fun z => (key z).1, fun z => (key z).2⟩

/-- The inverse has the same dilatation. -/
theorem IsDiffeo.inverse {H g : ℂ → ℂ} {k : ℝ} (h : IsDiffeo H k) (hg : ∀ w, H (g w) = w) : IsDiffeo g k := by
  have eg : ⇑(h.homeo.homeomorph H).symm = g := by
    funext w
    apply h.homeo.injective
    rw [hg, ← IsHomeomorph.homeomorph_apply H h.homeo, Homeomorph.apply_symm_apply]
  have hgC : ContDiff ℝ 1 g := by
    rw [← eg]
    refine Homeomorph.contDiff_symm (f₀' := fun z => (fderiv ℝ H z).toContinuousLinearEquivOfDetNeZero (h.det_pos z).ne') _ (fun z => ?_) h.contDiff
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (h.contDiff.differentiable one_ne_zero z).hasFDerivAt
  have hgh : IsHomeomorph g := eg ▸ (h.homeo.homeomorph H).symm.isHomeomorph
  have key : ∀ w, dz g w ≠ 0 ∧ ‖dzbar g w‖ ≤ k * ‖dz g w‖ := by
    intro w
    obtain ⟨c1, c2⟩ := dz_comp (h.contDiff.differentiable one_ne_zero (g w)) (hgC.differentiable one_ne_zero w)
    have e : H ∘ g = id := funext hg
    have i1 : dz (H ∘ g) w = 1 := by
      rw [e, dz, fderiv_id]
      simp only [ContinuousLinearMap.id_apply]
      linear_combination (-(1 / 2) : ℂ) * Complex.I_sq
    have i2 : dzbar (H ∘ g) w = 0 := by
      rw [e, dzbar, fderiv_id]
      simp only [ContinuousLinearMap.id_apply]
      linear_combination ((1 / 2) : ℂ) * Complex.I_sq
    rw [i1] at c1
    rw [i2] at c2
    have ha : 0 < ‖dz H (g w)‖ := norm_pos_iff.mpr (h.ne _)
    have hn : ‖dz H (g w)‖ * ‖dzbar g w‖ = ‖dzbar H (g w)‖ * ‖dz g w‖ := by
      have := congrArg norm (eq_neg_of_add_eq_zero_left c2.symm)
      rwa [norm_neg, norm_mul, norm_mul, Complex.norm_conj] at this
    have hle : ‖dzbar g w‖ ≤ k * ‖dz g w‖ := by
      have h1 : ‖dz H (g w)‖ * ‖dzbar g w‖ ≤ ‖dz H (g w)‖ * (k * ‖dz g w‖) := by
        rw [hn]
        calc _ ≤ k * ‖dz H (g w)‖ * ‖dz g w‖ := by gcongr; exact h.le _
          _ = _ := by ring
      exact le_of_mul_le_mul_left h1 ha
    refine ⟨fun h0 => ?_, hle⟩
    rw [h0, norm_zero, mul_zero] at hle
    have hb0 : dzbar g w = 0 := norm_le_zero_iff.mp hle
    rw [h0, hb0] at c1
    simp at c1
  exact ⟨hgC, hgh, h.nonneg, h.lt_one, fun w => (key w).1, fun w => (key w).2⟩

/-- A `C¹` diffeomorphism with bounded dilatation is quasiconformal. -/
theorem IsDiffeo.exists_isQCAnalytic {H : ℂ → ℂ} {k : ℝ} (h : IsDiffeo H k) : ∃ b : BeltramiCoeff, IsQCAnalytic H b := isQCAnalytic_of_contDiff h.contDiff h.homeo h.lt_one h.ne h.le

/-- The Wirtinger derivatives, read off from the differential. -/
theorem dz_of_hasFDerivAt {F : ℂ → ℂ} {T : ℂ →L[ℝ] ℂ} {z a b : ℂ} (h : HasFDerivAt F T z) (hT : ∀ v, T v = a * v + b * conj v) : dz F z = a ∧ dzbar F z = b := by
  rw [dz, dzbar, h.fderiv, hT, hT, map_one, Complex.conj_I]
  constructor
  · linear_combination (-(1 / 2 : ℂ) * (a - b)) * Complex.I_sq
  · linear_combination ((1 / 2 : ℂ) * (a - b)) * Complex.I_sq

/-- Multiplication by a constant. -/
theorem isDiffeo_mul {a : ℂ} (ha : a ≠ 0) : IsDiffeo (fun z => a * z) 0 := by
  have h : ∀ z, dz (fun z => a * z) z = a ∧ dzbar (fun z => a * z) z = 0 := fun z =>
    dz_of_hasFDerivAt (((hasDerivAt_id z).const_mul a).hasFDerivAt.restrictScalars ℝ) fun v => by simp [mul_comm]
  refine isDiffeo_of_bijective (by fun_prop) (mulLeft_bijective₀ a ha) le_rfl one_pos (fun z => by rw [(h z).1]; exact ha) fun z => by rw [(h z).2]; simp

/-- **A radial diffeomorphism** that is `t ↦ l t` on the unit disc and the identity for `|t| ≥ ρ`. -/
theorem exists_shrink {l ρ : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hρ : 1 < ρ) : ∃ (κ : ℂ → ℂ) (k : ℝ), IsDiffeo κ k ∧ (∀ t, ‖t‖ ≤ 1 → κ t = l * t) ∧ (∀ t, ρ ≤ ‖t‖ → κ t = t) ∧ ∀ t, ‖κ t‖ ≤ ‖t‖ := by
  have hρ2 : 0 < ρ ^ 2 - 1 := by nlinarith
  set χ : ℝ → ℝ := fun x => Real.smoothTransition ((x - 1) / (ρ ^ 2 - 1)) with hχ
  have hχc : ContDiff ℝ 1 χ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hχm : Monotone χ := Real.smoothTransition.monotone.comp fun x y h => by gcongr
  set p : ℝ → ℝ := fun x => l + (1 - l) * χ x with hp
  have hpc : ContDiff ℝ 1 p := by fun_prop
  have hpm : Monotone p := fun x y h => by have := hχm h; simp only [hp]; nlinarith
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => Real.smoothTransition.nonneg _
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => Real.smoothTransition.le_one _
  have hpl : ∀ x, l ≤ p x := fun x => by have := hχ0 x; simp only [hp]; nlinarith
  have hp1 : ∀ x, p x ≤ 1 := fun x => by have := hχ1 x; simp only [hp]; nlinarith
  have hpin : ∀ x, x ≤ 1 → p x = l := fun x hx => by
    simp only [hp, hχ, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith : x - 1 ≤ 0) hρ2.le), mul_zero, add_zero]
  have hpout : ∀ x, ρ ^ 2 ≤ x → p x = 1 := fun x hx => by
    simp only [hp, hχ, Real.smoothTransition.one_of_one_le ((one_le_div hρ2).mpr (by linarith : ρ ^ 2 - 1 ≤ x - 1))]
    ring
  have hd0 : ∀ x, 0 ≤ deriv p x := fun x => hpm.deriv_nonneg
  have hdc : Continuous (deriv p) := hpc.continuous_deriv le_rfl
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ x, 0 ≤ x → x * deriv p x ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := ρ ^ 2)).exists_bound_of_continuousOn (f := fun x => x * deriv p x) (by fun_prop)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, by positivity⟩)
    refine ⟨B, hB0, fun x hx => ?_⟩
    rcases le_or_gt x (ρ ^ 2) with h | h
    · exact (le_abs_self _).trans (hB x ⟨hx, h⟩)
    · have : deriv p x = 0 := by
        have : p =ᶠ[𝓝 x] fun _ => 1 := by filter_upwards [lt_mem_nhds h] with y hy using hpout y hy.le
        rw [this.deriv_eq]; simp
      rw [this, mul_zero]; exact hB0
  set κ : ℂ → ℂ := fun t => (p (‖t‖ ^ 2) : ℂ) * t with hκ
  have hn : ∀ t : ℂ, HasFDerivAt (fun t : ℂ => ‖t‖ ^ 2) (2 • (innerSL ℝ t)) t := fun t => by simpa using (hasStrictFDerivAt_norm_sq t).hasFDerivAt
  have hκc : ContDiff ℝ 1 κ := by
    have h1 : ContDiff ℝ 1 fun t : ℂ => p (‖t‖ ^ 2) := hpc.comp (contDiff_norm_sq ℝ)
    exact (Complex.ofRealCLM.contDiff.comp h1).mul contDiff_id
  have hκd : ∀ t, dz κ t = (p (‖t‖ ^ 2) + ‖t‖ ^ 2 * deriv p (‖t‖ ^ 2) : ℝ) ∧ dzbar κ t = t ^ 2 * (deriv p (‖t‖ ^ 2) : ℝ) := by
    intro t
    have h1 := ((hpc.differentiable one_ne_zero (‖t‖ ^ 2)).hasDerivAt).comp_hasFDerivAt t (hn t)
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp t h1).mul (hasFDerivAt_id (𝕜 := ℝ) t)
    refine dz_of_hasFDerivAt h2 fun v => ?_
    have e : (‖t‖ ^ 2 : ℂ) = t * conj t := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have e2 : (v.re * t.re + v.im * t.im : ℂ) * 2 = conj t * v + t * conj v := by
      apply Complex.ext <;> simp <;> ring
    simp
    rw [e]
    linear_combination (deriv p (‖t‖ ^ 2) * t : ℂ) * e2
  have hnκ : ∀ t, ‖κ t‖ = p (‖t‖ ^ 2) * ‖t‖ := fun t => by
    simp only [hκ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hl.le.trans (hpl _))]
  have hinc : ∀ x y : ℝ, 0 ≤ x → x < y → p (x ^ 2) * x < p (y ^ 2) * y := fun x y hx hxy => by
    have h1 : p (x ^ 2) ≤ p (y ^ 2) := hpm (by nlinarith)
    have h2 := hl.trans_le (hpl (y ^ 2))
    nlinarith
  have hbij : Function.Bijective κ := by
    constructor
    · intro s t h
      have h1 : ‖s‖ = ‖t‖ := by
        have := congrArg norm h
        rw [hnκ, hnκ] at this
        rcases lt_trichotomy ‖s‖ ‖t‖ with h | h | h
        · exact absurd this (hinc _ _ (norm_nonneg _) h).ne
        · exact h
        · exact absurd this (hinc _ _ (norm_nonneg _) h).ne'
      simp only [hκ, h1] at h
      exact mul_left_cancel₀ (by exact_mod_cast (hl.trans_le (hpl _)).ne') h
    · intro w
      have hcont : ContinuousOn (fun x : ℝ => p (x ^ 2) * x) (Icc 0 (‖w‖ + ρ)) := by have := hpc.continuous; fun_prop
      have h1 : ‖w‖ ∈ Icc (p (0 ^ 2) * 0) (p ((‖w‖ + ρ) ^ 2) * (‖w‖ + ρ)) := by
        rw [hpout ((‖w‖ + ρ) ^ 2) (pow_le_pow_left₀ (by linarith) (by linarith [norm_nonneg w]) 2)]
        constructor
        · simp
        · linarith
      obtain ⟨x, hx, hxw⟩ := intermediate_value_Icc (by positivity) hcont h1
      have hpx := hl.trans_le (hpl (x ^ 2))
      refine ⟨w / p (x ^ 2), ?_⟩
      have : ‖w / (p (x ^ 2) : ℂ)‖ = x := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpx.le, ← hxw]; field_simp
      simp only [hκ, this]
      exact mul_div_cancel₀ _ (by exact_mod_cast hpx.ne')
  have hlB : 0 < l + B := by linarith
  refine ⟨κ, B / (l + B), isDiffeo_of_bijective hκc hbij (by positivity) (by rw [div_lt_one hlB]; linarith) (fun t => ?_) fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun t => ?_⟩
  · rw [(hκd t).1]
    exact_mod_cast (add_pos_of_pos_of_nonneg (hl.trans_le (hpl _)) (mul_nonneg (by positivity) (hd0 _))).ne'
  · have h1 := hB (‖t‖ ^ 2) (by positivity)
    have h2 := hpl (‖t‖ ^ 2)
    have h3 : 0 ≤ ‖t‖ ^ 2 * deriv p (‖t‖ ^ 2) := mul_nonneg (by positivity) (hd0 _)
    rw [(hκd t).1, (hκd t).2, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hd0 _), Real.norm_of_nonneg (by linarith), div_mul_eq_mul_div, le_div_iff₀ hlB]
    nlinarith
  · simp only [hκ, hpin _ (by nlinarith [norm_nonneg t] : ‖t‖ ^ 2 ≤ 1)]
  · simp only [hκ, hpout _ (pow_le_pow_left₀ (by linarith) ht 2), Complex.ofReal_one, one_mul]
  · rw [hnκ]
    exact mul_le_of_le_one_left (norm_nonneg _) (hp1 _)

/-- A map whose differential is near multiplication by `a` is a diffeomorphism of the plane. -/
theorem isDiffeo_of_near {H : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0) (hH : ContDiff ℝ 1 H) {A : ℂ →L[ℝ] ℂ} (hA : ∀ v, A v = a * v) (hb : ∀ z, ‖fderiv ℝ H z - A‖ ≤ ‖a‖ / 4) : IsDiffeo H (1 / 3) := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hA' : HasFDerivAt (A : ℂ → ℂ) A 0 := A.hasFDerivAt
  obtain ⟨d1, d2⟩ := dz_of_hasFDerivAt (b := 0) hA' fun v => by rw [hA]; ring
  have hdet : A.det ≠ 0 := by
    have := det_fderiv_eq_wirtinger A 0
    rw [hA'.fderiv, d1, d2, norm_zero] at this
    rw [this]; simpa using ha
  set E := A.toContinuousLinearEquivOfDetNeZero hdet with hE
  have eE : (E : ℂ →L[ℝ] ℂ) = A := ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet
  have hN : ‖(E.symm : ℂ →L[ℝ] ℂ)‖ ≤ ‖a‖⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    have h1 : a * E.symm w = w := by rw [← hA, ← eE]; simp
    have h2 : ‖a‖ * ‖E.symm w‖ = ‖w‖ := by rw [← norm_mul, h1]
    change ‖E.symm w‖ ≤ _
    rw [← h2, inv_mul_cancel_left₀ ha'.ne']
  have hNpos : 0 < ‖(E.symm : ℂ →L[ℝ] ℂ)‖ := E.norm_symm_pos
  set c : NNReal := ⟨‖a‖ / 4, by positivity⟩ with hc
  have hcN : c < ‖(E.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_inv, coe_nnNorm]
    calc ‖a‖ / 4 < ‖a‖ := by linarith
      _ ≤ _ := (le_inv_comm₀ ha' hNpos).mpr hN
  have hap : ApproximatesLinearOn H (E : ℂ →L[ℝ] ℂ) univ c := by
    intro x _ y _
    exact (convex_univ (𝕜 := ℝ) (E := ℂ)).norm_image_sub_le_of_norm_fderiv_le' (f := H) (φ := (E : ℂ →L[ℝ] ℂ)) (C := ‖a‖ / 4) (𝕜 := ℝ) (fun x _ => hH.differentiable one_ne_zero x) (fun x _ => by rw [eE]; exact hb x) (mem_univ y) (mem_univ x)
  have hhom : IsHomeomorph H := (hap.toHomeomorph H (Or.inr hcN)).isHomeomorph
  have h1 : ∀ z, 3 / 4 * ‖a‖ ≤ ‖dz H z‖ ∧ ‖dzbar H z‖ ≤ ‖a‖ / 4 := fun z => by
    obtain ⟨e1, e2⟩ := dz_sub_le H A z 0
    rw [hA'.fderiv, d1] at e1
    rw [hA'.fderiv, d2, sub_zero] at e2
    have := norm_sub_norm_le a (dz H z)
    rw [norm_sub_rev] at this
    exact ⟨by linarith [hb z], e2.trans (hb z)⟩
  exact ⟨hH, hhom, by norm_num, by norm_num, fun z => norm_pos_iff.mp (by linarith [(h1 z).1]), fun z => by linarith [(h1 z).1, (h1 z).2]⟩

/-- **The conjugate of a radial diffeomorphism by a univalent map**, continued by the identity. -/
theorem exists_transport {m κ : ℂ → ℂ} {R ρ k : ℝ} (hm : DifferentiableOn ℂ m (Metric.ball 0 R)) (hmi : InjOn m (Metric.ball 0 R)) (hρR : ρ < R) (hκ : IsDiffeo κ k) (hout : ∀ t, ρ ≤ ‖t‖ → κ t = t) (hle : ∀ t, ‖κ t‖ ≤ ‖t‖) :
    ∃ Θ : ℂ → ℂ, IsDiffeo Θ k ∧ (∀ t ∈ Metric.ball (0 : ℂ) R, Θ (m t) = m (κ t)) ∧ ∀ z ∉ m '' Metric.closedBall 0 ρ, Θ z = z := by
  classical
  set B := Metric.ball (0 : ℂ) R with hB
  have hBo : IsOpen B := Metric.isOpen_ball
  have hW : IsOpen (m '' B) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hBo hm hmi
  set n := Function.invFunOn m B with hn
  have hnm : ∀ t ∈ B, n (m t) = t := fun t ht => hmi.leftInvOn_invFunOn ht
  have hnh : DifferentiableOn ℂ n (m '' B) := hm.invFunOn hBo hmi
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ B := Metric.closedBall_subset_ball hρR
  have hK : IsClosed (m '' Metric.closedBall 0 ρ) := ((isCompact_closedBall _ _).image_of_continuousOn (hm.continuousOn.mono hsub)).isClosed
  have hκB : ∀ t ∈ B, κ t ∈ B := fun t ht => by
    rw [hB, mem_ball_zero_iff] at ht ⊢; exact (hle t).trans_lt ht
  set Θ : ℂ → ℂ := fun z => if z ∈ m '' B then m (κ (n z)) else z with hΘ
  have hΘm : ∀ t ∈ B, Θ (m t) = m (κ t) := fun t ht => by simp only [hΘ, ite_eq_left (mem_image_of_mem m ht), hnm t ht]
  have hΘo : ∀ z ∉ m '' Metric.closedBall 0 ρ, Θ z = z := fun z hz => by
    by_cases h : z ∈ m '' B
    · obtain ⟨t, ht, rfl⟩ := h
      rw [hΘm t ht, hout t]
      by_contra h
      exact hz ⟨t, by rw [mem_closedBall_zero_iff]; exact (not_le.mp h).le, rfl⟩
    · simp only [hΘ, ite_eq_right h]
  have hin : ∀ t ∈ B, Θ =ᶠ[𝓝 (m t)] m ∘ κ ∘ n := fun t ht => by
    filter_upwards [hW.mem_nhds (mem_image_of_mem m ht)] with z hz
    simp only [hΘ, ite_eq_left hz, Function.comp_apply]
  have hoff : ∀ z ∉ m '' B, Θ =ᶠ[𝓝 z] id := fun z hz => by
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hz (image_mono hsub h)] with y hy using hΘo y hy
  have hC : ContDiff ℝ 1 Θ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases h : z ∈ m '' B
    · obtain ⟨t, ht, rfl⟩ := h
      refine ContDiffAt.congr_of_eventuallyEq ?_ (hin t ht)
      have a1 : ContDiffAt ℝ 1 n (m t) := ((hnh.contDiffOn hW).contDiffAt (hW.mem_nhds (mem_image_of_mem m ht))).restrict_scalars ℝ
      have a2 : ContDiffAt ℝ 1 m (κ (n (m t))) := by
        rw [hnm t ht]
        exact ((hm.contDiffOn hBo).contDiffAt (hBo.mem_nhds (hκB t ht))).restrict_scalars ℝ
      exact ContDiffAt.comp (g := m) (f := κ ∘ n) (m t) a2 (ContDiffAt.comp (g := κ) (f := n) (m t) hκ.contDiff.contDiffAt a1)
    · exact contDiffAt_id.congr_of_eventuallyEq (hoff z h)
  have hdz : ∀ z, dz Θ z ≠ 0 ∧ ‖dzbar Θ z‖ ≤ k * ‖dz Θ z‖ := by
    intro z
    by_cases h : z ∈ m '' B
    · obtain ⟨t, ht, rfl⟩ := h
      have a1 : HasDerivAt n (deriv n (m t)) (m t) := (hnh.differentiableAt (hW.mem_nhds (mem_image_of_mem m ht))).hasDerivAt
      have a2 : HasDerivAt m (deriv m (κ t)) (κ t) := (hm.differentiableAt (hBo.mem_nhds (hκB t ht))).hasDerivAt
      have a3 := (hκ.contDiff.differentiable one_ne_zero t).hasFDerivAt
      have hn0 : deriv n (m t) ≠ 0 := by
        refine TauCeti.deriv_ne_zero_of_injOn hnh hW (fun a ha b hb e => ?_) (mem_image_of_mem m ht)
        rw [← Function.invFunOn_eq ha, ← Function.invFunOn_eq hb]; exact congrArg m e
      have hm0 : deriv m (κ t) ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hm hBo hmi (hκB t ht)
      have a3' : HasFDerivAt κ (fderiv ℝ κ t) (n (m t)) := by rwa [hnm t ht]
      have a4 := a3'.comp (m t) (a1.hasFDerivAt.restrictScalars ℝ)
      have a2' : HasFDerivAt m ((ContinuousLinearMap.toSpanSingleton ℂ (deriv m (κ t))).restrictScalars ℝ) ((κ ∘ n) (m t)) := by
        rw [Function.comp_apply, hnm t ht]; exact a2.hasFDerivAt.restrictScalars ℝ
      have a5 := (a2'.comp (m t) a4).congr_of_eventuallyEq (hin t ht)
      obtain ⟨e1, e2⟩ := dz_of_hasFDerivAt (a := deriv m (κ t) * dz κ t * deriv n (m t)) (b := deriv m (κ t) * dzbar κ t * conj (deriv n (m t))) a5 fun v => by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
        rw [fderiv_apply_eq κ, map_mul]
        ring
      rw [e1, e2]
      refine ⟨mul_ne_zero (mul_ne_zero hm0 (hκ.ne t)) hn0, ?_⟩
      simp only [norm_mul, Complex.norm_conj]
      calc _ ≤ ‖deriv m (κ t)‖ * (k * ‖dz κ t‖) * ‖deriv n (m t)‖ := by gcongr; exact hκ.le t
        _ = _ := by ring
    · have hd : HasFDerivAt Θ (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).congr_of_eventuallyEq (hoff z h)
      obtain ⟨e1, e2⟩ := dz_of_hasFDerivAt (a := 1) (b := 0) hd fun v => by simp
      rw [e1, e2]
      simp [hκ.nonneg]
  have hbij : Function.Bijective Θ := by
    constructor
    · intro x y e
      by_cases hx : x ∈ m '' B <;> by_cases hy : y ∈ m '' B
      · obtain ⟨s, hs, rfl⟩ := hx
        obtain ⟨t, ht, rfl⟩ := hy
        rw [hΘm s hs, hΘm t ht] at e
        rw [hκ.homeo.injective (hmi (hκB s hs) (hκB t ht) e)]
      · obtain ⟨s, hs, rfl⟩ := hx
        rw [hΘm s hs, hΘo y fun h => hy (image_mono hsub h)] at e
        exact absurd (e ▸ mem_image_of_mem m (hκB s hs)) hy
      · obtain ⟨t, ht, rfl⟩ := hy
        rw [hΘm t ht, hΘo x fun h => hx (image_mono hsub h)] at e
        exact absurd (e ▸ mem_image_of_mem m (hκB t ht)) hx
      · rwa [hΘo x fun h => hx (image_mono hsub h), hΘo y fun h => hy (image_mono hsub h)] at e
    · intro w
      by_cases hw : w ∈ m '' B
      · obtain ⟨s, hs, rfl⟩ := hw
        obtain ⟨t, rfl⟩ := hκ.homeo.surjective s
        have ht : t ∈ B := by
          by_contra h
          rw [hB, mem_ball_zero_iff, not_lt] at h
          rw [hout t (hρR.le.trans h), hB, mem_ball_zero_iff] at hs
          linarith
        exact ⟨m t, hΘm t ht⟩
      · exact ⟨w, hΘo w fun h => hw (image_mono hsub h)⟩
  exact ⟨Θ, isDiffeo_of_bijective hC hbij hκ.nonneg hκ.lt_one (fun z => (hdz z).1) fun z => (hdz z).2, hΘm, hΘo⟩

/-- The derivative of a univalent map of the unit disc near `0`. -/
theorem norm_deriv_sub_le {m : ℂ → ℂ} (hm : DifferentiableOn ℂ m (Metric.ball 0 1)) (hmi : InjOn m (Metric.ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1 / 4) : ‖deriv m z - deriv m 0‖ ≤ 16 * ‖z‖ * ‖deriv m 0‖ := by
  have hsub : Metric.ball (0 : ℂ) (1 / 4) ⊆ Metric.ball 0 1 := Metric.ball_subset_ball (by norm_num)
  have h1 : ∀ w ∈ Metric.ball (0 : ℂ) (1 / 4), ‖deriv m w‖ ≤ 3 * ‖deriv m 0‖ := fun w hw => by
    refine (Foundations.Koebe.conformal_distortion hm hmi (hsub hw)).2.trans ?_
    rw [mem_ball_zero_iff] at hw
    have h2 : (1 + ‖w‖) / (1 - ‖w‖) ^ 3 ≤ 3 := by
      rw [div_le_iff₀ (by have : 0 < 1 - ‖w‖ := by linarith
                          positivity)]
      have : (3 / 4 : ℝ) ^ 3 ≤ (1 - ‖w‖) ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
      nlinarith
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have h2 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := deriv m) (c := 0) (R₁ := 1 / 4) (R₂ := 4 * ‖deriv m 0‖) (((hm.deriv Metric.isOpen_ball)).mono hsub) (fun w hw => by
    rw [mem_closedBall_iff_norm]
    linarith [norm_sub_le (deriv m w) (deriv m 0), h1 w hw]) (z := z) (by simpa using hz)
  rw [dist_eq_norm, dist_eq_norm, sub_zero] at h2
  exact h2.trans_eq (by ring)

/-- Koebe's quarter theorem for a univalent map of the unit disc. -/
theorem exists_eq_of_quarter {m : ℂ → ℂ} (hm : DifferentiableOn ℂ m (Metric.ball 0 1)) (hmi : InjOn m (Metric.ball 0 1)) {w : ℂ} (hw : ‖w - m 0‖ < ‖deriv m 0‖ / 4) : ∃ z ∈ Metric.ball (0 : ℂ) 1, m z = w := by
  have ha : deriv m 0 ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hm Metric.isOpen_ball hmi (Metric.mem_ball_self one_pos)
  have ha' : 0 < ‖deriv m 0‖ := norm_pos_iff.mpr ha
  obtain ⟨z, hz, e⟩ := Foundations.Koebe.koebe_quarter (Foundations.Koebe.isSchlicht_normalize_disc hm hmi) (show (w - m 0) / deriv m 0 ∈ _ by
    rw [mem_ball_zero_iff, norm_div, div_lt_iff₀ ha']; linarith)
  exact ⟨z, hz, by simpa [div_left_inj₀ ha] using e⟩

/-- **A univalent map of a disc of radius `R > 1` agrees on the unit disc with a diffeomorphism of the plane that is affine outside every disc `|w| < r` that contains the image.** The bound of its dilatation depends only on `R`. -/
theorem exists_extension_deriv {R : ℝ} (hR : 1 < R) : ∃ k l : ℝ, 0 ≤ k ∧ k < 1 ∧ 0 < l ∧ ∀ m : ℂ → ℂ, DifferentiableOn ℂ m (Metric.ball 0 R) → InjOn m (Metric.ball 0 R) →
    ∃ Ω : ℂ → ℂ, IsDiffeo Ω k ∧ (∀ z, ‖z‖ ≤ 1 → Ω z = m z) ∧ ∀ r, MapsTo m (Metric.ball 0 R) (Metric.ball 0 r) → ∀ w, r ≤ ‖w‖ → Ω ((w - m 0) / (deriv m 0 * l)) = w := by
  obtain ⟨C, hC, hext⟩ := exists_affine_extension
  set l : ℝ := min (1 / 12) (1 / (4 * (1 + 2 * C)) / 48) with hldef
  have hl : 0 < l := lt_min (by norm_num) (by positivity)
  have hl12 : l ≤ 1 / 12 := min_le_left _ _
  have hl1 : l ≤ 1 := by linarith
  obtain ⟨κ, kκ, hκ, hκ1, hκ2, hκ3⟩ := exists_shrink (ρ := (1 + R) / 2) hl hl1 (by linarith)
  refine ⟨compBound 0 (compBound (1 / 3) kκ), l, Real.sqrt_nonneg _, compBound_lt le_rfl one_pos (Real.sqrt_nonneg _) (compBound_lt (by norm_num) (by norm_num) hκ.nonneg hκ.lt_one), hl, fun m hm hmi => ?_⟩
  set a := deriv m 0 with ha
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) R := Metric.mem_ball_self (by linarith)
  have ha0 : a ≠ 0 := TauCeti.deriv_ne_zero_of_injOn hm Metric.isOpen_ball hmi h0
  have h1R : Metric.ball (0 : ℂ) 1 ⊆ Metric.ball 0 R := Metric.ball_subset_ball hR.le
  have hnear : ∀ z, ‖z‖ < 3 * l → z ∈ Metric.ball (0 : ℂ) R ∧ ‖deriv m z - a‖ ≤ 1 / (4 * (1 + 2 * C)) * ‖a‖ := fun z hz => by
    refine ⟨by rw [mem_ball_zero_iff]; linarith, (norm_deriv_sub_le (hm.mono h1R) (hmi.mono h1R) (by linarith)).trans ?_⟩
    have : l ≤ 1 / (4 * (1 + 2 * C)) / 48 := min_le_right _ _
    have h3 : 16 * ‖z‖ ≤ 1 / (4 * (1 + 2 * C)) := by linarith
    exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) R, HasFDerivAt m ((ContinuousLinearMap.toSpanSingleton ℂ (deriv m z)).restrictScalars ℝ) z := fun z hz =>
    (hm.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
  obtain ⟨H, hH1, hH2, hH3, hH4⟩ := hext m 0 l (1 / (4 * (1 + 2 * C)) * ‖a‖) hl (by positivity) fun z hz => by
    rw [sub_zero] at hz
    obtain ⟨h1, h2⟩ := hnear z hz
    refine ⟨((hm.contDiffOn Metric.isOpen_ball).contDiffAt (Metric.isOpen_ball.mem_nhds h1)).restrict_scalars ℝ, ?_⟩
    rw [(hd z h1).fderiv, (hd 0 h0).fderiv]
    refine (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => le_of_eq ?_).trans h2
    simp only [sub_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
    rw [← mul_sub, norm_mul, mul_comm]
  simp only [sub_zero] at hH2 hH3
  have hAv : ∀ v, fderiv ℝ m 0 v = a * v := fun v => by rw [(hd 0 h0).fderiv]; simp [mul_comm, ha]
  have hHd : IsDiffeo H (1 / 3) := isDiffeo_of_near ha0 hH1 hAv fun z => (hH4 z).trans_eq (by field_simp)
  obtain ⟨Θ, hΘ, hΘ1, hΘ2⟩ := exists_transport hm hmi (by linarith : (1 + R) / 2 < R) hκ hκ2 hκ3
  obtain ⟨θ, hθ⟩ : ∃ θ : ℂ → ℂ, ∀ w, Θ (θ w) = w := ⟨_, fun w => (hΘ.homeo.surjective w).choose_spec⟩
  have hθΘ : ∀ z, θ (Θ z) = z := fun z => hΘ.homeo.injective (hθ (Θ z))
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  refine ⟨(θ ∘ H) ∘ fun z => l * z, ((hΘ.inverse hθ).comp hHd).comp (isDiffeo_mul hl0), fun z hz => ?_, fun r hr w hw => ?_⟩
  · have hz' : z ∈ Metric.ball (0 : ℂ) R := by rw [mem_ball_zero_iff]; linarith
    have hlz : ‖(l : ℂ) * z‖ ≤ l := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]; exact mul_le_of_le_one_right hl.le hz
    simp only [Function.comp_apply]
    rw [hH2 _ hlz, ← hκ1 z hz, ← hΘ1 z hz', hθΘ]
  · have hq : ‖a‖ / 4 ≤ ‖w - m 0‖ := by
      by_contra h
      obtain ⟨z, hz, e⟩ := exists_eq_of_quarter (hm.mono h1R) (hmi.mono h1R) (not_le.mp h)
      have := hr (h1R hz)
      rw [e, mem_ball_zero_iff] at this
      linarith
    have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha0
    have e1 : (l : ℂ) * ((w - m 0) / (a * l)) = (w - m 0) / a := by field_simp
    have h2 : 2 * l ≤ ‖(w - m 0) / a‖ := by
      rw [norm_div, le_div_iff₀ ha']
      nlinarith
    have hnot : w ∉ m '' Metric.closedBall 0 ((1 + R) / 2) := by
      rintro ⟨t, ht, rfl⟩
      have := hr (Metric.closedBall_subset_ball (by linarith : (1 + R) / 2 < R) ht)
      rw [mem_ball_zero_iff] at this
      linarith
    simp only [Function.comp_apply]
    rw [e1, hH3 _ h2, hAv, mul_div_cancel₀ _ ha0, add_sub_cancel]
    conv_lhs => rw [← hΘ2 _ hnot]
    exact hθΘ _

/-- The same without the value of the factor. -/
theorem exists_extension {R : ℝ} (hR : 1 < R) : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ m : ℂ → ℂ, DifferentiableOn ℂ m (Metric.ball 0 R) → InjOn m (Metric.ball 0 R) →
    ∃ Ω : ℂ → ℂ, IsDiffeo Ω k ∧ (∀ z, ‖z‖ ≤ 1 → Ω z = m z) ∧ ∃ a : ℂ, a ≠ 0 ∧ ∀ r, MapsTo m (Metric.ball 0 R) (Metric.ball 0 r) → ∀ w, r ≤ ‖w‖ → Ω ((w - m 0) / a) = w := by
  obtain ⟨k, l, h1, h2, h3, h⟩ := exists_extension_deriv hR
  refine ⟨k, h1, h2, fun m hm hmi => ?_⟩
  obtain ⟨Ω, a1, a2, a3⟩ := h m hm hmi
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  exact ⟨Ω, a1, a2, _, mul_ne_zero (TauCeti.deriv_ne_zero_of_injOn hm Metric.isOpen_ball hmi (Metric.mem_ball_self (by linarith))) hl0, a3⟩

end MLC.Qc
