import Mathlib

/-!
# The area of a set that is injective modulo a lattice

Two facts for the length–area argument on a torus `ℂ/(2πi ℤ + l ℤ)`, used in the Pommerenke–Levin–Yoccoz inequality:
a univalent function that changes by `w` over each horizontal side of a rectangle has an image of area at least `height · |w|² / width` (`length_area`);
a measurable set that is injective modulo the lattice has area at most `2π Re l` (`volume_le_of_lattice`).
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real

namespace MLC.Foundations.Koebe

/-- Length–area on a rectangle: if `ζ` is injective and changes by `w` over each horizontal side of length `T`, then
`2h |w|² ≤ T · area (ζ (rectangle))`. -/
theorem length_area {ζ : ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O) (hζ : DifferentiableOn ℂ ζ O) {a T h : ℝ} (hT : 0 < T) (_hh : 0 < h)
    (hsub : ∀ x ∈ Icc a (a + T), ∀ t ∈ Ioo (-h) h, (x + t * I : ℂ) ∈ O) (hinj : InjOn ζ (Ioo a (a + T) ×ℂ Ioo (-h) h)) {w : ℂ}
    (hw : ∀ t ∈ Ioo (-h) h, ζ ((a + T : ℝ) + t * I) - ζ (a + t * I) = w) :
    ENNReal.ofReal (2 * h * (‖w‖ ^ 2 / T)) ≤ volume (ζ '' (Ioo a (a + T) ×ℂ Ioo (-h) h)) := by
  set S := Ioo a (a + T) ×ℂ Ioo (-h) h with hS
  have hSO : S ⊆ O := fun z hz => by
    have := hsub z.re (Ioo_subset_Icc_self hz.1) z.im hz.2
    rwa [re_add_im] at this
  have hSm : MeasurableSet S := (isOpen_Ioo.reProdIm isOpen_Ioo).measurableSet
  have hdc : ContinuousOn (deriv ζ) O := (hζ.deriv hO).continuousOn
  have hdet : ∀ d : ℂ, |((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det| = ‖d‖ ^ 2 := fun d => by
    have : ((ContinuousLinearMap.toSpanSingleton ℂ d).restrictScalars ℝ).det = normSq d := by
      rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
      simp [LinearMap.toMatrix_apply, normSq_apply]
    rw [this, normSq_eq_norm_sq, abs_of_nonneg (by positivity)]
  have harea : volume (ζ '' S) = ∫⁻ z in S, ENNReal.ofReal (‖deriv ζ z‖ ^ 2) := by
    rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hSm (f' := fun z => (ContinuousLinearMap.toSpanSingleton ℂ (deriv ζ z)).restrictScalars ℝ)
      (fun z hz => ((hζ.differentiableAt (hO.mem_nhds (hSO hz))).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) hinj]
    simp only [hdet]
  -- each horizontal segment
  have hline : ∀ t ∈ Ioo (-h) h, ENNReal.ofReal (‖w‖ ^ 2 / T) ≤ ∫⁻ x in Ioo a (a + T), ENNReal.ofReal (‖deriv ζ (x + t * I)‖ ^ 2) := by
    intro t ht
    have hc : ContinuousOn (fun x : ℝ => deriv ζ (x + t * I)) (Icc a (a + T)) :=
      hdc.comp (by fun_prop) fun x hx => hsub x hx t ht
    have hle : a ≤ a + T := by linarith
    have hi : IntervalIntegrable (fun x : ℝ => deriv ζ (x + t * I)) volume a (a + T) := (hc.mono (by rw [uIcc_of_le hle])).intervalIntegrable
    have hc2 : ContinuousOn (fun x : ℝ => ‖deriv ζ (x + t * I)‖ ^ 2) (Icc a (a + T)) := hc.norm.pow 2
    have hi2 : IntervalIntegrable (fun x : ℝ => ‖deriv ζ (x + t * I)‖ ^ 2) volume a (a + T) := (hc2.mono (by rw [uIcc_of_le hle])).intervalIntegrable
    have hF : ∫ x in a..(a + T), deriv ζ (x + t * I) = w := by
      rw [← hw t ht]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => ζ (x + t * I)) (fun x hx => ?_) hi
      rw [uIcc_of_le hle] at hx
      have h1 := (hζ.differentiableAt (hO.mem_nhds (hsub x hx t ht))).hasDerivAt
      exact (HasDerivAt.comp_add_const (x : ℂ) (t * I) h1).comp_ofReal
    have h1 : ‖w‖ ≤ ∫ x in a..(a + T), ‖deriv ζ (x + t * I)‖ := by rw [← hF]; exact intervalIntegral.norm_integral_le_integral_norm hle
    have h2 : ‖w‖ ^ 2 / T ≤ ∫ x in a..(a + T), ‖deriv ζ (x + t * I)‖ ^ 2 := by
      set k := ‖w‖ / T
      have h3 : ∫ x in a..(a + T), (2 * k * ‖deriv ζ (x + t * I)‖ - k ^ 2) ≤ ∫ x in a..(a + T), ‖deriv ζ (x + t * I)‖ ^ 2 :=
        intervalIntegral.integral_mono_on hle ((hi.norm.const_mul _).sub intervalIntegrable_const) hi2 fun x _ => by
          nlinarith [sq_nonneg (‖deriv ζ (x + t * I)‖ - k)]
      rw [intervalIntegral.integral_sub (hi.norm.const_mul _) intervalIntegrable_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul] at h3
      have hk : 0 ≤ k := by positivity
      have h4 : ‖w‖ ^ 2 / T = 2 * k * ‖w‖ - (a + T - a) * k ^ 2 := by simp only [k]; field_simp; ring
      rw [h4]; nlinarith [mul_le_mul_of_nonneg_left h1 hk]
    rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] at h2
    rw [← ofReal_integral_eq_lintegral_ofReal (hc2.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (Eventually.of_forall fun x => by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  -- Fubini
  have hm : Measurable fun z => ENNReal.ofReal (‖deriv ζ z‖ ^ 2) := by have := measurable_deriv ζ; fun_prop
  have hfub : ∫⁻ z in S, ENNReal.ofReal (‖deriv ζ z‖ ^ 2) =
      ∫⁻ t in Ioo (-h) h, ∫⁻ x in Ioo a (a + T), ENNReal.ofReal (‖deriv ζ (x + t * I)‖ ^ 2) := by
    rw [← volume_preserving_equiv_real_prod.symm.setLIntegral_comp_preimage hSm hm]
    have e : measurableEquivRealProd.symm ⁻¹' S = Ioo a (a + T) ×ˢ Ioo (-h) h := by ext p; rfl
    have hm' : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (‖deriv ζ (p.1 + p.2 * I)‖ ^ 2) := hm.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1 + p.2 * I : ℂ))
    rw [e, Measure.volume_eq_prod]
    have e2 : ∀ p : ℝ × ℝ, measurableEquivRealProd.symm p = p.1 + p.2 * I := fun p => by
      rw [measurableEquivRealProd_symm_apply]; exact mk_eq_add_mul_I _ _
    simp only [e2]
    rw [setLIntegral_prod_symm _ hm'.aemeasurable]
  rw [harea, hfub]
  calc ENNReal.ofReal (2 * h * (‖w‖ ^ 2 / T)) = ∫⁻ _ in Ioo (-h) h, ENNReal.ofReal (‖w‖ ^ 2 / T) := by
        rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ _ := setLIntegral_mono' measurableSet_Ioo hline

/-- A set that is injective modulo the lattice `2πi ℤ + l ℤ` has area at most `2π Re l`. -/
theorem volume_le_of_lattice {l : ℂ} (hl : 0 < l.re) {S : Set ℂ} (hS : MeasurableSet S)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, ∀ a b : ℤ, x - y = a * (2 * π * I) + b * l → x = y) : volume S ≤ ENNReal.ofReal (2 * π * l.re) := by
  have hpi := Real.pi_pos
  have hli : LinearIndependent ℝ ![(2 * π * I : ℂ), l] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrArg re h; have h2 := congrArg im h
    simp at h1 h2
    have ht : t = 0 := by rcases h1 with h | h <;> [exact h; exact absurd h hl.ne']
    subst ht; simpa [hpi.ne'] using h2
  let b : Module.Basis (Fin 2) ℝ ℂ := basisOfLinearIndependentOfCardEqFinrank hli (by simp [finrank_real_complex])
  have hb : ∀ i, b i = ![(2 * π * I : ℂ), l] i := fun i => by simp [b]
  have hvol : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (2 * π * l.re) := by
    rw [ZSpan.measure_fundamentalDomain b volume Complex.basisOneI, Module.Basis.det_apply, Matrix.det_fin_two]
    have h1 : volume (ZSpan.fundamentalDomain Complex.basisOneI) = 1 := by
      have := Complex.orthonormalBasisOneI.volume_parallelepiped
      rw [Complex.coe_orthonormalBasisOneI, ← Complex.coe_basisOneI] at this
      rw [measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped Complex.basisOneI volume), this]
    rw [h1, mul_one]
    congr 1
    simp [Module.Basis.toMatrix_apply, hb, abs_mul, abs_of_pos hpi, abs_of_pos hl]; ring
  rw [← hvol]
  by_contra hcon
  push Not at hcon
  have : Countable (Submodule.span ℤ (range b)).toAddSubgroup := inferInstanceAs (Countable (Submodule.span ℤ (range b)))
  obtain ⟨u, v, huv, hd⟩ := exists_pair_mem_lattice_not_disjoint_vadd (L := (Submodule.span ℤ (range b)).toAddSubgroup)
    (ZSpan.isAddFundamentalDomain b volume) hS.nullMeasurableSet hcon
  obtain ⟨z, ⟨x, hx, hxz⟩, ⟨y, hy, hyz⟩⟩ := not_disjoint_iff.1 hd
  have hxz : (u : ℂ) + x = z := hxz
  have hyz : (v : ℂ) + y = z := hyz
  have hm : x - y ∈ Submodule.span ℤ (range b) := by
    have : x - y = ((v - u : _) : ℂ) := by push_cast; linear_combination hxz - hyz
    rw [this]; exact (v - u).2
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hm
  rw [Fin.sum_univ_two, hb, hb] at hc
  have := hinj x hx y hy (c 0) (c 1) (by rw [← hc]; simp)
  subst this
  exact huv (Subtype.ext (by linear_combination hxz - hyz))

end MLC.Foundations.Koebe
