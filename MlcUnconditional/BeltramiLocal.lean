import NoWanderingDomains.QC.MRMT.Uniqueness
import TauCeti.Analysis.Complex.Wirtinger.Weyl

/-!
# Maps that preserve a Beltrami coefficient

For stage 9 of `docs/plans/bounded_satellites.md` (the growth of the widths, by straightening). The measurable Riemann mapping theorem is used in the port of the code of Li and Luo (`NoWanderingDomains`), only in modules that the owner's port has too; no code of Kurik, no result of Jaswal.

* `differentiableOn_of_dzbar`: Weyl's lemma on an open set, from the distributional form in Tau Ceti.
* **`differentiableOn_comp_inverse`**: two quasiconformal maps whose coefficients agree on an open set differ there by a holomorphic map.
* `exists_affine_extension`, `exists_perturbation`, `exists_global`: a `C¹` map with positive Jacobian at a point agrees near it with a quasiconformal map of the plane.
* **`differentiableAt_conj`**: if `G` preserves the coefficient of `f` near `z₀`, then `f ∘ G ∘ f⁻¹` is holomorphic near `f z₀`.
-/

open MeasureTheory Set Filter Topology NoWanderingDomains
open scoped ComplexConjugate

namespace MLC.Qc

/-- A real differential by its two Wirtinger derivatives. -/
theorem fderiv_apply_eq (F : ℂ → ℂ) (z v : ℂ) : fderiv ℝ F z v = dz F z * v + dzbar F z * conj v := by
  set T := fderiv ℝ F z with hT
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    simp [Complex.re_add_im]
  have hTv : T v = v.re * T 1 + v.im * T Complex.I := by
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hc : conj v = v.re - v.im * Complex.I := by
    apply Complex.ext <;> simp
  have hv' : v = v.re + v.im * Complex.I := (Complex.re_add_im v).symm
  simp only [dz, dzbar, ← hT]
  rw [hTv, hc]
  linear_combination (-(1 / 2 : ℂ) * (T 1 - Complex.I * T Complex.I)) * hv' + ((v.im : ℂ) * T Complex.I) * Complex.I_sq

/-- The dilatation of a coefficient bounds its norm. -/
theorem normInf_le (b : BeltramiCoeff) : b.normInf ≤ (b.K - 1) / (b.K + 1) := by
  have h1 := b.normInf_lt_one
  have h2 := b.one_le_K
  have e : b.K * (1 - b.normInf) = 1 + b.normInf := by
    rw [show b.K = (1 + b.normInf) / (1 - b.normInf) from rfl, div_mul_cancel₀ _ (by linarith)]
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- Quasiconformal maps are quasiconformal in the geometric sense. -/
theorem geometric {f : ℂ → ℂ} {b : BeltramiCoeff} (h : IsQCAnalytic f b) : IsQCGeometric f b.K :=
  isQCGeometric_of_isQCAnalytic b.one_le_K (normInf_le b) h

/-- A quasiconformal map takes null sets to null sets. -/
theorem volume_image_eq_zero {f : ℂ → ℂ} {b : BeltramiCoeff} (h : IsQCAnalytic f b) {S : Set ℂ} (hS : volume S = 0) : volume (f '' S) = 0 := by
  obtain ⟨p, gx, gy, hp, hg, hx, hy⟩ := h.exists_weakGradient_memLpLocOn_gt_two
  exact lusinN_image_null_of_weakGradient hp h.1.1.continuous hg hx hy hS

/-- What holds almost everywhere in the source holds almost everywhere in the target. -/
theorem ae_of_ae_inverse {f g : ℂ → ℂ} {b : BeltramiCoeff} (h : IsQCAnalytic f b) (hg : ∀ w, f (g w) = w) {P : ℂ → Prop} (hP : ∀ᵐ z, P z) : ∀ᵐ w, P (g w) := by
  refine ae_iff.mpr (measure_mono_null ?_ (volume_image_eq_zero h (ae_iff.mp hP)))
  exact fun w hw => ⟨g w, hw, hg w⟩

/-- **Weyl's lemma on an open set**, for a quasiconformal map whose coefficient vanishes there. -/
theorem differentiableOn_of_dzbar {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) {W : Set ℂ} (hW : IsOpen W) (h0 : ∀ᵐ z, z ∈ W → dzbar f z = 0) :
    DifferentiableOn ℂ f W := by
  have hc : Continuous f := hf.1.1.continuous
  obtain ⟨-, gx, gy, ⟨hwx, hwy⟩, hmx, hmy⟩ := hf.2.1
  have hx : LocallyIntegrableOn gx univ := locallyIntegrableOn_of_memLpLocOn (p := 2) (by norm_num) (by rw [ENNReal.ofReal_ofNat]; exact hmx)
  have hy : LocallyIntegrableOn gy univ := locallyIntegrableOn_of_memLpLocOn (p := 2) (by norm_num) (by rw [ENNReal.ofReal_ofNat]; exact hmy)
  have hd := IsQCAnalytic.ae_differentiableAt hf
  have ex := fderiv_ae_eq_weakDirDeriv hwx hx hd (Or.inl rfl) hc.locallyIntegrable
  have ey := fderiv_ae_eq_weakDirDeriv hwy hy hd (Or.inr rfl) hc.locallyIntegrable
  have hz : ∀ᵐ z, z ∈ W → gx z + Complex.I * gy z = 0 := by
    filter_upwards [h0, ex, ey] with z a b c hz
    have := a hz
    rw [dzbar, b, c] at this
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  refine (show TauCeti.HasWeakConjWirtingerDerivOn volume ⟨W, hW⟩ f 0 from ?_).differentiableOn hc.continuousOn
  rw [TauCeti.hasWeakConjWirtingerDerivOn_iff]
  refine ⟨inferInstance, hc.locallyIntegrable.locallyIntegrableOn _, (locallyIntegrable_zero).locallyIntegrableOn _, fun φ => ?_⟩
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (φ : ℂ → ℝ) := φ.contDiff
  have hs : HasCompactSupport (φ : ℂ → ℝ) := φ.hasCompactSupport
  have hl : ∀ z v, lineDeriv ℝ (φ : ℂ → ℝ) z v = fderiv ℝ (φ : ℂ → ℝ) z v := fun z v => (hφ.differentiable (by simp) z).lineDeriv_eq_fderiv
  simp only [hl]
  rw [hwx φ hφ hs (subset_univ _), hwy φ hφ hs (subset_univ _)]
  have ix : Integrable fun z => (φ : ℂ → ℝ) z • gx z := (locallyIntegrableOn_univ.mp hx).integrable_smul_left_of_hasCompactSupport hφ.continuous hs
  have iy : Integrable fun z => (φ : ℂ → ℝ) z • gy z := (locallyIntegrableOn_univ.mp hy).integrable_smul_left_of_hasCompactSupport hφ.continuous hs
  have key : (∫ z, (φ : ℂ → ℝ) z • gx z) + Complex.I * ∫ z, (φ : ℂ → ℝ) z • gy z = 0 := by
    rw [← integral_const_mul, ← integral_add ix (iy.const_mul _)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hz] with z hz
    by_cases h : z ∈ W
    · have := hz h
      simp only [Pi.zero_apply, Complex.real_smul]
      linear_combination ((φ : ℂ → ℝ) z : ℂ) * this
    · have : (φ : ℂ → ℝ) z = 0 := image_eq_zero_of_notMem_tsupport fun h' => h (φ.tsupport_subset h')
      simp [this]
  simp only [smul_eq_mul, Pi.zero_apply, mul_zero, smul_zero, integral_zero]
  linear_combination -key

/-- The inverse of a quasiconformal map is quasiconformal. -/
theorem geometric_inverse {f g : ℂ → ℂ} {b : BeltramiCoeff} (h : IsQCAnalytic f b) (hg : ∀ w, f (g w) = w) : IsQCGeometric g b.K := by
  have h' := geometric h
  have eg : ⇑(h'.2.1.isHomeomorph.homeomorph f).symm = g := by
    funext w
    apply h.1.1.injective
    rw [hg, ← IsHomeomorph.homeomorph_apply f h'.2.1.isHomeomorph, Homeomorph.apply_symm_apply]
  exact eg ▸ isQCGeometric_inv_of_isQCGeometric h'

/-- **Two quasiconformal maps with the same coefficient on an open set differ there by a holomorphic map.** -/
theorem differentiableOn_comp_inverse {b₁ b₂ : BeltramiCoeff} {f₁ f₂ g : ℂ → ℂ} (h₁ : IsQCAnalytic f₁ b₁) (h₂ : IsQCAnalytic f₂ b₂) (hg : ∀ w, f₁ (g w) = w) {U : Set ℂ} (hU : IsOpen U)
    (hb : ∀ᵐ z, z ∈ U → b₁.μ z = b₂.μ z) : DifferentiableOn ℂ (f₂ ∘ g) (f₁ '' U) := by
  have hi : Function.Injective f₁ := h₁.1.1.injective
  have hgg := geometric_inverse h₁ hg
  have hgc : Continuous g := hgg.2.1.isHomeomorph.continuous
  obtain ⟨b', -, h'⟩ := isQCAnalytic_of_isQCGeometric (by nlinarith [b₁.one_le_K, b₂.one_le_K]) ((geometric h₂).comp hgg)
  refine differentiableOn_of_dzbar h' (h₁.1.1.isOpenMap U hU) ?_
  have hz : ∀ᵐ z, DifferentiableAt ℝ f₁ z ∧ 0 < (fderiv ℝ f₁ z).det ∧ dzbar f₁ z = b₁.μ z * dz f₁ z ∧ DifferentiableAt ℝ f₂ z ∧ dzbar f₂ z = b₂.μ z * dz f₂ z ∧ (z ∈ U → b₁.μ z = b₂.μ z) := by
    filter_upwards [IsQCAnalytic.ae_differentiableAt h₁, h₁.1.2, h₁.2.2, IsQCAnalytic.ae_differentiableAt h₂, h₂.2.2, hb] with z a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  have hw := ae_of_ae_inverse h₁ hg hz
  filter_upwards [hw] with w ⟨a, b, c, d, e, f⟩ hwU
  have hgU : g w ∈ U := by
    obtain ⟨z, hz, rfl⟩ := hwU
    rwa [hi (hg (f₁ z))]
  have hd := b.ne'
  set A := (fderiv ℝ f₁ (g w)).toContinuousLinearEquivOfDetNeZero hd with hA
  have eA : (A : ℂ →L[ℝ] ℂ) = fderiv ℝ f₁ (g w) := ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hd
  have hgd : HasFDerivAt g (A.symm : ℂ →L[ℝ] ℂ) w :=
    HasFDerivAt.of_local_left_inverse hgc.continuousAt (by rw [eA]; exact a.hasFDerivAt) (Eventually.of_forall hg)
  have hp : dz f₁ (g w) ≠ 0 := by
    intro h0
    have := det_fderiv_eq_wirtinger f₁ (g w)
    rw [h0, norm_zero] at this
    nlinarith [sq_nonneg ‖dzbar f₁ (g w)‖]
  have hm : ∀ v, fderiv ℝ f₂ (g w) v = dz f₂ (g w) / dz f₁ (g w) * fderiv ℝ f₁ (g w) v := fun v => by
    rw [fderiv_apply_eq f₁, fderiv_apply_eq f₂, e, c, f hgU]
    field_simp
  have hu : ∀ u, fderiv ℝ (f₂ ∘ g) w u = dz f₂ (g w) / dz f₁ (g w) * u := fun u => by
    rw [(d.hasFDerivAt.comp w hgd).fderiv, ContinuousLinearMap.comp_apply, hm, ← eA]
    simp
  rw [dzbar, hu, hu]
  linear_combination (dz f₂ (g w) / dz f₁ (g w) / 2) * Complex.I_sq

/-- A smooth cut-off with a bound for the derivative. -/
theorem exists_cutoff : ∃ χ : ℂ → ℝ, ContDiff ℝ 1 χ ∧ (∀ z, ‖z‖ ≤ 1 → χ z = 1) ∧ (∀ z, 2 ≤ ‖z‖ → χ z = 0) ∧ (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) ∧ ∃ C, 0 ≤ C ∧ ∀ z, ‖fderiv ℝ χ z‖ ≤ C := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hc : ContDiff ℝ 1 (χ : ℂ → ℝ) := χ.contDiff
  obtain ⟨C, hC⟩ := (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous (hc.continuous_fderiv one_ne_zero)
  refine ⟨χ, hc, fun z hz => χ.one_of_mem_closedBall (by simpa using hz), fun z hz => χ.zero_of_le_dist (by simpa using hz), fun z => ⟨χ.nonneg, χ.le_one⟩, C, (norm_nonneg _).trans (hC 0), hC⟩

/-- **A map that is nearly affine on a disc, continued by the affine map.** The constant is the same for all maps. -/
theorem exists_affine_extension : ∃ C : ℝ, 0 ≤ C ∧ ∀ (G : ℂ → ℂ) (z₀ : ℂ) (r δ : ℝ), 0 < r → 0 ≤ δ → (∀ z, ‖z - z₀‖ < 3 * r → ContDiffAt ℝ 1 G z ∧ ‖fderiv ℝ G z - fderiv ℝ G z₀‖ ≤ δ) →
    ∃ H : ℂ → ℂ, ContDiff ℝ 1 H ∧ (∀ z, ‖z - z₀‖ ≤ r → H z = G z) ∧ (∀ z, 2 * r ≤ ‖z - z₀‖ → H z = G z₀ + fderiv ℝ G z₀ (z - z₀)) ∧ ∀ z, ‖fderiv ℝ H z - fderiv ℝ G z₀‖ ≤ (1 + 2 * C) * δ := by
  obtain ⟨χ, hχ, h1, h0, h01, C, hC, hb⟩ := exists_cutoff
  refine ⟨C, hC, fun G z₀ r δ hr hδp hrs => ?_⟩
  set A := fderiv ℝ G z₀ with hA
  set R : ℂ → ℂ := fun z => G z - G z₀ - A (z - z₀) with hR
  set c : ℂ → ℝ := fun z => χ ((r⁻¹ : ℝ) • (z - z₀)) with hc
  have hcC : ContDiff ℝ 1 c := hχ.comp (by fun_prop : ContDiff ℝ 1 fun z : ℂ => (r⁻¹ : ℝ) • (z - z₀))
  have hnorm : ∀ z, ‖(r⁻¹ : ℝ) • (z - z₀)‖ = ‖z - z₀‖ / r := fun z => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, div_eq_inv_mul]
  have hc0 : ∀ z, 2 * r ≤ ‖z - z₀‖ → c z = 0 := fun z hz => h0 _ (by rw [hnorm, le_div_iff₀ hr]; exact hz)
  have hc1 : ∀ z, ‖z - z₀‖ ≤ r → c z = 1 := fun z hz => h1 _ (by rw [hnorm, div_le_one hr]; exact hz)
  have hRd : ∀ z, ‖z - z₀‖ < 3 * r → HasFDerivAt R (fderiv ℝ G z - A) z := fun z hz => by
    have h : HasFDerivAt G (fderiv ℝ G z) z := ((hrs z hz).1.differentiableAt one_ne_zero).hasFDerivAt
    have h' : HasFDerivAt (fun z => A (z - z₀)) A z := by
      have := A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)
      rwa [ContinuousLinearMap.comp_id] at this
    exact (h.sub_const _).sub h'
  have hRb : ∀ z, ‖z - z₀‖ < 3 * r → ‖R z‖ ≤ δ * ‖z - z₀‖ := fun z hz => by
    have := (convex_ball z₀ (3 * r)).norm_image_sub_le_of_norm_hasFDerivWithin_le (f := R) (f' := fun z => fderiv ℝ G z - A) (C := δ)
      (fun x hx => (hRd x (by rwa [mem_ball_iff_norm] at hx)).hasFDerivWithinAt) (fun x hx => (hrs x (by rwa [mem_ball_iff_norm] at hx)).2) (Metric.mem_ball_self (by positivity)) (by rwa [mem_ball_iff_norm] : z ∈ _)
    simpa [hR] using this
  set H : ℂ → ℂ := fun z => G z₀ + A (z - z₀) + c z • R z with hH
  have hHd : ∀ z, HasFDerivAt H (A + (c z • (if ‖z - z₀‖ < 3 * r then fderiv ℝ G z - A else 0) + (fderiv ℝ c z).smulRight (R z))) z := fun z => by
    have h' : HasFDerivAt (fun z => G z₀ + A (z - z₀)) A z := by
      have := (A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)).const_add (G z₀)
      rwa [ContinuousLinearMap.comp_id] at this
    refine h'.add ?_
    have hcd := ((hcC.differentiable one_ne_zero) z).hasFDerivAt
    split_ifs with hz
    · exact hcd.smul (hRd z hz)
    · have hev : ∀ᶠ y in 𝓝 z, c y = 0 := by
        have : ∀ᶠ y in 𝓝 z, 2 * r < ‖y - z₀‖ := (by fun_prop : ContinuousAt (fun y => ‖y - z₀‖) z).eventually (lt_mem_nhds (by push Not at hz; linarith))
        filter_upwards [this] with y hy using hc0 y hy.le
      have e1 : fderiv ℝ c z = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) hev]; simp
      rw [e1, hev.self_of_nhds]
      have : HasFDerivAt (fun _ : ℂ => (0 : ℂ)) (0 : ℂ →L[ℝ] ℂ) z := hasFDerivAt_const _ _
      have h2 := this.congr_of_eventuallyEq (f₁ := fun y => c y • R y) (by filter_upwards [hev] with y hy; rw [hy, zero_smul])
      convert h2 using 1
      ext v
      simp
  refine ⟨H, ?_, fun z hz => ?_, fun z hz => ?_, fun z => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    have h' : ContDiffAt ℝ 1 (fun z => G z₀ + A (z - z₀)) z := by fun_prop
    refine h'.add ?_
    by_cases hz : ‖z - z₀‖ < 3 * r
    · have : ContDiffAt ℝ 1 G z := (hrs z hz).1
      exact hcC.contDiffAt.smul ((this.sub contDiffAt_const).sub (by fun_prop))
    · have hev : ∀ᶠ y in 𝓝 z, c y • R y = 0 := by
        have : ∀ᶠ y in 𝓝 z, 2 * r < ‖y - z₀‖ := (by fun_prop : ContinuousAt (fun y => ‖y - z₀‖) z).eventually (lt_mem_nhds (by push Not at hz; linarith))
        filter_upwards [this] with y hy
        rw [hc0 y hy.le, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · simp only [hH, hR, hc1 z hz, one_smul]
    ring
  · simp only [hH, hc0 z hz, zero_smul, add_zero]
  · rw [(hHd z).fderiv, add_sub_cancel_left]
    have hcb : ‖fderiv ℝ c z‖ ≤ C / r := by
      have h2 : HasFDerivAt (fun z : ℂ => (r⁻¹ : ℝ) • (z - z₀)) ((r⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ) z := ((hasFDerivAt_id z).sub_const z₀).fun_const_smul _
      have h3 := (((hχ.differentiable one_ne_zero) ((r⁻¹ : ℝ) • (z - z₀))).hasFDerivAt).comp z h2
      rw [show c = χ ∘ fun z : ℂ => (r⁻¹ : ℝ) • (z - z₀) from rfl, h3.fderiv]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [div_eq_mul_inv]
      refine mul_le_mul (hb _) ?_ (norm_nonneg _) hC
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
    by_cases hz : ‖z - z₀‖ < 2 * r
    · rw [ite_eq_left (by linarith)]
      refine (norm_add_le _ _).trans ?_
      have t1 : ‖c z • (fderiv ℝ G z - A)‖ ≤ δ := by
        rw [norm_smul, Real.norm_of_nonneg (h01 _).1]
        calc c z * ‖fderiv ℝ G z - A‖ ≤ 1 * δ := mul_le_mul (h01 _).2 (hrs z (by linarith)).2 (norm_nonneg _) zero_le_one
          _ = δ := one_mul _
      have t2 : ‖(fderiv ℝ c z).smulRight (R z)‖ ≤ 2 * C * δ := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        calc ‖fderiv ℝ c z‖ * ‖R z‖ ≤ C / r * (δ * (2 * r)) := mul_le_mul hcb ((hRb z (by linarith)).trans (by gcongr)) (norm_nonneg _) (by positivity)
          _ = 2 * C * δ := by field_simp
      calc _ ≤ δ + 2 * C * δ := add_le_add t1 t2
        _ = _ := by ring
    · push Not at hz
      have hf : fderiv ℝ c z = 0 := by
        have hmin : IsLocalMin c z := Eventually.of_forall fun y => by rw [hc0 z hz]; exact (h01 _).1
        exact hmin.fderiv_eq_zero
      rw [hc0 z hz, hf]
      simp only [zero_smul, ContinuousLinearMap.zero_smulRight, add_zero, norm_zero]
      positivity

/-- **A local diffeomorphism as a small perturbation of its differential**, equal to it near the point. -/
theorem exists_perturbation {G : ℂ → ℂ} {z₀ : ℂ} (hG : ContDiffAt ℝ 1 G z₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℂ → ℂ, ContDiff ℝ 1 H ∧ H =ᶠ[𝓝 z₀] G ∧ ∀ z, ‖fderiv ℝ H z - fderiv ℝ G z₀‖ ≤ ε := by
  obtain ⟨C, hC, h⟩ := exists_affine_extension
  have hδp : 0 < ε / (1 + 2 * C) := by positivity
  have hcont : ContinuousAt (fderiv ℝ G) z₀ := (hG.fderiv_right (m := 0) le_rfl).continuousAt
  obtain ⟨s, hs, hs'⟩ := Metric.eventually_nhds_iff.mp ((hG.eventually (by simp)).and (hcont.eventually (Metric.closedBall_mem_nhds _ hδp)))
  obtain ⟨H, h1, h2, -, h3⟩ := h G z₀ (s / 3) _ (by positivity) hδp.le fun z hz => by
    obtain ⟨a, b⟩ := hs' (show dist z z₀ < s by rw [dist_eq_norm]; linarith)
    exact ⟨a, by rwa [dist_eq_norm] at b⟩
  refine ⟨H, h1, ?_, fun z => (h3 z).trans_eq (by field_simp)⟩
  filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : 0 < s / 3)] with z hz
  exact h2 z (by rw [mem_ball_iff_norm] at hz; exact hz.le)

theorem dz_sub_le (F G : ℂ → ℂ) (z w : ℂ) : ‖dz F z - dz G w‖ ≤ ‖fderiv ℝ F z - fderiv ℝ G w‖ ∧ ‖dzbar F z - dzbar G w‖ ≤ ‖fderiv ℝ F z - fderiv ℝ G w‖ := by
  set T := fderiv ℝ F z - fderiv ℝ G w with hT
  have h1 : ‖T 1‖ ≤ ‖T‖ := by simpa using T.le_opNorm 1
  have h2 : ‖Complex.I * T Complex.I‖ ≤ ‖T‖ := by simpa using T.le_opNorm Complex.I
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  constructor
  · have e : dz F z - dz G w = (1 / 2 : ℂ) * (T 1 - Complex.I * T Complex.I) := by simp only [dz, hT, sub_apply]; ring
    rw [e, norm_mul, hh]
    linarith [norm_sub_le (T 1) (Complex.I * T Complex.I)]
  · have e : dzbar F z - dzbar G w = (1 / 2 : ℂ) * (T 1 + Complex.I * T Complex.I) := by simp only [dzbar, hT, sub_apply]; ring
    rw [e, norm_mul, hh]
    linarith [norm_add_le (T 1) (Complex.I * T Complex.I)]

/-- Continuous functions are locally square integrable. -/
theorem memLpLocOn_of_continuous {f : ℂ → ℂ} (hf : Continuous f) : MemLpLocOn f 2 univ := by
  intro K _ hK
  have : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  exact (memLp_top_of_bound hf.aestronglyMeasurable C ((ae_restrict_iff' hK.measurableSet).mpr (Eventually.of_forall hC))).mono_exponent le_top

/-- **A diffeomorphism of the plane with dilatation bounded away from infinity is quasiconformal.** -/
theorem isQCAnalytic_of_contDiff {H : ℂ → ℂ} (hH : ContDiff ℝ 1 H) (hh : IsHomeomorph H) {k : ℝ} (hk : k < 1) (hd : ∀ z, dz H z ≠ 0) (hb : ∀ z, ‖dzbar H z‖ ≤ k * ‖dz H z‖) : ∃ b : BeltramiCoeff, IsQCAnalytic H b := by
  have hf := hH.continuous_fderiv one_ne_zero
  have c1 : Continuous fun z => fderiv ℝ H z 1 := by fun_prop
  have cI : Continuous fun z => fderiv ℝ H z Complex.I := by fun_prop
  have hz : Continuous (dz H) := by unfold dz; fun_prop
  have hzb : Continuous (dzbar H) := by unfold dzbar; fun_prop
  have hm : Continuous fun z => dzbar H z / dz H z := hzb.div hz hd
  have hbound : ∀ z, ‖dzbar H z / dz H z‖ ≤ k := fun z => by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (hd z))]; exact hb z
  refine ⟨⟨fun z => dzbar H z / dz H z, hm.measurable, ?_⟩, ⟨hh, Eventually.of_forall fun z => ?_⟩, ⟨memLpLocOn_of_continuous hH.continuous, _, _, ⟨HasWeakDirDeriv.of_contDiffOn isOpen_univ hH.contDiffOn, HasWeakDirDeriv.of_contDiffOn isOpen_univ hH.contDiffOn⟩, memLpLocOn_of_continuous c1, memLpLocOn_of_continuous cI⟩, Eventually.of_forall fun z => ?_⟩
  · refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_bound (C := k) (Eventually.of_forall hbound)) ?_
    rwa [ENNReal.ofReal_lt_one]
  · have h1 : 0 < ‖dz H z‖ := norm_pos_iff.mpr (hd z)
    have h2 : ‖dzbar H z‖ < ‖dz H z‖ := (hb z).trans_lt (by nlinarith)
    rw [det_fderiv_eq_wirtinger]
    nlinarith [norm_nonneg (dzbar H z)]
  · exact (div_mul_cancel₀ _ (hd z)).symm

/-- **A local diffeomorphism agrees near a point with a quasiconformal map of the plane.** -/
theorem exists_global {G : ℂ → ℂ} {z₀ : ℂ} (hG : ContDiffAt ℝ 1 G z₀) (hdet : 0 < (fderiv ℝ G z₀).det) :
    ∃ (H : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic H b ∧ H =ᶠ[𝓝 z₀] G := by
  have hd := hdet
  rw [det_fderiv_eq_wirtinger] at hd
  have hlt : ‖dzbar G z₀‖ < ‖dz G z₀‖ := by
    by_contra h
    push Not at h
    nlinarith [norm_nonneg (dz G z₀)]
  set A := (fderiv ℝ G z₀).toContinuousLinearEquivOfDetNeZero hdet.ne' with hA
  have eA : (A : ℂ →L[ℝ] ℂ) = fderiv ℝ G z₀ := ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet.ne'
  have hN : 0 < ‖(A.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    rw [inv_pos]
    exact A.nnNorm_symm_pos
  set ε : ℝ := min ((‖dz G z₀‖ - ‖dzbar G z₀‖) / 4) (‖(A.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ / 2 : NNReal) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by exact_mod_cast half_pos hN)
  obtain ⟨H, hH, he, hb⟩ := exists_perturbation hG hε0
  have hap : ApproximatesLinearOn H (A : ℂ →L[ℝ] ℂ) univ (‖(A.symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ / 2) := by
    intro x _ y _
    have := (convex_univ (𝕜 := ℝ) (E := ℂ)).norm_image_sub_le_of_norm_fderiv_le' (f := H) (φ := (A : ℂ →L[ℝ] ℂ)) (C := ε) (𝕜 := ℝ) (fun x _ => hH.differentiable one_ne_zero x) (fun x _ => by rw [eA]; exact hb x) (mem_univ y) (mem_univ x)
    exact this.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have hhom : IsHomeomorph H := by
    have := (hap.toHomeomorph H (Or.inr (half_lt_self hN))).isHomeomorph
    exact this
  have h4 : ε ≤ (‖dz G z₀‖ - ‖dzbar G z₀‖) / 4 := min_le_left _ _
  have hβ := norm_nonneg (dzbar G z₀)
  have hpos : 0 < ‖dz G z₀‖ - ε := by linarith
  have h1 : ∀ z, ‖dz G z₀‖ - ε ≤ ‖dz H z‖ := fun z => by
    have := (dz_sub_le H G z z₀).1.trans (hb z)
    linarith [norm_sub_norm_le (dz G z₀) (dz H z), norm_sub_rev (dz G z₀) (dz H z)]
  have h2 : ∀ z, ‖dzbar H z‖ ≤ ‖dzbar G z₀‖ + ε := fun z => by
    have := (dz_sub_le H G z z₀).2.trans (hb z)
    linarith [norm_sub_norm_le (dzbar H z) (dzbar G z₀)]
  obtain ⟨b, hb⟩ := isQCAnalytic_of_contDiff hH hhom (k := (‖dzbar G z₀‖ + ε) / (‖dz G z₀‖ - ε)) (by rw [div_lt_one hpos]; linarith) (fun z => norm_pos_iff.mp (hpos.trans_le (h1 z))) (fun z => by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    exact mul_le_mul (h2 z) (h1 z) hpos.le (by positivity))
  exact ⟨H, b, hb, he⟩

/-- `G` preserves the coefficient `μ` at `z`: the coefficient of `f ∘ G` at `z` is `μ z`, if `μ` is that of `f`. -/
def Preserves (G : ℂ → ℂ) (μ : ℂ → ℂ) (z : ℂ) : Prop :=
  μ z * (dz G z + μ (G z) * conj (dzbar G z)) = dzbar G z + μ (G z) * conj (dz G z)

/-- The Wirtinger derivatives of a composition. -/
theorem dz_comp {f H : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f (H z)) (hH : DifferentiableAt ℝ H z) :
    dz (f ∘ H) z = dz f (H z) * dz H z + dzbar f (H z) * conj (dzbar H z) ∧ dzbar (f ∘ H) z = dz f (H z) * dzbar H z + dzbar f (H z) * conj (dz H z) := by
  have h : ∀ v, fderiv ℝ (f ∘ H) z v = dz f (H z) * (dz H z * v + dzbar H z * conj v) + dzbar f (H z) * conj (dz H z * v + dzbar H z * conj v) := fun v => by
    rw [(hf.hasFDerivAt.comp z hH.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq H, fderiv_apply_eq f]
  constructor
  · rw [dz, h, h]
    simp only [map_one, map_add, map_mul, map_neg, Complex.conj_I]
    linear_combination (-(1 / 2 : ℂ) * (dz f (H z) * dz H z - dz f (H z) * dzbar H z - dzbar f (H z) * conj (dz H z) + dzbar f (H z) * conj (dzbar H z))) * Complex.I_sq
  · rw [dzbar, h, h]
    simp only [map_one, map_add, map_mul, map_neg, Complex.conj_I]
    linear_combination ((1 / 2 : ℂ) * (dz f (H z) * dz H z - dz f (H z) * dzbar H z - dzbar f (H z) * conj (dz H z) + dzbar f (H z) * conj (dzbar H z))) * Complex.I_sq

/-- **If `G` pulls the coefficient of `f` back to that of `ψ`, then `f ∘ G ∘ ψ⁻¹` is holomorphic**, near every point at which `G` is a local diffeomorphism. -/
theorem differentiableAt_semiconj {f ψ g G : ℂ → ℂ} {b ν : BeltramiCoeff} (hf : IsQCAnalytic f b) (hψ : IsQCAnalytic ψ ν) (hg : ∀ w, ψ (g w) = w) {z₀ : ℂ} (hG : ContDiffAt ℝ 1 G z₀) (hdet : 0 < (fderiv ℝ G z₀).det)
    {U : Set ℂ} (hU : U ∈ 𝓝 z₀) (hinv : ∀ᵐ z, z ∈ U → ν.μ z * (dz G z + b.μ (G z) * conj (dzbar G z)) = dzbar G z + b.μ (G z) * conj (dz G z)) : DifferentiableAt ℂ (f ∘ G ∘ g) (ψ z₀) := by
  obtain ⟨H, bH, hH, he⟩ := exists_global hG hdet
  obtain ⟨W, hWs, hW, hzW⟩ := mem_nhds_iff.mp (inter_mem hU he)
  obtain ⟨b', -, h'⟩ := isQCAnalytic_of_isQCGeometric (by nlinarith [b.one_le_K, bH.one_le_K]) ((geometric hf).comp (geometric hH))
  -- almost every point is mapped by `H` to a point at which `f` is regular
  obtain ⟨k, hk⟩ : ∃ k : ℂ → ℂ, ∀ w, H (k w) = w := ⟨_, fun w => (hH.1.1.surjective w).choose_spec⟩
  obtain ⟨bk, -, hk'⟩ := isQCAnalytic_of_isQCGeometric bH.one_le_K (geometric_inverse hH hk)
  have hkH : ∀ z, k (H z) = z := fun z => hH.1.1.injective (hk (H z))
  have hP := ae_of_ae_inverse hk' hkH ((IsQCAnalytic.ae_differentiableAt hf).and hf.2.2)
  have hb : ∀ᵐ z, z ∈ W → ν.μ z = b'.μ z := by
    filter_upwards [hP, IsQCAnalytic.ae_differentiableAt hH, h'.1.2, h'.2.2, hinv] with z ⟨a1, a2⟩ a3 a4 a5 a6 hzW'
    have hev : H =ᶠ[𝓝 z] G := by
      filter_upwards [hW.mem_nhds hzW'] with y hy using (hWs hy).2
    have hp := a6 (hWs hzW').1
    have e0 := hev.self_of_nhds
    have e1 : dz G z = dz H z := by rw [dz, dz, hev.fderiv_eq]
    have e2 : dzbar G z = dzbar H z := by rw [dzbar, dzbar, hev.fderiv_eq]
    rw [e1, e2, ← e0] at hp
    obtain ⟨c1, c2⟩ := dz_comp a1 a3
    have hne : dz (f ∘ H) z ≠ 0 := by
      intro h0
      rw [det_fderiv_eq_wirtinger, h0, norm_zero] at a4
      nlinarith [sq_nonneg ‖dzbar (f ∘ H) z‖]
    apply mul_right_cancel₀ hne
    rw [← a5, c1, c2, a2]
    linear_combination dz f (H z) * hp
  have hd := differentiableOn_comp_inverse hψ h' hg hW hb
  have hopen := hψ.1.1.isOpenMap W hW
  refine (hd.differentiableAt (hopen.mem_nhds (mem_image_of_mem ψ hzW))).congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds (mem_image_of_mem ψ hzW)] with w hw
  obtain ⟨z, hz, rfl⟩ := hw
  have hgz : g (ψ z) = z := hψ.1.1.injective (hg (ψ z))
  simp only [Function.comp_apply, hgz]
  rw [(hWs hz).2]

/-- **A map that preserves the coefficient of `f` becomes holomorphic after `f`**, near every point at which it is a local diffeomorphism. -/
theorem differentiableAt_conj {f g G : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) (hg : ∀ w, f (g w) = w) {z₀ : ℂ} (hG : ContDiffAt ℝ 1 G z₀) (hdet : 0 < (fderiv ℝ G z₀).det)
    {U : Set ℂ} (hU : U ∈ 𝓝 z₀) (hinv : ∀ᵐ z, z ∈ U → Preserves G b.μ z) : DifferentiableAt ℂ (f ∘ G ∘ g) (f z₀) :=
  differentiableAt_semiconj hf hf hg hG hdet hU hinv

end MLC.Qc
