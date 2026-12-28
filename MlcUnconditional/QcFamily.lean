import MlcUnconditional.InvariantCoefficient
import MlcUnconditional.Straightening
import Mlc.Foundations.FDynPuzzleNull
import Mlc.Research.RenormalizationPeriod
import NoWanderingDomains.QC.MRMT.AnalyticDependence

/-!
# The family of polynomials of an invariant coefficient

For stage 11 of `docs/plans/bounded_satellites.md`; Proposition "Open and closed" of `docs/independent`, Section 13. No code of Kurik, no result of Jaswal; the measurable Riemann mapping theorem with its holomorphic dependence is that of `NoWanderingDomains` (Li and Luo).

* **`preserves_of_conj`**: a quasiconformal conjugacy of `z² + x` and `z² + y` gives an invariant coefficient.
* **`exists_family`**: an invariant coefficient `μ` of `z² + x` with compact support gives a holomorphic function `κ` on the set of the `t` with `|t| ‖μ‖ < 1`, such that `z² + κ(t)` is conjugate to `z² + x` by a quasiconformal map with coefficient `t μ`; `κ(0) = x`, and `κ(1) = y` for the conjugacy above.
-/

open Set Filter Topology Metric NoWanderingDomains MeasureTheory ComplexConjugate
open MLC.Quadratic

namespace MLC.Qc

/-- The derivatives of `z² + x`. -/
lemma dz_fc (x z : ℂ) : dz (fc x) z = 2 * z ∧ dzbar (fc x) z = 0 := by
  have h : HasDerivAt (fc x) (2 * z) z := by
    have h1 : fc x = fun z => z ^ 2 + x := funext fun z => fc_eq x z
    rw [h1]; simpa using (hasDerivAt_pow 2 z).add_const x
  have h2 : fderiv ℝ (fc x) z = ((ContinuousLinearMap.toSpanSingleton ℂ (2 * z)).restrictScalars ℝ) := (h.hasFDerivAt.restrictScalars ℝ).fderiv
  constructor
  · simp only [dz, h2]; simp; linear_combination (-z) * Complex.I_sq
  · simp only [dzbar, h2]; simp; linear_combination (2 * z) * Complex.I_sq

/-- Invariance under `z² + x` is linear in the coefficient. -/
lemma preserves_fc_iff {x z : ℂ} {μ : ℂ → ℂ} : Preserves (fc x) μ z ↔ μ z * (2 * z) = μ (fc x z) * conj (2 * z) := by
  rw [Preserves, (dz_fc x z).1, (dz_fc x z).2]; simp

/-- **A conjugacy gives an invariant coefficient.** -/
theorem preserves_of_conj {x y : ℂ} {h : ℂ → ℂ} {b : BeltramiCoeff} (hb : IsQCAnalytic h b) (hh : ∀ z, h (fc x z) = fc y (h z)) : ∀ᵐ z, Preserves (fc x) b.μ z := by
  have h1 : ∀ᵐ z, DifferentiableAt ℝ h z ∧ 0 < (fderiv ℝ h z).det ∧ dzbar h z = b.μ z * dz h z := by
    filter_upwards [IsQCAnalytic.ae_differentiableAt hb, hb.1.2, hb.2.2] with z a c d
    exact ⟨a, c, d⟩
  have h2 : ∀ᵐ z, DifferentiableAt ℝ h (fc x z) ∧ 0 < (fderiv ℝ h (fc x z)).det ∧ dzbar h (fc x z) = b.μ (fc x z) * dz h (fc x z) := by
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h1)
    refine ae_iff.2 (measure_mono_null (fun z hz => ?_) (volume_preimage_fc_null x hNm hN0))
    exact hN hz
  filter_upwards [h1, h2] with z ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
  rw [preserves_fc_iff]
  have hG : ∀ w u : ℂ, DifferentiableAt ℝ (fc w) u := fun w u => (differentiable_fc w u).restrictScalars ℝ
  have e : h ∘ fc x = fc y ∘ h := funext hh
  obtain ⟨c1, c2⟩ := dz_comp (f := h) (H := fc x) b1 (hG x z)
  obtain ⟨d1, d2⟩ := dz_comp (f := fc y) (H := h) (hG y (h z)) a1
  rw [e, d1, (dz_fc x z).1, (dz_fc x z).2, (dz_fc y _).1, (dz_fc y _).2] at c1
  rw [e, d2, (dz_fc x z).1, (dz_fc x z).2, (dz_fc y _).1, (dz_fc y _).2, a3, b3] at c2
  have hp : dz h (fc x z) ≠ 0 := by
    intro h0
    have := det_fderiv_eq_wirtinger h (fc x z)
    rw [h0, norm_zero] at this
    nlinarith [sq_nonneg ‖dzbar h (fc x z)‖]
  refine mul_left_cancel₀ hp ?_
  simp only [map_zero, mul_zero, zero_mul, add_zero, zero_add] at c1 c2
  linear_combination -b.μ z * c1 + c2

/-- Two quasiconformal maps that fix `0` with one coefficient are proportional. -/
lemma eq_mul_of_same {f g : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) (hg : IsQCAnalytic g b) (f0 : f 0 = 0) (g0 : g 0 = 0) : ∃ a : ℂ, a ≠ 0 ∧ ∀ z, f z = a * g z := by
  have key : ∀ {u : ℂ → ℂ}, IsQCAnalytic u b → u 0 = 0 → u 1 ≠ 0 ∧ IsQCAnalytic (fun z => (u 1)⁻¹ * u z + 0) b ∧ (fun z => (u 1)⁻¹ * u z + 0) 0 = 0 ∧ (fun z => (u 1)⁻¹ * u z + 0) 1 = 1 := fun {u} hu u0 => by
    have h1 : u 1 ≠ 0 := fun h => one_ne_zero (hu.1.1.injective (h.trans u0.symm))
    exact ⟨h1, isQCAnalytic_affine hu (inv_ne_zero h1) 0, by simp [u0], by simp [h1]⟩
  obtain ⟨f1, f2, f3, f4⟩ := key hf f0
  obtain ⟨g1, g2, g3, g4⟩ := key hg g0
  have e := (mrmt_unique_normalized b).unique ⟨f2, f3, f4⟩ ⟨g2, g3, g4⟩
  refine ⟨f 1 * (g 1)⁻¹, mul_ne_zero f1 (inv_ne_zero g1), fun z => ?_⟩
  have h1 : (f 1)⁻¹ * f z = (g 1)⁻¹ * g z := by simpa using congrFun e z
  calc f z = f 1 * ((f 1)⁻¹ * f z) := by rw [mul_inv_cancel_left₀ f1]
    _ = _ := by rw [h1]; ring

/-- **A quasiconformal map with an invariant coefficient conjugates `z² + x` to a quadratic polynomial.** -/
theorem exists_quadratic {x : ℂ} {b : BeltramiCoeff} (hb : ∀ᵐ z, Preserves (fc x) b.μ z) {ψ : ℂ → ℂ} (hψ : IsQCAnalytic ψ b) (h0 : ψ 0 = 0) : ∃ a : ℂ, a ≠ 0 ∧ ∀ z, ψ (fc x z) = a * ψ z ^ 2 + ψ x := by
  obtain ⟨φ, P, hφ, φ0, -, hP, hconj⟩ := exists_conjugacy (G := fc x) (b := b) (F := {0}) (continuous_fc x) (finite_singleton _) (fun z hz => by
    refine ⟨((differentiable_fc x).analyticAt z).contDiffAt.restrict_scalars ℝ, ?_⟩
    rw [det_fderiv_eq_wirtinger, (dz_fc x z).1, (dz_fc x z).2, norm_zero]
    have : z ≠ 0 := hz
    have h2 : 0 < ‖2 * z‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero this)
    nlinarith) hb
  set g : ℂ → ℂ := ⇑(hφ.1.1.homeomorph φ).symm with hg
  have hφg : ∀ w, φ (g w) = w := fun w => (hφ.1.1.homeomorph φ).apply_symm_apply w
  have hgφ : ∀ z, g (φ z) = z := fun z => hφ.1.1.injective (hφg (φ z))
  have hgc : Continuous g := (hφ.1.1.homeomorph φ).continuous_symm
  obtain ⟨α, β, hα, hPq⟩ := quadratic_of_fold (P := P) (v := g) (w := φ) hP hgc hφ.1.1.continuous hgφ hφg fun u v => by
    rw [← fc_eq_fc_iff (c := x)]
    constructor
    · intro e; rw [← hφg u, ← hφg v, ← hconj, ← hconj] at e; exact hφ.1.1.injective e
    · intro e; rw [← hφg u, ← hφg v, ← hconj, ← hconj]; exact congrArg φ e
  obtain ⟨a, ha, hψφ⟩ := eq_mul_of_same hψ hφ h0 φ0
  have h1 : ∀ z, φ (fc x z) = α * φ z ^ 2 + β := fun z => by
    have := hPq (φ z)
    rwa [φ0, zero_add, ← hconj] at this
  have h2 : ψ x = a * β := by
    rw [hψφ, ← fc_zero_eq x, h1, φ0]; ring
  refine ⟨α / a, div_ne_zero hα ha, fun z => ?_⟩
  rw [h2, hψφ, hψφ z, h1]; field_simp

/-- **The family.** -/
theorem exists_family {x : ℂ} {b : BeltramiCoeff} {R : ℝ} (hR : ∀ z : ℂ, R < ‖z‖ → b.μ z = 0) (hb : ∀ᵐ z, Preserves (fc x) b.μ z) :
    ∃ κ : ℂ → ℂ, AnalyticOnNhd ℂ κ {t : ℂ | ‖t‖ * b.normInf < 1} ∧ κ 0 = x ∧ (∀ t : ℂ, ‖t‖ * b.normInf < 1 → ∃ ψ : ℂ → ℂ, IsHomeomorph ψ ∧ ψ 0 = 0 ∧ ∀ z, ψ (fc x z) = fc (κ t) (ψ z)) ∧
      ∀ (y : ℂ) (h : ℂ → ℂ), IsQCAnalytic h b → (∀ z, h (fc x z) = fc y (h z)) → κ 1 = y := by
  obtain ⟨F, hF, hFa⟩ := mrmt_holomorphic_dependence_principal b hR
  set Ω : Set ℂ := {t : ℂ | ‖t‖ * b.normInf < 1} with hΩ
  -- the conjugacy, normalized at `0`
  have key : ∀ t (ht : ‖t‖ * b.normInf < 1), IsQCAnalytic (fun z => 1 * F t z + -F t 0) (b.scale t ht) ∧ ∀ z, F t (fc x z) - F t 0 = (F t z - F t 0) ^ 2 + (F t x - F t 0) := fun t ht => by
    have h1 := isQCAnalytic_affine (hF t ht).isQCAnalytic one_ne_zero (-F t 0)
    refine ⟨h1, ?_⟩
    have hb' : ∀ᵐ z, Preserves (fc x) (b.scale t ht).μ z := by
      filter_upwards [hb] with z hz
      rw [preserves_fc_iff] at hz ⊢
      show t * b.μ z * (2 * z) = t * b.μ (fc x z) * conj (2 * z)
      rw [mul_assoc, hz, mul_assoc]
    obtain ⟨a, ha, h2⟩ := exists_quadratic hb' h1 (by simp)
    simp only [one_mul, ← sub_eq_add_neg] at h2
    -- the normalization at infinity
    have h3 := (hF t ht).tendsto_sub_id_cocompact
    have ha1 : a = 1 := by
      set e : ℂ → ℂ := fun z => F t z - z with he
      have hn : Tendsto (fun n : ℕ => (n : ℂ)) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simpa using tendsto_natCast_atTop_atTop (R := ℝ)
      have hn2 : Tendsto (fun n : ℕ => fc x n) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        have h4 : Tendsto (fun n : ℕ => (n : ℝ) - ‖x‖) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        refine tendsto_atTop_mono (fun n => ?_) h4
        have h5 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
        have h6 : ‖((n : ℂ)) ^ 2‖ - ‖x‖ ≤ ‖(n : ℂ) ^ 2 + x‖ := by have := norm_sub_norm_le ((n : ℂ) ^ 2) (-x); rwa [norm_neg, sub_neg_eq_add] at this
        rw [fc_eq]; rw [norm_pow, Complex.norm_natCast] at h6; linarith
      have e1 : Tendsto (fun n : ℕ => e n) atTop (𝓝 0) := h3.comp hn
      have e2 : Tendsto (fun n : ℕ => e (fc x n)) atTop (𝓝 0) := h3.comp hn2
      have i1 : Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)
      have l1 : Tendsto (fun n : ℕ => 1 + (x + e (fc x n) - F t 0) * ((n : ℂ)⁻¹ * (n : ℂ)⁻¹)) atTop (𝓝 (1 + (x + 0 - F t 0) * (0 * 0))) := tendsto_const_nhds.add (((tendsto_const_nhds.add e2).sub_const _).mul (i1.mul i1))
      have l2 : Tendsto (fun n : ℕ => a * (1 + (e n - F t 0) * (n : ℂ)⁻¹) ^ 2 + (F t x - F t 0) * ((n : ℂ)⁻¹ * (n : ℂ)⁻¹)) atTop (𝓝 (a * (1 + (0 - F t 0) * 0) ^ 2 + (F t x - F t 0) * (0 * 0))) :=
        ((tendsto_const_nhds.add ((e1.sub_const _).mul i1)).pow 2 |>.const_mul a).add ((i1.mul i1).const_mul _)
      have h7 : (fun n : ℕ => 1 + (x + e (fc x n) - F t 0) * ((n : ℂ)⁻¹ * (n : ℂ)⁻¹)) =ᶠ[atTop] fun n : ℕ => a * (1 + (e n - F t 0) * (n : ℂ)⁻¹) ^ 2 + (F t x - F t 0) * ((n : ℂ)⁻¹ * (n : ℂ)⁻¹) := by
        filter_upwards [eventually_ne_atTop 0] with n hn0
        have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
        have h8 := h2 n
        have h9 : F t (fc x n) = (n : ℂ) ^ 2 + x + e (fc x n) := by simp only [he]; rw [fc_eq]; ring
        have h10 : F t n = n + e n := by simp only [he]; ring
        rw [h9, h10] at h8
        field_simp
        linear_combination h8
      have h11 := tendsto_nhds_unique (l1.congr' h7) l2
      simpa using h11.symm
    intro z; rw [h2 z, ha1, one_mul]
  have hinj : ∀ t (ht : ‖t‖ * b.normInf < 1), Function.Injective (F t) := fun t ht => (hF t ht).injective
  have h0Ω : ‖(0 : ℂ)‖ * b.normInf < 1 := by simp
  refine ⟨fun t => F t x - F t 0, fun t ht => (hFa x t ht).sub (hFa 0 t ht), ?_, fun t ht => ?_, fun y h hh hconj => ?_⟩
  · -- the coefficient `0`
    obtain ⟨p, g, R', -, -, -, -, h1, h2⟩ := hF 0 h0Ω
    have h3 : g =ᵐ[volume] fun _ => 0 := by
      filter_upwards [h1] with z hz
      rw [hz]; simp [BeltramiCoeff.scale]
    have h4 : ∀ z, cauchyTransform g z = 0 := fun z => by
      rw [cauchyTransform, integral_congr_ae (g := fun _ => 0) (by filter_upwards [h3] with w hw; rw [hw, zero_div])]; simp
    show F 0 x - F 0 0 = x
    rw [h2, h2, h4, h4]; ring
  · obtain ⟨h1, h2⟩ := key t ht
    refine ⟨fun z => F t z - F t 0, ?_, sub_self _, fun z => by rw [fc_eq]; exact h2 z⟩
    have h3 := h1.1.1
    simpa only [one_mul, ← sub_eq_add_neg] using h3
  · have h1Ω : ‖(1 : ℂ)‖ * b.normInf < 1 := by simpa using b.normInf_lt_one
    obtain ⟨h1, h2⟩ := key 1 h1Ω
    have hh' : IsQCAnalytic h (b.scale 1 h1Ω) := ⟨hh.1, hh.2.1, by filter_upwards [hh.2.2] with z hz; simpa [BeltramiCoeff.scale] using hz⟩
    have hhi := hh.1.1.injective
    -- `h` fixes `0`
    have hsq : ∀ z, z ≠ 0 → h (-z) = -h z := fun z hz => by
      have e1 : fc y (h (-z)) = fc y (h z) := by rw [← hconj, ← hconj, fc_eq, fc_eq, neg_sq]
      rcases fc_eq_fc_iff.1 e1 with e | e
      · exact absurd (hhi e) fun e => hz (neg_eq_self.1 e)
      · exact e
    have hh0 : h 0 = 0 := by
      have hc := hh.1.1.continuous
      have l1 : Tendsto (fun z => h (-z) + h z) (𝓝[≠] (0 : ℂ)) (𝓝 (h (-0) + h 0)) := ((hc.comp continuous_neg).add hc).continuousAt.continuousWithinAt
      have l2 : Tendsto (fun z => h (-z) + h z) (𝓝[≠] (0 : ℂ)) (𝓝 0) := tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; rw [hsq z hz]; ring)
      have := tendsto_nhds_unique l1 l2
      rw [neg_zero, ← two_mul] at this
      simpa using this
    obtain ⟨a, ha, h3⟩ := eq_mul_of_same hh' h1 hh0 (by simp)
    simp only [one_mul, ← sub_eq_add_neg] at h3
    set ψ : ℂ → ℂ := fun z => F 1 z - F 1 0 with hψ
    have h4 : ∀ z, a * (ψ z ^ 2 + (F 1 x - F 1 0)) = (a * ψ z) ^ 2 + y := fun z => by
      have := hconj z
      rw [h3, h3 z, h2, fc_eq] at this
      exact this
    have h5 := h4 0
    have hψ0 : ψ 0 = 0 := sub_self _
    rw [hψ0] at h5
    -- a second point
    have hψ1 : ψ 1 ≠ 0 := fun e => one_ne_zero (hinj 1 h1Ω (sub_eq_zero.1 e))
    have h6 := h4 1
    have ha1 : a = 1 := by
      have h7 : a * (a - 1) * ψ 1 ^ 2 = 0 := by linear_combination h5 - h6
      rcases mul_eq_zero.1 h7 with h8 | h8
      · rcases mul_eq_zero.1 h8 with h9 | h9
        · exact absurd h9 ha
        · exact sub_eq_zero.1 h9
      · exact absurd h8 (pow_ne_zero 2 hψ1)
    rw [ha1] at h5
    show F 1 x - F 1 0 = y
    linear_combination h5

end MLC.Qc
