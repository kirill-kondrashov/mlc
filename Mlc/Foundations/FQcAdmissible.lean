import Mlc.Foundations.FQcCurve
/-!
# The modulus as an infimum over admissible metrics

Väisälä (*Lectures on n-dimensional quasiconformal mappings*, Def. 6.1) defines the modulus of a
curve family `Γ` as `M(Γ) = inf ∫ ρ² dm`, over the Borel metrics `ρ ≥ 0` that are **admissible**:
`∫_γ ρ ds ≥ 1` for every rectifiable `γ ∈ Γ`. This file proves that the modulus of `FQcCurve.lean`
(the reciprocal of the extremal length `sup_ρ L(ρ)² / A(ρ)` of Ahlfors) is that infimum
(`modulus_eq_iInf_admissible`), so the two textbook definitions agree for the representation of
curves chosen here.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set MLC.Research

noncomputable section

/-- `ρ` is admissible for `Γ`: every rectifiable curve of `Γ` has `ρ`-length at least `1`. -/
def Admissible (Γ : Set (ℝ → ℂ)) (ρ : ℂ → ℝ≥0∞) : Prop :=
  Measurable ρ ∧ ∀ γ ∈ Γ, IsRectifiable γ → 1 ≤ ∫⁻ z in trace γ, ρ z ∂μH[1]

/-- Non-vacuity: the constant metric `⊤` is admissible for every family of rectifiable curves of
positive length; in general admissible metrics exist whenever every curve has positive length. -/
lemma admissible_top_of_pos {Γ : Set (ℝ → ℂ)} (h : ∀ γ ∈ Γ, IsRectifiable γ → μH[1] (trace γ) ≠ 0) :
    Admissible Γ fun _ => ⊤ := by
  refine ⟨measurable_const, fun γ hγ hr => ?_⟩
  rw [setLIntegral_const, ENNReal.top_mul (h γ hγ hr)]
  exact le_top

/-- **Väisälä's definition**: `M(Γ) = inf {∫ ρ² : ρ admissible}`. -/
theorem modulus_eq_iInf_admissible (Γ : Set (ℝ → ℂ)) :
    modulus Γ = ⨅ (ρ : ℂ → ℝ≥0∞) (_ : Admissible Γ ρ), rhoArea volume ρ := by
  set Λ := curveMeasure '' {γ | γ ∈ Γ ∧ IsRectifiable γ} with hΛ
  refine le_antisymm (le_iInf₂ fun ρ hρ => modulus_le_rhoArea hρ.1 hρ.2) ?_
  -- the infimum is at most `(L² / A)⁻¹` for every measurable metric of finite area
  have hmin : ∀ ρ : ℂ → ℝ≥0∞, Measurable ρ → ∀ μ ∈ Λ,
      ∀ c : ℝ≥0∞, c * minLength ρ Λ ≤ rhoLength (fun z => c * ρ z) μ := by
    intro ρ hρ μ hμ c
    rw [rhoLength, lintegral_const_mul _ hρ]
    gcongr
    exact minLength_le_rhoLength hμ
  have hadm : ∀ ρ : ℂ → ℝ≥0∞, Measurable ρ → ∀ c : ℝ≥0∞, 1 ≤ c * minLength ρ Λ →
      Admissible Γ fun z => c * ρ z := by
    intro ρ hρ c hc
    refine ⟨hρ.const_mul c, fun γ hγ hr => hc.trans ?_⟩
    exact hmin ρ hρ _ ⟨γ, ⟨hγ, hr⟩, rfl⟩ c
  have harea : ∀ ρ : ℂ → ℝ≥0∞, Measurable ρ → ∀ c : ℝ≥0∞,
      rhoArea volume (fun z => c * ρ z) = c ^ 2 * rhoArea volume ρ := by
    intro ρ hρ c
    unfold rhoArea
    simp_rw [mul_pow]
    exact lintegral_const_mul _ (hρ.pow_const 2)
  set I := ⨅ (ρ : ℂ → ℝ≥0∞) (_ : Admissible Γ ρ), rhoArea volume ρ
  have key : ∀ ρ : ℂ → ℝ≥0∞, Measurable ρ → rhoArea volume ρ < ⊤ →
      I ≤ (minLength ρ Λ ^ 2 / rhoArea volume ρ)⁻¹ := by
    intro ρ hρ hA
    set L := minLength ρ Λ
    set A := rhoArea volume ρ
    rcases eq_or_ne L 0 with hL0 | hL0
    · rw [hL0]
      simp [ENNReal.zero_div]
    rcases eq_or_ne L ⊤ with hLt | hLt
    · -- all lengths are infinite: the metrics `c ρ` are admissible with area `c² A → 0`
      have : I ≤ 0 := by
        refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
        rw [zero_add]
        rcases eq_or_ne A 0 with hA0 | hA0
        · refine (iInf₂_le (fun z => 1 * ρ z)
            (hadm ρ hρ 1 (by change 1 ≤ 1 * L; rw [hLt]; simp))).trans ?_
          calc rhoArea volume (fun z => 1 * ρ z) = 1 ^ 2 * A := harea ρ hρ 1
            _ ≤ ε := by rw [hA0, mul_zero]; exact zero_le _
        set c : ℝ≥0∞ := (ε / A) ^ (1 / 2 : ℝ) with hc
        have hc0 : c ≠ 0 := by
          rw [hc]
          exact (ENNReal.rpow_pos (ENNReal.div_pos (by exact_mod_cast hε.ne') hA.ne)
            (ENNReal.div_ne_top ENNReal.coe_ne_top hA0)).ne'
        refine (iInf₂_le (fun z => c * ρ z)
          (hadm ρ hρ c (by change 1 ≤ c * L; rw [hLt, mul_top hc0]; exact le_top))).trans (le_of_eq ?_)
        calc rhoArea volume (fun z => c * ρ z) = c ^ 2 * A := harea ρ hρ c
          _ = ε := by
            rw [hc, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
            exact ENNReal.div_mul_cancel hA0 hA.ne
      exact this.trans (zero_le _)
    · -- the normalized metric `ρ / L`
      have hadm' := hadm ρ hρ L⁻¹ (by change 1 ≤ L⁻¹ * L; rw [ENNReal.inv_mul_cancel hL0 hLt])
      refine (iInf₂_le _ hadm').trans (le_of_eq ?_)
      calc rhoArea volume (fun z => L⁻¹ * ρ z) = L⁻¹ ^ 2 * A := harea ρ hρ _
        _ = (L ^ 2 / A)⁻¹ := by
          rw [ENNReal.inv_div (Or.inl hA.ne) (Or.inr (pow_ne_zero 2 hL0)), div_eq_mul_inv,
            ENNReal.inv_pow, mul_comm]
  unfold modulus extWidth extLength
  rw [← hΛ, ENNReal.inv_iSup]
  refine le_iInf fun ρ => ?_
  rw [ENNReal.inv_iSup]
  refine le_iInf fun hρ => ?_
  rw [ENNReal.inv_iSup]
  exact le_iInf fun hA => key ρ hρ hA

end

end MLC.Foundations.Qc
