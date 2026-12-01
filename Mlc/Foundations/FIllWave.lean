import Mlc.Foundations.FIllHull
/-!
# Readings of the Wave Lemma (register entry R217, node `D.3.2.1.3`)

The Wave Lemma of Dudko–Lyubich (arXiv:2309.02107) is printed as `W(U ∖ T) ≥_M W(S)` with the
symbol `≥_M` undefined, while its proof ends with `W(V ∖ T) ≥ 2^{-n} W(Uⁿ ∖ T) ≥ (2^{-n}/3) W(S)`.
The entry asks (i) whether `≥_M` is a multiplicative constant with a threshold or an additive error,
and (ii) whether the version with `U ∖ T` is weaker than the version with `V ∖ T`.

* **`threshold_iff_additive`** (answer to (i)): for nonnegative widths the two readings are
  equivalent up to the constants: `∃ c > 0, C ≥ 0, W(S) ≥ C → x ≥ c W(S)` holds for a class of waves
  if and only if `∃ c > 0, E ≥ 0, x ≥ c W(S) − E` holds for it.
* **`hullWidth_anti_domain`** (answer to (ii)): for `T ⊆ U ⊆ V` with `U` open,
  `𝒲(V ∖ T) ≤ 𝒲(U ∖ T)`: each curve from `T` to `∂V` contains, up to its first exit from `U`, a
  curve from `T` to `∂U`. So the statement with `V ∖ T` (the one the proof gives, `U ⊆ V` for a
  quadratic-like map `U → V`) implies the printed statement with `U ∖ T`: the printed version is
  the weaker one (`wave_U_of_wave_V`).
* **`two_pow_neg_div_three_le`**: the constant `2^{-n}/3` of the proof is at least `2^{-M³}/3` when
  the depth `n` is at most `M³`.

Whether the version with `U ∖ T` is trivially true is a question about the dynamics and is not
decided here.
-/

namespace MLC.Foundations.Ill

open MeasureTheory ENNReal Set Metric Real MLC.Research

noncomputable section

/-- **The multiplicative reading with a threshold and the additive reading are equivalent.** Here
`x i` is the width `W(V ∖ T)` and `y i` the width `W(S)` of the wave `i`. -/
theorem threshold_iff_additive {ι : Type*} (x y : ι → ℝ) (hx : ∀ i, 0 ≤ x i) :
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ i, C ≤ y i → c * y i ≤ x i) ↔
      (∃ c : ℝ, 0 < c ∧ ∃ E : ℝ, 0 ≤ E ∧ ∀ i, c * y i - E ≤ x i) := by
  constructor
  · rintro ⟨c, hc, C, hC, h⟩
    refine ⟨c, hc, c * C, mul_nonneg hc.le hC, fun i => ?_⟩
    rcases le_or_gt C (y i) with hy | hy
    · have := h i hy; nlinarith
    · have := hx i; nlinarith
  · rintro ⟨c, hc, E, hE, h⟩
    refine ⟨c / 2, half_pos hc, 2 * E / c, by positivity, fun i hy => ?_⟩
    have h1 := h i
    rw [div_le_iff₀ hc] at hy
    nlinarith

/-- **The constant of the periodic case**: `2^{-n}/3 ≥ 2^{-M³}/3` for `n ≤ M³`. -/
theorem two_pow_neg_div_three_le {n M : ℕ} (h : n ≤ M ^ 3) :
    ((2 : ℝ) ^ (M ^ 3))⁻¹ / 3 ≤ ((2 : ℝ) ^ n)⁻¹ / 3 := by
  gcongr
  · norm_num

lemma pathMeasure_mono_right {γ : ℝ → ℂ} {a b c : ℝ} (hγ : Continuous γ) (h : c ≤ b) :
    pathMeasure γ a c ≤ pathMeasure γ a b :=
  Measure.map_mono (Measure.restrict_mono (Ioc_subset_Ioc_right h) le_rfl) hγ.measurable

/-- **A smaller domain has the larger degeneration**: `T ⊆ U ⊆ V`, `U` open, give
`𝒲(V ∖ T) ≤ 𝒲(U ∖ T)`. -/
theorem hullWidth_anti_domain {T U V : Set ℂ} (hTU : T ⊆ U) (hU : IsOpen U) (hUV : U ⊆ V) :
    hullWidth V T ≤ hullWidth U T := by
  unfold hullWidth extWidth
  refine ENNReal.inv_le_inv.2 (extLength_mono fun μ hμ => ?_)
  obtain ⟨γ, a, b, hab, hγ, ha, hb, hmid, rfl⟩ := hμ
  have hc : Continuous γ := hγ.continuous
  set F : Set ℝ := Icc a b ∩ γ ⁻¹' Uᶜ with hF
  have hFc : IsClosed F := isClosed_Icc.inter (hU.isClosed_compl.preimage hc)
  have hbF : b ∈ F := ⟨⟨hab.le, le_rfl⟩, fun hbU => hb (hUV hbU)⟩
  have hFb : BddBelow F := ⟨a, fun t ht => ht.1.1⟩
  set τ := sInf F with hτ
  have hτF : τ ∈ F := hFc.csInf_mem ⟨b, hbF⟩ hFb
  have hτb : τ ≤ b := csInf_le hFb hbF
  have haτ : a < τ := by
    refine lt_of_le_of_ne hτF.1.1 fun h => ?_
    have : γ τ ∈ Uᶜ := hτF.2
    rw [← h] at this
    exact this (hTU ha)
  refine ⟨pathMeasure γ a τ, ⟨γ, a, τ, haτ, hγ, ha, hτF.2, fun t ht => ?_, rfl⟩,
    pathMeasure_mono_right hc hτb⟩
  have htab : t ∈ Ioo a b := ⟨ht.1, ht.2.trans_le hτb⟩
  refine ⟨?_, (hmid t htab).2⟩
  by_contra htU
  have : τ ≤ t := csInf_le hFb ⟨⟨htab.1.le, htab.2.le⟩, htU⟩
  linarith [ht.2]

/-- **The reading with `V ∖ T` implies the printed reading with `U ∖ T`**: if a family of waves
`S i` above sides of hulls `T i ⊆ U ⊆ V` satisfies `𝒲(V ∖ T i) ≥ c 𝒲(S i)`, it satisfies
`𝒲(U ∖ T i) ≥ c 𝒲(S i)`. -/
theorem wave_U_of_wave_V {ι : Type*} {U V : Set ℂ} (hU : IsOpen U) (hUV : U ⊆ V)
    (T : ι → Set ℂ) (hT : ∀ i, T i ⊆ U) (WS : ι → ℝ≥0∞) {c : ℝ≥0∞}
    (h : ∀ i, c * WS i ≤ hullWidth V (T i)) (i : ι) : c * WS i ≤ hullWidth U (T i) :=
  (h i).trans (hullWidth_anti_domain (hT i) hU hUV)

end

end MLC.Foundations.Ill
