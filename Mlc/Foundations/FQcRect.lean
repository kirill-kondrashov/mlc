import Mlc.Foundations.FQcCurve
/-!
# The modulus of a rectangle for the family of all curves joining its vertical sides

For the closed rectangle `R = [x₀, x₁] × [y₀, y₁]`, the family `Δ(left side, right side; R)` of the
simple curves in `R` that meet both vertical sides has modulus `(y₁ - y₀) / (x₁ - x₀)`
(`modulus_rectFamily`; Ahlfors, *Lectures on quasiconformal mappings*, ch. I, §D; Väisälä, Ex. 7.2).

* The lower bound for the extremal length uses the characteristic function of `R`: every curve of
  the family has length at least `x₁ - x₀`, because the projection `Re` is `1`-Lipschitz and the
  projection of the connected trace contains `[x₀, x₁]` (`le_hausdorffMeasure_trace`).
* The upper bound uses the horizontal segments, whose length measures are the curves `horizCurve`
  of `Mlc/Research/RectangleModulus.lean`, where the extremal length of that subfamily is computed.

Rectifiability is used only through `IsRectifiable` in the definition of the modulus.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research

noncomputable section

/-- The closed rectangle `[x₀, x₁] × [y₀, y₁]`. -/
def closedRect (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ := {z | z.re ∈ Icc x₀ x₁ ∧ z.im ∈ Icc y₀ y₁}

/-- The left side `{x₀} × [y₀, y₁]`. -/
def leftSide (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ := {z | z ∈ closedRect x₀ x₁ y₀ y₁ ∧ z.re = x₀}

/-- The right side `{x₁} × [y₀, y₁]`. -/
def rightSide (x₀ x₁ y₀ y₁ : ℝ) : Set ℂ := {z | z ∈ closedRect x₀ x₁ y₀ y₁ ∧ z.re = x₁}

/-- The simple curves of the closed rectangle that join its vertical sides. -/
def rectFamily (x₀ x₁ y₀ y₁ : ℝ) : Set (ℝ → ℂ) :=
  joinFamily (closedRect x₀ x₁ y₀ y₁) (leftSide x₀ x₁ y₀ y₁) (rightSide x₀ x₁ y₀ y₁)

lemma closedRect_eq (x₀ x₁ y₀ y₁ : ℝ) :
    closedRect x₀ x₁ y₀ y₁ = Complex.measurableEquivRealProd ⁻¹' (Icc x₀ x₁ ×ˢ Icc y₀ y₁) := by
  ext z; simp only [closedRect, mem_ofPred_eq, mem_preimage, Complex.measurableEquivRealProd_apply, mem_prod]

lemma isClosed_closedRect (x₀ x₁ y₀ y₁ : ℝ) : IsClosed (closedRect x₀ x₁ y₀ y₁) :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

lemma volume_closedRect {x₀ x₁ y₀ y₁ : ℝ} :
    volume (closedRect x₀ x₁ y₀ y₁) = ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) := by
  rw [closedRect_eq, Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]

lemma lipschitzWith_re : LipschitzWith 1 Complex.re :=
  LipschitzWith.of_dist_le_mul fun a b => by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Complex.dist_eq, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _

/-- **A curve that joins the vertical lines `Re = x₀` and `Re = x₁` has length at least
`x₁ - x₀`**: the projection `Re` is `1`-Lipschitz and its image of the connected trace contains
`[x₀, x₁]`. -/
theorem le_hausdorffMeasure_trace {γ : ℝ → ℂ} (hγ : ContinuousOn γ (Icc 0 1)) {x₀ x₁ : ℝ}
    (h₀ : ∃ z ∈ trace γ, z.re = x₀) (h₁ : ∃ z ∈ trace γ, z.re = x₁) :
    ENNReal.ofReal (x₁ - x₀) ≤ μH[1] (trace γ) := by
  obtain ⟨a, ha, rfl⟩ := h₀
  obtain ⟨b, hb, rfl⟩ := h₁
  have hconn : IsPreconnected (Complex.re '' trace γ) :=
    (isConnected_trace hγ).isPreconnected.image _ Complex.continuous_re.continuousOn
  have hsub : Icc a.re b.re ⊆ Complex.re '' trace γ :=
    hconn.Icc_subset (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  calc ENNReal.ofReal (b.re - a.re) = μH[1] (Icc a.re b.re) := by
        rw [hausdorffMeasure_real, Real.volume_Icc]
    _ ≤ μH[1] (Complex.re '' trace γ) := measure_mono hsub
    _ ≤ ((1 : ℝ≥0) : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (trace γ) :=
        lipschitzWith_re.hausdorffMeasure_image_le zero_le_one _
    _ = μH[1] (trace γ) := by simp

/-- The characteristic function of the closed rectangle. -/
def closedRectMetric (x₀ x₁ y₀ y₁ : ℝ) : ℂ → ℝ≥0∞ := (closedRect x₀ x₁ y₀ y₁).indicator 1

lemma measurable_closedRectMetric (x₀ x₁ y₀ y₁ : ℝ) :
    Measurable (closedRectMetric x₀ x₁ y₀ y₁) :=
  measurable_one.indicator (isClosed_closedRect x₀ x₁ y₀ y₁).measurableSet

lemma rhoArea_closedRectMetric (x₀ x₁ y₀ y₁ : ℝ) :
    rhoArea volume (closedRectMetric x₀ x₁ y₀ y₁) =
      ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀) := by
  have h : ∀ z, closedRectMetric x₀ x₁ y₀ y₁ z ^ 2 = closedRectMetric x₀ x₁ y₀ y₁ z := by
    intro z
    by_cases hz : z ∈ closedRect x₀ x₁ y₀ y₁ <;> simp [closedRectMetric, hz]
  unfold rhoArea
  simp only [h]
  rw [closedRectMetric, lintegral_indicator_one (isClosed_closedRect x₀ x₁ y₀ y₁).measurableSet,
    volume_closedRect]

/-- **The modulus of the rectangle.** The simple curves of `[x₀, x₁] × [y₀, y₁]` that join its
vertical sides have modulus `(y₁ - y₀) / (x₁ - x₀)`. -/
theorem modulus_rectFamily {x₀ x₁ y₀ y₁ : ℝ} (hx : x₀ < x₁) (hy : y₀ < y₁) :
    modulus (rectFamily x₀ x₁ y₀ y₁) = ENNReal.ofReal ((y₁ - y₀) / (x₁ - x₀)) := by
  have hw : 0 < x₁ - x₀ := sub_pos.2 hx
  have hh : 0 < y₁ - y₀ := sub_pos.2 hy
  set Λ := curveMeasure '' {γ | γ ∈ rectFamily x₀ x₁ y₀ y₁ ∧ IsRectifiable γ} with hΛ
  -- lower bound for the extremal length
  have hlow : ENNReal.ofReal ((x₁ - x₀) / (y₁ - y₀)) ≤ extLength volume Λ := by
    have harea := rhoArea_closedRectMetric x₀ x₁ y₀ y₁
    refine le_trans ?_ (ratio_le_extLength (measurable_closedRectMetric x₀ x₁ y₀ y₁) ?_)
    · have hmin : ENNReal.ofReal (x₁ - x₀) ≤ minLength (closedRectMetric x₀ x₁ y₀ y₁) Λ := by
        refine le_minLength fun μ hμ => ?_
        obtain ⟨γ, ⟨⟨hs, hG, ⟨z₀, hz₀, hz₀'⟩, ⟨z₁, hz₁, hz₁'⟩⟩, -⟩, rfl⟩ := hμ
        rw [rhoLength_curveMeasure, closedRectMetric,
          lintegral_indicator_one (isClosed_closedRect x₀ x₁ y₀ y₁).measurableSet,
          Measure.restrict_apply (isClosed_closedRect x₀ x₁ y₀ y₁).measurableSet,
          inter_eq_right.2 hG]
        exact le_hausdorffMeasure_trace hs.1 ⟨z₀, hz₀, hz₀'.2⟩ ⟨z₁, hz₁, hz₁'.2⟩
      rw [harea]
      calc ENNReal.ofReal ((x₁ - x₀) / (y₁ - y₀))
          = ENNReal.ofReal (x₁ - x₀) ^ 2 /
              (ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀)) := by
            rw [← ENNReal.ofReal_mul hw.le, ← ENNReal.ofReal_pow hw.le,
              ← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            field_simp
        _ ≤ minLength (closedRectMetric x₀ x₁ y₀ y₁) Λ ^ 2 /
              (ENNReal.ofReal (x₁ - x₀) * ENNReal.ofReal (y₁ - y₀)) := by gcongr
    · rw [harea]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  -- upper bound for the extremal length: the horizontal segments
  have hup : extLength volume Λ ≤ ENNReal.ofReal ((x₁ - x₀) / (y₁ - y₀)) := by
    rw [← extLength_horizFamily hx hy]
    refine extLength_mono fun μ hμ => ?_
    obtain ⟨y, hy', rfl⟩ := hμ
    refine ⟨curveMeasure (segment' x₀ x₁ y), ⟨segment' x₀ x₁ y, ⟨?_, ?_⟩, rfl⟩,
      (curveMeasure_segment' hx y).le⟩
    · refine ⟨isSimpleCurve_segment' hx y, ?_, ?_, ?_⟩
      · rw [trace_segment' hx]
        rintro _ ⟨x, hx', rfl⟩
        exact ⟨hx', Ioc_subset_Icc_self hy'⟩
      · refine ⟨segment' x₀ x₁ y 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_, ?_⟩
        · exact ⟨by simp [segment', rc, hx.le], by simpa [segment', rc] using Ioc_subset_Icc_self hy'⟩
        · simp [segment', rc]
      · refine ⟨segment' x₀ x₁ y 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, ?_, ?_⟩
        · exact ⟨by simp [segment', rc, hx.le], by simpa [segment', rc] using Ioc_subset_Icc_self hy'⟩
        · simp [segment', rc]
    · refine ⟨isSimpleCurve_segment' hx y, ?_⟩
      rw [hausdorffMeasure_trace_segment' hx]
      exact ENNReal.ofReal_ne_top
  have heq : extLength volume Λ = ENNReal.ofReal ((x₁ - x₀) / (y₁ - y₀)) := le_antisymm hup hlow
  unfold modulus extWidth
  rw [← hΛ, heq, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  congr 1
  field_simp

end

end MLC.Foundations.Qc
