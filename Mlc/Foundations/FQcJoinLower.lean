import Mlc.Foundations.FQcJoinBound

/-!
# A definite modulus for a ring of positive width

The modulus of the curves joining two sets at distance at least `δ` inside a set `G` of finite
area is at least `δ² / area G`: the test metric is the indicator of `G`, and a connected set that
contains points at distance `δ` has length at least `δ` (its projection to the line through the two
points is an interval of length `δ`, and the projection is `1`-Lipschitz).
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology MLC.Research Real

noncomputable section

/-- **A connected set is at least as long as the distance between two of its points.** -/
lemma dist_le_hausdorffMeasure_of_preconnected {S : Set ℂ} (hS : IsPreconnected S) {x y : ℂ}
    (hx : x ∈ S) (hy : y ∈ S) : ENNReal.ofReal (dist x y) ≤ μH[1] S := by
  by_cases hxy : x = y
  · simp [hxy]
  have hd : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hxy))
  set u : ℂ := (y - x) / (‖y - x‖ : ℂ) with hu
  set f : ℂ → ℝ := fun z => ((z - x) * (starRingEnd ℂ) u).re with hf
  have hun : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, norm_norm, div_self hd.ne']
  have hlip : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul, hf]
    simp only
    rw [← Complex.sub_re, ← sub_mul, sub_sub_sub_cancel_right]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj, hun, mul_one]
  have hfx : f x = 0 := by simp [hf]
  have hfy : f y = ‖y - x‖ := by
    simp only [hf]
    have : (y - x) * (starRingEnd ℂ) u = (‖y - x‖ : ℂ) := by
      rw [hu, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      have : (‖y - x‖ : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      push_cast
      field_simp
    rw [this, Complex.ofReal_re]
  have himg : Icc 0 ‖y - x‖ ⊆ f '' S := by
    have hconn : IsPreconnected (f '' S) := hS.image f hlip.continuous.continuousOn
    exact hconn.Icc_subset ⟨x, hx, hfx⟩ ⟨y, hy, hfy⟩
  calc ENNReal.ofReal (dist x y) = volume (Icc (0 : ℝ) ‖y - x‖) := by
        rw [Real.volume_Icc, sub_zero, dist_comm, dist_eq_norm]
    _ ≤ μH[1] (f '' S) := by rw [← hausdorffMeasure_real]; exact measure_mono himg
    _ ≤ μH[1] S := by
        have := hlip.hausdorffMeasure_image_le (zero_le_one' ℝ) S
        simpa using this

/-- **A definite modulus from a positive width** (the test metric `1_G`). If every point of `E`
is at distance at least `δ` from every point of `F`, the curves of the set `G` joining `E` to `F`
have extremal length at least `δ² / area G`. -/
theorem le_extLength_joinFamilyMeasures {G E F : Set ℂ} {δ : ℝ} (hG : MeasurableSet G)
    (hδ : ∀ x ∈ E, ∀ y ∈ F, δ ≤ dist x y) :
    ENNReal.ofReal δ ^ 2 / volume G ≤ extLength volume (joinFamilyMeasures G E F) := by
  by_cases hGt : volume G = ⊤
  · simp [hGt]
  set ρ : ℂ → ℝ≥0∞ := G.indicator 1 with hρdef
  have hρ : Measurable ρ := measurable_one.indicator hG
  have harea : rhoArea volume ρ = volume G := by
    unfold rhoArea
    have : ∀ z, ρ z ^ 2 = ρ z := fun z => by
      by_cases h : z ∈ G <;> simp [hρdef, h]
    simp_rw [this]
    exact lintegral_indicator_one hG
  have hmin : ENNReal.ofReal δ ≤ minLength ρ (joinFamilyMeasures G E F) := by
    refine le_minLength fun μ hμ => ?_
    obtain ⟨η, ⟨⟨hsimp, htr, ⟨x, hxη, hxE⟩, ⟨y, hyη, hyF⟩⟩, hrect⟩, rfl⟩ := hμ
    have hlen : rhoLength ρ (curveMeasure η) = μH[1] (trace η) := by
      unfold rhoLength curveMeasure
      rw [hρdef, lintegral_indicator_one hG, Measure.restrict_apply hG, inter_eq_right.2 htr]
    rw [hlen]
    exact (ENNReal.ofReal_le_ofReal (hδ x hxE y hyF)).trans
      (dist_le_hausdorffMeasure_of_preconnected (isConnected_trace hsimp.1).isPreconnected hxη hyη)
  calc ENNReal.ofReal δ ^ 2 / volume G
      ≤ minLength ρ (joinFamilyMeasures G E F) ^ 2 / rhoArea volume ρ := by
        rw [harea]; gcongr
    _ ≤ extLength volume (joinFamilyMeasures G E F) :=
        ratio_le_extLength hρ (harea ▸ lt_top_iff_ne_top.2 hGt)

/-- **Every ring of positive width has a positive modulus.** If `Pin ⊆ Pout` are open, `Pout` is
bounded and `closure Pin ⊆ Pout`, the curves of the ring `closure Pout ∖ Pin` joining `∂Pin` to
`∂Pout` have positive extremal length. -/
theorem extLength_join_pos {Pin Pout : Set ℂ} (hin : IsOpen Pin) (hout : IsOpen Pout)
    (hsub : closure Pin ⊆ Pout) (hbd : Bornology.IsBounded Pout) :
    0 < extLength volume (joinFamilyMeasures (closure Pout \ Pin) (frontier Pin)
      (frontier Pout)) := by
  have hKc : IsCompact (closure Pin) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure
      ((hbd.subset ((subset_closure.trans hsub))).closure)
  obtain ⟨δ, hδ, hth⟩ := hKc.exists_cthickening_subset_open hout hsub
  have hδd : ∀ x ∈ frontier Pin, ∀ y ∈ frontier Pout, δ ≤ dist x y := by
    intro x hx y hy
    by_contra hlt
    rw [not_le] at hlt
    have : y ∈ cthickening δ (closure Pin) :=
      Metric.mem_cthickening_of_dist_le y x δ (closure Pin) (frontier_subset_closure hx)
        (by rw [dist_comm]; exact hlt.le)
    exact not_mem_of_mem_frontier hout hy (hth this)
  have hGm : MeasurableSet (closure Pout \ Pin) := isClosed_closure.measurableSet.diff hin.measurableSet
  have hGf : volume (closure Pout \ Pin) ≠ ⊤ :=
    (hbd.closure.measure_lt_top.trans_le' (measure_mono sdiff_subset)).ne
  refine lt_of_lt_of_le ?_ (le_extLength_joinFamilyMeasures hGm hδd)
  exact ENNReal.div_pos (pow_ne_zero 2 (by simpa using hδ)) hGf

end

end MLC.Foundations.Qc
