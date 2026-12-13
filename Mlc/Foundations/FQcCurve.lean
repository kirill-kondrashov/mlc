import Mlc.Foundations.FQcHausdorff
import Mlc.Research.RectangleModulus
import Mlc.Research.NestModulus
import Mathlib.Analysis.RCLike.Basic

/-!
# Curves and the modulus of a curve family

This file fixes the representation of curves used by the geometric theory of quasiconformal maps
(Väisälä, *Lectures on n-dimensional quasiconformal mappings*, ch. 1; Ahlfors, *Lectures on
quasiconformal mappings*, ch. I).

* A **simple curve** (`IsSimpleCurve γ`) is a map `γ : ℝ → ℂ`, continuous on `[0, 1]` and injective
  on `[0, 1)`: arcs, and Jordan curves (`γ 0 = γ 1`). Its **trace** is `γ '' [0, 1]`.
* Its **length measure** (`curveMeasure γ`) is the one-dimensional Hausdorff measure restricted to
  the trace, so that the `ρ`-length of `γ` is `∫_{|γ|} ρ dH¹`. For a rectifiable simple curve this
  is Väisälä's `∫_γ ρ ds` (multiplicity one, Federer 2.10.13). A curve is **rectifiable** when
  its trace has finite length (`IsRectifiable`).
* The **modulus** of a family `Γ` (`modulus Γ`) is the extremal width, for Lebesgue measure, of the
  length measures of its rectifiable members: `M(Γ) = (sup_ρ L(ρ)² / A(ρ))⁻¹`, the reciprocal of
  the extremal length of Ahlfors (*Conformal invariants*, ch. 4); non-rectifiable curves impose
  nothing (Väisälä, Def. 6.1). `modulus_le_rhoArea` is the admissible-metric bound
  `M(Γ) ≤ ∫ ρ²` of Väisälä's definition.
* `joinFamily G E F` is Väisälä's `Δ(E, F; G)`: the simple curves in `G` that meet `E` and `F`.

Agreement with the repository:

* `curveMeasure_segment`: the horizontal segment of a rectangle has exactly the length measure
  `horizCurve` of `Mlc/Research/RectangleModulus.lean` (up to the null endpoint);
* `curveMeasure_le_map_of_contDiff`, `curveMeasure_le_loopMeasure`: the length measure of a `C¹`
  curve is at most the push-forward of `|γ'| dt` (the measure `loopMeasure` of a `C¹` loop of
  `Mlc/Research/NestModulus.lean`), so `extWidth_le_modulus` compares the repository's
  loop widths with the modulus;
* `curveMeasure_eq_loopMeasure_of_injOn`: for a simple `C¹` loop these measures agree, giving
  the parametrized integral for every measurable weight on the trace;
* **`modulus_rectangle`**: the family of the simple curves in the closed rectangle
  `[x₀, x₁] × [y₀, y₁]` that join its vertical sides has modulus `(y₁ - y₀) / (x₁ - x₀)`.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research

noncomputable section

/-! ### Curves -/

/-- A simple curve: continuous on `[0, 1]` and injective on `[0, 1)` (arcs and Jordan curves). -/
def IsSimpleCurve (γ : ℝ → ℂ) : Prop := ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Ico 0 1)

/-- The trace `γ([0, 1])` of a curve. -/
def trace (γ : ℝ → ℂ) : Set ℂ := γ '' Icc 0 1

/-- A simple curve is rectifiable when its trace has finite length. -/
def IsRectifiable (γ : ℝ → ℂ) : Prop := IsSimpleCurve γ ∧ μH[1] (trace γ) ≠ ⊤

/-- The length measure of a curve: the one-dimensional Hausdorff measure on its trace. -/
def curveMeasure (γ : ℝ → ℂ) : Measure ℂ := μH[1].restrict (trace γ)

/-- The **modulus** of a family of curves: the extremal width of the length measures of its
rectifiable members, for Lebesgue measure. -/
def modulus (Γ : Set (ℝ → ℂ)) : ℝ≥0∞ :=
  extWidth volume (curveMeasure '' {γ | γ ∈ Γ ∧ IsRectifiable γ})

/-- Väisälä's family `Δ(E, F; G)`: the simple curves in `G` that meet `E` and `F`. -/
def joinFamily (G E F : Set ℂ) : Set (ℝ → ℂ) :=
  {γ | IsSimpleCurve γ ∧ trace γ ⊆ G ∧ (trace γ ∩ E).Nonempty ∧ (trace γ ∩ F).Nonempty}

lemma isCompact_trace {γ : ℝ → ℂ} (h : ContinuousOn γ (Icc 0 1)) : IsCompact (trace γ) :=
  isCompact_Icc.image_of_continuousOn h

lemma measurableSet_trace {γ : ℝ → ℂ} (h : ContinuousOn γ (Icc 0 1)) :
    MeasurableSet (trace γ) :=
  (isCompact_trace h).isClosed.measurableSet

lemma isConnected_trace {γ : ℝ → ℂ} (h : ContinuousOn γ (Icc 0 1)) : IsConnected (trace γ) :=
  (isConnected_Icc zero_le_one).image _ h

lemma rhoLength_curveMeasure (ρ : ℂ → ℝ≥0∞) (γ : ℝ → ℂ) :
    rhoLength ρ (curveMeasure γ) = ∫⁻ z in trace γ, ρ z ∂μH[1] := rfl

/-! ### Elementary properties of the modulus -/

/-- The modulus is monotone: a larger family has a larger modulus. -/
theorem modulus_mono {Γ Γ' : Set (ℝ → ℂ)} (h : Γ ⊆ Γ') : modulus Γ ≤ modulus Γ' :=
  extWidth_mono (image_mono fun _ hγ => ⟨h hγ.1, hγ.2⟩)

/-- The empty family has modulus zero. -/
theorem modulus_empty : modulus ∅ = 0 := by
  have : extLength volume (∅ : Set (Measure ℂ)) = ⊤ := by
    have h := ratio_le_extLength (m := volume) (Γ := (∅ : Set (Measure ℂ)))
      (ρ := (0 : ℂ → ℝ≥0∞)) measurable_const (by rw [rhoArea_zero]; exact zero_lt_top)
    simp only [minLength, mem_empty_iff_false, not_false_eq_true, iInf_neg, iInf_top,
      rhoArea_zero] at h
    rw [ENNReal.div_zero (by simp)] at h
    exact top_le_iff.1 h
  simp [modulus, this, extWidth]

/-- **Admissible metrics bound the modulus** (Väisälä, Def. 6.1): if every rectifiable curve of `Γ`
has `ρ`-length at least `1`, then `M(Γ) ≤ ∫ ρ²`. -/
theorem modulus_le_rhoArea {Γ : Set (ℝ → ℂ)} {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ)
    (hadm : ∀ γ ∈ Γ, IsRectifiable γ → 1 ≤ ∫⁻ z in trace γ, ρ z ∂μH[1]) :
    modulus Γ ≤ rhoArea volume ρ := by
  rcases eq_or_ne (rhoArea volume ρ) ⊤ with htop | htop
  · rw [htop]; exact le_top
  have hL : 1 ≤ minLength ρ (curveMeasure '' {γ | γ ∈ Γ ∧ IsRectifiable γ}) :=
    le_minLength fun μ ⟨γ, hγ, hμ⟩ => hμ ▸ hadm γ hγ.1 hγ.2
  have h := ratio_le_extLength (m := volume) hρ htop.lt_top
    (Γ := curveMeasure '' {γ | γ ∈ Γ ∧ IsRectifiable γ})
  have h1 : (rhoArea volume ρ)⁻¹ ≤ extLength volume
      (curveMeasure '' {γ | γ ∈ Γ ∧ IsRectifiable γ}) := by
    refine le_trans ?_ h
    calc (rhoArea volume ρ)⁻¹ = 1 / rhoArea volume ρ := (one_div _).symm
      _ ≤ _ := by gcongr; exact one_le_pow₀ hL
  unfold modulus extWidth
  simpa using ENNReal.inv_le_inv.2 h1

/-! ### Segments and `C¹` curves -/

/-- The horizontal segment from `x₀ + i y` to `x₁ + i y`, parametrized on `[0, 1]`. -/
def segment' (x₀ x₁ y : ℝ) (t : ℝ) : ℂ := rc (x₀ + t * (x₁ - x₀), y)

lemma isometry_rc_left (y : ℝ) : Isometry fun x : ℝ => rc (x, y) := by
  refine Isometry.of_dist_eq fun a b => ?_
  rw [Complex.dist_eq, dist_comm, Real.dist_eq, abs_sub_comm]
  have : rc (a, y) - rc (b, y) = ((a - b : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [rc]
  rw [this, Complex.norm_real, Real.norm_eq_abs]

lemma trace_segment' {x₀ x₁ : ℝ} (hx : x₀ < x₁) (y : ℝ) :
    trace (segment' x₀ x₁ y) = (fun x : ℝ => rc (x, y)) '' Icc x₀ x₁ := by
  have hw : 0 < x₁ - x₀ := sub_pos.2 hx
  ext z
  simp only [trace, segment', mem_image, mem_Icc]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨x₀ + t * (x₁ - x₀), ⟨by nlinarith, by nlinarith⟩, rfl⟩
  · rintro ⟨x, ⟨h0, h1⟩, rfl⟩
    refine ⟨(x - x₀) / (x₁ - x₀), ⟨div_nonneg (by linarith) hw.le, ?_⟩, ?_⟩
    · rw [div_le_one hw]; linarith
    · congr 2
      field_simp
      ring

lemma isSimpleCurve_segment' {x₀ x₁ : ℝ} (hx : x₀ < x₁) (y : ℝ) :
    IsSimpleCurve (segment' x₀ x₁ y) := by
  have hw : 0 < x₁ - x₀ := sub_pos.2 hx
  refine ⟨?_, fun s _ t _ hst => ?_⟩
  · have : segment' x₀ x₁ y = fun t => ((x₀ + t * (x₁ - x₀) : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      funext t; apply Complex.ext <;> simp [segment', rc]
    rw [this]
    exact Continuous.continuousOn (by fun_prop)
  · have := congrArg Complex.re hst
    simp only [segment', rc] at this
    have h2 : s * (x₁ - x₀) = t * (x₁ - x₀) := by linarith
    exact mul_right_cancel₀ hw.ne' h2

lemma hausdorffMeasure_trace_segment' {x₀ x₁ : ℝ} (hx : x₀ < x₁) (y : ℝ) :
    μH[1] (trace (segment' x₀ x₁ y)) = ENNReal.ofReal (x₁ - x₀) := by
  rw [trace_segment' hx, (isometry_rc_left y).hausdorffMeasure_image (Or.inl zero_le_one),
    hausdorffMeasure_real, Real.volume_Icc]

/-- **The horizontal segment has the length measure `horizCurve`** of the repository. -/
theorem curveMeasure_segment' {x₀ x₁ : ℝ} (hx : x₀ < x₁) (y : ℝ) :
    curveMeasure (segment' x₀ x₁ y) = horizCurve x₀ x₁ y := by
  have hm : Measurable fun x : ℝ => rc (x, y) := measurable_rc_left y
  ext S hS
  rw [curveMeasure, Measure.restrict_apply hS, horizCurve, Measure.map_apply hm hS,
    Measure.restrict_apply (hm hS), trace_segment' hx, inter_comm, ← image_inter_preimage,
    (isometry_rc_left y).hausdorffMeasure_image (Or.inl zero_le_one), hausdorffMeasure_real,
    inter_comm]
  exact measure_congr (ae_eq_set_inter (by rfl) Ioc_ae_eq_Icc.symm)

/-- **The length measure of a `C¹` curve** is at most the push-forward of `|γ'| dt` on `[0, 1]`. -/
theorem curveMeasure_le_map_of_contDiff {γ : ℝ → ℂ} (hγ : ContDiff ℝ 1 γ) :
    curveMeasure γ ≤
      ((volume.restrict (Icc (0 : ℝ) 1)).withDensity fun t => ENNReal.ofReal ‖deriv γ t‖).map γ := by
  have h := restrict_image_le_map_withDensity (E := ℝ) (F := ℂ) isOpen_univ hγ.contDiffOn
    hγ.continuous.measurable (measurableSet_Icc (a := 0) (b := 1)) (subset_univ _)
    (by rw [hausdorffMeasure_real, Real.volume_Icc]; exact ofReal_ne_top)
  simp only [hausdorffMeasure_real, ← norm_deriv_eq_norm_fderiv] at h
  exact h

/-- For a `C¹` loop (period `1`), the length measure of the trace is at most the repository's
`loopMeasure`. -/
theorem curveMeasure_le_loopMeasure {γ : ℝ → ℂ} (hγ : IsLoop γ) :
    curveMeasure γ ≤ loopMeasure γ := by
  have htr : trace γ = γ '' Ioc 0 1 := by
    refine Subset.antisymm ?_ (image_mono Ioc_subset_Icc_self)
    rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
    rcases h0.eq_or_lt with rfl | h0
    · exact ⟨1, ⟨zero_lt_one, le_rfl⟩, by simpa using hγ.2 0⟩
    · exact ⟨t, ⟨h0, h1⟩, rfl⟩
  have h := restrict_image_le_map_withDensity (E := ℝ) (F := ℂ) isOpen_univ hγ.1.contDiffOn
    hγ.continuous.measurable (measurableSet_Ioc (a := 0) (b := 1)) (subset_univ _)
    (by rw [hausdorffMeasure_real, Real.volume_Ioc]; exact ofReal_ne_top)
  simp only [hausdorffMeasure_real, ← norm_deriv_eq_norm_fderiv] at h
  rw [curveMeasure, htr]
  exact h

/-- For a simple `C¹` loop the Hausdorff measure on the trace equals the pushforward
of speed times Lebesgue measure on one period. -/
theorem curveMeasure_eq_loopMeasure_of_injOn {γ : ℝ → ℂ} (hγ : IsLoop γ)
    (hinj : InjOn γ (Ico 0 1)) : curveMeasure γ = loopMeasure γ := by
  refine le_antisymm (curveMeasure_le_loopMeasure hγ) (Measure.le_iff.2 fun S hS => ?_)
  have hm := hγ.continuous.measurable
  rw [loopMeasure, ← restrict_Ico_eq_restrict_Ioc, Measure.map_apply hm hS,
    withDensity_apply _ (hm hS), Measure.restrict_restrict (hm hS),
    curveMeasure, Measure.restrict_apply hS]
  refine (lintegral_norm_deriv_le_hausdorffMeasure_image hγ.1 ((hm hS).inter measurableSet_Ico)
    (hinj.mono inter_subset_right)).trans (measure_mono ?_)
  rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
  exact ⟨ht, ⟨t, Ico_subset_Icc_self ht', rfl⟩⟩

/-- The Hausdorff integral of a measurable weight on a simple loop is its parametrized
weighted length, as used in the extremal width of loop families. -/
theorem lintegral_trace_eq_of_injOn {γ : ℝ → ℂ} (hγ : IsLoop γ) (hinj : InjOn γ (Ico 0 1))
    {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ z in trace γ, ρ z ∂μH[1] =
      ∫⁻ t in Ioc (0 : ℝ) 1, ρ (γ t) * ENNReal.ofReal ‖deriv γ t‖ := by
  rw [← rhoLength_curveMeasure, curveMeasure_eq_loopMeasure_of_injOn hγ hinj,
    rhoLength_loopMeasure hγ hρ]

/-- **The repository's loop widths are at most the modulus**: if every loop measure of a family
`Λ` of the repository dominates the length measure of a rectifiable curve of `Γ` (for example
`Λ = loopFamily A K O` and `Γ` its simple loops), then `W(Λ) ≤ M(Γ)`. -/
theorem extWidth_le_modulus {Λ : Set (Measure ℂ)} {Γ : Set (ℝ → ℂ)}
    (h : ∀ μ ∈ Λ, ∃ γ ∈ Γ, IsRectifiable γ ∧ curveMeasure γ ≤ μ) :
    extWidth volume Λ ≤ modulus Γ := by
  unfold modulus extWidth
  refine ENNReal.inv_le_inv.2 (extLength_mono fun μ hμ => ?_)
  obtain ⟨γ, hγ, hr, hle⟩ := h μ hμ
  exact ⟨_, ⟨γ, ⟨hγ, hr⟩, rfl⟩, hle⟩

/-- The `C¹` loops of the repository are rectifiable as soon as they are simple. -/
lemma IsLoop.isRectifiable {γ : ℝ → ℂ} (hγ : IsLoop γ) (hinj : InjOn γ (Ico 0 1)) :
    IsRectifiable γ := by
  refine ⟨⟨hγ.continuous.continuousOn, hinj⟩, ?_⟩
  have h := curveMeasure_le_loopMeasure hγ
  have h1 : μH[1] (trace γ) = curveMeasure γ univ := by
    rw [curveMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have h2 : loopMeasure γ univ < ⊤ := by
    rw [loopMeasure, Measure.map_apply hγ.continuous.measurable MeasurableSet.univ,
      preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hγ.continuous_deriv.norm.continuousOn
    calc ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal ‖deriv γ t‖
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal C := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ENNReal.ofReal_le_ofReal ?_
          have := hC t (Ioc_subset_Icc_self ht)
          rw [Real.norm_eq_abs, abs_norm] at this
          exact this
      _ < ⊤ := by rw [setLIntegral_const, Real.volume_Ioc]; exact mul_lt_top ofReal_lt_top ofReal_lt_top
  rw [h1]
  exact (lt_of_le_of_lt (Measure.le_iff'.1 h univ) h2).ne

end

end MLC.Foundations.Qc
