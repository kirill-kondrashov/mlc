import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The one-dimensional Hausdorff measure under a `C¹` map

The length of a curve is the one-dimensional Hausdorff measure `μH[1]` of its trace (for an arc,
Federer 2.10.13; Falconer, *The geometry of fractal sets*, Lemma 3.2). This file proves how that
length changes under a map of class `C¹`: the local stretching of `f` at `x` is at most the operator
norm `‖Df(x)‖`, and

* `hausdorffMeasure_image_le_lintegral`: for `f` of class `C¹` on an open set `U` of a second
  countable normed space and a Borel set `A ⊆ U` of finite length,
  `μH[1] (f '' A) ≤ ∫_A ‖Df‖ dμH[1]`;
* `restrict_image_le_map_withDensity`: the same statement as an inequality of measures,
  `μH[1]|_{f(A)} ≤ f_* (‖Df‖ · μH[1]|_A)`, which is the form of the change of the `ρ`-length of a
  curve under `f` that the pullback law of `Mlc/Research/ExtremalLength.lean` uses
  (Väisälä, *Lectures on n-dimensional quasiconformal mappings*, Thm. 5.3, for the length).

The proof covers `U` by countably many balls on which `‖Df‖` oscillates by less than `ε`, applies
the mean value theorem on each ball (`f` is `(‖Df(x)‖ + ε)`-Lipschitz there) and the Lipschitz bound
for Hausdorff measures of Mathlib, and lets `ε → 0`. Injectivity of `f` is not needed. The reverse
inequality (equality for injective immersions) is not proved here.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The `ε`-version of the length inequality: a `C¹` map on an open set stretches the Hausdorff
length of a Borel set by at most `∫ ‖Df‖ + 2ε · length`. -/
lemma hausdorffMeasure_image_le_lintegral_add {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ 1 f U) {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U) {ε : ℝ≥0}
    (hε : 0 < ε) :
    μH[1] (f '' A) ≤ ∫⁻ x in A, ENNReal.ofReal ‖fderiv ℝ f x‖ ∂μH[1] + 2 * ε * μH[1] A := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have hcont : ContinuousOn (fderiv ℝ f) U := hf.continuousOn_fderiv_of_isOpen hU le_rfl
  have hdiff : ∀ x ∈ U, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
  have hball : ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧
      ∀ y ∈ ball x r, ‖fderiv ℝ f y - fderiv ℝ f x‖ < ε := by
    intro x hx
    have h1 : ∀ᶠ y in 𝓝 x, ‖fderiv ℝ f y - fderiv ℝ f x‖ < ε := by
      have := ((hcont x hx).continuousAt (hU.mem_nhds hx)).sub_const (fderiv ℝ f x)
      have h2 := this.norm
      simp only [sub_self, norm_zero] at h2
      exact h2.eventually (gt_mem_nhds (by exact_mod_cast hε))
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (hU.mem_nhds hx) h1)
    exact ⟨r, hr, fun y hy => (hsub hy).1, fun y hy => (hsub hy).2⟩
  choose r hr hrU hrosc using hball
  let B : E → Set E := fun x => if h : x ∈ U then ball x (r x h) else univ
  have hB : ∀ x ∈ U, B x ∈ 𝓝[U] x := fun x hx => by
    simp only [B, dif_pos hx]
    exact mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr x hx))
  obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hB
  have htne : t.Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    have := hcov (hAU ha)
    simp only [mem_iUnion] at this
    obtain ⟨x, hx, -⟩ := this
    exact ⟨x, hx⟩
  obtain ⟨g, rfl⟩ := htc.exists_eq_range htne
  have hgU : ∀ n, g n ∈ U := fun n => htU ⟨n, rfl⟩
  let P : ℕ → Set E := fun n => A ∩ ball (g n) (r (g n) (hgU n))
  have hPm : ∀ n, MeasurableSet (P n) := fun n => hA.inter isOpen_ball.measurableSet
  let D : ℕ → Set E := disjointed P
  have hDm : ∀ n, MeasurableSet (D n) := MeasurableSet.disjointed hPm
  have hDdisj : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed P
  have hDsub : ∀ n, D n ⊆ P n := disjointed_subset P
  have hDU : ⋃ n, D n = A := by
    rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n => inter_subset_left) fun a ha => ?_
    have := hcov (hAU ha)
    simp only [mem_iUnion, mem_range] at this
    obtain ⟨x, ⟨n, rfl⟩, hx⟩ := this
    simp only [B, dif_pos (hgU n)] at hx
    exact mem_iUnion.2 ⟨n, ha, hx⟩
  -- the Lipschitz constant on the `n`-th ball
  let C : ℕ → ℝ≥0 := fun n => ‖fderiv ℝ f (g n)‖₊ + ε
  have hLip : ∀ n, LipschitzOnWith (C n) f (D n) := by
    intro n
    refine ((convex_ball (g n) (r (g n) (hgU n))).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => hdiff y (hrU _ _ hy)) (fun y hy => ?_)).mono
      (fun y hy => (hDsub n hy).2)
    have h1 := hrosc _ _ y hy
    have h2 : ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ f (g n)‖ + ε := by
      have := norm_le_insert' (fderiv ℝ f y) (fderiv ℝ f (g n))
      linarith
    rw [← NNReal.coe_le_coe]
    simpa [C] using h2
  have hpiece : ∀ n, μH[1] (f '' D n) ≤
      ∫⁻ x in D n, (ENNReal.ofReal ‖fderiv ℝ f x‖ + 2 * ε) ∂μH[1] := by
    intro n
    calc μH[1] (f '' D n) ≤ (C n : ℝ≥0∞) ^ (1 : ℝ) * μH[1] (D n) :=
          (hLip n).hausdorffMeasure_image_le zero_le_one
      _ = ∫⁻ _ in D n, (C n : ℝ≥0∞) ∂μH[1] := by
          rw [ENNReal.rpow_one, setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in D n, (ENNReal.ofReal ‖fderiv ℝ f x‖ + 2 * ε) ∂μH[1] := by
          refine setLIntegral_mono' (hDm n) fun y hy => ?_
          have hy' : y ∈ ball (g n) (r (g n) (hgU n)) := (hDsub n hy).2
          have h1 := hrosc _ _ y hy'
          have h2 : ‖fderiv ℝ f (g n)‖ + ε ≤ ‖fderiv ℝ f y‖ + 2 * ε := by
            have := norm_le_insert' (fderiv ℝ f (g n)) (fderiv ℝ f y)
            rw [norm_sub_rev] at this
            linarith
          have h3 : ((C n : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (‖fderiv ℝ f (g n)‖ + ε) := by
            rw [← ENNReal.ofReal_coe_nnreal]
            simp [C]
          rw [h3, show (2 : ℝ≥0∞) * ε = ENNReal.ofReal (2 * ε) by
            rw [ENNReal.ofReal_mul zero_le_two]; simp, ← ENNReal.ofReal_add (norm_nonneg _)
              (by positivity)]
          exact ENNReal.ofReal_le_ofReal h2
  calc μH[1] (f '' A) = μH[1] (⋃ n, f '' D n) := by rw [← image_iUnion, hDU]
    _ ≤ ∑' n, μH[1] (f '' D n) := measure_iUnion_le _
    _ ≤ ∑' n, ∫⁻ x in D n, (ENNReal.ofReal ‖fderiv ℝ f x‖ + 2 * ε) ∂μH[1] :=
        ENNReal.tsum_le_tsum hpiece
    _ = ∫⁻ x in A, (ENNReal.ofReal ‖fderiv ℝ f x‖ + 2 * ε) ∂μH[1] := by
        rw [← lintegral_iUnion hDm hDdisj, hDU]
    _ = ∫⁻ x in A, ENNReal.ofReal ‖fderiv ℝ f x‖ ∂μH[1] + 2 * ε * μH[1] A := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]

/-- **The length of the image under a `C¹` map.** For `f` of class `C¹` on an open set `U` and a
Borel set `A ⊆ U` of finite one-dimensional Hausdorff measure,
`μH[1] (f '' A) ≤ ∫_A ‖Df‖ dμH[1]`. -/
theorem hausdorffMeasure_image_le_lintegral {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ 1 f U) {A : Set E} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hfin : μH[1] A ≠ ⊤) :
    μH[1] (f '' A) ≤ ∫⁻ x in A, ENNReal.ofReal ‖fderiv ℝ f x‖ ∂μH[1] := by
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  set M : ℝ≥0 := (μH[1] A).toNNReal with hM
  have hMA : μH[1] A = M := (ENNReal.coe_toNNReal hfin).symm
  set ε : ℝ≥0 := δ / (2 * M + 1) with hεdef
  have hden : (0 : ℝ≥0) < 2 * M + 1 := by positivity
  have hε : 0 < ε := div_pos hδ hden
  have hkey : 2 * ε * M ≤ δ := by
    rw [hεdef, mul_comm 2, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hden]
    calc δ * (2 * M) ≤ δ * (2 * M + 1) := by gcongr; exact le_self_add
      _ = δ * (2 * M + 1) := rfl
  refine (hausdorffMeasure_image_le_lintegral_add hU hf hA hAU hε).trans ?_
  gcongr
  rw [hMA]
  exact_mod_cast hkey

/-- **The length measure of the image under a `C¹` map**: for a Borel set `A ⊆ U` of finite length
and a measurable `f` of class `C¹` on `U`, the restriction of `μH[1]` to `f '' A` is at most the
push-forward by `f` of `‖Df‖ · μH[1]|_A`. -/
theorem restrict_image_le_map_withDensity {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : ContDiffOn ℝ 1 f U) (hfm : Measurable f) {A : Set E} (hA : MeasurableSet A)
    (hAU : A ⊆ U) (hfin : μH[1] A ≠ ⊤) :
    μH[1].restrict (f '' A) ≤
      ((μH[1].restrict A).withDensity fun x => ENNReal.ofReal ‖fderiv ℝ f x‖).map f := by
  refine Measure.le_iff.2 fun S hS => ?_
  rw [Measure.restrict_apply hS, Measure.map_apply hfm hS, withDensity_apply _ (hfm hS),
    Measure.restrict_restrict (hfm hS)]
  have himg : S ∩ f '' A = f '' (f ⁻¹' S ∩ A) := by
    rw [inter_comm S, ← image_inter_preimage, inter_comm]
  rw [himg]
  exact hausdorffMeasure_image_le_lintegral hU hf ((hfm hS).inter hA)
    (inter_subset_right.trans hAU)
    (ne_top_of_le_ne_top hfin (measure_mono inter_subset_right))

end

end MLC.Foundations.Qc
