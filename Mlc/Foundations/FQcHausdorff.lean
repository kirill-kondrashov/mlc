import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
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
for Hausdorff measures of Mathlib, and lets `ε → 0`. This upper bound allows multiple traversals.
For real-parametrized curves, `lintegral_norm_deriv_le_hausdorffMeasure_image` proves the reverse
bound on Borel sets of injectivity by projecting locally onto the tangent direction.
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

/-- Near a regular parameter, a norm-one real functional captures any prescribed fraction
of the speed. Its composition with the curve is monotone on a sufficiently small ball. -/
private lemma exists_open_projected_length_bound {γ : ℝ → F} (hγ : ContDiff ℝ 1 γ)
    {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (x : ℝ) :
    ∃ B : Set ℝ, IsOpen B ∧ (deriv γ x ≠ 0 → x ∈ B) ∧
      ∀ D ⊆ B, MeasurableSet D →
        (∫⁻ t in D, ENNReal.ofReal (q * ‖deriv γ t‖)) ≤ μH[1] (γ '' D) := by
  by_cases hx : deriv γ x = 0
  · exact ⟨∅, isOpen_empty, fun h => (h hx).elim, fun D hD _ => by simp [subset_empty_iff.mp hD]⟩
  obtain ⟨p, hp, hpx⟩ := exists_dual_vector ℝ (deriv γ x) (norm_ne_zero_iff.mpr hx)
  have hc := hγ.continuous_deriv le_rfl
  have hopen : IsOpen {t | q * ‖deriv γ t‖ < p (deriv γ t)} :=
    isOpen_lt (continuous_const.mul hc.norm) (p.continuous.comp hc)
  have hx' : q * ‖deriv γ x‖ < p (deriv γ x) := by
    rw [hpx]
    exact mul_lt_of_lt_one_left (norm_pos_iff.mpr hx) hq'
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx'
  have hd (t : ℝ) : HasDerivAt (p ∘ γ) (p (deriv γ t)) t :=
    p.hasFDerivAt.comp_hasDerivAt t ((hγ.differentiable one_ne_zero) t).hasDerivAt
  have hm : MonotoneOn (p ∘ γ) (ball x r) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_ball x r)
      (p.continuous.comp hγ.continuous).continuousOn (fun t _ => (hd t).hasDerivWithinAt)
      (fun t ht => (mul_nonneg hq (norm_nonneg _)).trans (show q * ‖deriv γ t‖ < p (deriv γ t) from hball (interior_subset ht)).le)
  refine ⟨ball x r, isOpen_ball, fun _ => mem_ball_self hr, fun D hD hDm => ?_⟩
  have hLip : LipschitzWith 1 p := by
    have hp' : ‖p‖₊ = 1 := NNReal.eq hp
    simpa only [hp'] using p.lipschitz
  calc (∫⁻ t in D, ENNReal.ofReal (q * ‖deriv γ t‖))
      ≤ ∫⁻ t in D, ENNReal.ofReal (p (deriv γ t)) :=
        setLIntegral_mono' hDm fun t ht => ENNReal.ofReal_le_ofReal (hball (hD ht)).le
    _ = volume ((p ∘ γ) '' D) := lintegral_deriv_eq_volume_image_of_monotoneOn hDm
      (fun t _ => (hd t).hasDerivWithinAt) (hm.mono hD)
    _ ≤ μH[1] (γ '' D) := by
      rw [← hausdorffMeasure_real, image_comp]
      simpa using hLip.hausdorffMeasure_image_le (d := 1) zero_le_one (γ '' D)

/-- On a Borel set of injectivity, the speed integral of a real-parametrized `C¹` curve
is bounded by the one-dimensional Hausdorff measure of its image. -/
theorem lintegral_norm_deriv_le_hausdorffMeasure_image {γ : ℝ → F} (hγ : ContDiff ℝ 1 γ)
    {A : Set ℝ} (hA : MeasurableSet A) (hinj : InjOn γ A) :
    (∫⁻ t in A, ENNReal.ofReal ‖deriv γ t‖) ≤ μH[1] (γ '' A) := by
  classical
  refine ENNReal.le_of_forall_lt_one_mul_le fun q hq => ?_
  have hqfin : q ≠ ⊤ := (hq.trans ENNReal.one_lt_top).ne
  have hqr : q.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hqfin ENNReal.one_ne_top).mpr hq
  choose B hB hmem hlocal using exists_open_projected_length_bound hγ q.toReal_nonneg hqr
  obtain ⟨k, hk⟩ := eq_open_union_nat B hB
  let U := ⋃ n, B (k n)
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun n => (hB (k n)).measurableSet
  let P := fun n => A ∩ B (k n)
  let D := disjointed P
  have hDm : ∀ n, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n => hA.inter (hB (k n)).measurableSet
  have hsub (n : ℕ) : D n ⊆ P n := disjointed_subset P n
  have hd : Pairwise (Function.onFun Disjoint D) := disjoint_disjointed P
  have hU : ⋃ n, D n = A ∩ U := by simp only [D, iUnion_disjointed, P, U, inter_iUnion]
  have him (n : ℕ) : MeasurableSet (γ '' D n) :=
    (hDm n).image_of_continuousOn_injOn hγ.continuous.continuousOn
      (hinj.mono ((hsub n).trans inter_subset_left))
  have hdisj : Pairwise (fun i j => Disjoint (γ '' D i) (γ '' D j)) := by
    intro i j hij
    refine disjoint_image_image fun a ha b hb hab => ?_
    have he := hinj (hsub i ha).1 (hsub j hb).1 hab
    exact Set.disjoint_left.mp (hd hij) ha (he ▸ hb)
  let f := fun t => ENNReal.ofReal (q.toReal * ‖deriv γ t‖)
  have hzero : ∫⁻ t in A \ U, f t = 0 := by
    refine setLIntegral_eq_zero (hA.diff hUm) fun t ht => ?_
    have hz : deriv γ t = 0 := by
      by_contra hn
      apply ht.2
      change t ∈ ⋃ n, B (k n)
      rw [hk]
      exact mem_iUnion.mpr ⟨t, hmem t hn⟩
    simp [f, hz]
  calc q * (∫⁻ t in A, ENNReal.ofReal ‖deriv γ t‖) = ∫⁻ t in A, f t := by
        simp only [f, ENNReal.ofReal_mul q.toReal_nonneg, ENNReal.ofReal_toReal hqfin,
          lintegral_const_mul' _ _ hqfin]
    _ = ∫⁻ t in ⋃ n, D n, f t := by
        rw [hU, ← lintegral_inter_add_diff f A hUm, hzero, add_zero]
    _ = ∑' n, ∫⁻ t in D n, f t := lintegral_iUnion hDm hd _
    _ ≤ ∑' n, μH[1] (γ '' D n) :=
        ENNReal.tsum_le_tsum fun n => hlocal (k n) _ ((hsub n).trans inter_subset_right) (hDm n)
    _ = μH[1] (γ '' (⋃ n, D n)) := by rw [image_iUnion, measure_iUnion hdisj him]
    _ ≤ μH[1] (γ '' A) := measure_mono (image_mono (hU ▸ inter_subset_left))

end

end MLC.Foundations.Qc
