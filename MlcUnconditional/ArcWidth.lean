import MlcUnconditional.CoveringLemma
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import Mlc.Foundations.FFormWidth
import Mlc.Foundations.FQcAnnulus
import Mlc.Foundations.FQcJoinLower
import Mlc.Foundations.FQcRect
import Mlc.Research.QuasiInvariance
import Mlc.Foundations.FFormArea

/-!
# Widths of families of arcs, and arcs above a long interval

Stage 2 of `docs/plans/bounded_satellites.md`, and the main estimate of Lemma 5.2 of Dudko and Lyubich, *MLC at Feigenbaum points* (arXiv:2309.02107). Nothing of the external project is imported.

An *arc* is here a measurable connected set of `σ`-finite length (`IsArc`), and `width 𝒯` is the extremal width of the arcs of a family `𝒯` of sets. The abstract theory is in `Mlc/Research/ExtremalLength.lean` and `Mlc/Foundations/FFormWidth.lean`; for simple curves in `Mlc/Foundations/FQcCurve.lean` and `FQcCrossing.lean`.

* `width_le_of_metric`, `width_mono`, `width_union_le`, `width_le_of_overflow`.
* **`four_mul_width_le`**: if every arc of `𝒯` contains an arc of `𝒮₁` and an arc of `𝒮₂` that meet in a set of length `0`, then `4 W(𝒯) ≤ W(𝒮₁) + W(𝒮₂)`. The two families need not live in disjoint regions; this is what the Wave Lemma needs, where one arc passes above one interval and then above another.
* **`width_series_le`**, **`groetzsch_step`**: the series law without disjoint supports, and the constant `C_δ = (1 - δ) / δ` of Dudko and Lyubich.
* **`width_le_of_map`**: if a holomorphic map with at most `d` preimages takes the arcs of `𝒯` to arcs of `𝒮`, then `W(𝒯) ≤ d W(𝒮)`; so the width is a conformal invariant (`width_eq_of_conformal`).
* **`width_le_of_levels`**, **`width_le_of_crossing`**: arcs that cross all the leaves of a conformal rectangle of width `W`, whose chart takes every value at most `d` times, have width at most `d / W`. This is the shift argument.
* **`width_far_le`**: connected sets whose closure contains two points `x`, `y` with `|x - y| ≥ |y - a| ≥ 1`, `|y - a| ≤ M`, have width at most `4 (π + 2π log (4 M))`.
* **`width_wave_le`**: arcs from the left of the interval `[a, b]` of the line to the right of it, between points at distance at most `m`, have the width of those with both ends within one period, up to `O(log m)`. This is Lemma 5.2 in the universal cover of the annulus, where the covering of degree `m` is the identity.
  In the paper it is proved by the shift argument and by removing the outermost arcs; here only the subadditivity and one explicit metric are used. `width_wave_le_of_one_le`: if `[a, b]` is longer than one period, the whole width is `O(log m)`.
-/

open Set Filter Topology MeasureTheory Complex Metric
open scoped ENNReal Real NNReal

namespace MLC.Waves

open MLC.Research MLC.Foundations

noncomputable section

/-- A `σ`-compact connected set of `σ`-finite length. An open arc whose length is infinite near its ends is allowed, so the notion is invariant under conformal maps of plane domains. -/
structure IsArc (T : Set ℂ) : Prop where
  sigmaCompact : IsSigmaCompact T
  connected : IsPreconnected T
  sigmaFinite : SigmaFinite ((μH[1] : Measure ℂ).restrict T)

lemma measurableSet_of_isSigmaCompact {T : Set ℂ} (h : IsSigmaCompact T) : MeasurableSet T := by
  obtain ⟨K, hK, rfl⟩ := h
  exact .iUnion fun n => (hK n).isClosed.measurableSet

lemma IsArc.measurable {T : Set ℂ} (h : IsArc T) : MeasurableSet T := measurableSet_of_isSigmaCompact h.sigmaCompact

/-- A compact connected set of finite length is an arc. -/
lemma IsArc.of_isCompact {T : Set ℂ} (h1 : IsCompact T) (h2 : IsPreconnected T) (h3 : μH[1] T ≠ ⊤) : IsArc T :=
  ⟨h1.isSigmaCompact, h2, by
    have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict T) := isFiniteMeasure_restrict.2 h3
    infer_instance⟩

/-- **The length of an image**, for a `C¹` map on an open set and a measurable set of `σ`-finite length. -/
lemma lintegral_image_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F] {U : Set ℂ} (hU : IsOpen U) {f : ℂ → F} (hf : ContDiffOn ℝ 1 f U) (hfm : Measurable f)
    {A : Set ℂ} (hA : MeasurableSet A) (hAU : A ⊆ U) (hs : SigmaFinite ((μH[1] : Measure ℂ).restrict A)) {ρ : F → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ w in f '' A, ρ w ∂μH[1] ≤ ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ f z‖ * ρ (f z) ∂μH[1] := by
  set μ : Measure ℂ := (μH[1] : Measure ℂ).restrict A with hμ
  set B : ℕ → Set ℂ := fun n => A ∩ disjointed (spanningSets μ) n with hB
  have hdm : ∀ n, MeasurableSet (disjointed (spanningSets μ) n) := fun n => MeasurableSet.disjointed (measurableSet_spanningSets μ) n
  have hBm : ∀ n, MeasurableSet (B n) := fun n => hA.inter (hdm n)
  have hBd : Pairwise (Function.onFun Disjoint B) := fun i j hij => ((disjoint_disjointed (spanningSets μ)) hij).mono inter_subset_right inter_subset_right
  have hBu : ⋃ n, B n = A := by rw [hB, ← inter_iUnion, iUnion_disjointed, iUnion_spanningSets, inter_univ]
  have hBf : ∀ n, μH[1] (B n) ≠ ⊤ := fun n => by
    have h1 : μH[1] (B n) = μ (disjointed (spanningSets μ) n) := by
      rw [show μ (disjointed (spanningSets μ) n) = μH[1] (disjointed (spanningSets μ) n ∩ A) from Measure.restrict_apply (hdm n), inter_comm]
    rw [h1]
    exact ((measure_mono (disjointed_subset _ n)).trans_lt (measure_spanningSets_lt_top μ n)).ne
  have hd : Measurable fun z => ENNReal.ofReal ‖fderiv ℝ f z‖ := (measurable_fderiv ℝ f).norm.ennreal_ofReal
  calc ∫⁻ w in f '' A, ρ w ∂μH[1] = ∫⁻ w in ⋃ n, f '' B n, ρ w ∂μH[1] := by rw [← image_iUnion, hBu]
    _ ≤ ∑' n, ∫⁻ w in f '' B n, ρ w ∂μH[1] := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ∫⁻ z in B n, ENNReal.ofReal ‖fderiv ℝ f z‖ * ρ (f z) ∂μH[1] := by
        refine _root_.tsum_le_tsum fun n => ?_
        have h := Qc.restrict_image_le_map_withDensity hU hf hfm (hBm n) (inter_subset_left.trans hAU) (hBf n)
        refine (lintegral_mono' h le_rfl).trans (le_of_eq ?_)
        rw [lintegral_map hρ hfm]
        exact lintegral_withDensity_eq_lintegral_mul _ hd (hρ.comp hfm)
    _ = _ := by rw [← lintegral_iUnion hBm hBd, hBu]

/-- The length of the image of a set under a holomorphic map. -/
lemma lintegral_image_le_of_holomorphic {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {A : Set ℂ} (hA : MeasurableSet A) (hAU : A ⊆ U)
    (hs : SigmaFinite ((μH[1] : Measure ℂ).restrict A)) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) :
    ∫⁻ w in f '' A, ρ w ∂μH[1] ≤ ∫⁻ z in A, ENNReal.ofReal ‖deriv f z‖ * ρ (f z) ∂μH[1] := by
  classical
  set f' : ℂ → ℂ := U.piecewise f 0 with hf'
  have he : EqOn f' f U := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hd' : DifferentiableOn ℂ f' U := hf.congr he
  have hfm : Measurable f' := by
    refine measurable_of_restrict_of_restrict_compl hU.measurableSet ?_ ?_
    · exact (continuousOn_iff_continuous_domRestrict.1 hd'.continuousOn).measurable
    · have : Uᶜ.domRestrict f' = fun _ => 0 := funext fun z => piecewise_eq_of_notMem _ _ _ z.2
      rw [this]
      exact measurable_const
  have h := lintegral_image_le hU ((hd'.contDiffOn hU).restrict_scalars ℝ) hfm hA hAU hs hρ
  rw [(he.mono hAU).image_eq] at h
  refine h.trans (le_of_eq (setLIntegral_congr_fun hA fun z hz => ?_))
  have hz' := hAU hz
  simp only [he hz', fderiv_eq_mulCLM (hd'.differentiableAt (hU.mem_nhds hz')), norm_mulCLM]
  rw [(he.eventuallyEq_of_mem (hU.mem_nhds hz')).deriv_eq]

/-- The length measures of the arcs of a family of sets. -/
def lengths (𝒯 : Set (Set ℂ)) : Set (Measure ℂ) := (fun T => (μH[1] : Measure ℂ).restrict T) '' {T | T ∈ 𝒯 ∧ IsArc T}

/-- **The width of a family of arcs.** -/
def width (𝒯 : Set (Set ℂ)) : ℝ≥0∞ := extWidth volume (lengths 𝒯)

variable {𝒯 𝒮 𝒮₁ 𝒮₂ : Set (Set ℂ)}

/-- A metric for which every arc has length at least `1` bounds the width by its area. -/
lemma width_le_rhoArea {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) (h : ∀ T ∈ 𝒯, IsArc T → 1 ≤ ∫⁻ z in T, ρ z ∂μH[1]) : width 𝒯 ≤ rhoArea volume ρ := by
  rw [width, Form.extWidth_eq_iInf]
  exact Form.modulus_le hρ (le_minLength (by rintro _ ⟨T, ⟨h1, h2⟩, rfl⟩; exact h T h1 h2))

/-- The same with an arbitrary bound for the length: `W ≤ s² · area`, if the lengths are at least `1 / s`. -/
lemma width_le_of_metric {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) {s : ℝ≥0∞} (h : ∀ T ∈ 𝒯, IsArc T → 1 ≤ s * ∫⁻ z in T, ρ z ∂μH[1]) : width 𝒯 ≤ s ^ 2 * rhoArea volume ρ := by
  rw [← Form.rhoArea_const_mul volume s hρ]
  exact width_le_rhoArea (hρ.const_mul s) fun T h1 h2 => by rw [lintegral_const_mul _ hρ]; exact h T h1 h2

/-- An almost optimal metric. -/
lemma exists_metric (hw : width 𝒯 ≠ ⊤) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ ρ : ℂ → ℝ≥0∞, Measurable ρ ∧ (∀ T ∈ 𝒯, IsArc T → 1 ≤ ∫⁻ z in T, ρ z ∂μH[1]) ∧ rhoArea volume ρ ≤ width 𝒯 + ε := by
  have h : Form.modulus volume (lengths 𝒯) < width 𝒯 + ε := by
    rw [← Form.extWidth_eq_iInf]
    exact ENNReal.lt_add_right hw hε
  obtain ⟨ρ, h⟩ := iInf_lt_iff.1 h
  obtain ⟨h1, h⟩ := iInf_lt_iff.1 h
  obtain ⟨h2, h⟩ := iInf_lt_iff.1 h
  exact ⟨ρ, h1, fun T hT hT' => h2.trans (minLength_le_rhoLength ⟨T, ⟨hT, hT'⟩, rfl⟩), h.le⟩

/-- If every arc of `𝒯` contains an arc of `𝒮`, then `W(𝒯) ≤ W(𝒮)`. -/
lemma width_le_of_overflow (h : ∀ T ∈ 𝒯, IsArc T → ∃ S ∈ 𝒮, IsArc S ∧ S ⊆ T) : width 𝒯 ≤ width 𝒮 := by
  refine Form.extWidth_mono_of_dominates ?_
  rintro _ ⟨T, ⟨h1, h2⟩, rfl⟩
  obtain ⟨S, hS, hS', hST⟩ := h T h1 h2
  exact ⟨_, ⟨S, ⟨hS, hS'⟩, rfl⟩, Measure.restrict_mono hST le_rfl⟩

lemma width_mono (h : 𝒯 ⊆ 𝒮) : width 𝒯 ≤ width 𝒮 := width_le_of_overflow fun T hT hT' => ⟨T, h hT, hT', subset_rfl⟩

lemma width_union_le (𝒮₁ 𝒮₂ : Set (Set ℂ)) : width (𝒮₁ ∪ 𝒮₂) ≤ width 𝒮₁ + width 𝒮₂ := by
  have h : lengths (𝒮₁ ∪ 𝒮₂) = lengths 𝒮₁ ∪ lengths 𝒮₂ := by
    rw [lengths, lengths, lengths, ← image_union]
    congr 1
    ext T
    simp only [mem_union, mem_ofPred_eq]
    tauto
  rw [width, h]
  exact Form.extWidth_union_le _ _

/-- **Two arcs in one.** If every arc of `𝒯` contains an arc of `𝒮₁` and an arc of `𝒮₂` with an intersection of length `0`, then `4 W(𝒯) ≤ W(𝒮₁) + W(𝒮₂)`. No disjoint regions are needed: take the maximum of the two metrics. -/
theorem four_mul_width_le (h : ∀ T ∈ 𝒯, IsArc T → ∃ S₁ ∈ 𝒮₁, ∃ S₂ ∈ 𝒮₂, IsArc S₁ ∧ IsArc S₂ ∧ S₁ ⊆ T ∧ S₂ ⊆ T ∧ μH[1] (S₁ ∩ S₂) = 0) :
    4 * width 𝒯 ≤ width 𝒮₁ + width 𝒮₂ := by
  by_cases h1 : width 𝒮₁ = ⊤
  · simp [h1]
  by_cases h2 : width 𝒮₂ = ⊤
  · simp [h2]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := by simp [hε.ne']
  obtain ⟨ρ₁, hρ₁, hl₁, ha₁⟩ := exists_metric h1 hε2
  obtain ⟨ρ₂, hρ₂, hl₂, ha₂⟩ := exists_metric h2 hε2
  have hw : width 𝒯 ≤ (2⁻¹ : ℝ≥0∞) ^ 2 * rhoArea volume fun z => max (ρ₁ z) (ρ₂ z) := by
    refine width_le_of_metric (hρ₁.max hρ₂) fun T hT hT' => ?_
    obtain ⟨S₁, hS₁, S₂, hS₂, hA₁, hA₂, hs₁, hs₂, h0⟩ := h T hT hT'
    have hsum : (2 : ℝ≥0∞) ≤ ∫⁻ z in T, max (ρ₁ z) (ρ₂ z) ∂μH[1] := by
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ ≤ ∫⁻ z in S₁, ρ₁ z ∂μH[1] + ∫⁻ z in S₂, ρ₂ z ∂μH[1] := add_le_add (hl₁ S₁ hS₁ hA₁) (hl₂ S₂ hS₂ hA₂)
        _ ≤ ∫⁻ z in S₁, max (ρ₁ z) (ρ₂ z) ∂μH[1] + ∫⁻ z in S₂, max (ρ₁ z) (ρ₂ z) ∂μH[1] :=
            add_le_add (lintegral_mono fun z => le_max_left _ _) (lintegral_mono fun z => le_max_right _ _)
        _ = ∫⁻ z in S₁ ∪ S₂, max (ρ₁ z) (ρ₂ z) ∂μH[1] := by
            rw [Measure.restrict_union₀ (h0 : AEDisjoint _ _ _) hA₂.measurable.nullMeasurableSet, lintegral_add_measure]
        _ ≤ _ := lintegral_mono_set (union_subset hs₁ hs₂)
    calc (1 : ℝ≥0∞) = 2⁻¹ * 2 := (ENNReal.inv_mul_cancel (by simp) (by simp)).symm
      _ ≤ _ := by gcongr
  have harea : rhoArea volume (fun z => max (ρ₁ z) (ρ₂ z)) ≤ rhoArea volume ρ₁ + rhoArea volume ρ₂ := by
    rw [rhoArea, rhoArea, rhoArea, ← lintegral_add_left (hρ₁.pow_const 2)]
    refine lintegral_mono fun z => ?_
    rcases max_choice (ρ₁ z) (ρ₂ z) with h | h <;> simp only [h]
    exacts [le_self_add, le_add_self]
  have h4 : (4 : ℝ≥0∞) * (2⁻¹) ^ 2 = 1 := by
    rw [show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp), one_pow]
  calc 4 * width 𝒯 ≤ 4 * ((2⁻¹ : ℝ≥0∞) ^ 2 * rhoArea volume fun z => max (ρ₁ z) (ρ₂ z)) := by gcongr
    _ = rhoArea volume fun z => max (ρ₁ z) (ρ₂ z) := by rw [← mul_assoc, h4, one_mul]
    _ ≤ (width 𝒮₁ + ε / 2) + (width 𝒮₂ + ε / 2) := harea.trans (add_le_add ha₁ ha₂)
    _ = width 𝒮₁ + width 𝒮₂ + ε := by rw [add_add_add_comm, ENNReal.add_halves]

/-- **The series law, with weights.** If every arc of `𝒯` contains an arc of `𝒮₁` and an arc of `𝒮₂` with an intersection of length `0`, then `(s + t)² W(𝒯) ≤ s² W(𝒮₁) + t² W(𝒮₂)`. The best weights give `1 / W(𝒯) ≥ 1 / W(𝒮₁) + 1 / W(𝒮₂)`. The arcs of `𝒮₁` and of `𝒮₂` need not lie in disjoint regions. -/
theorem width_series_le (s t : ℝ≥0) (h : ∀ T ∈ 𝒯, IsArc T → ∃ S₁ ∈ 𝒮₁, ∃ S₂ ∈ 𝒮₂, IsArc S₁ ∧ IsArc S₂ ∧ S₁ ⊆ T ∧ S₂ ⊆ T ∧ μH[1] (S₁ ∩ S₂) = 0) :
    ((s : ℝ≥0∞) + t) ^ 2 * width 𝒯 ≤ s ^ 2 * width 𝒮₁ + t ^ 2 * width 𝒮₂ := by
  rcases eq_or_ne s 0 with rfl | hs
  · have h2 : width 𝒯 ≤ width 𝒮₂ := width_le_of_overflow fun T hT hT' => by
      obtain ⟨-, -, S₂, hS₂, -, hA₂, -, hs₂, -⟩ := h T hT hT'
      exact ⟨S₂, hS₂, hA₂, hs₂⟩
    simpa using mul_le_mul_right h2 ((t : ℝ≥0∞) ^ 2)
  rcases eq_or_ne t 0 with rfl | ht
  · have h2 : width 𝒯 ≤ width 𝒮₁ := width_le_of_overflow fun T hT hT' => by
      obtain ⟨S₁, hS₁, -, -, hA₁, -, hs₁, -, -⟩ := h T hT hT'
      exact ⟨S₁, hS₁, hA₁, hs₁⟩
    simpa using mul_le_mul_right h2 ((s : ℝ≥0∞) ^ 2)
  have hs' : (s : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hs)
  have ht' : (t : ℝ≥0∞) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast ht)
  by_cases h1 : width 𝒮₁ = ⊤
  · rw [h1, ENNReal.mul_top hs', top_add]; exact le_top
  by_cases h2 : width 𝒮₂ = ⊤
  · rw [h2, ENNReal.mul_top ht', add_top]; exact le_top
  have hst : (s : ℝ≥0∞) + t ≠ 0 := by simp [hs]
  have hstt : (s : ℝ≥0∞) + t ≠ ⊤ := by simp
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hsum : (s : ℝ≥0∞) ^ 2 + t ^ 2 ≠ 0 := fun h0 => hs' (by simpa using (add_eq_zero.1 h0).1)
  have hsumt : (s : ℝ≥0∞) ^ 2 + t ^ 2 ≠ ⊤ := by simp
  have hε2 : (ε : ℝ≥0∞) / (s ^ 2 + t ^ 2) ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hε.ne']
  obtain ⟨ρ₁, hρ₁, hl₁, ha₁⟩ := exists_metric h1 hε2
  obtain ⟨ρ₂, hρ₂, hl₂, ha₂⟩ := exists_metric h2 hε2
  set ρ : ℂ → ℝ≥0∞ := fun z => max (s * ρ₁ z) (t * ρ₂ z) with hρ
  have hρm : Measurable ρ := (hρ₁.const_mul _).max (hρ₂.const_mul _)
  have hw : width 𝒯 ≤ ((s : ℝ≥0∞) + t)⁻¹ ^ 2 * rhoArea volume ρ := by
    refine width_le_of_metric hρm fun T hT hT' => ?_
    obtain ⟨S₁, hS₁, S₂, hS₂, hA₁, hA₂, hs₁, hs₂, h0⟩ := h T hT hT'
    have hlen : (s : ℝ≥0∞) + t ≤ ∫⁻ z in T, ρ z ∂μH[1] := by
      calc (s : ℝ≥0∞) + t ≤ s * ∫⁻ z in S₁, ρ₁ z ∂μH[1] + t * ∫⁻ z in S₂, ρ₂ z ∂μH[1] := by
            refine add_le_add ?_ ?_
            · simpa using mul_le_mul_right (hl₁ S₁ hS₁ hA₁) (s : ℝ≥0∞)
            · simpa using mul_le_mul_right (hl₂ S₂ hS₂ hA₂) (t : ℝ≥0∞)
        _ = ∫⁻ z in S₁, s * ρ₁ z ∂μH[1] + ∫⁻ z in S₂, t * ρ₂ z ∂μH[1] := by rw [lintegral_const_mul _ hρ₁, lintegral_const_mul _ hρ₂]
        _ ≤ ∫⁻ z in S₁, ρ z ∂μH[1] + ∫⁻ z in S₂, ρ z ∂μH[1] := add_le_add (lintegral_mono fun z => le_max_left _ _) (lintegral_mono fun z => le_max_right _ _)
        _ = ∫⁻ z in S₁ ∪ S₂, ρ z ∂μH[1] := by rw [Measure.restrict_union₀ (h0 : AEDisjoint _ _ _) hA₂.measurable.nullMeasurableSet, lintegral_add_measure]
        _ ≤ _ := lintegral_mono_set (union_subset hs₁ hs₂)
    calc (1 : ℝ≥0∞) = ((s : ℝ≥0∞) + t)⁻¹ * (s + t) := (ENNReal.inv_mul_cancel hst hstt).symm
      _ ≤ _ := by gcongr
  have harea : rhoArea volume ρ ≤ s ^ 2 * rhoArea volume ρ₁ + t ^ 2 * rhoArea volume ρ₂ := by
    rw [← Form.rhoArea_const_mul volume _ hρ₁, ← Form.rhoArea_const_mul volume _ hρ₂, rhoArea, rhoArea, rhoArea, ← lintegral_add_left ((hρ₁.const_mul _).pow_const 2)]
    refine lintegral_mono fun z => ?_
    rcases max_choice (s * ρ₁ z) (t * ρ₂ z) with h | h <;> simp only [hρ, h]
    exacts [le_self_add, le_add_self]
  have hcancel : ((s : ℝ≥0∞) + t) ^ 2 * ((s : ℝ≥0∞) + t)⁻¹ ^ 2 = 1 := by rw [← mul_pow, ENNReal.mul_inv_cancel hst hstt, one_pow]
  calc ((s : ℝ≥0∞) + t) ^ 2 * width 𝒯 ≤ (s + t) ^ 2 * (((s : ℝ≥0∞) + t)⁻¹ ^ 2 * rhoArea volume ρ) := by gcongr
    _ = rhoArea volume ρ := by rw [← mul_assoc, hcancel, one_mul]
    _ ≤ s ^ 2 * (width 𝒮₁ + ε / (s ^ 2 + t ^ 2)) + t ^ 2 * (width 𝒮₂ + ε / (s ^ 2 + t ^ 2)) := harea.trans (by gcongr)
    _ = s ^ 2 * width 𝒮₁ + t ^ 2 * width 𝒮₂ + (s ^ 2 + t ^ 2) * (ε / (s ^ 2 + t ^ 2)) := by ring
    _ = _ := by rw [ENNReal.mul_div_cancel hsum hsumt]

/-- **The Grötzsch step.** A family of width at least `(1 - δ) K` whose arcs contain an arc of `𝒮₁` and an arc of a family `𝒮₂` of width at most `K`: then `W(𝒮₁) ≥ ((1 - δ) / δ) K`, here as `(1 - δ) K ≤ δ W(𝒮₁)`. This is the constant `C_δ` of Dudko and Lyubich, (6.3), with no loss and with no disjoint supports. -/
theorem groetzsch_step {K δ : ℝ≥0} (hδ0 : 0 < δ) (hδ : δ ≤ 1) (hK : ((1 - δ) * K : ℝ≥0) ≤ width 𝒯) (h2 : width 𝒮₂ ≤ K)
    (h : ∀ T ∈ 𝒯, IsArc T → ∃ S₁ ∈ 𝒮₁, ∃ S₂ ∈ 𝒮₂, IsArc S₁ ∧ IsArc S₂ ∧ S₁ ⊆ T ∧ S₂ ⊆ T ∧ μH[1] (S₁ ∩ S₂) = 0) :
    ((1 - δ) * K : ℝ≥0) ≤ δ * width 𝒮₁ := by
  by_cases hW : width 𝒮₁ = ⊤
  · rw [hW, ENNReal.mul_top (by exact_mod_cast hδ0.ne')]; exact le_top
  -- the weights `δ` and `1 - δ`
  have h1 := width_series_le δ (1 - δ) h
  have hone : (δ : ℝ≥0∞) + ((1 - δ : ℝ≥0) : ℝ≥0∞) = 1 := by rw [← ENNReal.coe_add, add_tsub_cancel_of_le hδ, ENNReal.coe_one]
  rw [hone, one_pow, one_mul] at h1
  lift width 𝒮₁ to ℝ≥0 using hW with w
  have h3 : ((1 - δ) * K : ℝ≥0) ≤ ((δ ^ 2 * w + (1 - δ) ^ 2 * K : ℝ≥0) : ℝ≥0∞) := by
    refine (hK.trans h1).trans ?_
    push_cast
    gcongr
  have h4 : (1 - δ) * K ≤ δ ^ 2 * w + (1 - δ) ^ 2 * K := by exact_mod_cast h3
  have h5 : (1 - δ) * K ≤ δ * w := by
    rw [← NNReal.coe_le_coe] at h4 ⊢
    push_cast [NNReal.coe_sub hδ] at h4 ⊢
    have h6 : (0 : ℝ) < δ := by exact_mod_cast hδ0
    have h7 : (δ : ℝ) * ((1 - δ) * K) ≤ δ * (δ * w) := by nlinarith
    exact le_of_mul_le_mul_left h7 h6
  exact_mod_cast h5

/-! ### Holomorphic maps -/

/-- The image of a `σ`-compact set of `σ`-finite length under a holomorphic map has `σ`-finite length. -/
lemma sigmaFinite_image {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {T : Set ℂ} (hT : IsSigmaCompact T) (hs : SigmaFinite ((μH[1] : Measure ℂ).restrict T)) (hTU : T ⊆ U) :
    SigmaFinite ((μH[1] : Measure ℂ).restrict (f '' T)) := by
  have hm := measurableSet_of_isSigmaCompact (hT.image_of_continuousOn (hf.continuousOn.mono hTU))
  have hTm := measurableSet_of_isSigmaCompact hT
  set μ : Measure ℂ := (μH[1] : Measure ℂ).restrict T with hμ
  set B : ℕ → Set ℂ := fun n => T ∩ (spanningSets μ n ∩ {z | ‖deriv f z‖ ≤ n}) with hB
  have hE : ∀ n : ℕ, MeasurableSet (spanningSets μ n ∩ {z | ‖deriv f z‖ ≤ n}) := fun n => (measurableSet_spanningSets μ n).inter (measurableSet_le (measurable_deriv f).norm measurable_const)
  have hBf : ∀ n, μH[1] (f '' B n) < ⊤ := fun n => by
    have hBs : SigmaFinite ((μH[1] : Measure ℂ).restrict (B n)) := by
      rw [show B n = (spanningSets μ n ∩ {z | ‖deriv f z‖ ≤ n}) ∩ T from inter_comm _ _, ← Measure.restrict_restrict (hE n)]
      infer_instance
    have hBm : MeasurableSet (B n) := hTm.inter (hE n)
    have h := lintegral_image_le_of_holomorphic hU hf hBm (inter_subset_left.trans hTU) hBs (ρ := fun _ => 1) measurable_const
    simp only [setLIntegral_const, one_mul, mul_one] at h
    have h1 : μH[1] (B n) < ⊤ := by
      have h2 : μH[1] (B n) = μ (spanningSets μ n ∩ {z | ‖deriv f z‖ ≤ n}) := by
        rw [show μ (spanningSets μ n ∩ {z | ‖deriv f z‖ ≤ n}) = μH[1] ((spanningSets μ n ∩ {z | ‖deriv f z‖ ≤ n}) ∩ T) from Measure.restrict_apply (hE n), inter_comm]
      rw [h2]
      exact (measure_mono inter_subset_left).trans_lt (measure_spanningSets_lt_top μ n)
    calc μH[1] (f '' B n) ≤ ∫⁻ z in B n, ENNReal.ofReal ‖deriv f z‖ ∂μH[1] := h
      _ ≤ ∫⁻ _ in B n, ENNReal.ofReal n ∂μH[1] := setLIntegral_mono' hBm fun z hz => ENNReal.ofReal_le_ofReal hz.2.2
      _ < ⊤ := by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h1
  refine ⟨⟨{ set := fun n => f '' B n ∪ (f '' T)ᶜ, set_mem := fun _ => trivial, finite := fun n => ?_, spanning := ?_ }⟩⟩
  · rw [Measure.restrict_apply' hm, union_inter_distrib_right, compl_inter_self, union_empty]
    exact (measure_mono inter_subset_left).trans_lt (hBf n)
  · refine eq_univ_of_forall fun w => ?_
    by_cases hw : w ∈ f '' T
    · obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨n, hn⟩ := mem_iUnion.1 ((iUnion_spanningSets μ).symm ▸ mem_univ z)
      obtain ⟨k, hk⟩ := exists_nat_ge ‖deriv f z‖
      refine mem_iUnion.2 ⟨max n k, .inl ⟨z, ⟨hz, monotone_spanningSets μ (le_max_left n k) hn, ?_⟩, rfl⟩⟩
      exact hk.trans (by exact_mod_cast le_max_right n k)
    · exact mem_iUnion.2 ⟨0, .inr hw⟩

/-- The image of an arc under a holomorphic map is an arc. -/
lemma IsArc.image {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {T : Set ℂ} (hT : IsArc T) (hTU : T ⊆ U) : IsArc (f '' T) :=
  ⟨hT.sigmaCompact.image_of_continuousOn (hf.continuousOn.mono hTU), hT.connected.image _ (hf.continuousOn.mono hTU), sigmaFinite_image hU hf hT.sigmaCompact hT.sigmaFinite hTU⟩

/-- **Transport by a holomorphic map.** If `f` takes every value at most `d` times on `U`, and the image of every arc of `𝒯` contains an arc of `𝒮`, then `W(𝒯) ≤ d W(𝒮)`. -/
theorem width_le_of_map {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {d : ℕ} (hd0 : d ≠ 0) (hd : ∀ w : ℂ, {z : ℂ | z ∈ U ∧ f z = w}.encard ≤ d)
    (h : ∀ T ∈ 𝒯, IsArc T → T ⊆ U ∧ ∃ S ∈ 𝒮, IsArc S ∧ S ⊆ f '' T) : width 𝒯 ≤ d * width 𝒮 := by
  by_cases hw : width 𝒮 = ⊤
  · rw [hw, ENNReal.mul_top (by exact_mod_cast hd0)]
    exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hd' : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd0
  obtain ⟨ρ, hρ, hl, ha⟩ := exists_metric hw (ε := ε / d) (by simp [hε.ne', ENNReal.div_eq_zero_iff])
  -- the metric `|f'| · ρ ∘ f` on `U`
  classical
  set f' : ℂ → ℂ := U.piecewise f 0 with hf'
  have he : ∀ z ∈ U, f' z = f z := fun z hz => piecewise_eq_of_mem _ _ _ hz
  have hfm : Measurable f' := by
    refine measurable_of_restrict_of_restrict_compl hU.measurableSet ?_ ?_
    · exact (continuousOn_iff_continuous_domRestrict.1 (hf.congr he).continuousOn).measurable
    · have : Uᶜ.domRestrict f' = fun _ => 0 := funext fun z => piecewise_eq_of_notMem _ _ _ z.2
      rw [this]
      exact measurable_const
  set σ : ℂ → ℝ≥0∞ := U.indicator fun z => ENNReal.ofReal ‖deriv f z‖ * ρ (f' z) with hσ
  have hσm : Measurable σ := ((measurable_deriv f).norm.ennreal_ofReal.mul (hρ.comp hfm)).indicator hU.measurableSet
  have h1 : width 𝒯 ≤ rhoArea volume σ := by
    refine width_le_rhoArea hσm fun T hT hA => ?_
    obtain ⟨hTU, S, hS, hSA, hST⟩ := h T hT hA
    calc (1 : ℝ≥0∞) ≤ ∫⁻ w in S, ρ w ∂μH[1] := hl S hS hSA
      _ ≤ ∫⁻ w in f '' T, ρ w ∂μH[1] := lintegral_mono_set hST
      _ ≤ ∫⁻ z in T, ENNReal.ofReal ‖deriv f z‖ * ρ (f z) ∂μH[1] := lintegral_image_le_of_holomorphic hU hf hA.measurable hTU hA.sigmaFinite hρ
      _ = ∫⁻ z in T, σ z ∂μH[1] := setLIntegral_congr_fun hA.measurable fun z hz => by simp only [hσ, indicator_of_mem (hTU hz), he z (hTU hz)]
  have h2 : rhoArea volume σ ≤ d * rhoArea volume ρ := by
    refine le_trans (le_of_eq ?_) (Covering.lintegral_deriv_sq_mul_le hU hf hd (hρ.pow_const 2))
    rw [rhoArea, ← lintegral_indicator hU.measurableSet]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ U
    · simp only [hσ, indicator_of_mem hz, he z hz, mul_pow]
    · simp [hσ, hz]
  calc width 𝒯 ≤ d * (width 𝒮 + ε / d) := h1.trans (h2.trans (by gcongr))
    _ = d * width 𝒮 + ε := by rw [mul_add, ENNReal.mul_div_cancel hd' (ENNReal.natCast_ne_top d)]

/-- **The width is a conformal invariant.** -/
theorem width_eq_of_conformal {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hi : InjOn f U) (hTU : ∀ T ∈ 𝒯, T ⊆ U) : width ((fun T => f '' T) '' 𝒯) = width 𝒯 := by
  have hcard : ∀ {V : Set ℂ} {g : ℂ → ℂ}, InjOn g V → ∀ w : ℂ, {z : ℂ | z ∈ V ∧ g z = w}.encard ≤ (1 : ℕ) := fun hg w => by
    rw [Nat.cast_one, encard_le_one_iff]
    exact fun a b ha hb => hg ha.1 hb.1 (ha.2.trans hb.2.symm)
  have hV : IsOpen (f '' U) := TauCeti.isOpen_image_of_differentiableOn_of_injOn hU hf hi
  have hg := hf.invFunOn hU hi
  have hinv : ∀ T, T ⊆ U → Function.invFunOn f U '' (f '' T) = T := fun T hT => by
    rw [← image_comp]
    refine (image_congr fun z hz => ?_).trans (image_id T)
    exact hi.leftInvOn_invFunOn (hT hz)
  have hgi : InjOn (Function.invFunOn f U) (f '' U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    rw [hi.leftInvOn_invFunOn hx, hi.leftInvOn_invFunOn hy] at h
    rw [h]
  refine le_antisymm ?_ ?_
  · have h := width_le_of_map (𝒯 := (fun T => f '' T) '' 𝒯) (𝒮 := 𝒯) hV hg one_ne_zero (hcard hgi) ?_
    · simpa using h
    rintro _ ⟨T, hT, rfl⟩ hA
    refine ⟨image_mono (hTU T hT), T, hT, ?_, (hinv T (hTU T hT)).ge⟩
    rw [← hinv T (hTU T hT)]
    exact hA.image hV hg (image_mono (hTU T hT))
  · have h := width_le_of_map (𝒯 := 𝒯) (𝒮 := (fun T => f '' T) '' 𝒯) hU hf one_ne_zero (hcard hi) fun T hT hA =>
      ⟨hTU T hT, f '' T, ⟨T, hT, rfl⟩, hA.image hU hf (hTU T hT), subset_rfl⟩
    simpa using h

/-! ### Arcs that cross a conformal rectangle -/

/-- **The crossing lemma, with an area.** Let `g` be holomorphic on the open set `U`, with values in the measurable set `R`, each at most `d` times. If every arc of `𝒯` meets every level `{im g = y}`, `y₀ < y < y₁`, then the width of `𝒯` is at most `d · area(R) / (y₁ - y₀)²`. -/
theorem width_le_of_levels {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {y₀ y₁ : ℝ} (hy : y₀ < y₁) {d : ℕ} {R : Set ℂ} (hR : MeasurableSet R)
    (hval : ∀ z ∈ U, g z ∈ R) (hd : ∀ w : ℂ, {z : ℂ | z ∈ U ∧ g z = w}.encard ≤ d)
    (hcross : ∀ T ∈ 𝒯, IsArc T → ∀ y ∈ Ioo y₀ y₁, ∃ z ∈ T ∩ U, (g z).im = y) :
    width 𝒯 ≤ (ENNReal.ofReal (y₁ - y₀))⁻¹ ^ 2 * (d * volume R) := by
  set J : ℂ → ℝ≥0∞ := U.indicator fun z => ENNReal.ofReal ‖deriv g z‖ with hJ
  have hJm : Measurable J := (measurable_deriv g).norm.ennreal_ofReal.indicator hU.measurableSet
  have hh : 0 < y₁ - y₀ := sub_pos.2 hy
  have hlen : ∀ T ∈ 𝒯, IsArc T → ENNReal.ofReal (y₁ - y₀) ≤ ∫⁻ z in T, J z ∂μH[1] := by
    intro T hT hA
    have hm : MeasurableSet (T ∩ U) := hA.measurable.inter hU.measurableSet
    have hs : SigmaFinite ((μH[1] : Measure ℂ).restrict (T ∩ U)) := by
      have := hA.sigmaFinite
      rw [inter_comm, ← Measure.restrict_restrict hU.measurableSet]
      infer_instance
    have h1 := lintegral_image_le_of_holomorphic hU hg hm inter_subset_right hs (ρ := fun _ => 1) measurable_const
    simp only [setLIntegral_const, one_mul, mul_one] at h1
    have h2 : Ioo y₀ y₁ ⊆ Complex.im '' (g '' (T ∩ U)) := fun y hy => by
      obtain ⟨z, hz, h⟩ := hcross T hT hA y hy
      exact ⟨g z, ⟨z, hz, rfl⟩, h⟩
    have hlip : LipschitzWith 1 Complex.im := LipschitzWith.of_dist_le_mul fun z w => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    calc ENNReal.ofReal (y₁ - y₀) = μH[1] (Ioo y₀ y₁) := by rw [hausdorffMeasure_real, Real.volume_Ioo]
      _ ≤ μH[1] (Complex.im '' (g '' (T ∩ U))) := measure_mono h2
      _ ≤ μH[1] (g '' (T ∩ U)) := by simpa using hlip.hausdorffMeasure_image_le (zero_le_one' ℝ) (g '' (T ∩ U))
      _ ≤ ∫⁻ z in T ∩ U, ENNReal.ofReal ‖deriv g z‖ ∂μH[1] := h1
      _ = ∫⁻ z in T, J z ∂μH[1] := by rw [hJ, lintegral_indicator hU.measurableSet, Measure.restrict_restrict hU.measurableSet, inter_comm]
  have harea : rhoArea volume J ≤ d * volume R := by
    have h := Form.areaMultiplicity_of_fibre_bound hU hg hd
    have hae : AEMeasurable g (volume.restrict U) := hg.continuousOn.aemeasurable hU.measurableSet
    calc rhoArea volume J = ∫⁻ z in U, ENNReal.ofReal ‖deriv g z‖ ^ 2 := by
          rw [rhoArea, ← lintegral_indicator hU.measurableSet]
          refine lintegral_congr fun z => ?_
          by_cases hz : z ∈ U <;> simp [hJ, hz]
      _ = ((volume.restrict U).withDensity fun z => ENNReal.ofReal ‖deriv g z‖ ^ 2) (g ⁻¹' R ∩ U) := by
          rw [withDensity_apply', Measure.restrict_restrict_of_subset inter_subset_right, inter_eq_self_of_subset_right fun z hz => hval z hz]
      _ ≤ (((volume.restrict U).withDensity fun z => ENNReal.ofReal ‖deriv g z‖ ^ 2).map g) R := by
          rw [Measure.map_apply_of_aemeasurable (hae.mono_ac (withDensity_absolutelyContinuous _ _)) hR]
          exact measure_mono inter_subset_left
      _ ≤ ((d : ℝ≥0∞) • volume) R := h R
      _ = _ := by rw [smul_apply, smul_eq_mul]
  have h := width_le_of_metric hJm (s := (ENNReal.ofReal (y₁ - y₀))⁻¹) (𝒯 := 𝒯) fun T hT hA => by
    have h0 := hlen T hT hA
    calc (1 : ℝ≥0∞) = (ENNReal.ofReal (y₁ - y₀))⁻¹ * ENNReal.ofReal (y₁ - y₀) := (ENNReal.inv_mul_cancel (by simpa using hy) ENNReal.ofReal_ne_top).symm
      _ ≤ _ := by gcongr
  exact h.trans (by gcongr)

/-- **The crossing lemma** (the shift argument). Let `g` be holomorphic on the open set `U`, with values in the rectangle `(x₀, x₁) × (y₀, y₁)`, each at most `d` times. If every arc of `𝒯` meets every leaf `{im g = y}`, `y₀ < y < y₁`, then the width of `𝒯` is at most `d (x₁ - x₀) / (y₁ - y₀)`,
that is, `d` divided by the width of the leaves of the rectangle. -/
theorem width_le_of_crossing {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U) {x₀ x₁ y₀ y₁ : ℝ} (hy : y₀ < y₁) {d : ℕ}
    (hval : ∀ z ∈ U, g z ∈ Ioo x₀ x₁ ×ℂ Ioo y₀ y₁) (hd : ∀ w : ℂ, {z : ℂ | z ∈ U ∧ g z = w}.encard ≤ d)
    (hcross : ∀ T ∈ 𝒯, IsArc T → ∀ y ∈ Ioo y₀ y₁, ∃ z ∈ T ∩ U, (g z).im = y) :
    width 𝒯 ≤ d * ENNReal.ofReal ((x₁ - x₀) / (y₁ - y₀)) := by
  have h := width_le_of_levels hU hg hy (Qc.isClosed_closedRect x₀ x₁ y₀ y₁).measurableSet (fun z hz => ⟨Ioo_subset_Icc_self (hval z hz).1, Ioo_subset_Icc_self (hval z hz).2⟩) hd hcross
  refine h.trans (le_of_eq ?_)
  have hne : ENNReal.ofReal (y₁ - y₀) ≠ 0 := by simpa using hy
  rw [Qc.volume_closedRect]
  set H := ENNReal.ofReal (y₁ - y₀) with hH
  calc H⁻¹ ^ 2 * (d * (ENNReal.ofReal (x₁ - x₀) * H)) = d * (ENNReal.ofReal (x₁ - x₀) * H⁻¹) * (H⁻¹ * H) := by ring
    _ = d * ENNReal.ofReal ((x₁ - x₀) / (y₁ - y₀)) := by rw [ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top, mul_one, ENNReal.ofReal_div_of_pos (sub_pos.2 hy), div_eq_mul_inv]

/-! ### Connected sets with two points far apart -/

/-- The metric `1 / |z|` on `1/2 < |z| ≤ R`, and `2` on the disc of radius `1/2`. -/
def farMetric (R : ℝ) (z : ℂ) : ℝ≥0∞ := annulusMetric (1 / 2) R z + (closedBall (0 : ℂ) (1 / 2)).indicator (fun _ => 2) z

lemma measurable_farMetric (R : ℝ) : Measurable (farMetric R) :=
  (measurable_annulusMetric _ _).add (measurable_const.indicator measurableSet_closedBall)

lemma rhoArea_farMetric_le {R : ℝ} (hR : 1 / 2 ≤ R) : rhoArea volume (farMetric R) ≤ ENNReal.ofReal (π + 2 * π * Real.log (2 * R)) := by
  have hsq : ∀ z, farMetric R z ^ 2 = annulusMetric (1 / 2) R z ^ 2 + (closedBall (0 : ℂ) (1 / 2)).indicator (fun _ => 4) z := by
    intro z
    by_cases hz : z ∈ closedBall (0 : ℂ) (1 / 2)
    · have h : ¬ (1 / 2 < ‖z‖) := not_lt.2 (by simpa using hz)
      simp only [farMetric, annulusMetric, h, false_and, ite_false, indicator_of_mem hz]
      norm_num
    · simp only [farMetric, indicator_of_notMem hz, add_zero]
  have hlog : 0 ≤ Real.log (2 * R) := Real.log_nonneg (by linarith)
  have h1 := rhoArea_annulusMetric (r := 1 / 2) (R := R) (by norm_num) hR
  rw [rhoArea] at h1 ⊢
  simp only [hsq]
  rw [lintegral_add_left ((measurable_annulusMetric _ _).pow_const 2), h1, lintegral_indicator measurableSet_closedBall, setLIntegral_const, Complex.volume_closedBall, show R / (1 / 2) = 2 * R by ring,
    ← ENNReal.ofReal_mul (by positivity), add_comm (π : ℝ), ENNReal.ofReal_add (by positivity) (by positivity)]
  gcongr
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  refine le_of_eq (congrArg _ ?_)
  rw [NNReal.coe_real_pi]
  ring

/-- A connected set that contains a point with `|y| = r` and a point with `|z| > 2 r` has length at least `log 2` in the metric `1 / |z|` of the ring `r < |z| ≤ 2 r`. -/
lemma log_two_le_of_leaves {T : Set ℂ} (hT : IsArc T) {r R : ℝ} (hr : 1 ≤ r) (hrR : 2 * r ≤ R) {y z : ℂ} (hy : y ∈ closure T) (hyr : ‖y‖ = r) (hz : z ∈ T) (hzr : 2 * r < ‖z‖) :
    ENNReal.ofReal (Real.log 2) ≤ ∫⁻ z in T, farMetric R z ∂μH[1] := by
  have hr0 : 0 < r := by linarith
  set A : Set ℂ := T ∩ {z | r < ‖z‖ ∧ ‖z‖ ≤ 2 * r} with hA
  have hR : MeasurableSet {z : ℂ | r < ‖z‖ ∧ ‖z‖ ≤ 2 * r} := (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hm : MeasurableSet A := hT.measurable.inter hR
  have hA0 : A ⊆ {0}ᶜ := fun w hw h => by have := hw.2.1; rw [mem_singleton_iff.1 h, norm_zero] at this; linarith
  have hs : SigmaFinite ((μH[1] : Measure ℂ).restrict A) := by
    have := hT.sigmaFinite
    rw [hA, inter_comm, ← Measure.restrict_restrict hR]
    infer_instance
  have h1 := lintegral_image_le isOpen_compl_singleton Qc.contDiffOn_logNorm (Real.measurable_log.comp measurable_norm) hm hA0 hs (ρ := fun _ => 1) measurable_const
  simp only [setLIntegral_const, one_mul, mul_one] at h1
  have h2 : Ioc (Real.log r) (Real.log (2 * r)) ⊆ (fun z : ℂ => Real.log ‖z‖) '' A := by
    intro t ht
    have hc : IsPreconnected ((fun z : ℂ => ‖z‖) '' T) := hT.connected.image _ continuous_norm.continuousOn
    have hrt : ‖y‖ < Real.exp t := by rw [hyr, ← Real.log_lt_iff_lt_exp hr0]; exact ht.1
    obtain ⟨y', hy', hyT⟩ := mem_closure_iff.1 hy _ (isOpen_lt continuous_norm continuous_const) hrt
    have he : Real.exp t ∈ Icc ‖y'‖ ‖z‖ := ⟨le_of_lt hy', by
      refine le_trans ?_ hzr.le
      rw [← Real.exp_log (show 0 < 2 * r by positivity)]
      exact Real.exp_le_exp.2 ht.2⟩
    obtain ⟨w, hw, hwt⟩ := hc.Icc_subset (mem_image_of_mem _ hyT) (mem_image_of_mem _ hz) he
    have hwt' : ‖w‖ = Real.exp t := hwt
    refine ⟨w, ⟨hw, ?_, ?_⟩, by simp only [hwt', Real.log_exp]⟩
    · rw [hwt', ← Real.log_lt_iff_lt_exp hr0]; exact ht.1
    · rw [hwt', ← Real.le_log_iff_exp_le (by positivity)]; exact ht.2
  calc ENNReal.ofReal (Real.log 2) = μH[1] (Ioc (Real.log r) (Real.log (2 * r))) := by
        rw [hausdorffMeasure_real, Real.volume_Ioc, Real.log_mul (by norm_num) hr0.ne', add_sub_cancel_right]
    _ ≤ μH[1] ((fun z : ℂ => Real.log ‖z‖) '' A) := measure_mono h2
    _ ≤ ∫⁻ z in A, ENNReal.ofReal ‖fderiv ℝ (fun z : ℂ => Real.log ‖z‖) z‖ ∂μH[1] := h1
    _ ≤ ∫⁻ z in A, farMetric R z ∂μH[1] := by
        refine setLIntegral_mono' hm fun w hw => ?_
        have hw1 := hw.2.1
        have hw2 := hw.2.2
        have h : 1 / 2 < ‖w‖ ∧ ‖w‖ ≤ R := ⟨by linarith, by linarith⟩
        refine le_trans (ENNReal.ofReal_le_ofReal (Qc.norm_fderiv_logNorm_le (by simpa using hA0 hw))) ?_
        simp only [farMetric, annulusMetric, h, and_self, ite_true]
        exact le_self_add
    _ ≤ _ := lintegral_mono_set inter_subset_left

/-- On the disc of radius `2 r` the metric is at least `1 / (2 r)`. -/
lemma le_farMetric {r R : ℝ} (hr : 1 ≤ r) (hrR : 2 * r ≤ R) {z : ℂ} (hz : ‖z‖ ≤ 2 * r) : ENNReal.ofReal (2 * r)⁻¹ ≤ farMetric R z := by
  by_cases h : 1 / 2 < ‖z‖
  · have h' : 1 / 2 < ‖z‖ ∧ ‖z‖ ≤ R := ⟨h, hz.trans hrR⟩
    simp only [farMetric, annulusMetric, h', and_self, ite_true]
    exact le_trans (ENNReal.ofReal_le_ofReal (inv_anti₀ (by linarith) hz)) le_self_add
  · have h' : z ∈ closedBall (0 : ℂ) (1 / 2) := by simpa using not_lt.1 h
    simp only [farMetric, indicator_of_mem h']
    refine le_trans ?_ le_add_self
    calc ENNReal.ofReal (2 * r)⁻¹ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by
          rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith)
      _ = 2 := by simp

/-- A connected set is at least as long as the distance of two points of its closure. -/
lemma dist_le_of_mem_closure {S : Set ℂ} (hS : IsPreconnected S) {x y : ℂ} (hx : x ∈ closure S) (hy : y ∈ closure S) : ENNReal.ofReal (dist x y) ≤ μH[1] S := by
  rw [← edist_dist]
  refine (Metric.edist_le_ediam_of_mem hx hy).trans ?_
  rw [Metric.ediam_closure]
  exact Metric.ediam_le fun x hx y hy => by rw [edist_dist]; exact Qc.dist_le_hausdorffMeasure_of_preconnected hS hx hy

/-- **Two points far apart.** The connected sets whose closure contains `x`, `y` with `|x - y| ≥ |y - a|` and `1 ≤ |y - a| ≤ M` have width `O(log M)`. -/
theorem width_far_le (a : ℂ) {M : ℝ} (hM : 1 ≤ M) (h : ∀ T ∈ 𝒯, IsArc T → ∃ x ∈ closure T, ∃ y ∈ closure T, ‖y - a‖ ≤ ‖x - y‖ ∧ 1 ≤ ‖y - a‖ ∧ ‖y - a‖ ≤ M) :
    width 𝒯 ≤ ENNReal.ofReal (4 * (π + 2 * π * Real.log (4 * M))) := by
  have hm : Measurable fun z => farMetric (2 * M) (z - a) := (measurable_farMetric _).comp (measurable_id.sub_const a)
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hhalf : (1 : ℝ≥0∞) = 2 * ENNReal.ofReal (1 / 2) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hw := width_le_of_metric hm (s := 2) (𝒯 := 𝒯) fun T hT hA => by
    obtain ⟨x, hx, y, hy, h1, h2, h3⟩ := h T hT hA
    rw [hhalf]
    refine mul_le_mul_right ?_ _
    -- the arc moved to the centre `0`
    set e : ℂ ≃ᵢ ℂ := IsometryEquiv.subRight a
    set S : Set ℂ := e '' T with hS
    have hmp := e.measurePreserving_hausdorffMeasure 1
    have hSm : MeasurableSet S := e.toHomeomorph.measurableEmbedding.measurableSet_image.2 hA.measurable
    have hSA : IsArc S := ⟨hA.sigmaCompact.image e.continuous, hA.connected.image _ e.continuous.continuousOn, by
      have := hA.sigmaFinite
      have hr : (μH[1] : Measure ℂ).restrict S = ((μH[1] : Measure ℂ).restrict T).map e := by
        rw [← hmp.map_eq, Measure.restrict_map e.continuous.measurable hSm, hS, preimage_image_eq _ e.injective, hmp.map_eq]
      rw [hr]
      exact e.toHomeomorph.toMeasurableEquiv.sigmaFinite_map⟩
    have hint : ∫⁻ z in T, farMetric (2 * M) (z - a) ∂μH[1] = ∫⁻ z in S, farMetric (2 * M) z ∂μH[1] := by
      rw [hS]
      exact (hmp.setLIntegral_comp_emb e.toHomeomorph.measurableEmbedding _ T).symm ▸ rfl
    rw [hint]
    have hcl : closure S = e '' closure T := (e.toHomeomorph.image_closure T).symm
    have hyS : y - a ∈ closure S := hcl ▸ ⟨y, hy, rfl⟩
    have hxS : x - a ∈ closure S := hcl ▸ ⟨x, hx, rfl⟩
    by_cases hout : ∃ z ∈ S, 2 * ‖y - a‖ < ‖z‖
    · obtain ⟨z, hz, hz2⟩ := hout
      exact (ENNReal.ofReal_le_ofReal hlog2).trans (log_two_le_of_leaves hSA h2 (by linarith) hyS rfl hz hz2)
    · push Not at hout
      have h0 : 0 < ‖y - a‖ := by linarith
      calc ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal ((2 * ‖y - a‖)⁻¹ * dist (x - a) (y - a)) := ENNReal.ofReal_le_ofReal (by
            rw [dist_eq_norm, sub_sub_sub_cancel_right]
            calc (1 : ℝ) / 2 = (2 * ‖y - a‖)⁻¹ * ‖y - a‖ := by field_simp
              _ ≤ _ := by gcongr)
        _ = ENNReal.ofReal (2 * ‖y - a‖)⁻¹ * ENNReal.ofReal (dist (x - a) (y - a)) := ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (2 * ‖y - a‖)⁻¹ * μH[1] S := by gcongr; exact dist_le_of_mem_closure hSA.connected hxS hyS
        _ = ∫⁻ _ in S, ENNReal.ofReal (2 * ‖y - a‖)⁻¹ ∂μH[1] := (setLIntegral_const _ _).symm
        _ ≤ _ := setLIntegral_mono' hSA.measurable fun z hz => le_farMetric h2 (by linarith) (hout z hz)
  refine hw.trans ?_
  have harea : rhoArea volume (fun z => farMetric (2 * M) (z - a)) = rhoArea volume (farMetric (2 * M)) := lintegral_sub_right_eq_self (fun z => farMetric (2 * M) z ^ 2) a
  rw [harea]
  refine (mul_le_mul_right (rhoArea_farMetric_le (by linarith)) _).trans (le_of_eq ?_)
  rw [show (2 : ℝ≥0∞) ^ 2 = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num), show 2 * (2 * M) = 4 * M by ring]

/-! ### Arcs above an interval of the line -/

/-- The sets in `G` that end at a point of the line at the left of `[a, b]` and at a point at the right of it, at distance at most `m`. In the universal cover of an annulus, where the deck transformations are the translations by the multiples of `m`, these are the lifts of the arcs above the interval. -/
def waves (G : Set ℂ) (a b m : ℝ) : Set (Set ℂ) := {T | T ⊆ G ∧ ∃ x y : ℝ, (x : ℂ) ∈ closure T ∧ (y : ℂ) ∈ closure T ∧ x ≤ a ∧ b ≤ y ∧ y - x ≤ m}

/-- The waves with both ends within one period from the interval. -/
def nearWaves (G : Set ℂ) (a b : ℝ) : Set (Set ℂ) := {T | T ⊆ G ∧ ∃ x y : ℝ, (x : ℂ) ∈ closure T ∧ (y : ℂ) ∈ closure T ∧ x ∈ Icc (b - 1) a ∧ y ∈ Icc b (a + 1)}

/-- The error term of the waves. -/
def waveError (m : ℝ) : ℝ := 4 * (π + 2 * π * Real.log (4 * m))

/-- **An interval longer than one period**: the waves above it have width `O(log m)`. -/
theorem width_wave_le_of_one_le (G : Set ℂ) {a b m : ℝ} (hab : 1 ≤ b - a) (hm : 1 ≤ m) : width (waves G a b m) ≤ ENNReal.ofReal (waveError m) := by
  refine width_far_le (a : ℂ) hm ?_
  rintro T ⟨-, x, y, hx, hy, hxa, hby, hxy⟩ -
  refine ⟨x, hx, y, hy, ?_⟩
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ y - a), abs_of_nonpos (by linarith : x - y ≤ 0)]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **The waves of a covering of degree `m`** (Lemma 5.2 of Dudko and Lyubich, in the universal cover): up to `O(log m)` their width is that of the waves with both ends within one period. -/
theorem width_wave_le (G : Set ℂ) {a b m : ℝ} (hm : 0 ≤ m) : width (waves G a b m) ≤ width (nearWaves G a b) + 2 * ENNReal.ofReal (waveError (m + 1)) := by
  set L : Set (Set ℂ) := {T | ∃ x y : ℝ, (x : ℂ) ∈ closure T ∧ (y : ℂ) ∈ closure T ∧ x ≤ b - 1 ∧ b ≤ y ∧ y ≤ b + m}
  set R : Set (Set ℂ) := {T | ∃ x y : ℝ, (x : ℂ) ∈ closure T ∧ (y : ℂ) ∈ closure T ∧ x ≤ a ∧ a - m ≤ x ∧ a + 1 ≤ y}
  have hsub : waves G a b m ⊆ nearWaves G a b ∪ (L ∪ R) := by
    rintro T ⟨hTG, x, y, hx, hy, hxa, hby, hxy⟩
    by_cases h1 : x ≤ b - 1
    · exact .inr (.inl ⟨x, y, hx, hy, h1, hby, by linarith⟩)
    by_cases h2 : a + 1 ≤ y
    · exact .inr (.inr ⟨x, y, hx, hy, hxa, by linarith, h2⟩)
    push Not at h1 h2
    exact .inl ⟨hTG, x, y, hx, hy, ⟨h1.le, hxa⟩, ⟨hby, h2.le⟩⟩
  have hL : width L ≤ ENNReal.ofReal (waveError (m + 1)) := by
    refine width_far_le ((b - 1 : ℝ) : ℂ) (by linarith) ?_
    rintro T ⟨x, y, hx, hy, h1, h2, h3⟩ -
    refine ⟨x, hx, y, hy, ?_⟩
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ y - (b - 1)), abs_of_nonpos (by linarith : x - y ≤ 0)]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hR : width R ≤ ENNReal.ofReal (waveError (m + 1)) := by
    refine width_far_le ((a + 1 : ℝ) : ℂ) (by linarith) ?_
    rintro T ⟨x, y, hx, hy, h1, h2, h3⟩ -
    refine ⟨y, hy, x, hx, ?_⟩
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (by linarith : x - (a + 1) ≤ 0), abs_of_nonneg (by linarith : 0 ≤ y - x)]
    exact ⟨by linarith, by linarith, by linarith⟩
  calc width (waves G a b m) ≤ width (nearWaves G a b ∪ (L ∪ R)) := width_mono hsub
    _ ≤ width (nearWaves G a b) + (width L + width R) := (width_union_le _ _).trans (add_le_add le_rfl (width_union_le _ _))
    _ ≤ _ := by rw [two_mul]; gcongr

end

end MLC.Waves
