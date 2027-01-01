import MlcUnconditional.PushWidth
import MlcUnconditional.BalancedPoints
import MlcUnconditional.ManyPieces

/-!
# The widths of different classes add

For stage 7 of `docs/plans/bounded_satellites.md`; Section 4 of `docs/independent` (Corollary "Superadditivity", Lemma "Classes that cross themselves"). No code of Kurik, no result of Jaswal.

* `coreOpen`: an open set in the half plane that contains the half circles of the core of a pair, and on which the covering is injective.
* **`MarkedCover.sum_classArcs_le`**: for finitely many classes, no two of them the same, the sum of the widths is at most the width of all their arcs together, plus an absolute constant for every class. With `width_union_le` this says that widths of classes are additive up to bounded errors; the canonical rectangles of Thurston and Kahn are used for the same purpose.
* **`sum_sq_mul_width_le`**, the conservation law: if the arcs of families in disjoint regions contain `n i` disjoint arcs of the families `𝒮 k`, then `∑ (n i)² W(𝒯 i) ≤ ∑ W(𝒮 k)`.
-/

open Set Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

open MLC.Foundations MLC.Research

noncomputable section

variable {P : ℂ → ℂ} {𝓛 : Set Seg} {L L' : Seg}

/-- An open half ring that contains the half circles of the core. -/
def coreOpen (L L' : Seg) : Set ℂ := {z | 0 < z.im ∧ 4 * (L'.a - L.b) < dist z ((L.b + L'.a) / 2 : ℝ) ∧ 8 * dist z ((L.b + L'.a) / 2 : ℝ) < min (L.b - L.a) (L'.b - L'.a)}

lemma isOpen_coreOpen : IsOpen (coreOpen L L') := by
  have h1 : Continuous fun z : ℂ => dist z ((L.b + L'.a) / 2 : ℝ) := by fun_prop
  exact (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).inter ((isOpen_lt (continuous_const (y := 4 * (L'.a - L.b))) h1).inter (isOpen_lt (show Continuous fun z : ℂ => 8 * dist z ((L.b + L'.a) / 2 : ℝ) by fun_prop) (continuous_const (y := min (L.b - L.a) (L'.b - L'.a)))))

lemma coreOpen_subset (h : L.Left L') : coreOpen L L' ⊆ region 1 L L' := fun z ⟨h1, h2, h3⟩ =>
  halfCircle_subset_region le_rfl h (by simpa using h2.le) (by simpa using h3.le) ⟨h1, rfl⟩

lemma halfCircle_subset_coreOpen (h : L.Left L') {r : ℝ} (hr : r ∈ radii 1 L L') : halfCircle ((L.b + L'.a) / 2) r ⊆ coreOpen L L' := by
  rintro z ⟨h1, h2⟩
  have hg : 0 < L'.a - L.b := sub_pos.2 h
  have h3 : dist z ((L.b + L'.a) / 2 : ℝ) = r := h1
  have h4 : 4 * 1 * (L'.a - L.b) < r := hr.1
  have h5 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 16 * 1)).1 hr.2
  exact ⟨h2, by rw [h3]; linarith, by rw [h3]; linarith⟩

/-- **Superadditivity.** -/
theorem MarkedCover.sum_classArcs_le (hP : MarkedCover P 𝓛) (hd : ∀ z ∈ upper, deriv P z ≠ 0) {ι : Type*} (s : Finset ι) (l l' : ι → Seg) (hl : ∀ i ∈ s, l i ∈ 𝓛 ∧ l' i ∈ 𝓛 ∧ (l i).Left (l' i)) (hne : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ¬ SameClass P (l i) (l' i) (l j) (l' j)) :
    ∑ i ∈ s, width (classArcs P (l i) (l' i)) ≤ width (⋃ i ∈ s, classArcs P (l i) (l' i)) + s.card * ENNReal.ofReal classError := by
  set 𝒮 : ι → Set (Set ℂ) := fun i => (fun T => P '' T) '' (halfCircle (((l i).b + (l' i).a) / 2) '' radii 1 (l i) (l' i)) with h𝒮
  have h1 : ∀ i ∈ s, width (classArcs P (l i) (l' i)) ≤ width (𝒮 i) + ENNReal.ofReal classError := fun i hi =>
    (hP.width_classArcs hd (hl i hi).1 (hl i hi).2.1 (hl i hi).2.2).1.trans (hP.width_pairArcs_le_image (hl i hi).1 (hl i hi).2.1 (hl i hi).2.2)
  have h2 : ∑ i ∈ s, width (𝒮 i) ≤ width (⋃ i ∈ s, 𝒮 i) := by
    refine sum_width_le s (U := fun i => P '' coreOpen (l i) (l' i)) (fun i hi => ?_) (fun i hi j hj hij => ?_) (fun i hi => ?_) fun i hi => subset_biUnion_of_mem (u := 𝒮) hi
    · have hsub := coreOpen_subset (hl i hi).2.2
      have hinj := (hP.injOn_region le_rfl (hl i hi).1 (hl i hi).2.1 (hl i hi).2.2).mono hsub
      exact (TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_coreOpen (hP.holo.mono (hsub.trans region_subset_upper)) hinj).measurableSet
    · exact (hP.disjoint_image_region le_rfl (hl i hi).1 (hl i hi).2.1 (hl j hj).1 (hl j hj).2.1 (hl i hi).2.2 (hne i hi j hj hij)).mono (image_mono (coreOpen_subset (hl i hi).2.2)) (image_mono (coreOpen_subset (hl j hj).2.2))
    · rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      exact image_mono (halfCircle_subset_coreOpen (hl i hi).2.2 hr)
  have h3 : width (⋃ i ∈ s, 𝒮 i) ≤ width (⋃ i ∈ s, classArcs P (l i) (l' i)) := by
    refine width_mono (iUnion₂_mono fun i hi => ?_)
    rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    have hsub := halfCircle_subset le_rfl (hl i hi).2.2 hr
    have hr0 : 0 < r := lt_trans (mul_pos (by norm_num) (sub_pos.2 (hl i hi).2.2)) hr.1
    exact halfCircle_mem_classArcs hP (hl i hi).1 (hl i hi).2.1 (hl i hi).2.2 hr
  calc ∑ i ∈ s, width (classArcs P (l i) (l' i)) ≤ ∑ i ∈ s, (width (𝒮 i) + ENNReal.ofReal classError) := Finset.sum_le_sum h1
    _ = ∑ i ∈ s, width (𝒮 i) + s.card * ENNReal.ofReal classError := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact h2.trans h3

/-- **The conservation law.** The families `𝒯 i` live in disjoint sets `U i`, and every arc of `𝒯 i` contains `n i` disjoint arcs of the families `𝒮 k`. Then `∑ (n i)² W(𝒯 i) ≤ ∑ W(𝒮 k)`. An arc that uses `n` pieces costs `n²`: so if the families `𝒮 k` are only as wide as the `𝒯 i` together, almost all arcs use one piece. -/
theorem sum_sq_mul_width_le {ι κ : Type*} [Fintype κ] (s : Finset ι) {U : ι → Set ℂ} (hU : ∀ i ∈ s, MeasurableSet (U i)) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j)) {𝒯 : ι → Set (Set ℂ)} (h𝒯 : ∀ i ∈ s, ∀ T ∈ 𝒯 i, T ⊆ U i) {𝒮 : κ → Set (Set ℂ)} (n : ι → ℕ)
    (h : ∀ i ∈ s, ∀ T ∈ 𝒯 i, IsArc T → ∃ S : Fin (n i) → Set ℂ, (∀ a, (∃ k, S a ∈ 𝒮 k) ∧ IsArc (S a) ∧ S a ⊆ T) ∧ Pairwise (Function.onFun Disjoint S)) : ∑ i ∈ s, (n i : ℝ≥0∞) ^ 2 * width (𝒯 i) ≤ ∑ k, width (𝒮 k) := by
  classical
  rcases isEmpty_or_nonempty κ with h0 | h0
  · refine le_of_eq_of_le (Finset.sum_eq_zero fun i hi => ?_) zero_le
    rcases Nat.eq_zero_or_pos (n i) with e | e
    · simp [e]
    · have : width (𝒯 i) ≤ 0 := by
        refine (width_le_rhoArea measurable_const fun T hT hTa => ?_).trans (le_of_eq (by simp [rhoArea] : rhoArea volume (fun _ : ℂ => (0 : ℝ≥0∞)) = 0))
        obtain ⟨S, hS, -⟩ := h i hi T hT hTa
        exact (h0.false (hS ⟨0, e⟩).1.choose).elim
      rw [nonpos_iff_eq_zero.1 this, mul_zero]
  by_cases htop : ∃ k, width (𝒮 k) = ⊤
  · obtain ⟨k, hk⟩ := htop
    exact le_top.trans (le_of_eq (top_unique (hk ▸ Finset.single_le_sum (f := fun k => width (𝒮 k)) (fun _ _ => zero_le) (Finset.mem_univ k))).symm)
  push Not at htop
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  set N : ℝ≥0∞ := (Fintype.card κ : ℝ≥0∞) with hN
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast Fintype.card_ne_zero
  have hNt : N ≠ ⊤ := ENNReal.natCast_ne_top _
  have hε2 : (ε : ℝ≥0∞) / N ≠ 0 := by simp [hε.ne', hNt]
  choose ρ hρ hl ha using fun k => exists_metric (htop k) hε2
  set R : ℂ → ℝ≥0∞ := fun z => ⨆ k, ρ k z with hR
  have hRm : Measurable R := Measurable.iSup hρ
  -- the cost of one family
  have key : ∀ i ∈ s, (n i : ℝ≥0∞) ^ 2 * width (𝒯 i) ≤ ∫⁻ z in U i, R z ^ 2 := fun i hi => by
    rcases Nat.eq_zero_or_pos (n i) with e | e
    · simp [e]
    have hn0 : (n i : ℝ≥0∞) ≠ 0 := by exact_mod_cast e.ne'
    have hnt : (n i : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hw : width (𝒯 i) ≤ (n i : ℝ≥0∞)⁻¹ ^ 2 * rhoArea volume ((U i).indicator R) := by
      refine width_le_of_metric (hRm.indicator (hU i hi)) fun T hT hTa => ?_
      obtain ⟨S, hS, hSd⟩ := h i hi T hT hTa
      have hsum : (n i : ℝ≥0∞) ≤ ∫⁻ z in T, (U i).indicator R z ∂μH[1] := by
        calc (n i : ℝ≥0∞) = ∑ _a : Fin (n i), (1 : ℝ≥0∞) := by simp
          _ ≤ ∑ a, ∫⁻ z in S a, R z ∂μH[1] := Finset.sum_le_sum fun a _ => by
              obtain ⟨⟨k, hk⟩, hSa, -⟩ := hS a
              exact (hl k (S a) hk hSa).trans (lintegral_mono fun z => le_iSup (fun k => ρ k z) k)
          _ = ∫⁻ z in ⋃ a, S a, R z ∂μH[1] := by rw [lintegral_iUnion (fun a => (hS a).2.1.measurable) hSd, tsum_fintype]
          _ ≤ ∫⁻ z in T, R z ∂μH[1] := lintegral_mono_set (iUnion_subset fun a => (hS a).2.2)
          _ = _ := setLIntegral_congr_fun hTa.measurable fun z hz => (indicator_of_mem (h𝒯 i hi T hT hz) R).symm
      calc (1 : ℝ≥0∞) = (n i : ℝ≥0∞)⁻¹ * n i := (ENNReal.inv_mul_cancel hn0 hnt).symm
        _ ≤ _ := by gcongr
    have hind : rhoArea volume ((U i).indicator R) = ∫⁻ z in U i, R z ^ 2 := by
      rw [rhoArea, ← lintegral_indicator (hU i hi)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ U i <;> simp [hz]
    calc (n i : ℝ≥0∞) ^ 2 * width (𝒯 i) ≤ (n i : ℝ≥0∞) ^ 2 * ((n i : ℝ≥0∞)⁻¹ ^ 2 * rhoArea volume ((U i).indicator R)) := by gcongr
      _ = _ := by rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel hn0 hnt, one_pow, one_mul, hind]
  have harea : rhoArea volume R ≤ ∑ k, rhoArea volume (ρ k) := by
    simp only [rhoArea]
    rw [← lintegral_finsetSum _ fun k _ => (hρ k).pow_const 2]
    refine lintegral_mono fun z => ?_
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun k => ρ k z)
    simp only [hR]
    rw [← hk]
    exact Finset.single_le_sum (f := fun k => ρ k z ^ 2) (fun _ _ => zero_le) (Finset.mem_univ k)
  calc ∑ i ∈ s, (n i : ℝ≥0∞) ^ 2 * width (𝒯 i) ≤ ∑ i ∈ s, ∫⁻ z in U i, R z ^ 2 := Finset.sum_le_sum key
    _ = ∫⁻ z in ⋃ i ∈ s, U i, R z ^ 2 := (lintegral_biUnion_finset (fun i hi j hj hij => hd i hi j hj hij) hU _).symm
    _ ≤ rhoArea volume R := setLIntegral_le_lintegral _ _
    _ ≤ ∑ k, rhoArea volume (ρ k) := harea
    _ ≤ ∑ k, (width (𝒮 k) + ε / N) := Finset.sum_le_sum fun k _ => ha k
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hN, ENNReal.mul_div_cancel hN0 hNt]

end

end MLC.Waves
