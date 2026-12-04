import Mlc.Foundations.FFormProperDegree

/-! Regular-fibre checks for the identity and the branched square map. -/

open Set Metric MeasureTheory MLC.Foundations.Form MLC.Research

private abbrev disk := ball (0 : ℂ) 2

private lemma proper_id : ProperHolomorphic id disk disk := by
  refine ⟨isOpen_ball, isOpen_ball, fun _ hx => hx, differentiableOn_id, ?_⟩
  intro K hK hc
  simpa only [preimage_id, inter_eq_right.mpr hK] using hc

example : AreaMultiplicity (volume.restrict disk) volume id (fun _ => 1) 1 := by
  have h1 : (1 : ℂ) ∈ disk := by norm_num [disk, mem_ball]
  have hf : {z : ℂ | z ∈ disk ∧ id z = 1} = {1} := by
    ext z
    simp only [id_eq, mem_setOf_eq, mem_singleton_iff, and_iff_right_iff_imp]
    rintro rfl
    exact h1
  have h := proper_id.areaMultiplicity_of_regular_value isBounded_ball (convex_ball _ _).isPreconnected
    h1 (fun _ _ _ => by simp)
  rw [hf, ncard_singleton] at h
  simpa using h

private lemma square_regular : ∀ z ∈ disk, z ^ 2 = (1 : ℂ) → deriv (fun t : ℂ => t ^ 2) z ≠ 0 := by
  intro z _ he
  have hz : z ≠ 0 := by
    rintro rfl
    norm_num at he
  simp [hz]

private lemma square_base : {z : ℂ | z ∈ disk ∧ z ^ 2 = 1}.ncard = 2 := by
  have hf : {z : ℂ | z ∈ disk ∧ z ^ 2 = 1} = {1, -1} := by
    ext z
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · intro hz
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hz.2 : z ^ 2 = (1 : ℂ) ^ 2)
    · rintro (rfl | rfl) <;> norm_num [disk, mem_ball]
  rw [hf, ncard_pair (by norm_num : (1 : ℂ) ≠ -1)]

example : AreaMultiplicity (volume.restrict disk) volume (fun z : ℂ => z ^ 2)
    (fun z => ENNReal.ofReal ‖deriv (fun t : ℂ => t ^ 2) z‖) 2 := by
  have h := properHolomorphic_sq.areaMultiplicity_of_regular_value isBounded_ball
    (convex_ball _ _).isPreconnected (by norm_num [mem_ball] : (1 : ℂ) ∈ ball 0 4) square_regular
  simpa only [square_base, Nat.cast_ofNat] using h

example : (0 : ℂ) ∈ disk ∧ deriv (fun z : ℂ => z ^ 2) 0 = 0 ∧
    {z : ℂ | z ∈ disk ∧ z ^ 2 = 0}.encard = 1 ∧
    {z : ℂ | z ∈ disk ∧ z ^ 2 = 0}.encard ≤ 2 := by
  have hf : {z : ℂ | z ∈ disk ∧ z ^ 2 = 0} = {0} := by
    ext z
    constructor
    · intro hz
      exact mem_singleton_iff.mpr (sq_eq_zero_iff.mp hz.2)
    · rintro rfl
      exact ⟨by norm_num [disk, mem_ball], by norm_num⟩
  have h := properHolomorphic_sq.fibre_bound_of_regular_value isBounded_ball
    (convex_ball _ _).isPreconnected (by norm_num [mem_ball] : (1 : ℂ) ∈ ball 0 4) square_regular 0
  exact ⟨by simp [disk], by simp, by rw [hf, encard_singleton], by
    simpa only [square_base, Nat.cast_ofNat] using h⟩

example : analyticOrderAt (𝕜 := ℂ) (fun z : ℂ => z ^ 2) 0 = 2 := by
  change analyticOrderAt ((id : ℂ → ℂ) ^ 2) 0 = 2
  simp [analyticOrderAt_pow analyticAt_id]

private lemma disk_nonempty : disk.Nonempty := ⟨0, mem_ball_self (by norm_num)⟩

example : ∃ w ∈ disk, (disk ∩ id ⁻¹' {w}).ncard = 1 ∧ ∀ z ∈ disk, id z = w → deriv id z ≠ 0 := by
  obtain ⟨w, hw, _, hreg⟩ := proper_id.exists_regular_value isBounded_ball disk_nonempty
    (convex_ball _ _).isPreconnected
  refine ⟨w, hw, ?_, hreg⟩
  rw [preimage_id, inter_eq_right.mpr (singleton_subset_iff.mpr hw), ncard_singleton]

-- The regular-value witness for the square map has a preimage and avoids the branch value.
example : ∃ w ∈ ball (0 : ℂ) 4, w ≠ 0 ∧ (∃ z ∈ disk, z ^ 2 = w) ∧
    ∀ z ∈ disk, z ^ 2 = w → deriv (fun t : ℂ => t ^ 2) z ≠ 0 := by
  obtain ⟨w, hw, ⟨z, hz, he⟩, hreg⟩ := properHolomorphic_sq.exists_regular_value
    isBounded_ball disk_nonempty (convex_ball _ _).isPreconnected
  refine ⟨w, hw, ?_, ⟨z, hz, he⟩, hreg⟩
  rintro rfl
  exact hreg 0 (mem_ball_self (by norm_num)) (by norm_num) (by simp)

-- Each map supplies its own area factor without choosing a target value in advance.
example : ∃ d : ℕ, 0 < d ∧ (∀ w : ℂ, {z ∈ disk | id z = w}.encard ≤ (d : ℕ∞)) ∧
    AreaMultiplicity (volume.restrict disk) volume id (fun _ => 1) d := by
  simpa using proper_id.exists_pos_fibre_bound isBounded_ball disk_nonempty
    (convex_ball _ _).isPreconnected

example : ∃ d : ℕ, 2 ≤ d ∧ (∀ w : ℂ, {z ∈ disk | z ^ 2 = w}.encard ≤ (d : ℕ∞)) ∧
    AreaMultiplicity (volume.restrict disk) volume (fun z : ℂ => z ^ 2)
      (fun z => ENNReal.ofReal ‖deriv (fun t : ℂ => t ^ 2) z‖) d := by
  obtain ⟨d, _, hbound, harea⟩ := properHolomorphic_sq.exists_pos_fibre_bound isBounded_ball
    disk_nonempty (convex_ball _ _).isPreconnected
  refine ⟨d, ?_, hbound, harea⟩
  have h := hbound 1
  have hfin : {z ∈ disk | z ^ 2 = 1}.Finite := properHolomorphic_sq.finite_fibre isBounded_ball 1
  rw [← hfin.cast_ncard_eq, square_base] at h
  exact_mod_cast h

-- An empty source satisfies properness, and every fibre is empty.
example : ProperHolomorphic id (∅ : Set ℂ) disk ∧
    ¬ ∃ w ∈ disk, ((∅ : Set ℂ) ∩ id ⁻¹' {w}).Nonempty := by
  refine ⟨⟨isOpen_empty, isOpen_ball, fun _ hz => hz.elim, differentiable_id.differentiableOn,
    fun K _ _ => by simp⟩, by simp⟩

#print axioms MLC.Foundations.Form.ProperHolomorphic.sum_divisor_eq_of_mem
#print axioms MLC.Foundations.Form.ProperHolomorphic.fibre_bound_of_regular_value
#print axioms MLC.Foundations.Form.ProperHolomorphic.areaMultiplicity_of_regular_value
#print axioms MLC.Foundations.Form.ProperHolomorphic.exists_regular_value
#print axioms MLC.Foundations.Form.ProperHolomorphic.exists_pos_fibre_bound
