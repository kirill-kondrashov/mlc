import MlcUnconditional.ArcWidth

/-!
# The Wave Lemma: the step that closes on finitely many sides

Stage 3 of `docs/plans/bounded_satellites.md`, after Lemma 5.1 of Dudko and Lyubich (arXiv:2309.02107). Nothing of the external project is imported.

A side of a small Julia set is an interval of the ideal boundary of a tree-like set `T`; the waves above it are the arcs that start at its left and end at its right. Under a high iterate each side covers two sides, so an arc above it that stays in the domain of the iterate passes above two intervals, one after the other. The arcs of the first kind lift
to arcs that leave the domain (vertical arcs).

* **`wave_step`**: a family whose arcs are vertical, or exceptional, or contain two arcs of the families above two other sides, has `W ≤ V + E + (W₁ + W₂) / 4`.
* **`wave_bound`**: if this holds for finitely many sides, the two other sides being again among them, then every one of the widths is at most `2 (V + E)`. In the paper the width grows by the factor `4/3` at every step until a contradiction; here the largest width is taken at once.

What is not here: the topology, that is, that the arcs above a side have this form.
-/

open Set MeasureTheory
open scoped ENNReal

namespace MLC.Waves

noncomputable section

/-- **One step.** -/
theorem wave_step {𝒯 𝒱 ℰ 𝒮₁ 𝒮₂ : Set (Set ℂ)}
    (h : ∀ T ∈ 𝒯, IsArc T → (∃ S ∈ 𝒱, IsArc S ∧ S ⊆ T) ∨ (∃ S ∈ ℰ, IsArc S ∧ S ⊆ T) ∨ ∃ S₁ ∈ 𝒮₁, ∃ S₂ ∈ 𝒮₂, IsArc S₁ ∧ IsArc S₂ ∧ S₁ ⊆ T ∧ S₂ ⊆ T ∧ μH[1] (S₁ ∩ S₂) = 0) :
    width 𝒯 ≤ width 𝒱 + width ℰ + (width 𝒮₁ + width 𝒮₂) / 4 := by
  set 𝒟 : Set (Set ℂ) := {T | T ∈ 𝒯 ∧ ∃ S₁ ∈ 𝒮₁, ∃ S₂ ∈ 𝒮₂, IsArc S₁ ∧ IsArc S₂ ∧ S₁ ⊆ T ∧ S₂ ⊆ T ∧ μH[1] (S₁ ∩ S₂) = 0}
  have h1 : width 𝒯 ≤ width (𝒱 ∪ ℰ ∪ 𝒟) := width_le_of_overflow fun T hT hA => by
    rcases h T hT hA with ⟨S, hS, hSA, hST⟩ | ⟨S, hS, hSA, hST⟩ | h2
    exacts [⟨S, .inl (.inl hS), hSA, hST⟩, ⟨S, .inl (.inr hS), hSA, hST⟩, ⟨T, .inr ⟨hT, h2⟩, hA, subset_rfl⟩]
  have h2 : width 𝒟 ≤ (width 𝒮₁ + width 𝒮₂) / 4 := by
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num)), mul_comm]
    exact four_mul_width_le fun T hT _ => hT.2
  calc width 𝒯 ≤ width (𝒱 ∪ ℰ ∪ 𝒟) := h1
    _ ≤ width (𝒱 ∪ ℰ) + width 𝒟 := width_union_le _ _
    _ ≤ _ := add_le_add (width_union_le _ _) h2

/-- **The Wave Lemma, closed on finitely many sides.** `w i` is the width of the waves above the side `i`. -/
theorem wave_bound {ι : Type*} [Finite ι] {w : ι → ℝ≥0∞} (hw : ∀ i, w i ≠ ⊤) {V E : ℝ≥0∞} {a b : ι → ι} (h : ∀ i, w i ≤ V + E + (w (a i) + w (b i)) / 4) (i : ι) :
    w i ≤ 2 * (V + E) := by
  by_cases hV : V = ⊤
  · simp [hV, ENNReal.mul_top]
  by_cases hE : E = ⊤
  · simp [hE, ENNReal.mul_top]
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := Finite.exists_max w
  refine (hj i).trans ?_
  have h1 : w j ≤ V + E + (w j + w j) / 4 := (h j).trans (by gcongr; exacts [hj _, hj _])
  lift V to NNReal using hV
  lift E to NNReal using hE
  obtain ⟨x, hx⟩ : ∃ x : NNReal, w j = x := ⟨(w j).toNNReal, (ENNReal.coe_toNNReal (hw j)).symm⟩
  rw [hx] at h1 ⊢
  have h4 : (4 : ℝ≥0∞) = ((4 : NNReal) : ℝ≥0∞) := by norm_num
  rw [h4, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_div (by norm_num), ← ENNReal.coe_add, ENNReal.coe_le_coe] at h1
  have h2 : (x : ℝ) ≤ V + E + (x + x) / 4 := by exact_mod_cast h1
  have h3 : x ≤ 2 * (V + E) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith
  exact_mod_cast h3

end

end MLC.Waves
