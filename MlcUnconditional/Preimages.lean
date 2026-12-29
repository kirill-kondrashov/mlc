import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.Complex.Basic

/-!
# Components of the preimage of a connected set

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

* `exists_clopen_near`: a component of a compact set has relatively open and closed neighbourhoods as small as we like.
* **`no_compact_component`**: let `E` be open and continuous on the open set `O`, and `H` a closed connected set that is not compact. No component of the preimage of `H` in `O` is compact.
-/

open Set Filter Topology Metric

namespace MLC.Waves

/-- **Small clopen neighbourhoods of a component** of a compact set `S`. -/
theorem exists_clopen_near {S V : Set ℂ} (hS : IsCompact S) {w : ℂ} (hw : w ∈ S) (hV : IsOpen V) (hCV : connectedComponentIn S w ⊆ V) : ∃ Z U : Set ℂ, IsCompact Z ∧ IsOpen U ∧ Z = S ∩ U ∧ w ∈ Z ∧ Z ⊆ V := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  set x : S := ⟨w, hw⟩ with hx
  have h1 : connectedComponent x = ⋂ s : {s : Set S // IsClopen s ∧ x ∈ s}, (s : Set S) := connectedComponent_eq_iInter_isClopen x
  have hne : Nonempty {s : Set S // IsClopen s ∧ x ∈ s} := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  have hdir : Directed (· ⊇ ·) fun s : {s : Set S // IsClopen s ∧ x ∈ s} => (s : Set S) := fun s t =>
    ⟨⟨s ∩ t, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩
  have hsub : ⋂ s : {s : Set S // IsClopen s ∧ x ∈ s}, (s : Set S) ⊆ Subtype.val ⁻¹' V := by
    rw [← h1]
    intro y hy
    refine hCV ?_
    rw [connectedComponentIn_eq_image hw]
    exact ⟨y, hy, rfl⟩
  obtain ⟨⟨Z, hZ, hxZ⟩, hZV⟩ := exists_subset_nhds_of_compactSpace hdir (fun s => s.2.1.isClosed) ((hV.preimage continuous_subtype_val).mem_nhdsSet.2 hsub)
  obtain ⟨U, hU, hUZ⟩ := isOpen_induced_iff.1 hZ.isOpen
  refine ⟨Subtype.val '' Z, U, hZ.isClosed.isCompact.image continuous_subtype_val, hU, ?_, ⟨x, hxZ, rfl⟩, ?_⟩
  · ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨z.2, by rw [← hUZ] at hz; exact hz⟩
    · rintro ⟨h2, h3⟩; exact ⟨⟨y, h2⟩, by rw [← hUZ]; exact h3, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩; exact hZV hz

/-- **A connected set whose preimage has a compact component is in a compact part of the image.** -/
theorem subset_image_of_compact {E : ℂ → ℂ} {O H : Set ℂ} (hO : IsOpen O) (hEc : ContinuousOn E O) (hEo : ∀ U ⊆ O, IsOpen U → IsOpen (E '' U)) (hH : ∀ M ⊆ O, IsCompact M → IsClosed (M ∩ E ⁻¹' H)) (hHc : IsPreconnected H) {w : ℂ} (hw : w ∈ O ∩ E ⁻¹' H) (hC : IsCompact (connectedComponentIn (O ∩ E ⁻¹' H) w)) :
    ∃ Z ⊆ O, IsCompact Z ∧ H ⊆ E '' Z := by
  have hCO : connectedComponentIn (O ∩ E ⁻¹' H) w ⊆ O := (connectedComponentIn_subset _ _).trans inter_subset_left
  -- a compact neighbourhood of the component in `O`
  obtain ⟨M, hM, hCM, hMO⟩ := exists_compact_between hC hO hCO
  have hS : IsCompact (M ∩ E ⁻¹' H) := hM.of_isClosed_subset (hH M hMO hM) inter_subset_left
  have hwC : w ∈ connectedComponentIn (O ∩ E ⁻¹' H) w := mem_connectedComponentIn hw
  have hwS : w ∈ M ∩ E ⁻¹' H := ⟨interior_subset (hCM hwC), hw.2⟩
  have hsub : connectedComponentIn (M ∩ E ⁻¹' H) w ⊆ interior M := (connectedComponentIn_mono w (inter_subset_inter_left _ hMO)).trans hCM
  obtain ⟨Z, U, hZ, hU, hZU, hwZ, hZM⟩ := exists_clopen_near hS hwS isOpen_interior hsub
  -- its image is open and closed in `H`
  have hU' : IsOpen (U ∩ interior M) := hU.inter isOpen_interior
  have hU'O : U ∩ interior M ⊆ O := inter_subset_right.trans (interior_subset.trans hMO)
  have hZe : E '' Z = H ∩ E '' (U ∩ interior M) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      have h1 := hz
      rw [hZU] at h1
      exact ⟨h1.1.2, z, ⟨h1.2, hZM hz⟩, rfl⟩
    · rintro _ ⟨hh, z, hz, rfl⟩
      refine ⟨z, ?_, rfl⟩
      rw [hZU]; exact ⟨⟨interior_subset hz.2, hh⟩, hz.1⟩
  have hZO : Z ⊆ O := hZM.trans (interior_subset.trans hMO)
  have hEZ : IsCompact (E '' Z) := hZ.image_of_continuousOn (hEc.mono hZO)
  have hall : H ⊆ E '' Z := fun h hh => by
    by_contra hhZ
    have h1 : H ⊆ E '' (U ∩ interior M) ∪ (E '' Z)ᶜ := fun y hy => by
      by_cases hyZ : y ∈ E '' Z
      · rw [hZe] at hyZ; exact .inl hyZ.2
      · exact .inr hyZ
    have hwE : E w ∈ E '' Z := mem_image_of_mem E hwZ
    have h2 : (H ∩ E '' (U ∩ interior M)).Nonempty := ⟨E w, by rw [hZe] at hwE; exact hwE⟩
    obtain ⟨y, hyH, hy1, hy2⟩ := hHc _ _ (hEo _ hU'O hU') hEZ.isClosed.isOpen_compl h1 h2 ⟨h, hh, hhZ⟩
    exact hy2 (by rw [hZe]; exact ⟨hyH, hy1⟩)
  exact ⟨Z, hZO, hZ, hall⟩

/-- **The preimage of a connected set that is not compact has no compact components.** -/
theorem no_compact_component {E : ℂ → ℂ} {O H : Set ℂ} (hO : IsOpen O) (hEc : ContinuousOn E O) (hEo : ∀ U ⊆ O, IsOpen U → IsOpen (E '' U)) (hH : IsClosed H) (hHc : IsPreconnected H) (hHn : ¬ IsCompact H) {w : ℂ} (hw : w ∈ O ∩ E ⁻¹' H) : ¬ IsCompact (connectedComponentIn (O ∩ E ⁻¹' H) w) := by
  intro hC
  obtain ⟨Z, h1, h2, h3⟩ := subset_image_of_compact hO hEc hEo (fun M hM hMc => (hEc.mono hM).preimage_isClosed_of_isClosed hMc.isClosed hH) hHc hw hC
  exact hHn ((h2.image_of_continuousOn (hEc.mono h1)).of_isClosed_subset hH h3)

end MLC.Waves
