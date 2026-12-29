import MlcUnconditional.GreenDomains

/-!
# Discs without full continua

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11, "Setting", for quadratic-like maps. No code of Kurik, no result of Jaswal.

* `isPreconnected_compl_disc`: the complement of a bounded simply connected domain is connected and not compact.
* **`escapes_disc`**: let `D' ⊆ D` be bounded simply connected domains, and `K i ⊆ D'` some sets. Then `D ∖ ⋃ K i` and `D' ∖ ⋃ K i` satisfy the condition `Escapes`. So the classes and the widths of arcs in `D'` can be compared with those in `D`.
* **`holedDomain_disc`**: a bounded simply connected domain without finitely many disjoint full continua has all the properties that the theorems on classes need.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles

noncomputable section

variable {D D' : Set ℂ} {k : ℕ} {K : Fin k → Set ℂ}

/-- **The complement of a disc.** -/
lemma isPreconnected_compl_disc (hD : IsOpen D) (hDs : IsSimplyConnected D) (hDb : Bornology.IsBounded D) : IsPreconnected Dᶜ ∧ ¬ Bornology.IsBounded Dᶜ := by
  have e : TauCeti.filledHull D = D := (hDs.filledHull_subset hD).antisymm TauCeti.subset_filledHull
  refine ⟨?_, fun h => NormedSpace.unbounded_univ ℝ ℂ ((hDb.union h).subset fun z _ => em _)⟩
  have h1 := (TauCeti.isConnected_compl_filledHull MLC.Foundations.Thick.rank_lt hDb).isPreconnected
  rwa [e] at h1

/-- **Points of a disc off a smaller one can escape to the boundary.** -/
theorem escapes_disc (hD : IsOpen D) (hD' : IsOpen D') (hDs' : IsSimplyConnected D') (hDb : Bornology.IsBounded D') (hK : ∀ i, K i ⊆ D') : Escapes (D \ ⋃ i, K i) (D' \ ⋃ i, K i) := by
  rintro w ⟨⟨h1, h2⟩, h3⟩
  have hw' : w ∉ D' := fun h => h3 ⟨h, h2⟩
  obtain ⟨c1, c2⟩ := isPreconnected_compl_disc hD' hDs' hDb
  have hw : w ∈ D ∩ (fun z => z) ⁻¹' D'ᶜ := ⟨h1, hw'⟩
  have hno := no_compact_component (E := fun z => z) hD continuousOn_id (fun U _ hU => by rwa [image_id']) hD'.isClosed_compl c1 (fun h => c2 h.isBounded) hw
  refine ⟨connectedComponentIn (D ∩ D'ᶜ) w, fun z hz => ?_, mem_connectedComponentIn hw, isPreconnected_connectedComponentIn, fun C hC hCc hsub => hno ?_⟩
  · have h4 := connectedComponentIn_subset _ _ hz
    exact ⟨⟨h4.1, fun h5 => by obtain ⟨i, hi⟩ := mem_iUnion.1 h5; exact h4.2 (hK i hi)⟩, fun h5 => h4.2 h5.1⟩
  · -- a component in a compact part of the disc is compact
    refine hCc.of_isClosed_subset ?_ hsub
    have h5 : closure (connectedComponentIn (D ∩ D'ᶜ) w) ⊆ D ∩ D'ᶜ := fun z hz => ⟨(hC (closure_minimal hsub hCc.isClosed hz)).1, closure_minimal (fun a ha => (connectedComponentIn_subset (D ∩ D'ᶜ) w ha).2) hD'.isClosed_compl hz⟩
    exact isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hw)) h5)

/-- **A disc without finitely many disjoint full continua.** -/
theorem holedDomain_disc (hD : IsOpen D) (hDs : IsSimplyConnected D) (hDb : Bornology.IsBounded D) (h3 : 3 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hKD : ∀ i, K i ⊆ D) :
    ∃ z₀ Pa, HoledDomain (D \ ⋃ i, K i) Dᶜ K z₀ Pa := by
  classical
  obtain ⟨c1, c2⟩ := isPreconnected_compl_disc hD hDs hDb
  have hYo : IsOpen (D \ ⋃ i, K i) := hD.sdiff (isCompact_iUnion hK).isClosed
  have hYb : Bornology.IsBounded (D \ ⋃ i, K i) := hDb.subset sdiff_subset
  have hDc : IsPreconnected D := hDs.isPathConnected.isConnected.isPreconnected
  -- the complement of the outside and of some of the sets
  have hcon : ∀ t : Finset (Fin k), IsPreconnected (Dᶜ ∪ ⋃ i ∈ t, K i)ᶜ := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using hDc
    | insert a t ha ih =>
      have e : Dᶜ ∪ ⋃ i ∈ insert a t, K i = (Dᶜ ∪ ⋃ i ∈ t, K i) ∪ K a := by
        rw [Finset.set_biUnion_insert]; ext z; simp only [mem_union]; tauto
      rw [e]
      refine Plane.isPreconnected_compl_union (hD.isClosed_compl.union (t.isCompact_biUnion fun i _ => hK i).isClosed) (hK a).isClosed ?_ ih (hKf a)
      refine disjoint_left.2 fun z hz hza => ?_
      rcases hz with hz | hz
      · exact hz (hKD a hza)
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
        exact disjoint_left.1 (hKd i a fun h => ha (h ▸ hi)) hzi hza
  have hYe : D \ ⋃ i, K i = (Dᶜ ∪ ⋃ i ∈ (Finset.univ : Finset (Fin k)), K i)ᶜ := by ext z; simp
  have hYc : IsPreconnected (D \ ⋃ i, K i) := by rw [hYe]; exact hcon _
  have hoff : ∀ i, Disjoint (K i) (D \ ⋃ i, K i) := fun i => disjoint_left.2 fun z hz h => h.2 (mem_iUnion.2 ⟨i, hz⟩)
  -- the points near one of the sets
  have hring : ∀ i, ∃ Q, RingCov (D \ ⋃ i, K i) (K i) Q := fun i => by
    have hOo : IsOpen (D ∩ (⋃ j ∈ (Finset.univ.erase i), K j)ᶜ) := hD.inter ((Finset.univ.erase i).isCompact_biUnion fun j _ => hK j).isClosed.isOpen_compl
    have hKO : K i ⊆ D ∩ (⋃ j ∈ (Finset.univ.erase i), K j)ᶜ := fun z hz => ⟨hKD i hz, fun h => by
      obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hKd j i (Finset.ne_of_mem_erase hj)) hzj hz⟩
    obtain ⟨δ, hδ, h1⟩ := (hK i).exists_thickening_subset_open hOo hKO
    refine exists_ringCov hYo hYb (hK i) (hKc i) (hKf i) (hKn i) (hoff i) hδ fun y hy hlt => ?_
    have h2 := h1 ((mem_thickening_iff_infDist_lt (hKn i).nonempty).2 hlt)
    refine ⟨h2.1, fun h => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    by_cases hji : j = i
    · exact hy (hji ▸ hj)
    · exact h2.2 (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, Finset.mem_univ _⟩, hj⟩)
  choose Pa hPa using hring
  obtain ⟨z₀, hz₀⟩ : (Dᶜ).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h; exact c2 (h ▸ Bornology.isBounded_empty)
  refine ⟨z₀, Pa, h3, hYo, hYc, hK, fun i => (hKn i).nonempty, hoff, hKd, hPa, hYb, hKc, hKf, c1, hz₀, fun i => disjoint_left.2 fun z hz hzi => hz (hKD i hzi), disjoint_left.2 fun z hz h => hz h.1, fun z hz => ?_⟩
  by_cases h : z ∈ D
  · right
    by_contra hno
    exact hz ⟨h, fun h' => hno (mem_iUnion.1 h')⟩
  · exact .inl h

end

end MLC.Waves
