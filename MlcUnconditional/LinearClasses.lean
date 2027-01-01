import MlcUnconditional.PlanarLoops
import MlcUnconditional.ArcSides
import TauCeti.Analysis.Complex.PlaneSeparation.Basic

/-!
# The number of classes of disjoint arcs between holes is linear in the number of holes

For stage 7 of `docs/plans/bounded_satellites.md`: there the number of iterates in the alignment has to be linear in the number of holes, so the bound of `ClassCount.lean` is not enough. No code of Kurik, no result of Jaswal.

* `IsRing K z₀ V F`: a compact connected set `F` that contains the holes `K v`, `v ∈ V`, and misses the others; `enc K z₀ V F`: the holes that `F` separates from `z₀`.
* **`IsRing.laminar`**: if `F' \ F` and `F \ F'` are connected and `F ∩ F'` does not separate, then the sets of enclosed holes are nested or disjoint; if `V` and `V'` are different sets of one size and the sets are not empty, they are different.
* `two_arcs_separate`: two disjoint arcs between the same two holes separate the plane (from Janiszewski's converse in Tau Ceti).
* `ClassSystem`: disjoint arcs between the holes, no one of them separating, with a hole or `z₀` in every component of the complement of two of them; that is, of different classes. **`ClassSystem.card_le`**: such arcs are at most `2 n` more than the pairs of holes that they join.
-/

open Set Filter Topology Metric

namespace MLC.Plane

variable {n : ℕ} {K : Fin n → Set ℂ} {z₀ : ℂ} {V V' : Finset (Fin n)} {F F' : Set ℂ}

/-- A compact connected set with some of the holes in it, the others off it. -/
structure IsRing (K : Fin n → Set ℂ) (z₀ : ℂ) (V : Finset (Fin n)) (F : Set ℂ) : Prop where
  compact : IsCompact F
  conn : IsPreconnected F
  nonempty : F.Nonempty
  base : z₀ ∉ F
  inside : ∀ v ∈ V, K v ⊆ F
  off : ∀ k ∉ V, Disjoint (K k) F

/-- The holes that `F` separates from `z₀`. -/
noncomputable def enc (K : Fin n → Set ℂ) (z₀ : ℂ) (V : Finset (Fin n)) (F : Set ℂ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun k => k ∉ V ∧ Disjoint (K k) (outer F z₀)

lemma mem_enc {k : Fin n} : k ∈ enc K z₀ V F ↔ k ∉ V ∧ Disjoint (K k) (outer F z₀) := by simp [enc]

/-- A component of the complement of `F` that is one of the complement of `F'` too is everything off `F ∩ F'`. -/
lemma component_eq_of_both {x : ℂ} (hF : IsClosed F) (hx : x ∉ F) (hx' : x ∉ F') (hc : IsPreconnected (F ∩ F')ᶜ) (h : connectedComponentIn Fᶜ x = connectedComponentIn F'ᶜ x) : (F ∩ F')ᶜ ⊆ connectedComponentIn Fᶜ x := by
  refine hc.subset_of_closure_inter_subset hF.isOpen_compl.connectedComponentIn ⟨x, fun h => hx h.1, mem_connectedComponentIn hx⟩ ?_
  rintro z ⟨hz, hzF⟩
  by_cases h1 : z ∈ F
  · have h2 : z ∉ F' := fun h2 => hzF ⟨h1, h2⟩
    rw [h] at hz ⊢
    exact component_closure hz h2 hx'
  · exact component_closure hz h1 hx

/-- Two rings that are outside each other enclose disjoint sets of holes. -/
lemma IsRing.enc_disjoint (h : IsRing K z₀ V F) (h' : IsRing K z₀ V' F') (hne : ∀ i, (K i).Nonempty) (hc : IsPreconnected (F ∩ F')ᶜ) (a' : F' \ F ⊆ outer F z₀) (b' : F \ F' ⊆ outer F' z₀) : Disjoint (enc K z₀ V F) (enc K z₀ V' F') := by
  rw [Finset.disjoint_left]
  intro k hk hk'
  obtain ⟨k1, k2⟩ := mem_enc.1 hk
  obtain ⟨k3, k4⟩ := mem_enc.1 hk'
  obtain ⟨x, hx⟩ := hne k
  have hxF : x ∉ F := disjoint_left.1 (h.off k k1) hx
  have hxF' : x ∉ F' := disjoint_left.1 (h'.off k k3) hx
  -- the components of `x` are equal
  have half : ∀ {F F' : Set ℂ}, x ∉ F → x ∉ F' → x ∉ outer F z₀ → F' \ F ⊆ outer F z₀ → connectedComponentIn Fᶜ x ⊆ connectedComponentIn F'ᶜ x := by
    intro F F' hxF hxF' hxO hs
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hxF) fun z hz hzF' => hxO ?_
    have h5 := hs ⟨hzF', connectedComponentIn_subset _ _ hz⟩
    rw [outer, connectedComponentIn_eq h5, ← connectedComponentIn_eq hz]; exact mem_connectedComponentIn hxF
  have hxO : x ∉ outer F z₀ := disjoint_left.1 k2 hx
  have e := Subset.antisymm (half hxF hxF' hxO a') (half hxF' hxF (disjoint_left.1 k4 hx) b')
  have h5 := component_eq_of_both h.compact.isClosed hxF hxF' hc e
  have h6 : z₀ ∈ connectedComponentIn Fᶜ x := h5 fun h6 => h.base h6.1
  apply hxO
  rw [outer, ← connectedComponentIn_eq h6]; exact mem_connectedComponentIn hxF

/-- **Rings enclose nested or disjoint sets of holes.** -/
theorem IsRing.laminar (hne : ∀ i, (K i).Nonempty) (h : IsRing K z₀ V F) (h' : IsRing K z₀ V' F') (h1 : IsPreconnected (F' \ F)) (h2 : IsPreconnected (F \ F')) (hc : IsPreconnected (F ∩ F')ᶜ) :
    (enc K z₀ V F).NestedOrDisjoint (enc K z₀ V' F') ∧ (V.card = V'.card → V ≠ V' → (enc K z₀ V F).Nonempty → enc K z₀ V F ≠ enc K z₀ V' F') := by
  -- if one set misses the outer part of the other
  have key : ∀ {V V' : Finset (Fin n)} {F F' : Set ℂ}, IsRing K z₀ V F → IsRing K z₀ V' F' → IsPreconnected (F \ F') → IsPreconnected (F ∩ F')ᶜ → Disjoint (F' \ F) (outer F z₀) → enc K z₀ V' F' ⊆ enc K z₀ V F ∧ (V.card = V'.card → V ≠ V' → enc K z₀ V F ≠ enc K z₀ V' F') := by
    intro V V' F F' h h' h2 hc hd
    have hd' : Disjoint F' (outer F z₀) := disjoint_left.2 fun z hz hzO => by
      by_cases hzF : z ∈ F
      · exact disjoint_left.1 outer_disjoint hzO hzF
      · exact disjoint_left.1 hd ⟨hz, hzF⟩ hzO
    have hO : outer F z₀ ⊆ outer F' z₀ := outer_subset h.base hd'
    refine ⟨fun k hk => ?_, fun hcard hVV e => ?_⟩
    · obtain ⟨k1, k2⟩ := mem_enc.1 hk
      refine mem_enc.2 ⟨fun hkV => ?_, k2.mono_right hO⟩
      -- then `F \ F'` misses the outer part of `F'`, and the outer parts are equal
      obtain ⟨x, hx⟩ := hne k
      have hxF := h.inside k hkV hx
      have hxF' : x ∉ F' := fun h3 => disjoint_left.1 (h'.off k k1) hx h3
      have h3 : Disjoint (F \ F') (outer F' z₀) := by
        by_contra hno
        have h4 : F \ F' ⊆ outer F' z₀ := subset_of_meets h2 disjoint_sdiff_left (not_disjoint_iff_nonempty_inter.1 hno)
        exact disjoint_left.1 k2 hx (h4 ⟨hxF, hxF'⟩)
      have h4 : outer F' z₀ ⊆ outer F z₀ := outer_subset h'.base (disjoint_left.2 fun z hz hzO => by
        by_cases hzF : z ∈ F'
        · exact disjoint_left.1 outer_disjoint hzO hzF
        · exact disjoint_left.1 h3 ⟨hz, hzF⟩ hzO)
      have h5 := component_eq_of_both h.compact.isClosed h.base h'.base hc (Subset.antisymm hO h4)
      exact connectedComponentIn_subset _ _ (h5 (show x ∈ (F ∩ F')ᶜ from fun h6 => hxF' h6.2)) hxF
    · -- a hole of `V'` that is not in `V` is enclosed by `F`
      obtain ⟨k, hk, hkV⟩ : ∃ k ∈ V', k ∉ V := by
        by_contra hno
        push Not at hno
        exact hVV (Finset.eq_of_subset_of_card_le hno hcard.le).symm
      have h3 : k ∈ enc K z₀ V F := mem_enc.2 ⟨hkV, hd'.mono_left (h'.inside k hk)⟩
      rw [e] at h3
      exact (mem_enc.1 h3).1 hk
  by_cases a : Disjoint (F' \ F) (outer F z₀)
  · obtain ⟨b1, b2⟩ := key h h' h2 hc a
    exact ⟨.inr (.inl b1), fun c1 c2 _ => b2 c1 c2⟩
  by_cases b : Disjoint (F \ F') (outer F' z₀)
  · obtain ⟨b1, b2⟩ := key h' h h1 (by rw [inter_comm]; exact hc) b
    exact ⟨.inl b1, fun c1 c2 _ => (b2 c1.symm c2.symm).symm⟩
  -- each is in the outer part of the other
  have a' : F' \ F ⊆ outer F z₀ := subset_of_meets h1 disjoint_sdiff_left (not_disjoint_iff_nonempty_inter.1 a)
  have b' : F \ F' ⊆ outer F' z₀ := subset_of_meets h2 disjoint_sdiff_left (not_disjoint_iff_nonempty_inter.1 b)
  have hdis := h.enc_disjoint h' hne hc a' b'
  refine ⟨.inr (.inr hdis), fun _ _ hn e => ?_⟩
  rw [← e, Finset.disjoint_self_iff_empty] at hdis
  exact hn.ne_empty hdis

/-- **Two disjoint arcs between the same two holes separate the plane.** -/
theorem two_arcs_separate {K₁ K₂ A B : Set ℂ} (h1 : IsCompact K₁) (h2 : IsCompact K₂) (n1 : K₁.Nonempty) (n2 : K₂.Nonempty) (hKK : Disjoint K₁ K₂) (hAc : IsCompact (A ∪ (K₁ ∪ K₂))) (hBc : IsCompact (B ∪ (K₁ ∪ K₂))) (hA : IsPreconnected (A ∪ (K₁ ∪ K₂))) (hB : IsPreconnected (B ∪ (K₁ ∪ K₂))) (hAB : Disjoint A B) :
    ¬ IsPreconnected (K₁ ∪ K₂ ∪ (A ∪ B))ᶜ := by
  have hi : (A ∪ (K₁ ∪ K₂)) ∩ (B ∪ (K₁ ∪ K₂)) = K₁ ∪ K₂ := by rw [← inter_union_distrib_right, hAB.inter_eq, empty_union]
  have hu : (A ∪ (K₁ ∪ K₂)) ∪ (B ∪ (K₁ ∪ K₂)) = K₁ ∪ K₂ ∪ (A ∪ B) := by ext z; simp only [mem_union]; tauto
  rw [← hu]
  refine TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter hAc.isClosed hBc.isClosed hA hB (hAc.isBounded.subset inter_subset_left) ?_
  rw [hi]
  intro hp
  obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.1 hp K₁ K₂ h1.isClosed h2.isClosed Subset.rfl ⟨_, .inl n1.some_mem, n1.some_mem⟩ ⟨_, .inr n2.some_mem, n2.some_mem⟩
  exact disjoint_left.1 hKK hz'.1 hz'.2

/-! ### Three arcs between two holes -/

variable {H A B C : Set ℂ}

/-- A connected set together with a connected set that it comes near. -/
lemma union_touch {D T : Set ℂ} (hD : IsPreconnected D) (hT : IsPreconnected T) (h : (closure D ∩ T).Nonempty) : IsPreconnected (D ∪ T) := by
  obtain ⟨v, hv, hvT⟩ := h
  have h2 : IsPreconnected (insert v D) := hD.subset_closure (subset_insert _ _) (insert_subset hv subset_closure)
  have := h2.union v (mem_insert _ _) hvT hT
  rwa [insert_union, insert_eq_of_mem (mem_union_right _ hvT)] at this

/-- **Every component off two arcs comes near the second one**, if the first one does not separate. -/
lemma touch_second (hcl : IsClosed (H ∪ A ∪ B)) (hA : IsPreconnected (H ∪ A)ᶜ) (hB : B.Nonempty) (hBH : Disjoint B H) (hAB : Disjoint A B) {w : ℂ} (hw : w ∉ H ∪ A ∪ B) : (closure (connectedComponentIn (H ∪ A ∪ B)ᶜ w) ∩ B).Nonempty := by
  by_contra hno
  have h1 := component_of_not_touch hcl hw hno hA disjoint_compl_left (fun h => hw (.inl h))
  obtain ⟨b, hb⟩ := hB
  exact connectedComponentIn_subset _ _ (h1 (show b ∈ (H ∪ A)ᶜ from fun h => h.elim (disjoint_left.1 hBH hb) fun h => disjoint_left.1 hAB h hb)) (.inr hb)

/-- If the complement is not connected, some component misses a given connected set. -/
lemma exists_other {P T : Set ℂ} (hP : ¬ IsPreconnected Pᶜ) (hT : IsPreconnected T) (hTP : Disjoint T P) (hTn : T.Nonempty) : ∃ w ∉ P, Disjoint T (connectedComponentIn Pᶜ w) := by
  by_contra hno
  push Not at hno
  obtain ⟨t, ht⟩ := hTn
  refine hP (isPreconnected_of_forall t fun w hw => ⟨connectedComponentIn Pᶜ w, connectedComponentIn_subset _ _, ?_, mem_connectedComponentIn hw, isPreconnected_connectedComponentIn⟩)
  exact subset_of_meets hT hTP (not_disjoint_iff_nonempty_inter.1 (hno w hw)) ht

/-- Four sets, one of them inside `F`, the others off it. -/
lemma diff_four {F X Y C D : Set ℂ} (hX : X ⊆ F) (hY : Disjoint Y F) (hC : Disjoint C F) (hD : Disjoint D F) : (X ∪ Y ∪ C ∪ D) \ F = (C ∪ Y) ∪ (D ∪ Y) ∧ F ∩ (X ∪ Y ∪ C ∪ D) = X := by
  constructor
  · refine Subset.antisymm ?_ ?_
    · rintro z ⟨((h | h) | h) | h, hF⟩
      exacts [absurd (hX h) hF, .inl (.inr h), .inl (.inl h), .inr (.inl h)]
    · rintro z ((h | h) | (h | h))
      exacts [⟨.inl (.inr h), disjoint_left.1 hC h⟩, ⟨.inl (.inl (.inr h)), disjoint_left.1 hY h⟩, ⟨.inr h, disjoint_left.1 hD h⟩, ⟨.inl (.inl (.inr h)), disjoint_left.1 hY h⟩]
  · refine Subset.antisymm ?_ fun z h => ⟨hX h, .inl (.inl (.inl h))⟩
    rintro z ⟨hF, ((h | h) | h) | h⟩
    exacts [h, absurd hF (disjoint_left.1 hY h), absurd hF (disjoint_left.1 hC h), absurd hF (disjoint_left.1 hD h)]

lemma diff_last {G A B : Set ℂ} (h : Disjoint B G) (h' : Disjoint B A) : (G ∪ B) \ (G ∪ A) = B := by
  refine Subset.antisymm ?_ fun z hz => ⟨.inr hz, fun h1 => h1.elim (disjoint_left.1 h hz) (disjoint_left.1 h' hz)⟩
  rintro z ⟨h1 | h1, h2⟩
  exacts [absurd (.inl h1) h2, h1]

/-- What is used of three disjoint arcs between two holes with the union `H`. -/
structure Triple (H A B C : Set ℂ) (z₀ : ℂ) : Prop where
  clAB : IsClosed (H ∪ A ∪ B)
  clBC : IsClosed (H ∪ B ∪ C)
  cl : IsClosed (H ∪ (A ∪ B ∪ C))
  cA : IsPreconnected A
  cB : IsPreconnected B
  cC : IsPreconnected C
  nA : A.Nonempty
  nB : B.Nonempty
  nC : C.Nonempty
  AH : Disjoint A H
  BH : Disjoint B H
  CH : Disjoint C H
  AB : Disjoint A B
  BC : Disjoint B C
  AC : Disjoint A C
  sA : IsPreconnected (H ∪ A)ᶜ
  sB : IsPreconnected (H ∪ B)ᶜ
  sC : IsPreconnected (H ∪ C)ᶜ
  sepAB : ¬ IsPreconnected (H ∪ A ∪ B)ᶜ
  sepBC : ¬ IsPreconnected (H ∪ B ∪ C)ᶜ
  base : z₀ ∉ H ∪ (A ∪ B ∪ C)

/-- **A component between two arcs that is not seen from `z₀`.** If the component of `z₀` off three arcs does not come near `A` or does not come near `C`, there is a component `W` off `H`, `A`, `B`, or off `H`, `B`, `C`, that is not in the outer part of `H ∪ A ∪ B`, but in the outer part of `H ∪ A ∪ C`. -/
theorem Triple.exists_between (t : Triple H A B C z₀) (hu : ¬ (closure (outer (H ∪ (A ∪ B ∪ C)) z₀) ∩ A).Nonempty ∨ ¬ (closure (outer (H ∪ (A ∪ B ∪ C)) z₀) ∩ C).Nonempty) :
    ∃ w, ((w ∉ H ∪ A ∪ B ∧ ∃ W, W = connectedComponentIn (H ∪ A ∪ B)ᶜ w ∧ z₀ ∉ W ∧ Disjoint W (outer (H ∪ A ∪ B) z₀) ∧ W ⊆ outer (H ∪ A ∪ C) z₀) ∨
      (w ∉ H ∪ B ∪ C ∧ ∃ W, W = connectedComponentIn (H ∪ B ∪ C)ᶜ w ∧ z₀ ∉ W ∧ Disjoint W (outer (H ∪ A ∪ B) z₀) ∧ W ⊆ outer (H ∪ A ∪ C) z₀)) := by
  set F := H ∪ (A ∪ B ∪ C) with hF
  set D := outer F z₀ with hD
  have hzD : z₀ ∈ D := mem_connectedComponentIn t.base
  have hDF : Disjoint D F := outer_disjoint
  have eAB : F = (H ∪ A ∪ B) ∪ C := by ext z; simp only [hF, mem_union]; tauto
  have eBC : F = (H ∪ B ∪ C) ∪ A := by ext z; simp only [hF, mem_union]; tauto
  have sAB : H ∪ A ∪ B ⊆ F := by rw [eAB]; exact subset_union_left
  have sBC : H ∪ B ∪ C ⊆ F := by rw [eBC]; exact subset_union_left
  have sAC : H ∪ A ∪ C ⊆ F := fun z hz => by simp only [hF, mem_union] at hz ⊢; tauto
  have bAB : z₀ ∉ H ∪ A ∪ B := fun h => t.base (sAB h)
  have bBC : z₀ ∉ H ∪ B ∪ C := fun h => t.base (sBC h)
  have bAC : z₀ ∉ H ∪ A ∪ C := fun h => t.base (sAC h)
  -- the last step
  have fin : (closure D ∩ B).Nonempty → ∀ W : Set ℂ, IsPreconnected W → (closure W ∩ B).Nonempty → Disjoint W F → W ⊆ outer (H ∪ A ∪ C) z₀ := by
    intro hDB W hW hWB hWF
    obtain ⟨b, hb⟩ := t.nB
    have h1 := (union_touch isPreconnected_connectedComponentIn t.cB hDB).union b (mem_union_right _ hb) (mem_union_right _ hb) (union_touch hW t.cB hWB)
    refine (subset_union_left.trans subset_union_right).trans (h1.subset_connectedComponentIn (.inl (.inl hzD)) ?_)
    have hBoff : ∀ z ∈ B, z ∈ (H ∪ A ∪ C)ᶜ := by
      rintro z hz ((h | h) | h)
      exacts [disjoint_left.1 t.BH hz h, disjoint_left.1 t.AB h hz, disjoint_left.1 t.BC hz h]
    rintro z ((hz | hz) | (hz | hz))
    exacts [fun h => disjoint_left.1 hDF hz (sAC h), hBoff z hz, fun h => disjoint_left.1 hWF hz (sAC h), hBoff z hz]
  rcases hu with hu | hu
  · -- `D` is a component off `B` and `C`
    have h1 : outer (H ∪ B ∪ C) z₀ ⊆ D := by
      have := component_of_not_touch (F := H ∪ B ∪ C) (A := A) (eBC ▸ t.cl) (eBC ▸ t.base) (by rw [← eBC]; exact hu) isPreconnected_connectedComponentIn (outer_disjoint (F := H ∪ B ∪ C) (z₀ := z₀)) (mem_connectedComponentIn bBC)
      rwa [← eBC] at this
    have hDB : (closure D ∩ B).Nonempty := by
      have h2 := touch_second (H := H) (A := C) (B := B) (by have := t.clBC; rwa [union_right_comm] at this) t.sC t.nB t.BH t.BC.symm (w := z₀) (by rw [union_right_comm]; exact bBC)
      rw [union_right_comm] at h2
      exact h2.mono (inter_subset_inter_left _ (closure_mono h1))
    obtain ⟨w, hw, hwC⟩ := exists_other t.sepAB t.cC (disjoint_left.2 (by
      rintro z hz ((h | h) | h); exacts [disjoint_left.1 t.CH hz h, disjoint_left.1 t.AC h hz, disjoint_left.1 t.BC h hz])) t.nC
    set W := connectedComponentIn (H ∪ A ∪ B)ᶜ w with hW
    have hWF : Disjoint W F := by
      rw [eAB]; exact Disjoint.union_right (disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz) hwC.symm
    have hWB := touch_second t.clAB t.sA t.nB t.BH t.AB hw
    have hWA : (closure W ∩ A).Nonempty := by
      have h2 := touch_second (H := H) (A := B) (B := A) (by have := t.clAB; rwa [union_right_comm] at this) t.sB t.nA t.AH t.AB.symm (w := w) (by rw [union_right_comm]; exact hw)
      rwa [union_right_comm] at h2
    have hzW : z₀ ∉ W := fun h => hu (hWA.mono (inter_subset_inter_left _ (closure_mono (isPreconnected_connectedComponentIn.subset_connectedComponentIn h fun z hz hzF => disjoint_left.1 hWF hz hzF))))
    refine ⟨w, .inl ⟨hw, W, rfl, hzW, ?_, fin hDB W isPreconnected_connectedComponentIn hWB hWF⟩⟩
    refine disjoint_left.2 fun z hz hz' => hzW ?_
    rw [hW, connectedComponentIn_eq hz, ← connectedComponentIn_eq hz']; exact mem_connectedComponentIn bAB
  · -- `D` is a component off `A` and `B`
    have h1 : outer (H ∪ A ∪ B) z₀ ⊆ D := by
      have := component_of_not_touch (F := H ∪ A ∪ B) (A := C) (eAB ▸ t.cl) (eAB ▸ t.base) (by rw [← eAB]; exact hu) isPreconnected_connectedComponentIn (outer_disjoint (F := H ∪ A ∪ B) (z₀ := z₀)) (mem_connectedComponentIn bAB)
      rwa [← eAB] at this
    have hDB : (closure D ∩ B).Nonempty := (touch_second t.clAB t.sA t.nB t.BH t.AB bAB).mono (inter_subset_inter_left _ (closure_mono h1))
    obtain ⟨w, hw, hwA⟩ := exists_other t.sepBC t.cA (disjoint_left.2 (by
      rintro z hz ((h | h) | h); exacts [disjoint_left.1 t.AH hz h, disjoint_left.1 t.AB hz h, disjoint_left.1 t.AC hz h])) t.nA
    set W := connectedComponentIn (H ∪ B ∪ C)ᶜ w with hW
    have hWF : Disjoint W F := by
      rw [eBC]; exact Disjoint.union_right (disjoint_left.2 fun z hz => connectedComponentIn_subset _ _ hz) hwA.symm
    have hWC := touch_second t.clBC t.sB t.nC t.CH t.BC hw
    have hWB : (closure W ∩ B).Nonempty := by
      have h2 := touch_second (H := H) (A := C) (B := B) (by have := t.clBC; rwa [union_right_comm] at this) t.sC t.nB t.BH t.BC.symm (w := w) (by rw [union_right_comm]; exact hw)
      rwa [union_right_comm] at h2
    have hWD : Disjoint W D := by
      by_contra hno
      have h3 := subset_of_meets (y := z₀) isPreconnected_connectedComponentIn hWF (not_disjoint_iff_nonempty_inter.1 hno)
      exact hu (hWC.mono (inter_subset_inter_left _ (closure_mono h3)))
    exact ⟨w, .inr ⟨hw, W, rfl, fun h => disjoint_left.1 hWD h hzD, hWD.mono_right h1, fin hDB W isPreconnected_connectedComponentIn hWB hWF⟩⟩

/-- **A component off three bridges does not come near all of them.** -/
theorem not_touch_all {K₁ K₂ : Set ℂ} {T : Fin 3 → Set ℂ} {k : ℂ} (h1 : IsCompact K₁) (h2 : IsCompact K₂) (hKK : Disjoint K₁ K₂) (n1 : K₁.Nonempty) (n2 : K₂.Nonempty) (hTc : ∀ i, IsCompact (T i ∪ (K₁ ∪ K₂))) (hTp : ∀ i, IsPreconnected (T i ∪ (K₁ ∪ K₂)))
    (hT : ∀ i, IsPreconnected (T i)) (hTH : ∀ i, Disjoint (T i) (K₁ ∪ K₂)) (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hk : k ∉ K₁ ∪ K₂ ∪ ⋃ i, T i) (htouch : ∀ j, (closure (connectedComponentIn (K₁ ∪ K₂ ∪ ⋃ i, T i)ᶜ k) ∩ T j).Nonempty) : False := by
  set D := connectedComponentIn (K₁ ∪ K₂ ∪ ⋃ i, T i)ᶜ k with hD
  have hkD : k ∈ D := mem_connectedComponentIn hk
  have hX : ∀ j, ∃ X, IsOpen X ∧ IsPreconnected X ∧ D ∪ T j ⊆ X ∧ Disjoint X (⋃ i ∈ {i : Fin 3 | i ≠ j}, (T i ∪ (K₁ ∪ K₂))) := by
    intro j
    refine exists_open_connected (union_touch isPreconnected_connectedComponentIn (hT j) (htouch j)) (Set.Finite.isClosed_biUnion (toFinite _) fun i _ => (hTc i).isClosed) (disjoint_left.2 ?_)
    rintro z hz hz'
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
    rcases hz with hz | hz
    · exact connectedComponentIn_subset _ _ hz (hzi.elim (fun h => .inr (mem_iUnion.2 ⟨i, h⟩)) .inl)
    · exact hzi.elim (fun h => disjoint_left.1 (hdis i j hi) h hz) (disjoint_left.1 (hTH j) hz)
  choose X hXo hXc hXs hXd using hX
  refine not_three_bridges (E := fun i => T i ∪ (K₁ ∪ K₂)) (k := k) h1 h2 hKK n1 n2 hTc hTp (fun _ => subset_union_right) hXo hXc (fun j => hXs j (.inl hkD)) (fun j z hz => hXs j (.inr (hz.1.resolve_right hz.2))) fun i j hij => ?_
  exact (hXd j).mono_right fun z hz => mem_iUnion₂.2 ⟨i, hij, hz⟩

/-! ### Systems of arcs -/

/-- Disjoint arcs between holes, of different classes. -/
structure ClassSystem {α : Type*} (K : Fin n → Set ℂ) (z₀ : ℂ) (T : α → Set ℂ) (l r : α → Fin n) : Prop where
  lt : ∀ a, l a < r a
  conn : ∀ a, IsPreconnected (T a)
  left : ∀ a, (closure (T a) ∩ K (l a)).Nonempty
  right : ∀ a, (closure (T a) ∩ K (r a)).Nonempty
  compact : ∀ a, IsCompact (T a ∪ (K (l a) ∪ K (r a)))
  off : ∀ a k, Disjoint (T a) (K k)
  disj : ∀ a b, a ≠ b → Disjoint (T a) (T b)
  base : ∀ a, z₀ ∉ T a
  single : ∀ a b, a ≠ b → l a = l b → r a = r b → IsPreconnected (K (l a) ∪ K (r a) ∪ T a)ᶜ
  hole : ∀ a b, a ≠ b → l a = l b → r a = r b → ∀ w ∉ K (l a) ∪ K (r a) ∪ T a ∪ T b, z₀ ∈ connectedComponentIn (K (l a) ∪ K (r a) ∪ T a ∪ T b)ᶜ w ∨ ∃ k, k ≠ l a ∧ k ≠ r a ∧ (K k ∩ connectedComponentIn (K (l a) ∪ K (r a) ∪ T a ∪ T b)ᶜ w).Nonempty

/-- The holes of a compact plane domain. -/
structure Holes (K : Fin n → Set ℂ) (z₀ : ℂ) : Prop where
  compact : ∀ i, IsCompact (K i)
  nonempty : ∀ i, (K i).Nonempty
  conn : ∀ i, IsPreconnected (K i)
  full : ∀ i, IsPreconnected (K i)ᶜ
  disj : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  base : ∀ i, z₀ ∉ K i

namespace ClassSystem

variable {α : Type*} {T : α → Set ℂ} {l r : α → Fin n} (S : ClassSystem K z₀ T l r) (hK : Holes K z₀)
include S

lemma nonempty (a : α) : (T a).Nonempty := by
  by_contra h
  have := S.left a
  rw [not_nonempty_iff_eq_empty.1 h, closure_empty, empty_inter] at this
  exact not_nonempty_empty this

include hK

lemma conn_left (a : α) : IsPreconnected (T a ∪ K (l a)) := union_touch (S.conn a) (hK.conn _) (S.left a)
lemma conn_right (a : α) : IsPreconnected (T a ∪ K (r a)) := union_touch (S.conn a) (hK.conn _) (S.right a)

lemma conn_both (a : α) : IsPreconnected (T a ∪ (K (l a) ∪ K (r a))) := by
  obtain ⟨t, ht⟩ := S.nonempty a
  have := (S.conn_left hK a).union t (mem_union_left _ ht) (mem_union_left _ ht) (S.conn_right hK a)
  rwa [← union_union_distrib_left] at this

/-- Two parallel arcs with their holes. -/
lemma isRing {a b : α} (h1 : l a = l b) (h2 : r a = r b) : IsRing K z₀ {l a, r a} (K (l a) ∪ K (r a) ∪ T a ∪ T b) := by
  have e : K (l a) ∪ K (r a) ∪ T a ∪ T b = (T a ∪ (K (l a) ∪ K (r a))) ∪ (T b ∪ (K (l b) ∪ K (r b))) := by rw [← h1, ← h2]; ext z; simp only [mem_union]; tauto
  obtain ⟨x, hx⟩ := hK.nonempty (l a)
  refine ⟨by rw [e]; exact (S.compact a).union (S.compact b), ?_, ⟨x, .inl (.inl (.inl hx))⟩, ?_, ?_, ?_⟩
  · rw [e]; exact (S.conn_both hK a).union x (.inr (.inl hx)) (.inr (.inl (h1 ▸ hx))) (S.conn_both hK b)
  · rintro (((h | h) | h) | h)
    exacts [hK.base _ h, hK.base _ h, S.base _ h, S.base _ h]
  · intro v hv
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact fun z hz => .inl (.inl (.inl hz))
    · rw [Finset.mem_singleton.1 hv]; exact fun z hz => .inl (.inl (.inr hz))
  · intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    exact (((hK.disj _ _ hk.1).union_right (hK.disj _ _ hk.2)).union_right (S.off a k).symm).union_right (S.off b k).symm

lemma isClosed_ring {a b : α} (h1 : l a = l b) (h2 : r a = r b) : IsClosed (K (l a) ∪ K (r a) ∪ T a ∪ T b) := (S.isRing hK h1 h2).compact.isClosed

lemma separate {a b : α} (hab : a ≠ b) (h1 : l a = l b) (h2 : r a = r b) : ¬ IsPreconnected (K (l a) ∪ K (r a) ∪ T a ∪ T b)ᶜ := by
  rw [union_assoc (K (l a) ∪ K (r a))]
  exact two_arcs_separate (hK.compact _) (hK.compact _) (hK.nonempty _) (hK.nonempty _) (hK.disj _ _ (S.lt a).ne) (S.compact a) (by rw [h1, h2]; exact S.compact b) (S.conn_both hK a) (by rw [h1, h2]; exact S.conn_both hK b) (S.disj a b hab)

/-- Parallel arcs enclose something. -/
lemma enc_nonempty {a b : α} (hab : a ≠ b) (h1 : l a = l b) (h2 : r a = r b) : (enc K z₀ {l a, r a} (K (l a) ∪ K (r a) ∪ T a ∪ T b)).Nonempty := by
  have hR := S.isRing hK h1 h2
  obtain ⟨w, hw, hd⟩ := exists_other (T := {z₀}) (S.separate hK hab h1 h2) isPreconnected_singleton (disjoint_singleton_left.2 hR.base) (singleton_nonempty _)
  obtain ⟨k, k1, k2, x, hx, hxw⟩ := (S.hole a b hab h1 h2 w hw).resolve_left (disjoint_singleton_left.1 hd)
  have hkV : k ∉ ({l a, r a} : Finset (Fin n)) := by simp [k1, k2]
  refine ⟨k, mem_enc.2 ⟨hkV, disjoint_left.2 fun y hy hy' => disjoint_singleton_left.1 hd ?_⟩⟩
  have h3 := subset_of_meets (hK.conn k) (hR.off k hkV) ⟨x, hx, hxw⟩ hy
  rw [connectedComponentIn_eq h3, ← connectedComponentIn_eq hy']; exact mem_connectedComponentIn hR.base

/-- **Different arcs enclose different sets with the same first arc.** -/
theorem enc_ne {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (l1 : l a = l b) (r1 : r a = r b) (l2 : l a = l c) (r2 : r a = r c) :
    enc K z₀ {l a, r a} (K (l a) ∪ K (r a) ∪ T a ∪ T b) ≠ enc K z₀ {l a, r a} (K (l a) ∪ K (r a) ∪ T a ∪ T c) := by
  have hoffH : ∀ d : α, Disjoint (T d) (K (l a) ∪ K (r a)) := fun d => (S.off d _).union_right (S.off d _)
  have hone : ∀ d : α, a ≠ d → l a = l d → r a = r d → IsPreconnected (K (l a) ∪ K (r a) ∪ T d)ᶜ := fun d h h1 h2 => by rw [h1, h2]; exact S.single d a h.symm h1.symm h2.symm
  have hzH : z₀ ∉ K (l a) ∪ K (r a) := fun h => h.elim (hK.base _) (hK.base _)
  have hcomp : ∀ d : α, l a = l d → r a = r d → IsCompact (T d ∪ (K (l a) ∪ K (r a))) := fun d h1 h2 => by rw [h1, h2]; exact S.compact d
  have hconn : ∀ d : α, l a = l d → r a = r d → IsPreconnected (T d ∪ (K (l a) ∪ K (r a))) := fun d h1 h2 => by rw [h1, h2]; exact S.conn_both hK d
  -- one half
  have half : ∀ {b c : α}, a ≠ b → a ≠ c → b ≠ c → l a = l b → r a = r b → l a = l c → r a = r c →
      (¬ (closure (outer (K (l a) ∪ K (r a) ∪ (T a ∪ T b ∪ T c)) z₀) ∩ T a).Nonempty ∨ ¬ (closure (outer (K (l a) ∪ K (r a) ∪ (T a ∪ T b ∪ T c)) z₀) ∩ T c).Nonempty) →
      ∃ k, k ∈ enc K z₀ {l a, r a} (K (l a) ∪ K (r a) ∪ T a ∪ T b) ∧ k ∉ enc K z₀ {l a, r a} (K (l a) ∪ K (r a) ∪ T a ∪ T c) := by
    intro b c hab hac hbc l1 r1 l2 r2 hu
    have hBC : K (l a) ∪ K (r a) ∪ T b ∪ T c = K (l b) ∪ K (r b) ∪ T b ∪ T c := by rw [l1, r1]
    have hRab := S.isRing hK l1 r1
    have hRbc : IsRing K z₀ {l a, r a} (K (l a) ∪ K (r a) ∪ T b ∪ T c) := by rw [hBC, l1, r1]; exact S.isRing hK (l1.symm.trans l2) (r1.symm.trans r2)
    have t : Triple (K (l a) ∪ K (r a)) (T a) (T b) (T c) z₀ := by
      refine ⟨hRab.compact.isClosed, hRbc.compact.isClosed, ?_, S.conn a, S.conn b, S.conn c, S.nonempty a, S.nonempty b, S.nonempty c, hoffH a, hoffH b, hoffH c, S.disj a b hab, S.disj b c hbc, S.disj a c hac, S.single a b hab l1 r1, hone b hab l1 r1, hone c hac l2 r2,
        S.separate hK hab l1 r1, by rw [hBC]; exact S.separate hK hbc (l1.symm.trans l2) (r1.symm.trans r2), ?_⟩
      · have e : K (l a) ∪ K (r a) ∪ (T a ∪ T b ∪ T c) = (T a ∪ (K (l a) ∪ K (r a))) ∪ (T b ∪ (K (l a) ∪ K (r a))) ∪ (T c ∪ (K (l a) ∪ K (r a))) := by ext z; simp only [mem_union]; tauto
        rw [e]; exact (((hcomp a rfl rfl).union (hcomp b l1 r1)).union (hcomp c l2 r2)).isClosed
      · rintro (h | ((h | h) | h))
        exacts [hzH h, S.base _ h, S.base _ h, S.base _ h]
    -- a hole in the component
    have last : ∀ {P W : Set ℂ} {w : ℂ} {k : Fin n}, W = connectedComponentIn Pᶜ w → IsRing K z₀ {l a, r a} P → k ≠ l a → k ≠ r a → (K k ∩ W).Nonempty → Disjoint W (outer (K (l a) ∪ K (r a) ∪ T a ∪ T b) z₀) → W ⊆ outer (K (l a) ∪ K (r a) ∪ T a ∪ T c) z₀ →
        k ∈ enc K z₀ {l a, r a} (K (l a) ∪ K (r a) ∪ T a ∪ T b) ∧ k ∉ enc K z₀ {l a, r a} (K (l a) ∪ K (r a) ∪ T a ∪ T c) := by
      intro P W w k hW hP k1 k2 hkW d1 d2
      have hkV : k ∉ ({l a, r a} : Finset (Fin n)) := by simp [k1, k2]
      have h3 : K k ⊆ W := by rw [hW] at hkW ⊢; exact subset_of_meets (hK.conn k) (hP.off k hkV) hkW
      refine ⟨mem_enc.2 ⟨hkV, d1.mono_left h3⟩, fun h4 => ?_⟩
      obtain ⟨x, hx⟩ := hK.nonempty k
      exact disjoint_left.1 (mem_enc.1 h4).2 hx (d2 (h3 hx))
    obtain ⟨w, ⟨hw, W, hW, hz, d1, d2⟩ | ⟨hw, W, hW, hz, d1, d2⟩⟩ := t.exists_between hu
    · obtain ⟨k, k1, k2, hk⟩ := (S.hole a b hab l1 r1 w hw).resolve_left (hW ▸ hz)
      exact ⟨k, last hW hRab k1 k2 (hW ▸ hk) d1 d2⟩
    · obtain ⟨k, k1, k2, hk⟩ := (S.hole b c hbc (l1.symm.trans l2) (r1.symm.trans r2) w (by rw [← hBC]; exact hw)).resolve_left (by rw [← hBC, ← hW]; exact hz)
      rw [← hBC, ← hW] at hk
      exact ⟨k, last hW hRbc (l1 ▸ k1) (r1 ▸ k2) hk d1 d2⟩
  -- the component of `z₀` does not come near all three arcs
  have hmiss : ¬ ((closure (outer (K (l a) ∪ K (r a) ∪ (T a ∪ T b ∪ T c)) z₀) ∩ T a).Nonempty ∧ (closure (outer (K (l a) ∪ K (r a) ∪ (T a ∪ T b ∪ T c)) z₀) ∩ T b).Nonempty ∧ (closure (outer (K (l a) ∪ K (r a) ∪ (T a ∪ T b ∪ T c)) z₀) ∩ T c).Nonempty) := by
    rintro ⟨u1, u2, u3⟩
    set I : Fin 3 → Set ℂ := ![T a, T b, T c] with hI
    have hall : ∀ p : Set ℂ → Prop, p (T a) → p (T b) → p (T c) → ∀ i, p (I i) := fun p p1 p2 p3 i => by fin_cases i; exacts [p1, p2, p3]
    have e : ⋃ i, I i = T a ∪ T b ∪ T c := by
      ext z; simp [hI, Fin.exists_fin_succ, or_assoc]
    refine not_touch_all (T := I) (k := z₀) (hK.compact (l a)) (hK.compact (r a)) (hK.disj _ _ (S.lt a).ne) (hK.nonempty _) (hK.nonempty _) (hall (fun X => IsCompact (X ∪ (K (l a) ∪ K (r a)))) (hcomp a rfl rfl) (hcomp b l1 r1) (hcomp c l2 r2))
      (hall (fun X => IsPreconnected (X ∪ (K (l a) ∪ K (r a)))) (hconn a rfl rfl) (hconn b l1 r1) (hconn c l2 r2)) (hall IsPreconnected (S.conn a) (S.conn b) (S.conn c)) (hall (fun X => Disjoint X (K (l a) ∪ K (r a))) (hoffH a) (hoffH b) (hoffH c)) ?_ ?_ ?_
    · have d1 := S.disj a b hab
      have d2 := S.disj a c hac
      have d3 := S.disj b c hbc
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact d1 | exact d1.symm | exact d2 | exact d2.symm | exact d3 | exact d3.symm
    · rw [e]; rintro (h | ((h | h) | h))
      exacts [hzH h, S.base _ h, S.base _ h, S.base _ h]
    · rw [e]; exact hall (fun X => (closure (outer (K (l a) ∪ K (r a) ∪ (T a ∪ T b ∪ T c)) z₀) ∩ X).Nonempty) u1 u2 u3
  intro heq
  by_cases u1 : (closure (outer (K (l a) ∪ K (r a) ∪ (T a ∪ T b ∪ T c)) z₀) ∩ T a).Nonempty
  · by_cases u3 : (closure (outer (K (l a) ∪ K (r a) ∪ (T a ∪ T b ∪ T c)) z₀) ∩ T c).Nonempty
    · -- it misses the second one
      obtain ⟨k, k1, k2⟩ := half hac hab hbc.symm l2 r2 l1 r1 (.inr (by rw [union_right_comm (T a) (T c)]; exact fun u2 => hmiss ⟨u1, u2, u3⟩))
      exact k2 (heq ▸ k1)
    · obtain ⟨k, k1, k2⟩ := half hab hac hbc l1 r1 l2 r2 (.inr u3)
      exact k2 (heq ▸ k1)
  · obtain ⟨k, k1, k2⟩ := half hab hac hbc l1 r1 l2 r2 (.inl u1)
    exact k2 (heq ▸ k1)

/-- How two pairs of parallel arcs between different pairs of holes lie. -/
lemma cross {a b c d : α} (h1 : l a = l b) (h2 : r a = r b) (h3 : l c = l d) (h4 : r c = r d) (hne : ¬ (l a = l c ∧ r a = r c)) :
    IsPreconnected ((K (l c) ∪ K (r c) ∪ T c ∪ T d) \ (K (l a) ∪ K (r a) ∪ T a ∪ T b)) ∧ IsPreconnected ((K (l a) ∪ K (r a) ∪ T a ∪ T b) ∩ (K (l c) ∪ K (r c) ∪ T c ∪ T d))ᶜ := by
  have hR := S.isRing hK h1 h2
  have hR' := S.isRing hK h3 h4
  set F := K (l a) ∪ K (r a) ∪ T a ∪ T b with hF
  have hTc : Disjoint (T c) F := ((((S.off c _).union_right (S.off c _)).union_right (S.disj c a (by rintro rfl; exact hne ⟨rfl, rfl⟩))).union_right (S.disj c b (by rintro rfl; exact hne ⟨h1, h2⟩)))
  have hTd : Disjoint (T d) F := ((((S.off d _).union_right (S.off d _)).union_right (S.disj d a (by rintro rfl; exact hne ⟨h3.symm, h4.symm⟩))).union_right (S.disj d b (by rintro rfl; exact hne ⟨h1.trans h3.symm, h2.trans h4.symm⟩)))
  -- the holes of the second pair
  have hin : ∀ k, k ∈ ({l a, r a} : Finset (Fin n)) → K k ⊆ F := hR.inside
  have hout : ∀ k, k ∉ ({l a, r a} : Finset (Fin n)) → Disjoint (K k) F := hR.off
  by_cases p1 : l c ∈ ({l a, r a} : Finset (Fin n))
  · by_cases p2 : r c ∈ ({l a, r a} : Finset (Fin n))
    · exfalso
      simp only [Finset.mem_insert, Finset.mem_singleton] at p1 p2
      have q1 := S.lt a
      have q2 := S.lt c
      rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
      · rw [p1, p2] at q2; exact lt_irrefl _ q2
      · exact hne ⟨p1.symm, p2.symm⟩
      · rw [p1, p2] at q2; exact absurd q1 (not_lt.2 q2.le)
      · rw [p1, p2] at q2; exact lt_irrefl _ q2
    · obtain ⟨x, hx⟩ := hK.nonempty (r c)
      obtain ⟨e, e'⟩ := diff_four (hin _ p1) (hout _ p2) hTc hTd
      rw [e, e']
      exact ⟨(S.conn_right hK c).union x (mem_union_right _ hx) (mem_union_right _ hx) (by rw [h4]; exact S.conn_right hK d), hK.full _⟩
  · by_cases p2 : r c ∈ ({l a, r a} : Finset (Fin n))
    · obtain ⟨x, hx⟩ := hK.nonempty (l c)
      obtain ⟨e, e'⟩ := diff_four (hin _ p2) (hout _ p1) hTc hTd
      rw [union_comm (K (r c))] at e e'
      rw [e, e']
      exact ⟨(S.conn_left hK c).union x (mem_union_right _ hx) (mem_union_right _ hx) (by rw [h3]; exact S.conn_left hK d), hK.full _⟩
    · have hd : Disjoint (K (l c) ∪ K (r c) ∪ T c ∪ T d) F := (((hout _ p1).union_left (hout _ p2)).union_left hTc).union_left hTd
      rw [hd.sdiff_eq_left, inter_comm, hd.inter_eq, compl_empty]
      exact ⟨hR'.conn, isPreconnected_univ⟩

/-- **The number of arcs is linear in the number of holes**: at most the number of the pairs of holes that are joined, and `2 n`. -/
theorem card_le [Fintype α] : Fintype.card α ≤ (Finset.univ.image fun a => (l a, r a)).card + 2 * n := by
  classical
  set P := Finset.univ.image fun a => (l a, r a) with hP
  -- one arc for every pair
  have hex : ∀ p : Fin n × Fin n, ∃ o : Option α, (∀ a, o = some a → (l a, r a) = p) ∧ (p ∈ P → ∃ a, o = some a) := by
    intro p
    by_cases h : p ∈ P
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h
      exact ⟨some a, fun b hb => by rw [← Option.some.inj hb]; exact ha, fun _ => ⟨a, rfl⟩⟩
    · exact ⟨none, fun b hb => absurd hb (Option.some_ne_none b).symm, fun h' => absurd h' h⟩
  choose β h1 h2 using hex
  have hmem : ∀ a, (l a, r a) ∈ P := fun a => Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩
  choose γ hγ using fun a => h2 _ (hmem a)
  have hγl : ∀ a, l (γ a) = l a ∧ r (γ a) = r a := fun a => Prod.mk.inj (h1 _ _ (hγ a))
  have hγe : ∀ a b, l a = l b → r a = r b → γ a = γ b := fun a b e1 e2 => by
    have h3 := hγ a
    rw [e1, e2, hγ b] at h3
    exact (Option.some.inj h3).symm
  -- the other arcs
  set N := Finset.univ.filter fun a => a ≠ γ a with hN
  set φ : α → Finset (Fin n) := fun a => enc K z₀ {l (γ a), r (γ a)} (K (l (γ a)) ∪ K (r (γ a)) ∪ T (γ a) ∪ T a) with hφ
  have hpair : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → (φ a).NestedOrDisjoint (φ b) ∧ φ a ≠ φ b := by
    intro a ha b hb hab
    have ha' : a ≠ γ a := (Finset.mem_filter.1 ha).2
    have hb' : b ≠ γ b := (Finset.mem_filter.1 hb).2
    obtain ⟨a1, a2⟩ := hγl a
    obtain ⟨b1, b2⟩ := hγl b
    by_cases hs : l a = l b ∧ r a = r b
    · have e := hγe a b hs.1 hs.2
      have c1 : l (γ a) = l b := a1.trans hs.1
      have c2 : r (γ a) = r b := a2.trans hs.2
      have hne : φ a ≠ φ b := by
        simp only [hφ]; rw [← e]
        exact S.enc_ne hK ha'.symm (by rw [e]; exact hb'.symm) hab a1 a2 c1 c2
      refine ⟨?_, hne⟩
      simp only [hφ]; rw [← e]
      have hTab := S.disj a b hab
      have hga := S.disj a (γ a) ha'
      have hgb : Disjoint (T b) (T (γ a)) := by rw [e]; exact S.disj b _ hb'
      have f1 := diff_last (((S.off b (l (γ a))).union_right (S.off b (r (γ a)))).union_right hgb) hTab.symm
      have f2 := diff_last (((S.off a (l (γ a))).union_right (S.off a (r (γ a)))).union_right hga) hTab
      have f3 : (K (l (γ a)) ∪ K (r (γ a)) ∪ T (γ a) ∪ T a) ∩ (K (l (γ a)) ∪ K (r (γ a)) ∪ T (γ a) ∪ T b) = K (l (γ a)) ∪ K (r (γ a)) ∪ T (γ a) := by
        rw [← union_inter_distrib_left, hTab.inter_eq, union_empty]
      exact (IsRing.laminar hK.nonempty (S.isRing hK a1 a2) (S.isRing hK c1 c2) (by rw [f1]; exact S.conn b) (by rw [f2]; exact S.conn a) (by rw [f3]; exact S.single _ a ha'.symm a1 a2)).1
    · have hs' : ¬ (l (γ a) = l (γ b) ∧ r (γ a) = r (γ b)) := by rw [a1, a2, b1, b2]; exact hs
      obtain ⟨x1, x2⟩ := S.cross hK a1 a2 b1 b2 hs'
      obtain ⟨x3, -⟩ := S.cross hK b1 b2 a1 a2 fun h => hs' ⟨h.1.symm, h.2.symm⟩
      obtain ⟨y1, y2⟩ := IsRing.laminar hK.nonempty (S.isRing hK a1 a2) (S.isRing hK b1 b2) x1 x3 x2
      refine ⟨y1, y2 ?_ ?_ (S.enc_nonempty hK ha'.symm a1 a2)⟩
      · rw [Finset.card_pair (S.lt _).ne, Finset.card_pair (S.lt _).ne]
      · intro e
        apply hs'
        have u1 : l (γ a) ∈ ({l (γ b), r (γ b)} : Finset (Fin n)) := by rw [← e]; simp
        have u2 : r (γ a) ∈ ({l (γ b), r (γ b)} : Finset (Fin n)) := by rw [← e]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at u1 u2
        have q1 := S.lt (γ a)
        have q2 := S.lt (γ b)
        rcases u1 with u1 | u1 <;> rcases u2 with u2 | u2
        · rw [u1, u2] at q1; exact absurd q1 (lt_irrefl _)
        · exact ⟨u1, u2⟩
        · rw [u1, u2] at q1; exact absurd q2 (not_lt.2 q1.le)
        · rw [u1, u2] at q1; exact absurd q1 (lt_irrefl _)
  have hinj : InjOn φ (N : Set α) := fun a ha b hb e => by
    by_contra hab; exact (hpair a ha b hb hab).2 e
  have hNc : N.card ≤ 2 * n := by
    rw [← Finset.card_image_of_injOn hinj]
    refine (Graph.card_laminar_le Finset.univ (N.image φ) (fun A hA B hB => ?_) fun A hA => ?_).trans (by simp)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hB
      by_cases h : a = b
      · rw [h]; exact .inl (Finset.Subset.refl _)
      · exact (hpair a ha b hb h).1
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hA
      exact ⟨S.enc_nonempty hK (Finset.mem_filter.1 ha).2.symm (hγl a).1 (hγl a).2, Finset.subset_univ _⟩
  -- the arcs that were chosen
  have hrest : (Finset.univ.filter fun a => ¬ a ≠ γ a).card ≤ P.card := by
    refine Finset.card_le_card_of_injOn (fun a => (l a, r a)) (fun a _ => hmem a) fun a ha b hb e => ?_
    have h3 : a = γ a := not_not.1 (Finset.mem_filter.1 ha).2
    have h4 : b = γ b := not_not.1 (Finset.mem_filter.1 hb).2
    rw [h3, h4]; exact hγe a b (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have h5 : N.card + (Finset.univ.filter fun a => ¬ a ≠ γ a).card = Fintype.card α := by
    rw [hN, ← Finset.card_univ]
    convert Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (fun a => a ≠ γ a)
  omega

end ClassSystem

end MLC.Plane
