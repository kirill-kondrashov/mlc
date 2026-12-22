import Mlc.Research.Wave.WV2Shrink
import Mlc.Research.LevelGeometry

/-!
# Models of the virtual fragment of the programme (V.9)

The virtual fragment of `ProgrammeInput` is the five lemmas VT1 (`VirtualTeichmuller`), VD1
(`VirtualDichotomy`), VG2 (`VirtualJumpCap`), VD2 (`VirtualLinearDichotomy`) and VT
(`VirtualTransfer`) about a dictionary `Geometry`. This module audits them for vacuity and for
mis-targeting by building explicit dictionaries.

* **The statements are consistent, with a non-empty virtual class.** For a set of parameters `Cb`
  (virtual bounded type) and `Cn` (virtual near-neutral) at which `M` has shrinking connected nests,
  `modelGeometry Cb Cn` gives them the towers `constTower` (relative period `2`, width `1`) and
  `growTower` (relative periods `k + 2`, width `1`), and satisfies all five lemmas
  (`exists_virtual_model`). The towers are bounded, so the dichotomies hold with the trivial
  amplification, VT1 holds with `A = Δ = 1`, and the cap holds with the ceiling `1`. None of
  VT1, VD1, VG2, VD2 is contradictory with the others or with a non-empty virtual class.
* **Non-vacuity needs a local connectivity input** (`virtualFragment_nonvacuous_iff`): for a
  boundary parameter `c₀` of `M`, some dictionary satisfies the five lemmas and gives `c₀` a virtual
  class if and only if `M` has a shrinking connected nest at `c₀`. Indeed VT1, VD1, VG2 and VD2 give
  a bound on the virtual tower (`Geometry.virtual_hasBound`), and with the bound Lemma VT is the
  existence of the nest (`virtualTransfer_iff_shrinking`). So the five lemmas can be shown to be
  non-vacuous at a given parameter only by proving MLC there.
* **Lemma VT does not localize the difficulty** (`mlc_iff_virtualModel`): MLC is equivalent to
  the existence of a dictionary that makes every boundary parameter virtual and satisfies the five
  lemmas. The partition of the boundary into virtual and other classes is a choice of the
  dictionary, and the tower lemmas VT1, VD1, VG2, VD2 hold for constant towers; the whole content
  sits in Lemma VT and in the faithfulness of the dictionary.
* **VG2 is the conclusion** (`jumpCap_iff_aPrioriBounds`): for a tower of unbounded relative
  periods with the linear dichotomy, a cap on the jumps at the levels of large period is equivalent
  to a priori bounds. So VG2 is not a step towards a priori bounds that is independent of them.

What is not proved: that the true dictionary (the towers of `f_c`) satisfies any of the lemmas.
The models show that the statements are well posed, not that they are true of the dynamics.
-/

namespace MLC.Research.WV2

open MLC.Research Set

noncomputable section

/-! ### Two towers with constant width -/

/-- The tower with relative period `2` at every level and width `1`. -/
def constTower : WidthTower where
  rel := fun _ => 2
  two_le := fun _ => le_rfl
  kind := fun _ => LevelKind.satellite
  width := fun _ => 1
  width_pos := fun _ => one_pos

/-- The tower with relative periods `k + 2` (unbounded) and width `1`. -/
def growTower : WidthTower where
  rel := fun k => k + 2
  two_le := fun k => by omega
  kind := fun _ => LevelKind.satellite
  width := fun _ => 1
  width_pos := fun _ => one_pos

section ConstantWidth

variable (T : WidthTower) (h1 : ∀ k, T.width k = 1)
include h1

theorem expGrowth_of_width_one : T.ExpGrowth :=
  ⟨1, 1, one_pos, fun k => by simp [h1]⟩

theorem linearDichotomy_of_width_one : T.LinearDichotomy := by
  intro C _
  refine ⟨1, one_pos, 1, zero_le_one, fun k n => Or.inl ?_⟩
  unfold WidthTower.Amplifies
  simp [h1]

theorem dichotomy_of_width_one : T.Dichotomy := (linearDichotomy_of_width_one T h1).toDichotomy

theorem largePeriodJumpCap_of_width_one (P₀ : ℕ) : T.LargePeriodJumpCap P₀ 1 1 := by
  intro m _ _
  simp [h1]

end ConstantWidth

/-! ### The dictionary -/

open Classical in
/-- The class of the model: `Cb` virtual bounded, `Cn` virtual near-neutral, and finite
elsewhere. -/
def modelCls (Cb Cn : Set ℂ) (c : ℂ) : BoundaryClass :=
  if c ∈ Cb then .virtualBounded else if c ∈ Cn then .virtualNearNeutral else .finite

open Classical in
/-- The virtual tower of the model. -/
def modelVtower (Cb Cn : Set ℂ) (c : ℂ) : Option WidthTower :=
  if c ∈ Cb then some constTower else if c ∈ Cn then some growTower else none

lemma modelCls_of_mem_b {Cb Cn : Set ℂ} {c : ℂ} (h : c ∈ Cb) :
    modelCls Cb Cn c = .virtualBounded := by
  classical
  unfold modelCls
  rw [ite_eq_left h]

lemma modelCls_of_mem_n {Cb Cn : Set ℂ} {c : ℂ} (hb : c ∉ Cb) (hn : c ∈ Cn) :
    modelCls Cb Cn c = .virtualNearNeutral := by
  classical
  unfold modelCls
  rw [ite_eq_right hb, ite_eq_left hn]

lemma modelCls_of_not_mem {Cb Cn : Set ℂ} {c : ℂ} (hb : c ∉ Cb) (hn : c ∉ Cn) :
    modelCls Cb Cn c = .finite := by
  classical
  unfold modelCls
  rw [ite_eq_right hb, ite_eq_right hn]

lemma modelVtower_of_mem_b {Cb Cn : Set ℂ} {c : ℂ} (h : c ∈ Cb) :
    modelVtower Cb Cn c = some constTower := by
  classical
  unfold modelVtower
  rw [ite_eq_left h]

lemma modelVtower_of_mem_n {Cb Cn : Set ℂ} {c : ℂ} (hb : c ∉ Cb) (hn : c ∈ Cn) :
    modelVtower Cb Cn c = some growTower := by
  classical
  unfold modelVtower
  rw [ite_eq_right hb, ite_eq_left hn]

lemma mem_of_modelCls_virtualBounded {Cb Cn : Set ℂ} {c : ℂ}
    (h : modelCls Cb Cn c = .virtualBounded) : c ∈ Cb := by
  classical
  by_contra hb
  by_cases hn : c ∈ Cn
  · rw [modelCls_of_mem_n hb hn] at h
    cases h
  · rw [modelCls_of_not_mem hb hn] at h
    cases h

lemma mem_of_modelCls_virtualNearNeutral {Cb Cn : Set ℂ} {c : ℂ}
    (h : modelCls Cb Cn c = .virtualNearNeutral) : c ∉ Cb ∧ c ∈ Cn := by
  classical
  by_cases hb : c ∈ Cb
  · rw [modelCls_of_mem_b hb] at h
    cases h
  · refine ⟨hb, ?_⟩
    by_contra hn
    rw [modelCls_of_not_mem hb hn] at h
    cases h

/-- **The model dictionary.** Parameters of `Cb` are of virtual bounded type with the tower
`constTower`, parameters of `Cn` are virtual near-neutral with the tower `growTower`; the ordinary
towers are absent. -/
def modelGeometry (Cb Cn : Set ℂ) : Geometry where
  cls := modelCls Cb Cn
  tower := fun _ => none
  vtower := modelVtower Cb Cn
  bounded_spec := fun c h => by
    classical
    by_cases hb : c ∈ Cb
    · rw [modelCls_of_mem_b hb] at h; cases h
    · by_cases hn : c ∈ Cn
      · rw [modelCls_of_mem_n hb hn] at h; cases h
      · rw [modelCls_of_not_mem hb hn] at h; cases h
  virtualBounded_spec := fun c h =>
    ⟨constTower, by rw [modelVtower_of_mem_b (mem_of_modelCls_virtualBounded h)], 2,
      fun _ => le_rfl⟩
  unboundedSatellite_spec := fun c h => by
    classical
    by_cases hb : c ∈ Cb
    · rw [modelCls_of_mem_b hb] at h; cases h
    · by_cases hn : c ∈ Cn
      · rw [modelCls_of_mem_n hb hn] at h; cases h
      · rw [modelCls_of_not_mem hb hn] at h; cases h

/-- Every virtual tower of the model has width `1`. -/
lemma modelGeometry_width {Cb Cn : Set ℂ} {c : ℂ} {T : WidthTower}
    (h : (modelGeometry Cb Cn).vtower c = some T) : ∀ k, T.width k = 1 := by
  classical
  intro k
  change modelVtower Cb Cn c = some T at h
  by_cases hb : c ∈ Cb
  · rw [modelVtower_of_mem_b hb] at h
    obtain rfl := Option.some.inj h
    rfl
  · by_cases hn : c ∈ Cn
    · rw [modelVtower_of_mem_n hb hn] at h
      obtain rfl := Option.some.inj h
      rfl
    · unfold modelVtower at h
      rw [ite_eq_right hb, ite_eq_right hn] at h
      cases h

/-- **The five virtual lemmas hold for the model**, if `M` has a shrinking connected nest at every
boundary parameter of `Cb ∪ Cn`. -/
theorem exists_virtual_model (Cb Cn : Set ℂ)
    (hnest : ∀ c ∈ Cb ∪ Cn, c ∈ MLC.Quadratic.MandelbrotSet →
      c ∉ interior MLC.Quadratic.MandelbrotSet → HasShrinkingNest MLC.Quadratic.MandelbrotSet c) :
    (∀ c, c ∈ Cb ∪ Cn → (modelGeometry Cb Cn).IsVirtual c) ∧
      (modelGeometry Cb Cn).VirtualTeichmuller ∧ (modelGeometry Cb Cn).VirtualDichotomy ∧
      (modelGeometry Cb Cn).VirtualJumpCap ∧ (modelGeometry Cb Cn).VirtualLinearDichotomy ∧
      (modelGeometry Cb Cn).VirtualTransfer := by
  classical
  refine ⟨fun c hc => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hb : c ∈ Cb
    · exact Or.inl (modelCls_of_mem_b hb)
    · exact Or.inr (modelCls_of_mem_n hb (hc.resolve_left hb))
  · intro c _ _ _ T hT _
    exact expGrowth_of_width_one T (modelGeometry_width hT)
  · intro c _ _ h
    have hb := mem_of_modelCls_virtualBounded (Cn := Cn) h
    exact ⟨constTower, modelVtower_of_mem_b hb,
      dichotomy_of_width_one constTower fun _ => rfl⟩
  · intro c _ _ h
    obtain ⟨hb, hn⟩ := mem_of_modelCls_virtualNearNeutral h
    exact ⟨growTower, modelVtower_of_mem_n hb hn, 0, 1, 1, one_pos,
      largePeriodJumpCap_of_width_one growTower (fun _ => rfl) 0⟩
  · intro c _ _ h
    obtain ⟨hb, hn⟩ := mem_of_modelCls_virtualNearNeutral h
    exact ⟨growTower, modelVtower_of_mem_n hb hn,
      linearDichotomy_of_width_one growTower fun _ => rfl⟩
  · refine (virtualTransfer_iff_shrinking _).2 ?_
    intro c hc hi hv B hB _
    refine hnest c ?_ hc hi
    rcases hv with h | h
    · exact Or.inl (mem_of_modelCls_virtualBounded h)
    · exact Or.inr (mem_of_modelCls_virtualNearNeutral h).2

/-- **The five virtual lemmas give a shrinking nest at a virtual parameter.** VT1, VD1, VG2 and VD2
bound the virtual tower (`Geometry.virtual_hasBound`), and Lemma VT turns the bound into a nest. -/
theorem hasShrinkingNest_of_virtual_fragment (G : Geometry) (hT1 : G.VirtualTeichmuller)
    (hD1 : G.VirtualDichotomy) (hG2 : G.VirtualJumpCap) (hD2 : G.VirtualLinearDichotomy)
    (hVT : G.VirtualTransfer) {c : ℂ} (hc : c ∈ MLC.Quadratic.MandelbrotSet)
    (hi : c ∉ interior MLC.Quadratic.MandelbrotSet) (hv : G.IsVirtual c) :
    HasShrinkingNest MLC.Quadratic.MandelbrotSet c := by
  obtain ⟨B, hB, hbd⟩ := G.virtual_hasBound hT1 hD1 hG2 hD2 hc hi hv
  exact (virtualTransfer_iff_shrinking G).1 hVT c hc hi hv B hB hbd

/-- **Non-vacuity of the virtual fragment at a parameter is local connectivity there.** For a
boundary parameter `c₀` of `M`, some dictionary satisfies VT1, VD1, VG2, VD2 and VT and gives `c₀` a
virtual class if and only if `M` has a shrinking connected nest at `c₀`. -/
theorem virtualFragment_nonvacuous_iff {c₀ : ℂ} (hc : c₀ ∈ MLC.Quadratic.MandelbrotSet)
    (hi : c₀ ∉ interior MLC.Quadratic.MandelbrotSet) :
    (∃ G : Geometry, G.IsVirtual c₀ ∧ G.VirtualTeichmuller ∧ G.VirtualDichotomy ∧
      G.VirtualJumpCap ∧ G.VirtualLinearDichotomy ∧ G.VirtualTransfer) ↔
      HasShrinkingNest MLC.Quadratic.MandelbrotSet c₀ := by
  constructor
  · rintro ⟨G, hv, hT1, hD1, hG2, hD2, hVT⟩
    exact hasShrinkingNest_of_virtual_fragment G hT1 hD1 hG2 hD2 hVT hc hi hv
  · intro h
    obtain ⟨hv, h1, h2, h3, h4, h5⟩ := exists_virtual_model {c₀} ∅ (fun c hc' _ _ => by
      rcases hc' with rfl | hc'
      · exact h
      · exact absurd hc' (Set.notMem_empty c))
    exact ⟨modelGeometry {c₀} ∅, hv c₀ (Or.inl rfl), h1, h2, h3, h4, h5⟩

/-- **Lemma VT does not localize the difficulty.** MLC is equivalent to the existence of a
dictionary that makes every boundary parameter of `M` virtual of bounded type and satisfies VT1,
VD1, VG2, VD2 and VT. -/
theorem mlc_iff_virtualModel :
    LocallyConnectedSpace MLC.Quadratic.MandelbrotSet ↔
      ∃ G : Geometry, (∀ c ∈ MLC.Quadratic.MandelbrotSet,
          c ∉ interior MLC.Quadratic.MandelbrotSet → G.IsVirtual c) ∧ G.VirtualTeichmuller ∧
        G.VirtualDichotomy ∧ G.VirtualJumpCap ∧ G.VirtualLinearDichotomy ∧ G.VirtualTransfer := by
  constructor
  · intro hM
    have hnest := locallyConnectedSpace_iff_hasShrinkingNest.1 hM
    obtain ⟨hv, h1, h2, h3, h4, h5⟩ := exists_virtual_model
      (MLC.Quadratic.MandelbrotSet \ interior MLC.Quadratic.MandelbrotSet) ∅ (fun c hc' hcM hci => by
        exact hnest c hcM)
    refine ⟨modelGeometry (MLC.Quadratic.MandelbrotSet \ interior MLC.Quadratic.MandelbrotSet) ∅,
      fun c hcM hci => hv c (Or.inl ⟨hcM, hci⟩), h1, h2, h3, h4, h5⟩
  · rintro ⟨G, hv, hT1, hD1, hG2, hD2, hVT⟩
    refine (locallyConnectedSpace_iff_pointwise _).2 fun x => ?_
    by_cases hx : x.1 ∈ interior MLC.Quadratic.MandelbrotSet
    · exact locallyConnectedAt_of_interior x.2 hx
    · exact (hasShrinkingNest_of_virtual_fragment G hT1 hD1 hG2 hD2 hVT x.2 hx
        (hv x.1 x.2 hx)).locallyConnectedAt x.2

/-! ### VG2 is the conclusion -/

/-- **For a tower of unbounded relative periods with the linear dichotomy, a cap on the jumps at the
levels of large period is equivalent to a priori bounds.** (A priori bounds give the cap with the
ceiling `B`; the cap and the dichotomy give a priori bounds by the record argument.) -/
theorem jumpCap_iff_aPrioriBounds (T : WidthTower) (hD : T.LinearDichotomy)
    (hU : ∀ P : ℕ, ∃ k, P < T.rel k) :
    (∃ (P₀ : ℕ) (C₀ B₀ : ℝ), 0 < C₀ ∧ T.LargePeriodJumpCap P₀ C₀ B₀) ↔ T.APrioriBounds := by
  constructor
  · rintro ⟨P₀, C₀, B₀, hC, hL⟩
    exact T.aPrioriBounds_of_unbounded_cap hL hD (T.exists_large_rel_ge hU P₀)
  · rintro ⟨B, hB⟩
    exact ⟨0, 1, B, one_pos, fun m _ _ => hB (m + 1)⟩

end

end MLC.Research.WV2
