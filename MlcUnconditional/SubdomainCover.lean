import MlcUnconditional.CrossingPieces
import MlcUnconditional.CoveringDomains
import MlcUnconditional.Preimages

/-!
# The part of the covering half plane over a smaller domain

For stage 7 of `docs/plans/bounded_satellites.md`; Section 11 of `docs/independent` (the stable system). No code of Kurik, no result of Jaswal.

The stable system is found with the widths of the arcs of a class that stay in a smaller domain `Y'`, for instance `Y' = D_t ∖ C` in `Y = D_0 ∖ C`. These arcs lift to the components of the preimage of `Y'` in the covering half plane of `Y`.

* `Escapes Y Y'`: every point of `Y ∖ Y'` is in a connected part of `Y ∖ Y'` that is not in a compact part of `Y`. This holds for `Y ∖ Y' = D_0 ∖ D_t`; a path that leaves every compact part is enough (`Escapes.of_path`).
* **`isSimplyConnected_part`**: then every component of the preimage of `Y'` is simply connected. A hole in it would be a compact set in the half plane that contains a component of the preimage of such a set.
* `exists_iso_part`: so it has conformal coordinates in the half plane.
-/

open Set Filter Topology Metric

namespace MLC.Waves

open MLC.Foundations.Riem MLC.Covering

/-- Every point of `Y` off `Y'` is in a connected set off `Y'` that is not in a compact part of `Y`. -/
def Escapes (Y Y' : Set ℂ) : Prop := ∀ w ∈ Y \ Y', ∃ H ⊆ Y \ Y', w ∈ H ∧ IsPreconnected H ∧ ∀ K ⊆ Y, IsCompact K → ¬ H ⊆ K

/-- A path that leaves every compact part is enough. -/
lemma Escapes.of_path {Y Y' : Set ℂ} (h : ∀ w ∈ Y \ Y', ∃ γ : ℝ → ℂ, ContinuousOn γ (Ico 0 1) ∧ γ 0 = w ∧ MapsTo γ (Ico 0 1) (Y \ Y') ∧ ∀ K ⊆ Y, IsCompact K → ∃ t ∈ Ico (0 : ℝ) 1, γ t ∉ K) : Escapes Y Y' := fun w hw => by
  obtain ⟨γ, g1, g2, g3, g4⟩ := h w hw
  refine ⟨γ '' Ico 0 1, image_subset_iff.2 g3, ⟨0, ⟨le_rfl, one_pos⟩, g2⟩, isPreconnected_Ico.image _ g1, fun K hK hKc hsub => ?_⟩
  obtain ⟨t, ht, h1⟩ := g4 K hK hKc
  exact h1 (hsub ⟨t, ht, rfl⟩)

/-- The component of `z₀` in the preimage of `Y'`. -/
noncomputable def part (Q : ℂ → ℂ) (Y' : Set ℂ) (z₀ : ℂ) : Set ℂ := connectedComponentIn (upper ∩ Q ⁻¹' Y') z₀

variable {P : ℂ → ℂ} {Y Y' : Set ℂ} {z₀ : ℂ}

lemma isOpen_over (hP : IsDiscCov P (ball 0 1) Y) (hY' : IsOpen Y') : IsOpen (upper ∩ (P ∘ uncayley) ⁻¹' Y') :=
  hP.halfPlane.1.continuousOn.isOpen_inter_preimage isOpen_upper hY'

lemma part_subset {Q : ℂ → ℂ} : part Q Y' z₀ ⊆ upper ∩ Q ⁻¹' Y' := connectedComponentIn_subset _ _

lemma isOpen_part (hP : IsDiscCov P (ball 0 1) Y) (hY' : IsOpen Y') : IsOpen (part (P ∘ uncayley) Y' z₀) := (isOpen_over hP hY').connectedComponentIn

/-- Images of open sets under the covering are open. -/
lemma isOpen_image_cover (hP : IsDiscCov P (ball 0 1) Y) {U : Set ℂ} (hU : IsOpen U) (hUu : U ⊆ upper) : IsOpen ((P ∘ uncayley) '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := (((hP.halfPlane.1).analyticOnNhd isOpen_upper) z (hUu hz)).hasStrictDerivAt
  rw [← h1.map_nhds_eq (hP.halfPlane.2.2.1 z (hUu hz))]
  exact image_mem_map (hU.mem_nhds hz)

/-- **The components of the preimage of the smaller domain are simply connected.** -/
theorem isSimplyConnected_part (hP : IsDiscCov P (ball 0 1) Y) (hY : IsOpen Y) (hY' : IsOpen Y') (hesc : Escapes Y Y') (hz₀ : z₀ ∈ upper) (hz₀' : (P ∘ uncayley) z₀ ∈ Y') : IsSimplyConnected (part (P ∘ uncayley) Y' z₀) := by
  set Q := P ∘ uncayley with hQ
  set O := upper ∩ Q ⁻¹' Y' with hO
  set X := part Q Y' z₀ with hX
  have hOo : IsOpen O := isOpen_over hP hY'
  have hXo : IsOpen X := isOpen_part hP hY'
  have hXu : X ⊆ upper := part_subset.trans inter_subset_left
  have hXc : IsConnected X := isConnected_connectedComponentIn_iff.2 ⟨hz₀, hz₀'⟩
  refine TauCeti.isSimplyConnected_of_filledHull_subset hXo hXc fun z hz => ?_
  by_contra hzX
  set B := connectedComponentIn Xᶜ z with hB
  have hBb : Bornology.IsBounded B := hz
  have hzB : z ∈ B := mem_connectedComponentIn hzX
  have hBcl : IsClosed B := hXo.isClosed_compl.connectedComponentIn
  have hBc : IsCompact B := isCompact_of_isClosed_isBounded hBcl hBb
  have hBX : ∀ {S : Set ℂ}, IsPreconnected S → Disjoint S X → (S ∩ B).Nonempty → S ⊆ B := fun {S} hS hd ⟨w, hw, hwB⟩ => by
    rw [hB, connectedComponentIn_eq hwB]
    exact hS.subset_connectedComponentIn hw fun a ha => disjoint_left.1 hd ha
  -- the hole is in the half plane
  have hBu : B ⊆ upper := fun w hw => by
    by_contra hwu
    have h1 : {z : ℂ | z.im ≤ 0} ⊆ B := hBX (convex_halfSpace_im_le 0).isPreconnected (disjoint_left.2 fun a (ha : a.im ≤ 0) haX => absurd (hXu haX : 0 < a.im) (not_lt.2 ha)) ⟨w, (not_lt.1 hwu : w.im ≤ 0), hw⟩
    obtain ⟨R, hR⟩ := hBb.exists_norm_le
    have h2 := hR ((|R| + 1 : ℝ) : ℂ) (h1 (by simp))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    linarith [le_abs_self R]
  -- a point of the hole over `Y ∖ Y'`
  obtain ⟨w, hwB, hwY⟩ : ∃ w ∈ B, Q w ∉ Y' := by
    by_cases hzY : Q z ∈ Y'
    swap
    · exact ⟨z, hzB, hzY⟩
    set X' := connectedComponentIn O z with hX'
    have hzO : z ∈ O := ⟨hBu hzB, hzY⟩
    have hX'B : X' ⊆ B := hBX isPreconnected_connectedComponentIn (disjoint_left.2 fun a ha haX => hzX (by
      have e : X' = X := (connectedComponentIn_eq ha).trans (connectedComponentIn_eq haX).symm
      rw [← e]; exact mem_connectedComponentIn hzO)) ⟨z, mem_connectedComponentIn hzO, hzB⟩
    have hX'o : IsOpen X' := hOo.connectedComponentIn
    have hne : (frontier X').Nonempty := by
      rw [nonempty_frontier_iff]
      refine ⟨⟨z, mem_connectedComponentIn hzO⟩, fun e => ?_⟩
      exact NormedSpace.unbounded_univ ℝ ℂ (e ▸ hBb.subset hX'B)
    obtain ⟨w, hw⟩ := hne
    have hwB : w ∈ B := closure_minimal hX'B hBcl (frontier_subset_closure hw)
    refine ⟨w, hwB, fun hwY => hw.2 ?_⟩
    rw [hX'o.interior_eq]
    have hwO : w ∈ O := ⟨hBu hwB, hwY⟩
    obtain ⟨a, ha, haX'⟩ := mem_closure_iff.1 (frontier_subset_closure hw) _ hOo.connectedComponentIn (mem_connectedComponentIn hwO)
    rw [hX', connectedComponentIn_eq haX', ← connectedComponentIn_eq ha]
    exact mem_connectedComponentIn hwO
  -- the connected set at this point, closed in `Y`
  have hwu := hBu hwB
  have hQc : ContinuousOn Q upper := hP.halfPlane.1.continuousOn
  obtain ⟨H₀, h1, h2, h3, h4⟩ := hesc (Q w) ⟨hP.halfPlane.2.1 hwu, hwY⟩
  set H := closure H₀ ∩ Y with hH
  have hH0 : H₀ ⊆ H := fun y hy => ⟨subset_closure hy, (h1 hy).1⟩
  have hHY : H ⊆ Y \ Y' := fun y hy => ⟨hy.2, fun hy' => by
    obtain ⟨a, ha, ha'⟩ := mem_closure_iff.1 hy.1 Y' hY' hy'
    exact (h1 ha').2 ha⟩
  have hHc : IsPreconnected H := h3.subset_closure hH0 inter_subset_left
  have hwH : w ∈ upper ∩ Q ⁻¹' H := ⟨hwu, hH0 h2⟩
  -- its component in the preimage is compact
  have hsub : connectedComponentIn (upper ∩ Q ⁻¹' H) w ⊆ B := hBX isPreconnected_connectedComponentIn (disjoint_left.2 fun a ha haX => (hHY (connectedComponentIn_subset _ _ ha).2).2 (part_subset haX).2) ⟨w, mem_connectedComponentIn hwH, hwB⟩
  have hrel : ∀ M ⊆ upper, IsCompact M → IsClosed (M ∩ Q ⁻¹' H) := fun M hM hMc => by
    have e : M ∩ Q ⁻¹' H = M ∩ Q ⁻¹' closure H₀ := by
      ext a; exact ⟨fun ha => ⟨ha.1, ha.2.1⟩, fun ha => ⟨ha.1, ha.2, hP.halfPlane.2.1 (hM ha.1)⟩⟩
    rw [e]; exact (hQc.mono hM).preimage_isClosed_of_isClosed hMc.isClosed isClosed_closure
  have hcpt : IsCompact (connectedComponentIn (upper ∩ Q ⁻¹' H) w) := by
    refine hBc.of_isClosed_subset ?_ hsub
    have hcl : closure (connectedComponentIn (upper ∩ Q ⁻¹' H) w) ⊆ B := closure_minimal hsub hBcl
    have h5 : closure (connectedComponentIn (upper ∩ Q ⁻¹' H) w) ⊆ upper ∩ Q ⁻¹' H := fun a ha => by
      have h6 : IsClosed (B ∩ Q ⁻¹' H) := hrel B hBu hBc
      have h7 : connectedComponentIn (upper ∩ Q ⁻¹' H) w ⊆ B ∩ Q ⁻¹' H := fun b hb => ⟨hsub hb, (connectedComponentIn_subset _ _ hb).2⟩
      exact ⟨hBu (hcl ha), (closure_minimal h7 h6 ha).2⟩
    exact isClosed_of_closure_subset ((isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hwH)) h5)
  obtain ⟨Z, z1, z2, z3⟩ := subset_image_of_compact isOpen_upper hQc (fun U hU hUo => isOpen_image_cover hP hUo hU) hrel hHc hwH hcpt
  exact h4 (Q '' Z) (by rintro _ ⟨a, ha, rfl⟩; exact hP.halfPlane.2.1 (z1 ha)) (z2.image_of_continuousOn (hQc.mono z1)) (hH0.trans z3)

/-- **Conformal coordinates of a component.** -/
theorem exists_iso_part (hP : IsDiscCov P (ball 0 1) Y) (hY : IsOpen Y) (hY' : IsOpen Y') (hesc : Escapes Y Y') (hz₀ : z₀ ∈ upper) (hz₀' : (P ∘ uncayley) z₀ ∈ Y') : ∃ Φ Ψ, Iso (part (P ∘ uncayley) Y' z₀) upper Φ Ψ := by
  have h1 := isOpen_part (z₀ := z₀) hP hY'
  have h2 := isSimplyConnected_part hP hY hY' hesc hz₀ hz₀'
  have h3 : part (P ∘ uncayley) Y' z₀ ≠ univ := fun e => by
    have : (0 : ℂ) ∈ part (P ∘ uncayley) Y' z₀ := e ▸ mem_univ _
    have h4 : (0 : ℝ) < (0 : ℂ).im := (part_subset this).1
    simp at h4
  obtain ⟨φ, a1, a2, a3, -⟩ := riemann_mapping h1 h2 h3 (mem_connectedComponentIn ⟨hz₀, hz₀'⟩)
  obtain ⟨Φ, Ψ, h, -⟩ := exists_iso h1 ⟨a1, a2, a3⟩
  exact ⟨Φ, Ψ, h⟩

end MLC.Waves
