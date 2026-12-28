import MlcUnconditional.CrossingPieces
import MlcUnconditional.CoveringDomains

/-!
# The part of the covering half plane over a smaller domain

For stage 7 of `docs/plans/bounded_satellites.md`; Section 11 of `docs/independent` (the stable system). No code of Kurik, no result of Jaswal.

The stable system is found with the widths of the arcs of a class that stay in a smaller domain `Y'`, for instance `Y' = D_t ∖ C` in `Y = D_0 ∖ C`. These arcs lift to the components of the preimage of `Y'` in the covering half plane of `Y`.

* `Escapes Y Y'`: from every point of `Y ∖ Y'` a path in `Y ∖ Y'` leaves every compact part of `Y`. This holds for `Y ∖ Y' = D_0 ∖ D_t`.
* **`isSimplyConnected_part`**: then every component of the preimage of `Y'` is simply connected. A hole in it would be a compact set in the half plane that contains the lift of such a path.
* `exists_iso_part`: so it has conformal coordinates in the half plane.
-/

open Set Filter Topology Metric

namespace MLC.Waves

open MLC.Foundations.Riem MLC.Covering

/-- From every point of `Y` off `Y'` a path off `Y'` leaves every compact part of `Y`. -/
def Escapes (Y Y' : Set ℂ) : Prop := ∀ w ∈ Y \ Y', ∃ γ : ℝ → ℂ, ContinuousOn γ (Ico 0 1) ∧ γ 0 = w ∧ MapsTo γ (Ico 0 1) (Y \ Y') ∧ ∀ K ⊆ Y, IsCompact K → ∃ t ∈ Ico (0 : ℝ) 1, γ t ∉ K

/-- The component of `z₀` in the preimage of `Y'`. -/
noncomputable def part (Q : ℂ → ℂ) (Y' : Set ℂ) (z₀ : ℂ) : Set ℂ := connectedComponentIn (upper ∩ Q ⁻¹' Y') z₀

variable {P : ℂ → ℂ} {Y Y' : Set ℂ} {z₀ : ℂ}

lemma isOpen_over (hP : IsDiscCov P (ball 0 1) Y) (hY' : IsOpen Y') : IsOpen (upper ∩ (P ∘ uncayley) ⁻¹' Y') :=
  hP.halfPlane.1.continuousOn.isOpen_inter_preimage isOpen_upper hY'

lemma part_subset {Q : ℂ → ℂ} : part Q Y' z₀ ⊆ upper ∩ Q ⁻¹' Y' := connectedComponentIn_subset _ _

lemma isOpen_part (hP : IsDiscCov P (ball 0 1) Y) (hY' : IsOpen Y') : IsOpen (part (P ∘ uncayley) Y' z₀) := (isOpen_over hP hY').connectedComponentIn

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
  -- the lift of the path from this point
  have hwu := hBu hwB
  obtain ⟨γ, g1, g2, g3, g4⟩ := hesc (Q w) ⟨hP.halfPlane.2.1 hwu, hwY⟩
  have m1 : MapsTo (fun t : ℝ => max t 0) (Ioo (-1) 1) (Ico 0 1) := fun t ht => ⟨le_max_right _ _, max_lt ht.2 one_pos⟩
  obtain ⟨σ, s1, s2, s3, s4⟩ := exists_path_lift_Ioo hP hY (t₀ := -1) (t₁ := 1) (by norm_num) (γ := fun t => γ (max t 0)) (g1.comp (by fun_prop) m1) (fun t ht => (g3 (m1 ht)).1) (t := 0) ⟨by norm_num, by norm_num⟩ hwu (by simp [hQ, g2])
  have h1 : σ '' Ioo (-1) 1 ⊆ B := by
    refine hBX (isPreconnected_Ioo.image _ s1) (disjoint_left.2 ?_) ⟨w, ⟨0, ⟨by norm_num, by norm_num⟩, s4⟩, hwB⟩
    rintro _ ⟨t, ht, rfl⟩ haX
    have h2 : Q (σ t) ∈ Y' := (part_subset haX).2
    rw [show Q (σ t) = γ (max t 0) from s3 t ht] at h2
    exact (g3 (m1 ht)).2 h2
  obtain ⟨t, ht, htK⟩ := g4 (Q '' B) (by rintro _ ⟨a, ha, rfl⟩; exact hP.halfPlane.2.1 (hBu ha)) (hBc.image_of_continuousOn (hP.halfPlane.1.continuousOn.mono hBu))
  refine htK ⟨σ t, h1 ⟨t, ⟨by linarith [ht.1], ht.2⟩, rfl⟩, ?_⟩
  rw [show Q (σ t) = γ (max t 0) from s3 t ⟨by linarith [ht.1], ht.2⟩, max_eq_left ht.1]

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
