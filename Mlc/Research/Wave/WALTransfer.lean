import Mathlib

/-!
# Connectedness im kleinen is a local topological property

Local connectivity of the Mandelbrot set at a parameter `c` can be moved along a homeomorphism that
is defined on a neighbourhood of `c` and has a neighbourhood of the image point as its range. This
is the topological content of two reductions in the problem trees:

* **tuning**: the tuning map `τ_w : M → M_w` is a homeomorphism onto the little copy `M_w`, and `M_w`
  is a neighbourhood in `M` of each of its points other than the root and the principal tip, so
  the local connectivity of `M` at `τ_w (c')` is the local connectivity of `M` at `c'` (the
  reduction of MLC at a point of a copy to the tail of its renormalization tower);
* **surgery embeddings**: the Branner–Douady surgeries `Φ_q : M̂_{1/q} → M̂_{1/(q+1)}` of Kahn–Kapiamba–
  Lyubich's parabolic tails are embeddings of limbs, so local connectivity at a parameter of the
  limb and at its image agree wherever the image is a neighbourhood.

* `ConnectedImKleinen x`: every neighbourhood of `x` contains a connected neighbourhood of `x`.
  By Mathlib's `locallyConnectedSpace_iff_connected_subsets` a space is locally connected exactly
  when this holds at every point.
* `connectedImKleinen_subtype_iff`: for `s ∈ 𝓝 x` the property at `x` in `X` and at `x` in the
  subspace `s` agree.
* `connectedImKleinen_homeomorph_iff`: invariance under homeomorphisms.
* **`connectedImKleinen_iff_of_embedding_nhds`**: if `e : s → Y` is an embedding of a neighbourhood
  `s` of `c`, and the range of `e` is a neighbourhood of `e c`, then `X` is connected im kleinen at
  `c` exactly when `Y` is at `e c`.

What is not proved: that the tuning maps or the surgery embeddings have a neighbourhood of the image
point as range in `M` (this requires the structure of `M` near the root and the principal tip, and the
position of the image of a Branner–Douady embedding in the target limb); the hypothesis is explicit.
-/

namespace MLC.Research.WAL

open Set Filter Topology

noncomputable section

section CIK

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Connected im kleinen at `x`**: every neighbourhood of `x` contains a connected neighbourhood. -/
def ConnectedImKleinen (x : X) : Prop := ∀ U ∈ 𝓝 x, ∃ V ∈ 𝓝 x, IsPreconnected V ∧ V ⊆ U

/-- A space is locally connected exactly when it is connected im kleinen at every point. -/
theorem locallyConnectedSpace_iff_forall_connectedImKleinen :
    LocallyConnectedSpace X ↔ ∀ x : X, ConnectedImKleinen x :=
  locallyConnectedSpace_iff_connected_subsets

/-- **The property at a point of a neighbourhood is the property in the subspace.** -/
theorem connectedImKleinen_subtype_iff {s : Set X} {x : X} (hs : s ∈ 𝓝 x) :
    ConnectedImKleinen x ↔ ConnectedImKleinen (⟨x, mem_of_mem_nhds hs⟩ : s) := by
  constructor
  · intro h U' hU'
    obtain ⟨u, hu, huU'⟩ := (mem_nhds_subtype s ⟨x, mem_of_mem_nhds hs⟩ U').mp hU'
    obtain ⟨V, hV, hVconn, hVu⟩ := h (u ∩ s) (inter_mem hu hs)
    refine ⟨Subtype.val ⁻¹' V, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_,
      fun z hz => huU' (hVu hz).1⟩
    have himg : Subtype.val '' (Subtype.val ⁻¹' V : Set s) = V := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hz
        exact ⟨⟨z, (hVu hz).2⟩, hz, rfl⟩
    have himg' : IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' V : Set s)) := by
      rw [himg]; exact hVconn
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp himg'
  · intro h U hU
    have hU' : (Subtype.val ⁻¹' U : Set s) ∈ 𝓝 (⟨x, mem_of_mem_nhds hs⟩ : s) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    obtain ⟨V', hV', hV'conn, hV'U⟩ := h _ hU'
    refine ⟨Subtype.val '' V', ?_, hV'conn.image _ continuous_subtype_val.continuousOn, ?_⟩
    · have h1 := Filter.image_mem_map (m := (Subtype.val : s → X)) hV'
      rw [map_nhds_subtype_val, nhdsWithin_eq_nhds.mpr hs] at h1
      exact h1
    · rintro _ ⟨w, hw, rfl⟩
      exact hV'U hw

theorem connectedImKleinen_of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) {x : X} (hx : ConnectedImKleinen x) : ConnectedImKleinen (h x) := by
  intro U hU
  have hpre : h ⁻¹' U ∈ 𝓝 x := h.continuous.continuousAt.preimage_mem_nhds hU
  obtain ⟨V, hV, hVconn, hVU⟩ := hx _ hpre
  refine ⟨h '' V, h.isOpenMap.image_mem_nhds hV, hVconn.image _ h.continuous.continuousOn, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hVU hz

/-- **Invariance under homeomorphisms.** -/
theorem connectedImKleinen_homeomorph_iff (h : X ≃ₜ Y) (x : X) :
    ConnectedImKleinen x ↔ ConnectedImKleinen (h x) := by
  refine ⟨connectedImKleinen_of_homeomorph h, fun hy => ?_⟩
  have := connectedImKleinen_of_homeomorph h.symm hy
  simpa using this

/-- **Local connectivity at a point moves along an embedding of a neighbourhood onto a
neighbourhood.** If `e : s → Y` is an embedding of a neighbourhood `s` of `c` whose range is a
neighbourhood of `e c`, then `X` is connected im kleinen at `c` exactly when `Y` is at `e c`. -/
theorem connectedImKleinen_iff_of_embedding_nhds {s : Set X} {c : X} (hs : s ∈ 𝓝 c) {e : s → Y}
    (he : Topology.IsEmbedding e) (hrange : range e ∈ 𝓝 (e ⟨c, mem_of_mem_nhds hs⟩)) :
    ConnectedImKleinen c ↔ ConnectedImKleinen (e ⟨c, mem_of_mem_nhds hs⟩) := by
  rw [connectedImKleinen_subtype_iff hs, connectedImKleinen_subtype_iff hrange,
    connectedImKleinen_homeomorph_iff he.toHomeomorph]
  rfl

end CIK

end

end MLC.Research.WAL
