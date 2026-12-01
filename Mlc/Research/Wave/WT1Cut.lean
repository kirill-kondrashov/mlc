import Mlc.Research.Wave.WT1Shrink
/-!
# Pieces cut out by separation lines (node T.2.2.3)

Schleicher's fibres of the Mandelbrot set are defined through *separation lines*: closed subsets
`γ ⊆ ℂ` (a pair of rational parameter rays landing at a common point, or such a pair joined by an
arc through a hyperbolic component), and two points `c, z` are separated by `γ` if `γ` avoids both
and they lie in different components of `ℂ ∖ γ`. This file proves the purely topological part of
"the pieces cut out by finitely many separation lines form a directed family of open neighbourhoods
whose closures separate the points of the fibre":

* `not_mem_closure_cutPiece`: if `γ` is closed and `γ` separates `c` and `z`, then `z` is not in the
  closure of the piece `connectedComponentIn γᶜ c`;
* `exists_connectedNest_of_separation`: a compact set `K`, a family `𝒢` of closed sets avoiding `c`,
  closed under binary union, such that every piece has connected trace on `K` and every
  `z ∈ K ∖ {c}` is separated from `c` by a member of `𝒢`, carries a connected nest at `c` with
  kernel `{c}` (the finite-subcover step of Schleicher, Prop. 3.5, in the abstract setting).

What is *not* proved here: that the traces `M ∩ piece` of the Mandelbrot set are connected, and that
rational ray pairs form a family `𝒢` of closed sets (those are the planar inputs of node T.2.2.3).
-/

namespace MLC.Research.WT1

open Set Topology Metric

/-- The piece of `c` cut out by the closed set `γ` is open. -/
theorem isOpen_cutPiece {γ : Set ℂ} (hγ : IsClosed γ) (c : ℂ) :
    IsOpen (connectedComponentIn γᶜ c) :=
  hγ.isOpen_compl.connectedComponentIn

/-- A closed set `γ` that separates `c` from `z` (it avoids `z`, and `z` is not in the component of
`c` in the complement of `γ`) keeps `z` out of the closure of the piece of `c`. -/
theorem not_mem_closure_cutPiece {γ : Set ℂ} (hγ : IsClosed γ) {c z : ℂ} (hz : z ∉ γ)
    (hzc : z ∉ connectedComponentIn γᶜ c) : z ∉ closure (connectedComponentIn γᶜ c) := by
  intro hcl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hγ.isOpen_compl z hz
  obtain ⟨w, hwB, hwW⟩ := mem_closure_iff.1 hcl (ball z ε) isOpen_ball (mem_ball_self hε)
  have hc : c ∈ γᶜ := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hwW
    exact hwW
  have hunion : IsPreconnected (connectedComponentIn γᶜ c ∪ ball z ε) :=
    isPreconnected_connectedComponentIn.union w hwW hwB (convex_ball z ε).isPreconnected
  have hsub := hunion.subset_connectedComponentIn (Or.inl (mem_connectedComponentIn hc))
    (union_subset (connectedComponentIn_subset _ _) hball)
  exact hzc (hsub (Or.inr (mem_ball_self hε)))

/-- The piece of `c` for a union `γ ∪ γ'` lies in both pieces: the family of pieces cut out by
finite unions of closed sets is directed downwards. -/
theorem cutPiece_union_subset (γ γ' : Set ℂ) (c : ℂ) :
    connectedComponentIn (γ ∪ γ')ᶜ c ⊆
      connectedComponentIn γᶜ c ∩ connectedComponentIn γ'ᶜ c :=
  subset_inter (connectedComponentIn_mono c (compl_subset_compl.2 subset_union_left))
    (connectedComponentIn_mono c (compl_subset_compl.2 subset_union_right))

/-- **Finitely many cuts leave a connected nest** (the abstract form of Schleicher, Prop. 3.5).
`𝒢` is a family of closed sets avoiding `c` and closed under binary unions (finite unions of
separation lines); the piece of `c` for `γ ∈ 𝒢` is the component of `c` in `ℂ ∖ γ`. If all traces of
pieces on the compact set `K` are connected and every other point of `K` is separated from `c` by
some member of `𝒢`, then `K` has a connected nest at `c` with kernel `{c}`, so `K` is openly locally
connected at `c`. -/
theorem exists_connectedNest_of_separation {K : Set ℂ} (hK : IsCompact K) {c : ℂ} (hcK : c ∈ K)
    {𝒢 : Set (Set ℂ)} (hne : 𝒢.Nonempty) (hcl : ∀ γ ∈ 𝒢, IsClosed γ) (hc : ∀ γ ∈ 𝒢, c ∉ γ)
    (hunion : ∀ γ ∈ 𝒢, ∀ γ' ∈ 𝒢, γ ∪ γ' ∈ 𝒢)
    (hconn : ∀ γ ∈ 𝒢, IsPreconnected (connectedComponentIn γᶜ c ∩ K))
    (hsep : ∀ z ∈ K, z ≠ c → ∃ γ ∈ 𝒢, z ∉ γ ∧ z ∉ connectedComponentIn γᶜ c) :
    ∃ D : ConnectedNest K c, D.kernel = {c} := by
  refine exists_connectedNest_of_trivialFibre hK hcK
    (𝓦 := (fun γ => connectedComponentIn γᶜ c) '' 𝒢) (hne.image _) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨γ, hγ, rfl⟩ _ ⟨γ', hγ', rfl⟩
    refine ⟨connectedComponentIn (γ ∪ γ')ᶜ c, ⟨γ ∪ γ', hunion γ hγ γ' hγ', rfl⟩, ?_, ?_⟩
    · exact fun x hx => (cutPiece_union_subset γ γ' c hx).1
    · exact fun x hx => (cutPiece_union_subset γ γ' c hx).2
  · rintro _ ⟨γ, hγ, rfl⟩
    exact isOpen_cutPiece (hcl γ hγ) c
  · rintro _ ⟨γ, hγ, rfl⟩
    exact mem_connectedComponentIn (hc γ hγ)
  · rintro _ ⟨γ, hγ, rfl⟩
    exact hconn γ hγ
  · intro z hz hzc
    obtain ⟨γ, hγ, hzγ, hzW⟩ := hsep z hz hzc
    exact ⟨_, ⟨γ, hγ, rfl⟩, not_mem_closure_cutPiece (hcl γ hγ) hzγ hzW⟩

end MLC.Research.WT1
