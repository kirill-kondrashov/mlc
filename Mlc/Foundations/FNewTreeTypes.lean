import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod

/-!
# Combinatorial types of marked trees: the vertex bound and finiteness

A *spanning tree of `r` marked points* is the combinatorial skeleton of the minimal (regulated)
tree containing `r` marked points of a dendrite or a hull: its vertices are the marked points and
the branch points, so that every unmarked vertex has degree `≥ 3` (Douady–Hubbard, *Étude
dynamique des polynômes complexes I*, Exposé IV; Poirier, *Hubbard trees*, Fund. Math. 208
(2010), §2: the vertices of a Hubbard tree are the postcritical points and the branch points).

* `card_add_two_le_of_isTree` : a finite tree with at least two vertices in which every unmarked
  vertex has degree `≥ 3` has `card V + 2 ≤ 2 · #marks` (Euler: `Σ deg = 2 (card V - 1)`).
* `exists_model` : every such tree, with any self-map of its vertices (the combinatorial
  return map) and any local rotation data (the planar embedding), is isomorphic to one of the
  finitely many *models* `TreeModel r` on `Fin n`, `n ≤ 2r - 2`. Hence the number of combinatorial
  types of partial Hubbard trees with `r` marked points is bounded by `Fintype.card (TreeModel r)`,
  a function of `r` alone (register entry R131, part (b)).

The topological part of R131 (that the minimal tree of the hull through the first `r` critical
returns exists, is a finite tree, and has its vertices at marked or branch points) is a separate
input (part (a)); it is stated as the hypotheses `hG`, `hbranch` here.
-/

namespace MLC.Foundations.New

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Vertex bound for spanning trees of marked points.** In a finite tree with at least two
vertices, if every vertex outside the finset `S` has degree at least `3`, then
`card V + 2 ≤ 2 · #S`. -/
theorem card_add_two_le_of_isTree (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (S : Finset V) (hbranch : ∀ v, v ∉ S → 3 ≤ G.degree v) (h2 : 2 ≤ Fintype.card V) :
    Fintype.card V + 2 ≤ 2 * S.card := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have hpos : ∀ v, 1 ≤ G.degree v := fun v => hG.isConnected.preconnected.degree_pos_of_nontrivial v
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hE := hG.card_edgeFinset
  rw [← Finset.sum_add_sum_compl S] at hsum
  have hS : S.card ≤ ∑ v ∈ S, G.degree v := by
    simpa using Finset.card_nsmul_le_sum S (fun v => G.degree v) 1 (fun v _ => hpos v)
  have hSc : 3 * Sᶜ.card ≤ ∑ v ∈ Sᶜ, G.degree v := by
    have := Finset.card_nsmul_le_sum Sᶜ (fun v => G.degree v) 3
      (fun v hv => hbranch v (Finset.mem_compl.1 hv))
    simpa [mul_comm] using this
  have hcard : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  omega

/-- Combinatorial data of a marked tree on a vertex type `W`: adjacency, the `r` marks, a vertex
self-map, and a permutation of `W` at every vertex (the local cyclic order). -/
abbrev TreeData (r : ℕ) (W : Type*) := (W → W → Bool) × (Fin r → W) × (W → W) × (W → Equiv.Perm W)

/-- The models: tree data on `Fin n` with `n < 2r - 1`. A finite type. -/
abbrev TreeModel (r : ℕ) := Σ n : Fin (2 * r - 1), TreeData r (Fin n)

/-- Isomorphism of a marked tree with a model, through a bijection `e : V ≃ Fin n` that carries
adjacency, marks, the self-map and the rotations. -/
def IsoModel {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (mark : Fin r → V) (f : V → V)
    (rot : V → Equiv.Perm V) (m : TreeModel r) : Prop :=
  ∃ e : V ≃ Fin m.1,
    (∀ a b, m.2.1 (e a) (e b) = decide (G.Adj a b)) ∧ (∀ i, m.2.2.1 i = e (mark i)) ∧
    (∀ a, m.2.2.2.1 (e a) = e (f a)) ∧ (∀ a, m.2.2.2.2 (e a) = e.permCongr (rot a))

/-- **Finiteness of combinatorial types.** Every finite tree with `≥ 2` vertices whose unmarked
vertices are branch points (degree `≥ 3`), with `r` marks, a vertex self-map and local rotations,
is isomorphic to one of the finitely many models `TreeModel r`. -/
theorem exists_model {r : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (mark : Fin r → V) (hbranch : ∀ v, v ∉ Set.range mark → 3 ≤ G.degree v)
    (h2 : 2 ≤ Fintype.card V) (f : V → V) (rot : V → Equiv.Perm V) :
    ∃ m : TreeModel r, IsoModel G mark f rot m := by
  have hb := card_add_two_le_of_isTree G hG (Finset.univ.image mark)
    (fun v hv => hbranch v (by simpa using hv)) h2
  have himg : (Finset.univ.image mark).card ≤ r := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin r))) (f := mark)
  have hlt : Fintype.card V < 2 * r - 1 := by omega
  let e := Fintype.equivFin V
  refine ⟨⟨⟨Fintype.card V, hlt⟩, (fun a b => decide (G.Adj (e.symm a) (e.symm b)), e ∘ mark,
    e ∘ f ∘ e.symm, fun a => e.permCongr (rot (e.symm a)))⟩, e, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    simp

/-- The model type is inhabited for `r ≥ 2`, so the bound `Fintype.card (TreeModel r)` is a
positive function of `r` alone. -/
theorem card_treeModel_pos (r : ℕ) (hr : 2 ≤ r) : 0 < Fintype.card (TreeModel r) :=
  Fintype.card_pos_iff.2 ⟨⟨⟨r, by omega⟩, (fun _ _ => false, id, id, fun _ => 1)⟩⟩

/-- The segment `⊤` on two vertices is a tree. -/
theorem isTree_top_fin_two : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.connected_top, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  simp

/-- Non-vacuity: the segment with both ends marked satisfies the hypotheses of `exists_model`. -/
theorem exists_model_segment :
    ∃ m : TreeModel 2, IsoModel (⊤ : SimpleGraph (Fin 2)) (fun i => i) id (fun _ => 1) m :=
  exists_model _ isTree_top_fin_two (fun i => i) (fun v hv => absurd ⟨v, rfl⟩ hv) (by simp) id
    (fun _ => 1)

end MLC.Foundations.New
