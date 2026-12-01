import Mlc.Research.Consistency
import Mlc.Research.VirtualNest
import Mlc.Research.DivergentNest

/-!
# The shrinking form of the transfer lemmas (V.6.1)

Lemma VT (`Geometry.VirtualTransfer`) concludes with `Nonempty (ParameterRealization M c b)` for the
canonical budget `b` of a bound `B`. The budget plays no role: the separation estimate of a nest
with an unbounded budget says that the closures of its pieces shrink into every ball around `c`,
at an arbitrary rate. This module makes the statement explicit.

* `Shrinks D`, `HasShrinkingNest S c`: the pieces of a connected nest shrink to its center; a set
  has a shrinking connected nest at `c`.
* `shrinks_iff_kernel`: a nest shrinks if and only if its kernel is `{c}`.
* `nonempty_parameterRealization_iff`: for a budget with linear loss, a parameter realization
  exists if and only if there is a shrinking connected nest. All such budgets are equivalent.
* `hasShrinkingNest_iff_divergent`: a shrinking nest exists if and only if a nest with divergent
  moduli exists (the Grötzsch–Teichmüller estimate and the subnest lemma of the repository).
* `locallyConnectedSpace_iff_hasShrinkingNest`: a subset `S` of the plane is locally connected if
  and only if it has a shrinking connected nest at each of its points. This is the form in which
  MLC is consumed by the root.
* `Geometry.virtualTransfer_iff_shrinking`: Lemma VT holds if and only if `M` has a shrinking
  connected nest at every boundary parameter of a virtual class whose virtual tower has a bound.
  So the content of Lemma VT, for a dictionary that assigns a bounded virtual tower to a parameter,
  is the local connectivity of `M` at that parameter in the nest form. The dynamics of the
  dictionary enters only through the premise.

These are lossless reformulations, as for `Geometry.virtualTransfer_iff_virtualNest`; they add the
form that matches the definition of local connectivity.
-/

namespace MLC.Research.WV2

open MLC.Research Set Metric Filter Topology

noncomputable section

section Nests

variable {S : Set ℂ} {c : ℂ}

/-- A connected nest **shrinks** to its center: every ball around `c` contains the closures of all
pieces from some index on. -/
def Shrinks (D : ConnectedNest S c) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε

/-- `S` has a shrinking connected nest at `c`. -/
def HasShrinkingNest (S : Set ℂ) (c : ℂ) : Prop :=
  ∃ D : ConnectedNest S c, Shrinks D

theorem shrinks_of_exists (D : ConnectedNest S c)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n, closure (D.piece n) ⊆ ball c ε) : Shrinks D := by
  intro ε hε
  obtain ⟨n, hn⟩ := h ε hε
  refine ⟨n, fun m hm => ?_⟩
  exact Set.Subset.trans
    (antitone_nat_of_succ_le (f := fun n => closure (D.piece n)) D.closure_nested hm) hn

/-- **A nest shrinks if and only if its kernel is the center.** -/
theorem shrinks_iff_kernel (D : ConnectedNest S c) : Shrinks D ↔ D.kernel = {c} := by
  constructor
  · intro h
    refine Set.Subset.antisymm (fun z hz => ?_) (singleton_subset_iff.2 D.mem_kernel)
    refine mem_singleton_iff.2 (eq_of_forall_dist_le fun ε hε => ?_)
    obtain ⟨N, hN⟩ := h ε hε
    exact (mem_ball.1 (hN N le_rfl (D.kernel_subset_closure N hz))).le
  · intro h
    refine shrinks_of_exists D fun ε hε => ?_
    obtain ⟨n, -, hn⟩ := (D.closure_basis_of_singleton h).mem_iff.1 (ball_mem_nhds c hε)
    exact ⟨n, hn⟩

/-- **A parameter realization of a budget with linear loss is a shrinking connected nest.** The
separation estimate of a budget with divergent partial sums says that the closures of the pieces
leave every ball around the center only finitely often (`ConnectedNest.exists_closure_subset_ball`),
and a shrinking nest has the separation estimate of every cost
(`ConnectedNest.separationEstimate_of_shrinking`). -/
theorem nonempty_parameterRealization_iff {b : ReturnBudget} (hb : b.LinearLossControl) :
    Nonempty (ParameterRealization S c b) ↔ HasShrinkingNest S c := by
  constructor
  · rintro ⟨⟨D, hsep⟩⟩
    exact ⟨D, shrinks_of_exists D fun ε hε =>
      D.exists_closure_subset_ball hsep (b.unbounded_of_linearLossControl hb) hε⟩
  · rintro ⟨D, hD⟩
    exact ⟨⟨D, D.separationEstimate_of_shrinking hD b.cost⟩⟩

/-- **A shrinking nest exists if and only if a nest with divergent moduli exists.** -/
theorem hasShrinkingNest_iff_divergent :
    HasShrinkingNest S c ↔ ∃ D : ConnectedNest S c, D.DivergentModuli := by
  constructor
  · rintro ⟨D, hD⟩
    exact D.exists_divergentSubnest fun ε hε => (hD ε hε).imp fun N hN => hN N le_rfl
  · rintro ⟨D, hD⟩
    exact ⟨D, fun ε hε => hD.shrinking hε⟩

/-- A shrinking nest at `c` gives local connectivity of `S` at `c`. -/
theorem HasShrinkingNest.locallyConnectedAt (hc : c ∈ S) (h : HasShrinkingNest S c) :
    LocallyConnectedAtSet S ⟨c, hc⟩ := by
  obtain ⟨D, hD⟩ := h
  exact D.locallyConnectedAt_of_singleton hc ((shrinks_iff_kernel D).1 hD)

/-- **MLC in the nest form.** A subset `S` of the plane is locally connected if and only if it has a
shrinking connected nest at each of its points. -/
theorem locallyConnectedSpace_iff_hasShrinkingNest :
    LocallyConnectedSpace S ↔ ∀ c ∈ S, HasShrinkingNest S c := by
  constructor
  · intro hS c hc
    obtain ⟨D, hD⟩ := exists_shrinkingNest_of_locallyConnectedSpace hc
    exact ⟨D, hD⟩
  · intro h
    refine (locallyConnectedSpace_iff_pointwise S).2 fun x => ?_
    exact (h x.1 x.2).locallyConnectedAt x.2

end Nests

section Virtual

variable (G : MLC.Research.Geometry)

/-- **Lemma VT in the shrinking form.** The virtual transfer holds if and only if `M` has a
shrinking connected nest at every boundary parameter `c` of a virtual class whose virtual tower is
bounded by some `B > 0`. -/
theorem virtualTransfer_iff_shrinking : G.VirtualTransfer ↔
    ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet → G.IsVirtual c →
      ∀ (B : ℝ), 0 < B → (∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
        HasShrinkingNest MLC.Quadratic.MandelbrotSet c := by
  constructor
  · intro h c hc hi hv B hB hbd
    exact (nonempty_parameterRealization_iff
      (ReturnBudget.ofBound_linearLossControl B hB)).1 (h c hc hi hv B hB hbd)
  · intro h c hc hi hv B hB hbd
    exact (nonempty_parameterRealization_iff
      (ReturnBudget.ofBound_linearLossControl B hB)).2 (h c hc hi hv B hB hbd)

/-- **Lemma VT gives local connectivity of `M` at the virtual parameters with a bounded virtual
tower.** -/
theorem locallyConnectedAt_of_virtualTransfer (h : G.VirtualTransfer) {c : ℂ}
    (hc : c ∈ MLC.Quadratic.MandelbrotSet) (hi : c ∉ interior MLC.Quadratic.MandelbrotSet)
    (hv : G.IsVirtual c) {B : ℝ} (hB : 0 < B)
    (hbd : ∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B) :
    LocallyConnectedAtSet MLC.Quadratic.MandelbrotSet ⟨c, hc⟩ :=
  ((virtualTransfer_iff_shrinking G).1 h c hc hi hv B hB hbd).locallyConnectedAt hc


/-- **The moduli form from the shrinking form (edge of V.6.1).** Lemma VT is equivalent to the
virtual phase–parameter relation in moduli form, `Geometry.VirtualNest`: VT is the shrinking form
(`virtualTransfer_iff_shrinking`), and a shrinking nest exists if and only if a nest with divergent
moduli exists (`hasShrinkingNest_iff_divergent`). -/
theorem virtualTransfer_iff_virtualNest_edge : G.VirtualTransfer ↔ G.VirtualNest := by
  rw [virtualTransfer_iff_shrinking G]
  constructor
  · intro h c hc hi hv B hB hbd
    exact hasShrinkingNest_iff_divergent.1 (h c hc hi hv B hB hbd)
  · intro h c hc hi hv B hB hbd
    exact hasShrinkingNest_iff_divergent.2 (h c hc hi hv B hB hbd)

end Virtual

end

end MLC.Research.WV2
