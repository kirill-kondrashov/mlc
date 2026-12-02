import Mlc.Research.Problem44
import Mlc.Research.PhaseParameter
import Mlc.Research.DivergentNest

/-!
# The virtual transfer in moduli form

Lemma VT (`Geometry.VirtualTransfer`, Problem 4.4) asks that a degeneration bound on the virtual
levels of a parameter `c` give a connected nest in `M` around `c` with the separation estimate of
the canonical budget. As for Lemma T (`PhaseParameter.lean`), the lemma has a moduli form: the
bound gives a connected nest whose annuli have moduli with an infinite sum. The two statements are
equivalent, the first half of the argument being the Grötzsch–Teichmüller estimate of
`NestModulus.lean` (a nest with divergent moduli shrinks to `c`, so every budget has a
realization) and the second the subnest of `DivergentNest.lean` (a shrinking nest has a subnest
with divergent moduli).

* **`Geometry.VirtualNest`**: a degeneration bound on the virtual levels gives a connected nest in
  `M` around `c` whose moduli add up to infinity.
* **Theorem `Geometry.virtualTransfer_iff_virtualNest`**: Lemma VT and `VirtualNest` are
  equivalent. So the moduli form is a lossless reformulation of Lemma VT, and what is open is the
  construction of the nest from the bound on the virtual levels, the virtual form of the
  phase–parameter relation: nothing about virtual Julia hulls enters the statement.

The survey's strategy builds the nest through partially invariant virtual Julia sets
(`Problem44.lean`, `Geometry.virtualTransfer_of_hullRoute`); the moduli form is the statement that
the programme needs, whichever way the nest is built.
-/

namespace MLC.Research

open MeasureTheory

noncomputable section

namespace Geometry

variable (G : Geometry)

/-- **The virtual phase–parameter relation, in moduli form.** A degeneration bound on the virtual
levels of a boundary parameter `c` in the virtual Molecule gives a connected nest of parameter
pieces around `c` in the Mandelbrot set whose annuli have moduli with an infinite sum. -/
def VirtualNest : Prop :=
  ∀ c ∈ MLC.Quadratic.MandelbrotSet, c ∉ interior MLC.Quadratic.MandelbrotSet → G.IsVirtual c →
    ∀ (B : ℝ) (_ : 0 < B), (∃ T, G.vtower c = some T ∧ ∀ k, T.width k ≤ B) →
      ∃ D : ConnectedNest MLC.Quadratic.MandelbrotSet c, D.DivergentModuli

/-- **Lemma VT from the moduli form.** The moduli of the annuli of the nest add up to infinity,
so the pieces shrink to `c` and the separation estimate holds for every budget. -/
theorem virtualTransfer_of_virtualNest (h : G.VirtualNest) : G.VirtualTransfer := by
  intro c hc hi hv B hB hbound
  obtain ⟨D, hD⟩ := h c hc hi hv B hB hbound
  exact D.nonempty_parameterRealization hD _

/-- **The moduli form follows from Lemma VT.** The nest of Lemma VT shrinks to `c`, because its
separation estimate has a divergent budget, and a shrinking nest has a subnest whose moduli add up
to infinity. -/
theorem virtualNest_of_virtualTransfer (h : G.VirtualTransfer) : G.VirtualNest := by
  intro c hc hi hv B hB hbound
  obtain ⟨⟨D, hsep⟩⟩ := h c hc hi hv B hB hbound
  have hbudget := (ReturnBudget.ofBound B hB).unbounded_of_linearLossControl
    (ReturnBudget.ofBound_linearLossControl B hB)
  exact D.exists_divergentSubnest fun ε hε => D.exists_closure_subset_ball hsep hbudget hε

/-- **Lemma VT is equivalent to the virtual phase–parameter relation in moduli form.** -/
theorem virtualTransfer_iff_virtualNest : G.VirtualTransfer ↔ G.VirtualNest :=
  ⟨G.virtualNest_of_virtualTransfer, G.virtualTransfer_of_virtualNest⟩

end Geometry

end

end MLC.Research
