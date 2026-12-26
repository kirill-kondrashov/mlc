import Mlc.Research.RenormalizationTower
import Mlc.Research.Programme
import Mlc.Research.Degeneration

/-!
# What this project did not prove

The Lean proof of the MLC conjecture is not ours: it is [KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) (see `docs/mlc_proved.md`).
This file states exactly what was missing here. It does not use that proof.

* `locallyConnectedAt_of_isEmpty_tower`: proved here: `M` is locally connected at every `c ∈ M` that has no infinite tower of renormalizations.
* `MissingPart`: not proved here: `M` is locally connected at every `c ∈ M` that has one.
* **`locallyConnectedSpace_iff_missingPart`**: MLC is equivalent to `MissingPart`. So with this part our proof is a proof of MLC, and nothing less is enough.

`MlcUnconditional.lean` obtains `MissingPart` from the external proof.
-/

open Set

namespace MLC.Quadratic

/-- **The part that this project did not prove**: the local connectivity of `M` at the parameters with an infinite tower of renormalizations. -/
def MissingPart : Prop :=
  ∀ c (hc : c ∈ MandelbrotSet), Nonempty (RenormalizationTower c) → MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩

/-- **The part that this project proved**: the local connectivity of `M` at every parameter without an infinite tower of renormalizations. -/
theorem locallyConnectedAt_of_isEmpty_tower {c : ℂ} (hc : c ∈ MandelbrotSet) (hT : IsEmpty (RenormalizationTower c)) :
    MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨c, hc⟩ := by
  obtain ⟨D⟩ := nonempty_parameterRealization_of_isEmpty_tower hc hT (MLC.Research.ReturnBudget.ofBound 1 one_pos)
  exact D.locallyConnectedAt hc (MLC.Research.ReturnBudget.ofBound_linearLossControl 1 one_pos)

/-- **MLC is equivalent to the missing part.** -/
theorem locallyConnectedSpace_iff_missingPart : LocallyConnectedSpace MandelbrotSet ↔ MissingPart := by
  rw [MLC.Research.locallyConnectedSpace_iff_pointwise]
  refine ⟨fun h c hc _ => h ⟨c, hc⟩, fun h c => ?_⟩
  rcases isEmpty_or_nonempty (RenormalizationTower (c : ℂ)) with hT | hT
  · exact locallyConnectedAt_of_isEmpty_tower c.2 hT
  · exact h c c.2 hT

end MLC.Quadratic
