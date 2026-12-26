import Mlc.Core
import Mlc.Research.MissingPart
import MLC.Main
import MlcUnconditional.Necklace

/-!
# The Mandelbrot set is locally connected, without hypotheses

The proof is not ours. It is the theorem `MLC.mlc_unconditional` of
[KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) (Apache License 2.0), registered as
[PALOMAR-2026-12-25-000167](https://palomar-registry.org/entry?id=PALOMAR-2026-12-25-000167&version=1), which this repository
uses as a dependency at the registered commit. It adapts preprints of Manvir Jaswal (December 2026).

Here it is stated for the set `MLC.mandelbrotSet` of this repository, whose own root theorem `MLC.mlc_conjecture` has two open
inputs. This file is not imported by `Mlc`: `lake build MlcUnconditional`. See `README.md`.
`MlcUnconditional/Necklace.lean` proves the necklace statement of this repository for the copies of `M`.
-/

namespace MLC

/-- Our Mandelbrot set is the set of the external theorem: the orbit of `0` under `z ↦ z ^ 2 + c` is bounded. -/
theorem mandelbrotSet_eq_isBounded :
    mandelbrotSet = {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} := by
  ext c
  have h : c ∈ {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} ↔
      ∃ C : ℝ, ∀ n : ℕ, ‖(fun z : ℂ => z ^ 2 + c)^[n] 0‖ ≤ C := by
    rw [Set.mem_ofPred_eq, isBounded_iff_forall_norm_le]
    simp only [Set.forall_mem_range]
  exact h.symm

/-- The external theorem, in the words of Mathlib only. -/
theorem external_mlc :
    LocallyConnectedSpace {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} :=
  MLC.mlc_unconditional

/-- **The two proofs meet here.** The external theorem is equivalent to `MissingPart`, the part that this project did not prove: the local connectivity of `M` at
the parameters with an infinite tower of renormalizations. This equivalence is ours and does not use the external proof. -/
theorem external_iff_missingPart :
    LocallyConnectedSpace {c : ℂ | Bornology.IsBounded (Set.range fun n : ℕ => (fun z => z ^ 2 + c)^[n] 0)} ↔ Quadratic.MissingPart := by
  rw [← mandelbrotSet_eq_isBounded]; exact Quadratic.locallyConnectedSpace_iff_missingPart

/-- **The missing part, closed by the external proof.** -/
theorem missingPart : Quadratic.MissingPart := external_iff_missingPart.1 external_mlc

/-- **The Mandelbrot set is locally connected**, for the set `mandelbrotSet` of this repository and with no hypotheses: at the parameters without an infinite tower
of renormalizations by our proof, at the other ones by `missingPart`. -/
theorem mandelbrotSet_locallyConnected : LocallyConnectedSpace mandelbrotSet :=
  Quadratic.locallyConnectedSpace_iff_missingPart.2 missingPart

end MLC

#print axioms MLC.mandelbrotSet_locallyConnected
#print axioms MLC.external_iff_missingPart
#print axioms MLC.Necklace.necklace
#print axioms MLC.Necklace.locallyConnected_of_necklace
#print axioms MLC.Necklace.finite_large_primitive
#print axioms MLC.Necklace.tendsto_diam_of_frequently_primitive
