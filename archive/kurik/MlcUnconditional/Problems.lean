import Mlc.Research.Consistency
import MlcUnconditional.Necklace

/-!
# The branch of Problems 4.3 and 4.4 is closed

`MLC.mlc_conjecture` (`Mlc/Core.lean`) derives MLC from `RootInput`: the operational forms, chosen in this repository, of Problems 4.3 and 4.4 of
[Dudko's survey](https://arxiv.org/abs/2512.24171). They were the two open inputs of the project. As MLC holds, they hold too:

* **`nonempty_rootInput`**: the two operational forms are satisfied;
* `exists_programme`: some geometric dictionary satisfies the fourteen lemmas of `ProgrammeInput`;
* **`realizations`**: for *every* dictionary the five lemmas that end with a parameter nest hold (Lemma T, the lemmas of Yoccoz, on neutral parameters and on quadratic
  growth, and the virtual transfer VT).

What this does *not* say. The problems of the survey ask for more than MLC: uniform a priori bounds (pseudo-Siegel bounds at satellite levels, bounds in the virtual
near-Molecule regime). A bound is not a consequence of local connectivity, and the dictionary in `exists_programme` has no towers, so its nine lemmas on bounds are
empty. As problems on bounds both stay open; as steps towards MLC they are no longer needed.
-/

namespace MLC.Problems

/-- MLC for the set of this repository. -/
theorem mlc : LocallyConnectedSpace mandelbrotSet := by
  have h := Necklace.mandelbrot_locallyConnected
  rwa [Dictionary.M_eq] at h

/-- **The operational forms of Problems 4.3 and 4.4 are satisfied.** -/
theorem nonempty_rootInput : Nonempty RootInput := Research.mlc_iff_nonempty_rootInput.1 mlc

/-- Some dictionary satisfies all the lemmas of the programme. -/
theorem exists_programme : ∃ G : Research.Geometry, Research.ProgrammeInput G := Research.mlc_iff_exists_programme.1 mlc

/-- **The lemmas of the programme that end with a parameter nest hold for every dictionary.** -/
theorem realizations (G : Research.Geometry) : G.Transfer ∧ G.Yoccoz ∧ G.Neutral ∧ G.QuadraticGrowth ∧ G.VirtualTransfer := G.realizations_of_mlc mlc

end MLC.Problems
