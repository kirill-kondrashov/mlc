# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md), part B (Lemma T at every primitive root, question Q41). The proof on paper is in [`primitive_roots_proof.md`](primitive_roots_proof.md); it has no independent reader. Done in Lean: −7/4 (update 188), one real root for every period n ≥ 3 (update 190), one root that is not real for every period n ≥ 4 (update 191), E1–E4 (updates 192–194), E5 (update 195: `nonempty_parameterRealization_of_separated`, Lemma T at c₀ from two hypotheses on f_{c₀}).
* **What is left:** the two hypotheses for every parabolic f_{c₀} with the multiplier 1 over the exact period n ≥ 2: **(R)** a ray fixed by n doublings lands at the cycle; **(S)** pairs of rational rays that fall on repelling cycles separate the points of the cycle.
* **Next step:** E6, first (R). The sketch is in section 4 of the proof, "What is left": for c ∉ M near c₀ at most two fixed points of f_c^n have the itinerary of the cycle.
  1. First write the sketch out in full, on paper. The critical point: the half of a point that is joined to a ray by a path off the cut, for c near c₀.
  2. c₀ is a limit of c ∉ M. Look at `FDynRootParabolic.lean` (`c₀ ∉ interior M` at a landing point of a parameter ray) and at `finite_parabolic` for the tools.
  3. The itinerary for points: `exists_signed_branch`, `landing_eq_of_itineraries` (`Mlc/Research/ExteriorItinerary.lean`); two fixed points at ζ: `exists_two_fixed`; the arcs: `exists_return`, `Quad` (`Mlc/Research/CyclePullback.lean`, for any d ≥ 2).
* **Then:** (S), by the second fixed point y and "The contradiction" in 4e; the case d = 1 is separate (`CycleClasses` asks for d ≥ 2).
* **Stop rule:** if (R) or (S) is not in Lean after one session each, write down where it stops; if it fails, close the plan with update 195 and its two hypotheses. Do not add an axiom.
* **State:** the next update is 196.
* **Waiting for the owner:** nothing.
