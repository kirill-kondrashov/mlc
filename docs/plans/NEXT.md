# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md) (Lemma T at the primitive roots, first at c = −7/4, question Q41).
* **Next step:** P1, the parameter rays at −7/4: θ = 3/7 and θ′ = 4/7 land at −7/4, and the pairs θ_k, θ′_k land together at x_k with W ⊂ W_{k+1} ⊂ W_k. New file `Mlc/Research/AirplanePairs.lean`; the pair 0 is `exists_tipWake_two`,
  the step k → k + 1 is `paraRays_land_of_chain` with N = 2.
* **Then:** P2b (the structure `PairNest` for c ∈ M in all W_k, so that `PairNest.limits_land_together` applies), P3, P4 (the outer fibre), P5, P6 (Lemma T at −7/4).
* **Stop rule:** if `ChainTop` for the pairs of P1 cannot be proved by the method of the plan, stop and write in the plan where.
* **State:** the lemma (L) is in the library since update 185 (`Mlc/Research/StripBranch.lean`), with the pairs of rays as hypotheses. They are not verified at any parameter yet. The next update is 186.
* **Waiting for the owner:** nothing.
