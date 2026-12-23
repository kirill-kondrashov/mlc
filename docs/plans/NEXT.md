# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md) (Lemma T at the primitive roots, first at c = −7/4, question Q41).
* **Next step:** P3 and P4, the outer fibre: ⋂_k (M ∩ cl W_k) ∖ W = {−7/4}. New file `Mlc/Research/OuterFibre.lean`. The input is `exists_airplane_nest` (`Mlc/Research/AirplanePairs.lean`) and the structure `WakeNest` (`Mlc/Research/WakePullback.lean`).
  P3 first: if θ, θ′ land together at a repelling point, c is inside the pair.
* **Then:** P5 (the inner part; the part with the high risk), P6 (Lemma T at −7/4).
* **Stop rule:** if the openness of A₀ in P4 (`sideOn_eventually_of_mem`) cannot be proved by the method of the plan, stop and write in the plan where.
* **State:** (L), P1 and P2b are done (updates 185, 186), for any period n, and there is no exceptional set E any more. The next update is 187.
* **Waiting for the owner:** nothing.
