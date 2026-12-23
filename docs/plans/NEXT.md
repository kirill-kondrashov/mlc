# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md) (Lemma T at the primitive roots, first at c = −7/4, question Q41).
* **Next step:** P5, the inner part: a small connected N′ ⊂ M ∩ cl W with c₀ = −7/4 in its interior relative to M ∩ cl W. New file `Mlc/Research/InnerCycle.lean`; the models are `Mlc/Research/SatelliteCycle.lean` and `Mlc/Research/SatelliteRoot.lean`.
  Start with what does not need the branch point: θ, θ′ land together at w(c) for c ∈ M ∩ W (last part of `exists_airplane_nest`), w(c) has the exact period 3, and (K′). Then y(c) and its multiplier ρ near c₀. This is the part with the high risk.
* **Then:** P6 (Lemma T at −7/4); its outer half is `airplane_outer_fibre` (`Mlc/Research/OuterFibre.lean`).
* **Stop rule:** if P5 fails at the branch point c₀, use the parameter c = c₀ + s², where the two cycles are holomorphic in s. If that fails too, stop and write in the plan where.
* **State:** (L) and P1–P4 are done (updates 185–187), for any period n. The next update is 188.
* **Waiting for the owner:** nothing.
