# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md), part B (Lemma T at other primitive roots, question Q41). Part A, Lemma T at c = −7/4, is done (update 188).
* **Next step:** decide if part B is possible, on paper first. Main question: for a primitive root c₀ of period n, is the common landing point w(c) of θ, θ′ near the parabolic cycle for c ∈ M ∩ W near c₀? The idea in the section "Part B" reduces it to Milnor's Lemma 2.7 for repelling cycles (at most two rays, if the rays do not rotate).
  So check first if the proof of `Portrait.one_orbit` (`Mlc/Foundations/FDynOneOrbit.lean`) works with three orbits of gaps.
* **Then:** the inner part for any n (two zeros by `parabolic_order` with q = 1 and Rouché; `isPreconnected_of_localOpen` is general), then the second example, the real primitive root of period 4.
* **Stop rule:** if the place of w(c) or Milnor's lemma has a gap after one session, stop part B, write in the plan where, and close the plan with part A as its result. Do not add an axiom.
* **State:** (L) and P1–P6 are done (updates 185–188); P1–P4 for any period n, P5 and P6 for −7/4 only. The next update is 189.
* **Waiting for the owner:** nothing.
