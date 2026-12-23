# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md), part B (Lemma T at other primitive roots, question Q41). Part A, Lemma T at c = −7/4, is done (update 188).
* **Next step:** the inner neighbourhood for any period n: the general form of `airplane_inner_nhd` (`Mlc/Research/InnerCycle.lean`). First the two points of f_c^n near z₀ for c ≠ c₀ near c₀: `parabolic_order` with q = 1 and Rouché, as in `exists_newPt` (`Mlc/Research/SatelliteCycle.lean`).
  One of them is on the cycle of w(c) (`eventually_near_cycle`), so there is exactly one other point y(c); its multiplier is ≠ 1 and `eventually_not_cycleRoot_one` is (K′). Then copy the section on μ and τ with y(c) for `OtherPt`; `isPreconnected_of_localOpen` is general.
* **Then:** P6 for any n (from `airplane_nhd`), with the data of part B as a structure; then the second example, the real primitive root of period 4.
* **Stop rule:** if the inner neighbourhood for any n is not in Lean after two sessions, write in the plan where it stops, and close the plan with updates 188 and 189 as its result. Do not add an axiom.
* **State:** (L) and P1–P6 are done for −7/4 (updates 185–188), P1–P4 for any n. For any n also: the place of w(c), Milnor's lemma and (K′) (update 189). The next update is 190.
* **Waiting for the owner:** nothing.
