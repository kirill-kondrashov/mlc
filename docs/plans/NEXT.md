# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md), part B (Lemma T at every primitive root, question Q41). The proof on paper is in [`primitive_roots_proof.md`](primitive_roots_proof.md); it has no independent reader. Done in Lean: −7/4 (update 188), one real root for every period n ≥ 3 (update 190), one root that is not real for every period n ≥ 4 (update 191), E1 and E2 (update 192), E3 (update 193).
* **Next step:** E4 of the table "Order in Lean" at the end of the proof: Lemma T at the common landing point c₀ of θ, θ′ from the angles in `OddPull` alone, for any winding. `OddPull.exists_roots` gives the wakes W_k, W and their data. What is missing is section 5, steps 3–6:
  1. (L) on ⋂W_k: `PairNest` already has any m, m′; its hypothesis on f^j(c), 1 ≤ j < n, came from the chain of `WakeNest`, which asks for m′ = m + 1. Off cl W use S₂ of step 3; for c ∈ W nothing is needed, as θ, θ′ land together there (`PairAngles.data_of_mem_wake`).
  2. The outer fibre: `not_lands_together_off_wake` follows from `PairAngles.mem_wake_of_sideIn` and `sideIn_of_lands_together_odd`. `WakeNest` has the field `chain`, and `PrimRoot`, `WakeNest.outer_fibre` have m + 1 in their statements; only the period of θ′ is used in P5.
  3. The first example: 13/31, 18/31 with the pair 5/12, 7/12 (m = 13, m′ = 18). `OddPull` holds there by a computer check. In Lean `PairAngles.half` is for all i and φ, so it needs a lemma that reduces i to the finite orbit.
* **Before E4:** read step 3 of section 5 critically (the frontier of S₂).
* **Then:** E5, E6 (section 4), the statement on f_{c₀} for every primitive root.
* **Stop rule:** if E6 (section 4e) fails, close the plan with E4 and E5. Do not add an axiom.
* **State:** the next update is 194.
* **Waiting for the owner:** nothing.
