# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md), part B (Lemma T at every primitive root, question Q41). The proof on paper is in [`primitive_roots_proof.md`](primitive_roots_proof.md); it has no independent reader. Done in Lean: −7/4 (update 188), one real root for every period n ≥ 3 (update 190), one root that is not real for every period n ≥ 4 (update 191), E1 and E2 (update 192).
* **Next step:** E3 of the table "Order in Lean" at the end of the proof: Lemma 4 (a characteristic pair of f_{c₀} gives a wake with its data), Lemma 4′, P3 for any winding, and `PairPull`, `PullLimit` with any m′ > m. Tools: `exists_charPair`, `sameHalf_of_side`, `not_mem_wake_of_parabolic`.
  `sameHalf_of_side` gives κ ∈ {0, 1/2} for x + k; `landing_eq_of_itineraries` asks for signs κ ∈ {0, ±1/2} of the angle itself, for the periodic part of the orbit. The first task is this translation and the pull-back of the preperiodic part.
* **Before E3:** read section 3 of the proof critically, in particular that X ∖ S is open at a c ∈ M where a, b land at different points. Section 1 had an error (two pairs at one point can cross); check sections 3 and 4 for the same use of "pairs do not cross".
* **Then:** E4. After E4 Lemma T follows from one pair of rays of f_{c₀}, for any winding (`PairPull` has only m′ = m + 1, which is false for example for 13/31, 18/31).
* **Stop rule:** if the open complement in Lemma 4 is not in Lean after one session, write in the proof where it stops. If E6 (section 4e) fails, close the plan with E4 and E5. Do not add an axiom.
* **State:** the next update is 193.
* **Waiting for the owner:** nothing.
