# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md), part B (Lemma T at every primitive root, question Q41). The proof on paper is in [`primitive_roots_proof.md`](primitive_roots_proof.md); it has no independent reader. Done in Lean: −7/4 (update 188), one real root for every period n ≥ 3 (update 190), one root that is not real for every period n ≥ 4 (update 191).
* **Next step:** E1 and E2 of the table "Order in Lean" at the end of the proof: Lemmas 1, 2 (angles) and Lemma 3 (a parabolic landing point gives a parameter ray at c). Before E1, read sections 1–3 of the proof critically; correct them there if a gap is found.
* **Then:** E3, E4. After E4 Lemma T follows from one pair of rays of f_{c₀}, for any winding (`PairPull` has only m′ = m + 1, which is false for example for 13/31, 18/31).
* **Stop rule:** if E2, or the open complement in Lemma 4, is not in Lean after one session each, write in the proof where it stops. If E6 (section 4e) fails, close the plan with E4 and E5. Do not add an axiom.
* **State:** no Lean was changed since update 191. The next update is 192.
* **Waiting for the owner:** nothing.
