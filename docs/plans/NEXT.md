# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`primitive_roots.md`](primitive_roots.md), part B (Lemma T at every primitive root, question Q41). The proof on paper is in [`primitive_roots_proof.md`](primitive_roots_proof.md); it has no independent reader. Done in Lean: −7/4 (update 188), one real root for every period n ≥ 3 (update 190), one root that is not real for every period n ≥ 4 (update 191), E1 and E2 (update 192), E3 (update 193), E4 (update 194: Lemma T from the angles in `OddPull`, any winding; 13/31, 18/31).
* **Next step:** E5 of the table "Order in Lean" at the end of the proof: sections 4a–4d, 4f and step 5 of section 5, for one map f_{c₀} with a parabolic cycle of the exact period n ≥ 2 and multiplier 1. The aim is `OddPull` for the ends θ, θ′ of the outer gap, under the hypothesis d = n of 4e.
  1. First write 4a–4c out in full, on paper: each uses facts on arcs in one line. Check which facts on x_i, U_i and z_i are in Lean (`FDynPetal.lean`; a ray lands at z₁). A definition of i ≡ j that uses only the points x_i = f^{i−1}(c₀) needs no Fatou components.
  2. Compare the conditions with `OddPull`: `gap_left`, `gap_right` are (C); `base` comes from `exists_charPair` or needs its own `OffSector`; `lim` is the pair (θ, θ′).
  3. Step 5: c₀ = c₁. `OddPull.mem_wake_root`, `OddPull.land_together` and `exists_paraRay_lands_of_parabolic` are the tools.
* **Then:** E6 (section 4e, d = n), the statement on f_{c₀} for every primitive root.
* **Stop rule:** if E6 (section 4e) fails, close the plan with E4 and E5. Do not add an axiom.
* **State:** the next update is 195.
* **Waiting for the owner:** nothing.
