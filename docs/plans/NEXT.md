# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`yoccoz_example.md`](yoccoz_example.md): parameters that satisfy the hypotheses of `nonempty_parameterRealization_of_yoccoz` (update 199). Chosen by the owner on 2026-12-24. Goal (G1): c = −2, so the theorem is not vacuous. Goal (G2): real c with an infinite critical orbit.
* **Done in Lean:** nothing yet. The proof is a sketch on paper; it does not use the theory of Milnor and Thurston.
* **Next step:** X0 (read the sketch critically, write out the start of section 3), then X1 (the rays 1/3, 2/3 at α for real c near −2) and X2 (real points in different parts A, B, C are in different pieces of depth 1; from the letters to the hypotheses). Then X3, c = −2, and register.
* **Stop rule:** if (G2) is not in Lean after two sessions, register (G1) alone. If a step of the sketch fails, write it in the plan and ask the owner. Do not add an axiom.
* **Later, the owner's choice:** the parameters that are finitely many times renormalizable; an independent reading of the proof of update 199 with a literature search.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** nothing.
* **State:** the next update is 200. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
