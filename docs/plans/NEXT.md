# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`finitely_renormalizable.md`](finitely_renormalizable.md): Lemma T at the parameters that are finitely many times renormalizable, without the straightening: the puzzle uses the rays at finitely many repelling cycles in place of the star at α. Chosen by the owner on 2026-12-24.
* **Done in Lean:** R1 and the first part of R2 (update 201, `Mlc/Research/RaySystem.lean`): `RaySystem`, `RaySystem.unique`, `RaySystem.stable`, `RaySystem.stable_pattern`, `exists_raySystem`. Sessions used: 1 of 4.
* **Next step:** the rest of R2: the graph of a system is closed and invariant, and two points are in one piece of depth 0 exactly when no single star separates them (`MLC.Foundations.Wind.janiszewski`, as in `Star.touch_unique`). Then R3, the smallest wake. These two are the places where the idea can fail.
* **Doubt:** condition 3 of the theorem is not automatic (section 3 of the plan). A numerical test on real c found good cycles for all tested parameters that are renormalizable once; this is no proof.
* **Stop rule:** if the proof of R2 or R3 fails, write it in the plan and ask the owner. If the theorem is not in Lean after four sessions, stop and ask. Do not add an axiom.
* **Later, in this order (the owner's choice):** an independent reading of the proof of update 199 with a literature search; the classical translation of the hypotheses of update 199, first that the parameters of update 200 have no indifferent cycle.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** nothing.
* **State:** the next update is 202. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
