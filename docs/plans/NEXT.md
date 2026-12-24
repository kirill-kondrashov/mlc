# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`finitely_renormalizable.md`](finitely_renormalizable.md): Lemma T at the parameters that are finitely many times renormalizable, without the straightening: the puzzle uses the rays at finitely many repelling cycles in place of the star at α. Chosen by the owner on 2026-12-24.
* **Done in Lean:** R1 (update 201), R2 and R3 (update 202): `RaySystem.stable_pattern`, `RaySystem.mem_piece_iff`, `RaySystem.mem_piece_congr`, `exists_domain_of_raySystem` (`Mlc/Research/RaySystem*.lean`). The two places where the idea could fail are done. Sessions used: 2 of 4.
* **Next step:** R4, the pieces over the parameters: `YoccozJoint`, then `YoccozCount` and `YoccozEnergy`, for `RaySystem` in place of `Star`. Only `eventually_not_mem_piece_zero` needs a new argument: use `mem_piece_congr` in place of `sector_dichotomy`. To avoid a second copy of about 1100 lines, first look
  whether the proofs can be stated for a family of graphs with the few properties that they use (closed jointly in c and z, invariant, rays with countably many angles, `exists_ray_point`, constant relation of the rays at depth 0). Then R5. Read section 3a of the plan: 𝒲 has finitely many roots, not one.
* **Doubt:** condition 3 of the theorem is not automatic (section 3 of the plan). A numerical test on real c found good cycles for all tested parameters that are renormalizable once; this is no proof.
* **Stop rule:** if the theorem is not in Lean after four sessions, stop and ask the owner. Do not add an axiom.
* **Later, in this order (the owner's choice):** an independent reading of the proof of update 199 with a literature search; the classical translation of the hypotheses of update 199, first that the parameters of update 200 have no indifferent cycle.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** nothing.
* **State:** the next update is 203. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
