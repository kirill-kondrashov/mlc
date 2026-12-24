# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`yoccoz_theorem.md`](yoccoz_theorem.md): Lemma T at the parameters that are not renormalizable (the theorem of Yoccoz in the parameter plane, question Q42). The proof on paper is complete: [`yoccoz_theorem_proof.md`](yoccoz_theorem_proof.md); it has no independent reader.
* **Done in Lean:** Y1 (update 197): `energy_box` (`Mlc/Foundations/FDynEnergyBox.lean`) and `subsingleton_of_small_energy` (`Mlc/Foundations/FDynEnergyPoint.lean`). Y2 and Y3 (update 198), `Mlc/Research/Yoccoz*.lean`: the star of the rays at α (`Star`, `Star.stable`, `AlphaPair.exists_star_of_mem_wake`), the pieces (`jointDom`, `jointPiece`, `paraPiece`), the count outside K (`AlphaPair.encard_paraPiece_le_critCount`).
* **Next step:** Y4 (sections 4 and 5 of the proof): condition (P) for a closed box in 𝒯_N (`BoxProper`, from `AlphaPair.mem_paraPiece_of_closure`), the estimate over a compact set, the inner pieces, the functions V_n. Then Y5 (the sum Σ 1/D_n with `critCount` and the tableau) and Y6.
* **Stop rule:** if a step of the proof fails, write it in section 10 of the proof and ask the owner. Do not add an axiom.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it. The dynamical part that is really proved is `puzzle_shrinks_of_critical_orbit_single`.
* **State:** the next update is 199. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
* **Waiting for the owner:** nothing.
