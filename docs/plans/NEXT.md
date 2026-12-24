# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`yoccoz_theorem.md`](yoccoz_theorem.md): Lemma T at the parameters that are not renormalizable (the theorem of Yoccoz in the parameter plane, question Q42). The proof on paper is complete: [`yoccoz_theorem_proof.md`](yoccoz_theorem_proof.md); it has no independent reader.
* **Done in Lean:** Y1 (update 197): `energy_box` (`Mlc/Foundations/FDynEnergyBox.lean`) and `subsingleton_of_small_energy` (`Mlc/Foundations/FDynEnergyPoint.lean`).
* **Next step:** Y2: the rays at α move continuously over the wake; the set 𝒯_N is open in ℂ²; the parameter pieces 𝒫_n and condition (P) (`BoxProper`). First look for the tools in `Mlc/Research/PairTransfer.lean` (`eventually_sideOn_iff`, `data_of_mem_wake`) and `eventually_continued_points`. Then Y3, the count outside K: this is the step with the highest risk.
* **Stop rule:** if Y3 is not in Lean after two sessions, register Y1 and Y2 alone. If a step of the proof fails, write it in section 10 of the proof and ask the owner. Do not add an axiom.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it. The dynamical part that is really proved is `puzzle_shrinks_of_critical_orbit_single`.
* **State:** the next update is 198. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
* **Waiting for the owner:** nothing.
