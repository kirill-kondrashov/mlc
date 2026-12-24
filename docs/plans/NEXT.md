# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`yoccoz_theorem.md`](yoccoz_theorem.md): Lemma T at the parameters that are not renormalizable (the theorem of Yoccoz in the parameter plane). Chosen by the owner on 2026-12-24.
* **Next step:** Y0, on paper only: write section 3 out in full, above all the bound "F_n takes each value at most D_n times"; check the two points "to check" in section 2; find one parameter with an infinite critical orbit that satisfies the hypotheses. Then Y1 (the energy estimate) and Y4 in Lean.
* **Stop rule:** if the bound fails on paper, write down where and ask the owner; the usual proof with holomorphic motions is a much larger plan. Do not add an axiom.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it. The dynamical part that is really proved is `puzzle_shrinks_of_critical_orbit_single`.
* **State:** the last plan (question Q41, every parameter with an indifferent cycle) is finished in update 196. The next update is 197; it needs a new question in `docs/programme/questions.json`. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
* **Waiting for the owner:** nothing.
