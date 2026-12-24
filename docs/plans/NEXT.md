# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`finitely_renormalizable.md`](finitely_renormalizable.md): Lemma T at the parameters that are finitely many times renormalizable, without the straightening: the puzzle uses the rays at finitely many repelling cycles in place of the star at α. Chosen by the owner on 2026-12-24.
* **Done in Lean:** the theorem (B), `nonempty_parameterRealization_of_rays` (update 204, `Mlc/Research/RaySystemTheorem.lean`), after three sessions of four. The steps R1 to R6 are done.
* **Next step:** R7, an example: a real c that is renormalizable once and satisfies the hypotheses of (B). Without it (B) can say no more than the theorem of update 199. Start with one parameter whose critical orbit is finite, as c = −2 was the first example for (A) (`YoccozReal.lean`):
  the tip of the period-3 copy, where the critical orbit falls on the β-fixed point of the renormalization. First find a good cycle with [`renormalizable_gap_check.py`](renormalizable_gap_check.py), then write the proof on paper: which real points the rays of the cycle separate, and why infinitely many
  critical rings are genuine. Lemma T itself is known at such a parameter (update 178); the point is only that the hypotheses of (B) can hold at a renormalizable c. Then ask for an infinite critical orbit, as in `YoccozExample.lean`.
* **Doubt:** condition 3 of the theorem is not automatic (section 3 of the plan). A numerical test on real c found good cycles for 20 of 24 parameters; this is no proof. That every finitely renormalizable c has such rays is not proved, also not on paper.
* **Stop rule:** if there is no example after two sessions, stop and ask the owner. Do not add an axiom.
* **Later, in this order (the owner's choice):** an independent reading of the proof of updates 199 and 204 with a literature search; the classical translation of the hypotheses of update 199, first that the parameters of update 200 have no indifferent cycle.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** nothing.
* **State:** the next update is 205. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
