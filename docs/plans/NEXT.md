# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`finitely_renormalizable.md`](finitely_renormalizable.md): Lemma T at the parameters that are finitely many times renormalizable, without the straightening: the puzzle uses the rays at finitely many repelling cycles in place of the star at α. Chosen by the owner on 2026-12-24.
* **Done in Lean:** R1 to R6 (updates 201 to 204). The theorem (B) is `nonempty_parameterRealization_of_rays` in `Mlc/Research/RaySystemTheorem.lean`.
* **Next step:** R7, an example: a real c that is renormalizable and satisfies the hypotheses of (B). Without it (B) can say no more than the theorem of update 199. The parameter, the rays and a sketch are in **section 3c** of the plan:
  c = −1.79032749…, the tip of the period-3 copy, with the six rays k/9 (k = 1, 2, 4, 5, 7, 8). In this order:
  1. the landing: the pairs 4/9 and 5/9, 1/9 and 8/9, 2/9 and 7/9 land at the three real points of one repelling cycle. This is the only part without a pattern in the repository, so do it first;
  2. each pair separates the real points on its two sides (pattern: `real_separation` in `YoccozReal.lean`);
  3. the three hypotheses (pattern: `closure_piece_disjoint`, `yoccozParam_of_letters`), then (B).
* **What the example is worth:** Lemma T is known at this c (update 178). The point is only that the hypotheses of (B) can hold at a renormalizable c. Then take real c in the period-3 window with an infinite critical orbit (pattern: `YoccozExample.lean`).
* **Doubt:** section 3c is a sketch with floating-point numbers. That every finitely renormalizable c has good rays is not proved, also not on paper (section 3); the numerical test found them for 20 of 24 real parameters.
* **Stop rule:** if there is no example after two sessions, stop and ask the owner. Sessions used for R7: 0 of 2. Do not add an axiom.
* **Later, in this order (the owner's choice):** an independent reading of the proof of updates 199 and 204 with a literature search; the classical translation of the hypotheses of update 199, first that the parameters of update 200 have no indifferent cycle.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** nothing.
* **State:** the next update is 205. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
