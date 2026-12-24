# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`finitely_renormalizable.md`](finitely_renormalizable.md): Lemma T at the parameters that are finitely many times renormalizable, without the straightening: the puzzle uses the rays at finitely many repelling cycles in place of the star at α. Chosen by the owner on 2026-12-24.
* **Done in Lean:** R1 to R7 (updates 201 to 205). The theorem (B) is `nonempty_parameterRealization_of_rays` in `Mlc/Research/RaySystemTheorem.lean`. The first renormalizable example is `exists_threeTip_parameterRealization` in
  `Mlc/Research/RealThreeCycle.lean`: the tip of the period-3 copy, near −1.7903. The theorem for the rays at α does not apply there (`ThreeTip.not_yoccozParam`).
* **Next step:** R8: uncountably many renormalizable real c with an **infinite critical orbit** that satisfy the hypotheses of (B). At the example of R7 Lemma T was known before (update 178); at these c it would be new for the repository.
  Ready: `ThreeCycle.realSystem` (the rays k/9 at every real x with a repelling cycle q₁ < 0 < q₂, q₃) and `RealSystem.nonempty_parameterRealization` (the hypotheses from the order on the line). Missing:
  1. the cycle q₁, q₂, q₃ on an interval of x, continuous in x (at one x: `ThreeTip.exists_cycle`);
  2. the itineraries of z_{3k} by nested intervals (pattern: `exists_stage_step` in `YoccozExample.lean`);
  3. the infinite orbit and the uncountability (pattern: the end of `YoccozExample.lean`).
* **Doubt:** that every finitely renormalizable c has good rays is not proved, also not on paper (section 3 of the plan); the numerical test found them for 20 of 24 real parameters.
* **Stop rule:** if R8 is not done after two sessions, stop and ask the owner. Sessions used for R8: 0 of 2. Do not add an axiom.
* **For all the work (the owner's rule):** search Tau Ceti and Mathlib before you prove something general; see `AGENTS.md`. The study itself is in `ROADMAP.md`, section "Tau Ceti and Mathlib: use what exists". Its step 1, the inventory, is
  not started; do it after R8, or earlier if the owner says so.
* **Later, in this order (the owner's choice):** an independent reading of the proof of updates 199 and 204 with a literature search; the classical translation of the hypotheses of update 199, first that the parameters of update 200 have no indifferent cycle.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** nothing.
* **State:** the next update is 206. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
