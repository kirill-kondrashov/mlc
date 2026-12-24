# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`external_libraries.md`](external_libraries.md): use what other Lean repositories have. The owner asked for it on 2026-12-24, for all the work.
* **Next step:** L1a, then L1b: port to our Lean and Mathlib `v4.36.0` the part of `will1491/no-wandering-domains` (with the part of Carleson that it needs) that proves the **measurable Riemann mapping theorem**. The commands are in section 5 of the plan.
  In a first trial 34 of 158 files compile without a change; the 14 that fail have 1 to 13 errors each. Then `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound` are allowed (Carleson has files with `sorry`). Vendor nothing before this check.
* **Doubt:** the number of errors in the 110 files that wait is unknown, and 120 000 vendored lines can make the CI slow. The theorem alone is not the straightening: the surgery is still missing.
* **Stop rule:** if L1a and L1b do not compile after two sessions, stop and write down what is left. Sessions used: 0 of 2. Do not add an axiom.
* **After it (or before it, if the owner says so):** R8 of [`finitely_renormalizable.md`](finitely_renormalizable.md): uncountably many renormalizable real c with an **infinite critical orbit** that satisfy the hypotheses of (B). It does not need L1, and it is ready to start:
  R1 to R7 are done (updates 201 to 205), the first renormalizable example is `exists_threeTip_parameterRealization` in `Mlc/Research/RealThreeCycle.lean`. Ready tools: `ThreeCycle.realSystem`, `RealSystem.nonempty_parameterRealization`. Missing:
  1. the cycle q₁, q₂, q₃ on an interval of x, continuous in x (at one x: `ThreeTip.exists_cycle`);
  2. the itineraries of z_{3k} by nested intervals (pattern: `exists_stage_step` in `YoccozExample.lean`);
  3. the infinite orbit and the uncountability (pattern: the end of `YoccozExample.lean`).

  Stop rule for R8: two sessions, 0 used.
* **Later, in this order (the owner's choice):** an independent reading of the proof of updates 199 and 204 with a literature search; the classical translation of the hypotheses of update 199, first that the parameters of update 200 have no indifferent cycle.
  Also: L2 and L3 of the plan (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** nothing.
* **State:** the next update is 206. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
