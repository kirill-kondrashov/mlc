# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`external_libraries.md`](external_libraries.md): use what other Lean repositories have. The owner asked for it on 2026-12-24, for all the work.
* **Done:** L1a and L1b (2026-12-25): the **measurable Riemann mapping theorem** compiles with our Lean and Mathlib `v4.36.0` (159 of 159 files), axioms `propext`, `Classical.choice`, `Quot.sound` only. Section 3a of the plan has the result.
  The port has a repository of its own since 2026-12-25: [`kirill-kondrashov/measurable-riemann-mapping`](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (`fcf193f`, local: `/home/kir/pers/measurable-riemann-mapping`).
  `lake build` works there (5 min 13 s with 14 threads, Mathlib ready), and `AxiomCheck.lean` checks the axioms of the three theorems at every build. Nothing of it is required in `lakefile.lean` here.
* **Next step:** the end of L1c, in the repository of the port: points 4 and 5 of section 6 of the plan. CI on GitHub (`lake exe cache get`, `lake build`), measure its time; when it is green, the tag `v4.36.0`.
  `lake exe cache get` in a fresh clone was not tried: the first build used a copy of the Mathlib of this repository. **Then** R8, below.
* **Doubt:** the theorem alone is not the straightening: the surgery is missing, and our `QcEmbedding` is `C¹` while the solution is only in `W^{1,2}_loc`.
* **After that:** R8 of [`finitely_renormalizable.md`](finitely_renormalizable.md): uncountably many renormalizable real c with an **infinite critical orbit** that satisfy the hypotheses of (B). It does not need the port, and it is ready to start:
  R1 to R7 are done (updates 201 to 205), the first renormalizable example is `exists_threeTip_parameterRealization` in `Mlc/Research/RealThreeCycle.lean`. Ready tools: `ThreeCycle.realSystem`, `RealSystem.nonempty_parameterRealization`. Missing:
  1. the cycle q₁, q₂, q₃ on an interval of x, continuous in x (at one x: `ThreeTip.exists_cycle`);
  2. the itineraries of z_{3k} by nested intervals (pattern: `exists_stage_step` in `YoccozExample.lean`);
  3. the infinite orbit and the uncountability (pattern: the end of `YoccozExample.lean`).

  Stop rule for R8: two sessions, 0 used.
* **Later, in this order (the owner's choice):** an independent reading of the proof of updates 199 and 204 with a literature search; the classical translation of the hypotheses of update 199, first that the parameters of update 200 have no indifferent cycle.
  Also: L2 and L3 of the plan (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6). It blocks nothing.
* **State:** the next update is 206. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
