# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`preperiodic_rays.md`](preperiodic_rays.md): Lemma T for the puzzle of periodic **and preperiodic** rays (Theorem (C)), so that every finitely renormalizable c can be treated. The owner asked on 2026-12-25 for the proof on paper and then for the formalization.
* **State:** Part I is done, on paper and in Lean: P1 to P8 (updates 208 to 213). Theorem (C) is in `PreperiodicTheorem.lean`, an example in `RealTwoOrbit.lean` (uncountably many real c in the satellite copy of the period 2).
  Part II (every finitely renormalizable c has such a graph) is on paper only, with one sketch (4.5); it uses the theory of renormalization, which is not in Lean. Written by an AI agent, no human reader.
* **Found in P8:** the example is *not* out of reach of the periodic rays (Theorem (B)), as the plan had said: numerically one more cycle in the graph suffices (section 7 of the plan).
* **Answered for real c (2026-12-26, on paper and numerically, no human reader):** periodic rays at more cycles suffice for every finitely renormalizable real c (Proposition (E), section 8 of the plan). So Theorem (B) is enough there. The proof is one-dimensional and uses no quadratic-like maps. Numerically: 420 of 420 parameters, periods 1 to 7.
  Section 8 was re-read line by line (by an AI agent): no error; two steps are added in 8.6, and Case 2 has its own test, 414 of 414 for m ≥ 8.
  For complex c it is open; section 8.8 says what is missing.
* **Decided by the owner (2026-12-26): formalize (E) for real c, first with p = 1.** The case p = 1 is **done (update 214)**: Lemma T at every real x ∈ M that is not renormalizable on the intervals of the line, with no other hypothesis
  (`nonempty_parameterRealization_of_not_realRenormalizable` in `RealNotRenormalizable.lean`). The table of steps is section 9 of the plan.
* **Next step: E6, every finitely renormalizable real c** (section 9, "For E6"). First on paper: the list of the facts of `CoreData` that are really used, for Q = f^p on the last interval [−B, B], and how "all cycles are repelling" gives them (8.1). Then make them the fields of a structure and
  move E2 and E3 to it, with p = 1 as an instance. Then 8.6 for the times that are not multiples of p.
  **Stop rule:** two sessions for the structure and its instance f^p. If a quadratic-like map or a straightening is needed anywhere, stop and ask. Complex c (section 8.8) and Part II are not to be formalized without a decision of the owner.
* **Done before:** updates 199 to 214: (A) and (B), examples, that all cycles are repelling, and P1 to P8 ([`yoccoz_theorem.md`](yoccoz_theorem.md), [`finitely_renormalizable.md`](finitely_renormalizable.md), [`yoccoz_reading.md`](yoccoz_reading.md)).
  L1 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`); nothing of it is required here.
  The bridge to `QcEmbedding` is open: ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing.
* **Later:** L2 and L3 of [`external_libraries.md`](external_libraries.md) (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`). It blocks nothing.
* **Branch:** the next update is 215. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
