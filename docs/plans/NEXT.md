# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`preperiodic_rays.md`](preperiodic_rays.md): Lemma T for the puzzle of periodic **and preperiodic** rays (Theorem (C)), so that every finitely renormalizable c can be treated. The owner asked on 2026-12-25 for the proof on paper and then for the formalization.
* **State of the paper:** "inner stays inner" has a proof: `hper` and `disj` are not needed, only that the graph is saturated (section 3.4). Part I (the transfer) is complete on paper. Part II (every finitely renormalizable c has such a graph) uses the theory of renormalization, which is not in Lean, and has one sketch (4.5).
  Written by an AI agent, no human reader. The numerical test (`preperiodic_graph_check.py`, real c) agrees: 60 of 60.
* **Next step: P8** of section 6 there, as update 213: an example that (B) does not reach, a real c in the satellite copy of the period 2. P1 to P7 are done (updates 208 to 212): Theorem (C) with each of the conditions 3, 3* and 3′ is in `PreperiodicTheorem.lean`.
  1. Read first the earlier example: `RealRaySystem.lean`, `RealThreeCycle.lean`, `RealThreeOrbit.lean`, `BlockItinerary.lean`, and section 4 of the plan (the graph of (D)).
  2. On paper: choose c (R = f² not renormalizable), the graph cycle(β) = {α_f} with f^{−2} of the rays at the cycle of α, and check (a), (b), 1 and one of 3, 3′ by hand. With 3′ the hypothesis 2 is not needed. Write it in the plan; test it with `preperiodic_graph_check.py`.
  3. `RealRaySystem.lean` for preperiodic real points; then the example.

  **Stop rule:** none was set by the owner for P8 (medium risk, about 500 lines); if it takes more than two sessions, write what is missing and ask. Part II is not to be formalized without a decision of the owner.
* **Done before:** updates 199 to 212: (A) and (B), examples, that all cycles are repelling, and P1 to P7 ([`yoccoz_theorem.md`](yoccoz_theorem.md), [`finitely_renormalizable.md`](finitely_renormalizable.md), [`yoccoz_reading.md`](yoccoz_reading.md)).
  L1 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`); nothing of it is required here.
  The bridge to `QcEmbedding` is open: ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing.
* **Later:** L2 and L3 of [`external_libraries.md`](external_libraries.md) (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`). It blocks nothing.
* **State:** the next update is 213. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
