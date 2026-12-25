# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`preperiodic_rays.md`](preperiodic_rays.md): Lemma T for the puzzle of periodic **and preperiodic** rays (Theorem (C)), so that every finitely renormalizable c can be treated. The owner asked on 2026-12-25 for the proof on paper and then for the formalization.
* **State of the paper:** "inner stays inner" has a proof: `hper` and `disj` are not needed, only that the graph is saturated (section 3.4). Part I (the transfer) is complete on paper. Part II (every finitely renormalizable c has such a graph) uses the theory of renormalization, which is not in Lean, and has one sketch (4.5).
  Written by an AI agent, no human reader. The numerical test (`preperiodic_graph_check.py`, real c) agrees: 60 of 60.
* **Next step: P7** of section 6 there (sections 3.5 to 3.8), as update 212: the depth m in place of 1. P1 to P6 are done (updates 208 to 211): Theorem (C) with the condition 3 is `nonempty_parameterRealization_of_preperiodic_rays` (`PreperiodicTheorem.lean`).
  1. Read first where the depth 1 is used: `GraphFamilyInner.lean` (`InnerFamily.near`, `touch_eventually`, `not_touch_of_not_touch`), `YoccozCut.lean`, `YoccozPoint.lean` (`iInter_closure_eq`), `YoccozSum.lean`. Write the list in the plan.
  2. `near` and `touch_eventually` at the depth m: `sat` for f^m by induction (3.4 (iii)), `near` with ρ/2^{m−1} in place of ρ (3.5). Keep the old statements as the case m = 1.
  3. The sum: only the n of one residue class modulo m (3.8). Then the hypothesis 3*, and 3′ ⟹ 3* (the critical point is not recurrent: `critCount` is bounded).

  **After it:** P8 (an example that (B) does not reach: a real c in the satellite copy of the period 2).
  **Stop rule:** none was set by the owner for P7 (medium risk); if it takes more than two sessions, write what is missing and ask. Part II is not to be formalized without a decision of the owner.
* **Done before:** updates 199 to 211: (A) and (B), examples, that all cycles are repelling, and P1 to P6 ([`yoccoz_theorem.md`](yoccoz_theorem.md), [`finitely_renormalizable.md`](finitely_renormalizable.md), [`yoccoz_reading.md`](yoccoz_reading.md)).
  L1 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`); nothing of it is required here.
  The bridge to `QcEmbedding` is open: ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing.
* **Later:** L2 and L3 of [`external_libraries.md`](external_libraries.md) (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`). It blocks nothing.
* **State:** the next update is 212. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
