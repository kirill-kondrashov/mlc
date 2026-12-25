# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`preperiodic_rays.md`](preperiodic_rays.md): Lemma T for the puzzle of periodic **and preperiodic** rays (Theorem (C)), so that every finitely renormalizable c can be treated. The owner asked on 2026-12-25 for the proof on paper and then for the formalization.
* **State of the paper:** "inner stays inner" has a proof: `hper` and `disj` are not needed, only that the graph is saturated (section 3.4). Part I (the transfer) is complete on paper. Part II (every finitely renormalizable c has such a graph) uses the theory of renormalization, which is not in Lean, and has one sketch (4.5).
  Written by an AI agent, no human reader. The numerical test (`preperiodic_graph_check.py`, real c) agrees: 60 of 60.
* **Next step: P4** of section 6 there (section 3.3), as update 210, in a new file `Mlc/Research/RaySystemPreperiodic.lean`. P1 to P3 are done (updates 208, 209): `raySystemInner` holds for every `Saturated` system over an open set with one pattern.
  1. Search first (`AGENTS.md`): the pull-back of a landing ray lands (`Lands`, `MisiurewiczRays.lean`, `exists_paraRay_of_not_goodRay`), and `exists_domain_of_raySystem` in `RaySystemOut.lean` for the periodic part 𝒲⁰, Y⁰.
  2. `exists_raySystem` for preperiodic i: one P with |(f^P)′(A_i)| > 1 for all i, if σ^l(i) is periodic and the orbits of the A_i miss 0.
  3. V = {x ∈ 𝒲⁰ : f_x^j(x) ∉ Γ⁰_x for 0 ≤ j ≤ l} is open and contains c. Over V there is a system: for x ∈ M by the pull-back and 2.; for x ∉ M by `exists_raySystem_of_exterior`.
  4. 𝒲 = the component of c in V: one pattern (`RaySystem.stable_pattern`); finitely many points bound it in M (`tailP l q`); off M it is a union of whole parameter rays.

  **After it:** P5 with P6 (Theorem (C) with the old condition 3), P7 (the depth m), P8 (an example that (B) does not reach).
  **Stop rule:** P4 two sessions (none is used); see section 6. Part II is not to be formalized without a decision of the owner.
* **Done before:** updates 199 to 209: (A) and (B), examples, that all cycles are repelling, and P1 to P3 ([`yoccoz_theorem.md`](yoccoz_theorem.md), [`finitely_renormalizable.md`](finitely_renormalizable.md), [`yoccoz_reading.md`](yoccoz_reading.md)).
  L1 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`); nothing of it is required here.
  The bridge to `QcEmbedding` is open: ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing.
* **Later:** L2 and L3 of [`external_libraries.md`](external_libraries.md) (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`). It blocks nothing.
* **State:** the next update is 210. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
