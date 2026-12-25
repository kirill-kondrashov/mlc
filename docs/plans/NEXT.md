# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`external_libraries.md`](external_libraries.md): use what other Lean repositories have. The owner asked for it on 2026-12-24, for all the work.
* **Done:** L1a and L1b (2026-12-25): the **measurable Riemann mapping theorem** compiles with our Lean and Mathlib `v4.36.0` (159 of 159 files), axioms `propext`, `Classical.choice`, `Quot.sound` only. Section 3a of the plan has the result.
  The port has a repository of its own since 2026-12-25: [`kirill-kondrashov/measurable-riemann-mapping`](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (tag `v4.36.0`, commit `14c8d9a`; local: `/home/kir/pers/measurable-riemann-mapping`).
  `lake build` works there (5 min 13 s with 14 threads, Mathlib ready), and `AxiomCheck.lean` checks the axioms of the three theorems at every build. Nothing of it is required in `lakefile.lean` here.
  L1c is done but for the bridge to `QcEmbedding`: CI on GitHub is green from a fresh clone, 14 min 11 s (`lake exe cache get` 1 min 30 s, `lake build` 12 min 37 s).
* **Doubt:** the theorem alone is not the straightening: the surgery is missing, and our `QcEmbedding` is `C¹` while the solution is only in `W^{1,2}_loc`.
* **Done:** R8 of [`finitely_renormalizable.md`](finitely_renormalizable.md) (update 206, 2026-12-25): uncountably many renormalizable real c with an infinite critical orbit that satisfy the hypotheses of (B)
  (`not_countable_renormalizable_parameterRealization` in `Mlc/Research/RealThreeOrbit.lean`). So R1 to R8 are done, and that plan is finished; its section 3e has what R8 found.
* **Done:** the second reading of updates 199 and 204 with a literature search (2026-12-25): [`yoccoz_reading.md`](yoccoz_reading.md). No error found; the reader was an AI agent, not a human.
  The strategy is known (Hubbard 1993, sections 13 and 14.3: length and area, no holomorphic motion, a larger graph in place of the straightening); our estimate of the area was not found in the literature.
* **Done:** update 207 (2026-12-25): under "0 in all the domains" and "no f^j(0), j ≥ 1, in all P_n(0)" every cycle of f_c is repelling (`GraphFamily.allCyclesRepelling` in `Mlc/Research/CyclesRepelling.lean`).
  So the parameters of updates 200 and 206 have no indifferent cycle. What is left of the classical translation is in section 7 of [`yoccoz_reading.md`](yoccoz_reading.md).
* **Next step (a proposal, the owner decides):** preperiodic rays in the graph of (B), so that every finitely renormalizable c can be treated (section 5 of `yoccoz_reading.md`). First on paper, no Lean: a statement and a proof that replace `disj`, `hper` and the use of −Γ in "inner stays inner".
  **Stop rule:** one session on paper; if "inner stays inner" has no proof for a graph with preperiodic rays, write where it fails and ask the owner.
* **Later:** L2 and L3 of the plan above (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6). It blocks nothing.
* **State:** the next update is 208. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
