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
* **Next step (the owner's order):** the classical translation of the hypotheses of update 199, first that the parameters of updates 200 and 206 have no indifferent cycle. No Lean yet.
  **Proposed statement:** for an `InnerFamily` at c ∈ M with "0 in all the domains" and "no f^j(0), j ≥ 1, in all P_n(0)", every cycle of f_c is repelling. It would cover both updates at once; condition 3 is not used.
  **Sketch (by hand, 2026-12-25, not checked further).** Let f^q(z) = z.
  1. If the orbit of z meets Γ, it is one of the repelling cycles of Γ. Otherwise z is in all the domains.
  2. If 0 ∈ P_n(z_i) for all n, for one point z_i of the cycle, then f^q(0) ∈ P_n(z_i) = P_n(0) for all n: this contradicts the second hypothesis. So for large n no P_n(z_i) contains 0.
  3. Then f^q maps P_{n+q}(z) one-to-one onto P_n(z) ⊇ P_{n+q}(z). The inverse g maps P_n(z) into itself and fixes z, so |g′(z)| ≤ 1 by Schwarz.
  4. If |g′(z)| = 1, g is onto, so P_{n+q}(z) = P_n(z) = f^q(P_{n+q}(z)). Then sup G = 2^q sup G on this piece, so it is in K; but every piece has points off K.

  **Start from:** `injOn_piece` (used in `InnerFamily.nonempty_parameterRealization`, `Mlc/Research/YoccozTheorem.lean`), `PuzzleBase.image_piece_succ`, `GraphFamily.point`. Search Mathlib and Tau Ceti first for step 4 (Schwarz on a simply connected or bounded domain, the case of equality).
  **Stop rule:** two sessions; if step 4 has no library lemma and needs the Riemann map, write that here and ask the owner.
* **After it (a proposal, the owner decides):** preperiodic rays in the graph of (B), so that every finitely renormalizable c can be treated (section 5 of `yoccoz_reading.md`).
* **Later:** L2 and L3 of the plan above (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6). It blocks nothing.
* **With the next Lean commit:** cite Hubbard's sections 13 and 14.3 in the two docstrings and in Q42 (section 6 of `yoccoz_reading.md`).
* **State:** the next update is 207. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
