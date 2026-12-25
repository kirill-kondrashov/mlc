# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`preperiodic_rays.md`](preperiodic_rays.md): Lemma T for the puzzle of periodic **and preperiodic** rays (Theorem (C)), so that every finitely renormalizable c can be treated. The owner asked on 2026-12-25 for the proof on paper and then for the formalization.
* **State of the paper:** "inner stays inner" has a proof: `hper` and `disj` are not needed, only that the graph is saturated (section 3.4). Part I (the transfer) is complete on paper. Part II (every finitely renormalizable c has such a graph) uses the theory of renormalization, which is not in Lean, and has one sketch (4.5).
  Written by an AI agent, no human reader. The numerical test (`preperiodic_graph_check.py`, real c) agrees: 60 of 60.
* **Next step: P3** of section 6 there, as update 209, in `Mlc/Research/RaySystemInner.lean`. P1 and P2 are done (update 208): `RaySystem.stable_pattern` without periodicity, `InnerFamily.sat` in place of `odd` and `disj`.
  1. Define `RaySystem.Saturated` on σ, θ, A: if `A j = A (σ i)`, there is i′ with `A i′ = A i` and `θ (σ i′) = θ j` modulo 1.
  2. Section 3.4: (i) a star S misses −S; (ii) `sat` for a saturated system over an open set with one pattern; write (ii) with sequences or with `RaySystem.stable`; (iv) periodic systems are saturated.
  3. `RaySystem.near` with `R = f^{-1}(Γ) ∖ S` in place of `sysPart Pᶜ ∪ -Γ`; the new part is that R is closed, by (ii). `mem_famDom_one` gives the domain of depth 1. Then `raySystemInner` for saturated systems, and the periodic case from (iv).
  4. Check: the statements of `nonempty_parameterRealization_of_rays` and `nonempty_parameterRealization_of_yoccoz` do not change; `#print axioms` for both.

  **After it:** P4 (the largest: the rays over the domain 𝒲), P5 with P6 (Theorem (C) with the old condition 3), P7 (the depth m), P8 (an example that (B) does not reach).
  **Stop rule:** P1 to P3 two sessions (one is used), P4 two sessions; see section 6. Part II is not to be formalized without a decision of the owner.
* **Done before:** updates 199 to 208: (A) and (B), examples, that all cycles are repelling, and P1, P2 ([`yoccoz_theorem.md`](yoccoz_theorem.md), [`finitely_renormalizable.md`](finitely_renormalizable.md), [`yoccoz_reading.md`](yoccoz_reading.md)).
  L1 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`); nothing of it is required here.
  The bridge to `QcEmbedding` is open: ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing.
* **Later:** L2 and L3 of [`external_libraries.md`](external_libraries.md) (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`). It blocks nothing.
* **State:** the next update is 209. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
