# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`preperiodic_rays.md`](preperiodic_rays.md): Lemma T for the puzzle of periodic **and preperiodic** rays (Theorem (C)), so that every finitely renormalizable c can be treated. The owner asked on 2026-12-25 for the proof on paper and then for the formalization.
* **State of the paper:** "inner stays inner" has a proof: `hper` and `disj` are not needed, only that the graph is saturated (section 3.4). Part I (the transfer) is complete on paper. Part II (every finitely renormalizable c has such a graph) uses the theory of renormalization, which is not in Lean, and has one sketch (4.5).
  Written by an AI agent, no human reader. The numerical test (`preperiodic_graph_check.py`, real c) agrees: 60 of 60.
* **Next step: P1 and P2** of section 6 there, as update 208. The owner asked for the formalization.
  1. **P1**, `Mlc/Research/RaySystem.lean`, `RaySystem.stable_pattern`: drop `hp` and `hper`. The last three lines use `σ^[p] = id`; instead take n < n′ with (σⁿi, σⁿj) = (σⁿ′i, σⁿ′j) from `Finite.exists_ne_map_eq_of_infinite`, and make `hall` say that the ratio is strictly monotone in n.
     Then repair the call in `RaySystemWake.lean` (`H₁.stable_pattern hp hper one_pos 1`).
  2. **P2**, `Mlc/Research/GraphFamilyInner.lean`: in `InnerFamily` replace `odd` and `disj` by
     `sat : ∀ c ∈ W, ∀ g ∈ Γ c, ∀ᶠ q : ℂ × ℂ in 𝓝 (c, g), fc q.1 q.2 ∈ Γ q.1 → q.2 ∈ Γ q.1`. First prove `sat` from the old `odd`, `disj` and `joint` as a lemma; `raySystemInner` and the star family then use it. In `touch_eventually_of_lt` the event `-q.2 ∉ Γ q.1` becomes `sat`.
     `mem_domain_one_iff` is used in `YoccozCut.lean` (only for the potential) and in the proof of `touch_eventually_of_lt`; `InnerFamily.mono` and the instances in `YoccozInner.lean` and `RaySystemInner.lean` name the old fields.
  3. Check: the statements of `nonempty_parameterRealization_of_rays` and `nonempty_parameterRealization_of_yoccoz` do not change; `#print axioms` for both.

  **After it:** P3, P4 (the largest: the rays over the domain 𝒲), P5 with P6 (Theorem (C) with the old condition 3), P7 (the depth m), P8 (an example that (B) does not reach).
  **Stop rule:** P1 to P3 two sessions, P4 two sessions; see section 6. Part II is not to be formalized without a decision of the owner.
* **With the next Lean commit:** the docstring of `Mlc/Research/YoccozTheorem.lean` says "Classically these are the parameters that are not renormalizable, …" for all three hypotheses. This is wrong for the third one (section 2 of `preperiodic_rays.md`); say it for 1 and 2 only.
* **Done before:** updates 199 to 207: (A) and (B), examples, and that all cycles are repelling ([`yoccoz_theorem.md`](yoccoz_theorem.md), [`finitely_renormalizable.md`](finitely_renormalizable.md), [`yoccoz_reading.md`](yoccoz_reading.md)).
  L1 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`); nothing of it is required here.
  The bridge to `QcEmbedding` is open: ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing.
* **Later:** L2 and L3 of [`external_libraries.md`](external_libraries.md) (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`). It blocks nothing.
* **State:** the next update is 208. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
