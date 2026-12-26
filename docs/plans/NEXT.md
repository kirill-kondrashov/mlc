# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`finite_renormalization.md`](finite_renormalization.md): finitely renormalizable c are ray-separable. The paper session that the owner asked for is done (2026-12-26). *Written by an AI agent; no human reader; nothing of it is in Lean.*
* **State before it:** update 218: Lemma T holds at every **ray-separable** c ∈ M (`RaySeparable.lean`), with no other hypothesis; section 8.14 of [`preperiodic_rays.md`](preperiodic_rays.md). Real c: every finitely renormalizable one is done (update 215).
* **What the paper session found:** neither the straightening nor (R1) to (R4) are needed. (S): for every d, rational rays separate 0 from f^d(0); the proof is in Lean already for the points of a parabolic cycle (`CycleSeparation.lean`). (F): so Lemma T holds at every c ∈ M whose *puzzle periods* are bounded.
  (T), (Q): the same with the periods of quadratic-like restrictions of f^p.
* **Goal of the next session, if the owner agrees: N1 to N3 of section 7**, that is Theorem (F), without quadratic-like maps. N1: replace the basin of the parabolic cycle by the set of the points that do not fall on a repelling cycle, in the files from `RepPairs.lean` to `CycleSeparation.lean`.
  N2: Theorem (S), new `CriticalSeparation.lean`. N3: the graph of finitely many pairs and (F), new `FinitePuzzlePeriods.lean`. **Stop rule:** if a lemma of N1 needs more of the basin than the two properties of 𝓡 in section 3, write down which one, correct the text, and ask the owner.
* **N4** (the quadratic-like maps, Theorem (Q)) is large and a separate decision of the owner.
* **Other candidates:** the real finitely renormalizable c are `RaySeparable` (small); L1 to L3 of [`external_libraries.md`](external_libraries.md) (large; no longer needed for this plan).
* **Out of reach of these graphs:** the c with unbounded puzzle periods; classically the infinitely renormalizable ones.
* **Not to be claimed:** that bounded periods, ray-separable, or not `AlphaRenormalizable` is the same as "finitely renormalizable" or "not renormalizable" in the literature. See section 5 of the plan.
* **The procedure of an update** (build, registration, checks, report) is in the Rules of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md). Use cores 1 to 21, never core 0; run the graph, the axioms and the tests side by side.
* **Branch:** `lemma_t_renormalizable`, the only branch besides `main`; the next update is 219. `main` is at update 168. The owner opens the pull request; do not merge and do not make a new branch.
* **Later:** L1 to L3 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`), and nothing of it is required here;
  the bridge to `QcEmbedding` is open (ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing); the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib.
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to start N1 to N3; whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`).
