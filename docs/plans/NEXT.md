# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **State:** the plan [`preperiodic_rays.md`](preperiodic_rays.md) is finished with update 218. Lemma T holds at every **ray-separable** c ∈ M (`RaySeparable.lean`): some finite graph of periodic rays, at least two at every landing point,
  has no f^j(0), j ≥ 1, in all its pieces P_n(0). There is no other hypothesis. This is Theorem (K) of section 8.14, for complex c and any number of landing points. Real c: every finitely renormalizable one is done (update 215).
  *Written by an AI agent; no human reader.*
* **No next plan is chosen; ask the owner.** The candidates, the first one recommended:

| | candidate | what it gives | risk |
|---|---|---|---|
| A | the translation: a c ∈ M that is finitely renormalizable, with quadratic-like maps, is ray-separable | the theorem of Yoccoz in its usual words | large: quadratic-like maps, the straightening and (R1) to (R4) of `preperiodic_rays.md` are not in Lean. First a paper session: which definition of "renormalizable" needs no straightening (as `RealFinitelyRenormalizable` on the line) |
| B | the real finitely renormalizable c are `RaySeparable` | one theorem for all the known c; a check of the definition; new examples with more than one landing point | small: the graph is in `RealCycleGraph.lean`, only the form of the hypothesis differs |
| C | L1 to L3 of [`external_libraries.md`](external_libraries.md) | the way to quasiconformal maps, needed for A in full and for infinitely renormalizable c | large |

* **Out of reach of these graphs:** the c that are not ray-separable; classically these are the infinitely renormalizable ones.
* **Not to be claimed:** that ray-separable, or not `AlphaRenormalizable`, is the same as "finitely renormalizable" or "not renormalizable" with quadratic-like maps. This is classical, quoted, and not in Lean.
* **The procedure of an update** (build, registration, checks, report) is in the Rules of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md). Use cores 1 to 21, never core 0; run the graph, the axioms and the tests side by side.
* **Branch:** `lemma_t_renormalizable`, the only branch besides `main`; the next update is 219. `main` is at update 168. The owner opens the pull request; do not merge and do not make a new branch.
* **Later:** L1 to L3 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`), and nothing of it is required here;
  the bridge to `QcEmbedding` is open (ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing); the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib.
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** which candidate is next; whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`).
