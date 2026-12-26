# What to do next

**Nothing: the project is closed (2026-12-26).** MLC is proved in Lean by another project, see [`../mlc_proved.md`](../mlc_proved.md). The owner will archive the repository. What follows is the state at the end.

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **State:** the plan [`finite_renormalization.md`](finite_renormalization.md) is finished (updates 219 to 222). Lemma T holds at every c ∈ M **without an infinite tower of renormalizations** (`nonempty_parameterRealization_of_isEmpty_tower`, `RenormalizationTower.lean`), with no other hypothesis;
  so if the periods of the quadratic-like restrictions are bounded (update 221), if the puzzle periods are bounded (219), and for ray-separable c (218). Examples: every c with a finite critical orbit. *Written by an AI agent; no human reader.*
* **No next plan is chosen; ask the owner.**
* **Other candidates:** the real finitely renormalizable c are `RaySeparable` (small); L1 to L3 of [`external_libraries.md`](external_libraries.md) (large; needed for the infinitely renormalizable c, not for what is done).
* **What is left of Lemma T:** the c with unbounded renormalization periods, that is the infinitely renormalizable ones. No finite graph of rays reaches them; the known results need a priori bounds.
* **Open comparison:** a tower gives `InfinitelyRenormalizable` (first renormalizations at each step). It needs uniqueness of small Julia sets; see section 5 of the plan. It changes no result on Lemma T.
* **Not to be claimed:** that bounded renormalization periods, ray-separable, or not `AlphaRenormalizable` is the same as other definitions of "finitely renormalizable" or "not renormalizable" in the literature. See section 5 of the plan.
* **The procedure of an update** (build, registration, checks, report) is in the Rules of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md). Use cores 1 to 21, never core 0; run the graph, the axioms and the tests side by side.
* **Branch:** the last branch is `integrate_mlc_proof` (before 2026-12-26: `lemma_t_renormalizable`). It has the updates 169 to 223 and the integration of the external proof of MLC, checked together with our code; it is merged into `main` with a squash.
* **Later:** L1 to L3 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`), and nothing of it is required here;
  the bridge to `QcEmbedding` is open (ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing); the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib.
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** the next plan; whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`).
