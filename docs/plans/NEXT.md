# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`preperiodic_rays.md`](preperiodic_rays.md). **Read only section 8.14** (the proof to formalize) and the notation of 8.12; the rest is history.
* **Goal of the next session: formalize Theorem (K).** Finitely many periodic rays at repelling points, at least two at every point, with 1 (0 is in all the domains) and 2 (no f^j(0), j ≥ 1, is in all the pieces P_n(0)): then Lemma T holds at c. No condition on rings, on recurrence or on the period of a renormalization.
  This finishes the finitely renormalizable c, in terms of the puzzle. The owner asked for the paper session on 2026-12-26 and then for this file for a new session. *Written and tested by an AI agent; no human reader.*

| step | content | where |
|---|---|---|
| K1 | the tableau with depth m, only numbers: h : ℕ → ℕ with `RuleT`, `RuleA`; child times, excellent depths, (A) to (E), and the divergent sum over a set G that children inherit | new `Mlc/Foundations/FDynTableauDepth.lean`, next to `FDynTableauComb.lean` |
| K2 | w(q) ≥ w(p)/2 for a child (as `countS_child`), and `exists_divergent_count` with "the closure of P_m(z_q) misses Γ" in place of `NestedAt` | `Mlc/Research/YoccozSum.lean` or a new file |
| K3 | (K) for saturated preperiodic rays and for periodic rays: `InnerFamily.exists_depth_inner`, then recurrent (K2) or not (`exists_divergent_of_not_recurrent`), then `nonempty_parameterRealization_of_divergent_preperiodic_rays` | new `Mlc/Research/RaySeparable.lean` |
| K4 | the definition *ray-separable* and Lemma T at every ray-separable c ∈ M, with no other hypothesis; c = −2 as an example | same file |

* **Dictionary for K1:** h j is `sd j`, the number of the n with z_j ∈ P_n(0), so z_j ∈ P_n(0) ⟺ n < h j. Child time N of p: 1 ≤ N, p + m < h N, and h j + j ≤ p + N for 0 < j < N. Excellent: no j ≥ 1 with p < h j ≤ p + m. p₀: h r ≤ p₀ for 0 < r < m. Recurrent: ∀ B X, ∃ j ≥ X, B ≤ h j.
  *Attention:* `Strict` of `FDynTableauComb.lean` is a little stronger (h j + j + 1 ≤ p + N) and its `Excellent` is about p and p + 1; do not mix them with the new definitions.
* **What exists and is to be used:** `tableau_rules`, `exists_semiCritDepth` (h exists by 2), `tsum_modulus_eq_top_of_binary_family` (the end of the proof), `countS`, `critCount_eq_card`; `tableau_second_child_of_witness` and `tableau_chain` are the models for (D) and (E) at m = 1.
  K4: copy the case split of `nonempty_parameterRealization_of_not_alphaRenormalizable` in `AlphaPuzzle.lean` (a cycle that is not repelling; 0 falls on a landing point); `value_not_mem_piece_zero` and `not_alphaRenormalizable_neg_two` there are the models for the example.
* **Order:** K1 first; it needs no dynamics and checks in seconds. It is the only step with a risk. **Stop rule:** if a statement of (D) or (E) is false as written, write down the counterexample h, correct 8.14, and ask the owner. K1 to K3 are one update (218), K4 may be in the same.
* **State:** updates 216 (Lemma (H), `CornerPieces.lean`) and 217 (every c whose puzzle at α is not renormalizable, `AlphaPuzzle.lean`) are done. Real c: every finitely renormalizable one is done (update 215). For complex c with p ≥ 2, (K) is on paper only.
  Tests of 8.14: [`tableau_depth_check.py`](tableau_depth_check.py), 3590 parameters, no failure. (G) of section 8.11 is no longer needed.
* **Not to be claimed:** that ray-separable, or not `AlphaRenormalizable`, is the same as "finitely renormalizable" or "not renormalizable" with quadratic-like maps. This is classical, quoted, and not in Lean. The infinitely renormalizable c are out of reach of these graphs.
* **The procedure of an update** (build, registration, checks, report) is in the Rules of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md). Use cores 1 to 21, never core 0; run the graph, the axioms and the tests side by side.
* **Branch:** `lemma_t_renormalizable`, the only branch besides `main`; the next update is 218. `main` is at update 168. The owner opens the pull request; do not merge and do not make a new branch.
* **Later:** L1 to L3 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`), and nothing of it is required here;
  the bridge to `QcEmbedding` is open (ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing); the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib.
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`). It blocks nothing.
