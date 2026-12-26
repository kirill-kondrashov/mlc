# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`preperiodic_rays.md`](preperiodic_rays.md): Lemma T for the puzzle of periodic **and preperiodic** rays (Theorem (C)), so that every finitely renormalizable c can be treated. The owner asked on 2026-12-25 for the proof on paper and then for the formalization.
* **State:** Part I is done, on paper and in Lean: P1 to P8 (updates 208 to 213). Theorem (C) is in `PreperiodicTheorem.lean`, an example in `RealTwoOrbit.lean` (uncountably many real c in the satellite copy of the period 2).
  Part II (every finitely renormalizable c has such a graph) is on paper only (the sketch 4.5 is replaced by Lemma (H), 8.12); it uses the theory of renormalization, which is not in Lean. Written by an AI agent, no human reader.
* **Found in P8:** the example is *not* out of reach of the periodic rays (Theorem (B)), as the plan had said: numerically one more cycle in the graph suffices (section 7 of the plan).
* **Answered for real c (2026-12-26, on paper and numerically, no human reader):** periodic rays at more cycles suffice for every finitely renormalizable real c (Proposition (E), section 8 of the plan). So Theorem (B) is enough there. The proof is one-dimensional and uses no quadratic-like maps. Numerically: 420 of 420 parameters, periods 1 to 7.
  Section 8 was re-read line by line (by an AI agent): no error; two steps are added in 8.6, and Case 2 has its own test, 414 of 414 for m ≥ 8.
* **Tested for complex c (2026-12-26, numerically):** in the limbs 1/3, 1/4, 2/5, 1/2 and in copies up to the period 6, cycle(α) and at most one more periodic cycle sufficed at all 14349 parameters that were tested (section 8.10; 51 more were left out).
* **Proved on paper for complex c (2026-12-26, no human reader):** periodic rays suffice for **every** finitely renormalizable c with all cycles repelling whose 0 does not fall on a repelling cycle: Proposition (I), section 8.12. It has two parts:
  (G), section 8.11, for 0 recurrent (re-read line by line; four places repaired, the result stands; now also tested in copies: 7975 of 8000, the exceptions are explained there), and the new **Lemma (H)**: for periodic rays the conditions 1 and 2 already imply that 𝒩_m is infinite for some m.
  (H) uses no renormalization theory, and it replaces the sketch 4.5. Test of (H): 0 failures at 14263 parameters. (I) rests on quoted facts on renormalization, listed in 8.11 and 8.12.
* **Real c is done (updates 214 and 215):** Lemma T at every finitely renormalizable real x ∈ M, with no other hypothesis (`nonempty_parameterRealization_of_realFinitelyRenormalizable` in `RealFinitelyRenormalizable.lean`; "renormalizable" is meant on the
  intervals of the line). No quadratic-like map was needed. The table of steps is section 9 of the plan. On the real line only the infinitely renormalizable c are left; a puzzle with finitely many rays does not apply to them.
* **Lemma (H) is in Lean (update 216):** `nonempty_parameterRealization_of_rays_not_recurrent` in `CornerPieces.lean`, and for periodic rays `nonempty_parameterRealization_of_periodic_rays_not_recurrent`: Lemma T holds at c if finitely many rays satisfy 1 and 2 and 0 is not recurrent
  for their puzzle. `hgood` is gone. The proof in Lean is shorter than the one on paper (section 8.12). It gives no new parameter by itself: that a given c has such rays is a separate question.
* **Next step, needs a decision of the owner:** (a) *recommended, small:* the case p = 1 without renormalization theory: for the graph cycle(α), 1 and 2 already mean "not renormalizable" in the sense of the puzzle, so with (H) and `YoccozTheorem.lean` check whether Lemma T follows for **every** c with 1 and 2 for cycle(α),
  recurrent or not (if 0 is recurrent and 2 holds, is infinitely often z_n behind −α? this is 4.4 for p = 1). (b) (G) and (I) in Lean: they need the theory of renormalization ((R1) to (R4)), which is neither here nor was found by name in the libraries. (c) Merge the branch.
* **Done before:** updates 199 to 216: (A) and (B), examples, that all cycles are repelling, and P1 to P8 ([`yoccoz_theorem.md`](yoccoz_theorem.md), [`finitely_renormalizable.md`](finitely_renormalizable.md), [`yoccoz_reading.md`](yoccoz_reading.md)).
  L1 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`); nothing of it is required here.
  The bridge to `QcEmbedding` is open: ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing.
* **Later:** L2 and L3 of [`external_libraries.md`](external_libraries.md) (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`). It blocks nothing.
* **Branch:** the next update is 217. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
