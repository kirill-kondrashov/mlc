# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** [`preperiodic_rays.md`](preperiodic_rays.md): Lemma T for the puzzle of periodic **and preperiodic** rays (Theorem (C)), so that every finitely renormalizable c can be treated. The owner asked on 2026-12-25 for the proof on paper and then for the formalization.
* **State:** Part I is done, on paper and in Lean: P1 to P8 (updates 208 to 213). Theorem (C) is in `PreperiodicTheorem.lean`, an example in `RealTwoOrbit.lean` (uncountably many real c in the satellite copy of the period 2).
  Part II (every finitely renormalizable c has such a graph) is on paper only, with one sketch (4.5); it uses the theory of renormalization, which is not in Lean. Written by an AI agent, no human reader.
* **Found in P8:** the example is *not* out of reach of the periodic rays (Theorem (B)), as the plan had said: numerically one more cycle in the graph suffices (section 7 of the plan).
* **Answered for real c (2026-12-26, on paper and numerically, no human reader):** periodic rays at more cycles suffice for every finitely renormalizable real c (Proposition (E), section 8 of the plan). So Theorem (B) is enough there. The proof is one-dimensional and uses no quadratic-like maps. Numerically: 420 of 420 parameters, periods 1 to 7.
  Section 8 was re-read line by line (by an AI agent): no error; two steps are added in 8.6, and Case 2 has its own test, 414 of 414 for m ≥ 8.
* **Tested for complex c (2026-12-26, numerically):** in the limbs 1/3, 1/4, 2/5, 1/2 and in copies up to the period 6, cycle(α) and at most one more periodic cycle sufficed at all 14349 parameters that were tested (section 8.10; 51 more were left out).
* **Proved on paper for complex c with 0 recurrent (2026-12-26, no human reader):** periodic rays suffice, Proposition (G), section 8.11. The condition (∗∗) of 8.10 is wrong (it fails for every real c); the proof takes a good satellite C and an explicit cycle O_i. The explicit graph was right for 9569 of 9600 parameters; 24 are renormalizable, 3 have a non-recurrent 0,
  4 were beyond the limits of the script (one of them is good with larger limits). It rests on quoted facts, listed in 8.11.
* **Real c is done (updates 214 and 215):** Lemma T at every finitely renormalizable real x ∈ M, with no other hypothesis (`nonempty_parameterRealization_of_realFinitelyRenormalizable` in `RealFinitelyRenormalizable.lean`; "renormalizable" is meant on the
  intervals of the line). No quadratic-like map was needed. The table of steps is section 9 of the plan. On the real line only the infinitely renormalizable c are left; a puzzle with finitely many rays does not apply to them.
* **Next step, on paper:** (1) re-read 8.11 line by line, first step 2 and the two rays at v_i in step 3; test it in the copies with p ≥ 2. (2) Work out the remaining case, 0 **not** recurrent and p ≥ 2: 3′ with cycle(α) ∪ cycle(β), at the end of 8.11; this would also replace the sketch 4.5.
  Nothing is to be formalized in this step. **Stop rule:** one session; if a gap is found that does not close, write it down and ask the owner.
  To formalize complex c or Part II needs a decision of the owner. Part II with preperiodic rays (section 4) stays the way that does not need this step.
* **Done before:** updates 199 to 215: (A) and (B), examples, that all cycles are repelling, and P1 to P8 ([`yoccoz_theorem.md`](yoccoz_theorem.md), [`finitely_renormalizable.md`](finitely_renormalizable.md), [`yoccoz_reading.md`](yoccoz_reading.md)).
  L1 of [`external_libraries.md`](external_libraries.md): the port of the measurable Riemann mapping theorem is in [its own repository](https://github.com/kirill-kondrashov/measurable-riemann-mapping) (local: `/home/kir/pers/measurable-riemann-mapping`); nothing of it is required here.
  The bridge to `QcEmbedding` is open: ours is `C¹`, the solution is only in `W^{1,2}_loc`, and the surgery for the straightening is missing.
* **Later:** L2 and L3 of [`external_libraries.md`](external_libraries.md) (the other repositories; the inventory of `Mlc/Foundations/` against Tau Ceti and Mathlib).
* **For all the work:** look into the libraries before you prove something from scratch; see `AGENTS.md`.
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **Waiting for the owner:** whether to tell the author of `no-wandering-domains` about the port (section 6, point 6 of `external_libraries.md`). It blocks nothing.
* **Branch:** the next update is 216. The branch `lemma_t_renormalizable` (called `lemma_t_misiurewicz` before 2026-12-25; the finished plans use the old name) is not merged; the owner opens the pull request.
