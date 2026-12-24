# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** none. The last plan, [`yoccoz_theorem.md`](yoccoz_theorem.md) (question Q42), is finished in update 199: Lemma T holds at the parameters that are not renormalizable, in terms of the puzzle at the fixed point α
  (`nonempty_parameterRealization_of_yoccoz`, `Mlc/Research/YoccozTheorem.lean`, standard axioms). Read its section "Result" for what is not in Lean.
* **Waiting for the owner:** the next plan. If the owner only says "continue", ask which one. Proposals:
  1. *(recommended)* An example in Lean: one c, or infinitely many, that satisfies the hypotheses of the theorem and has an infinite critical orbit (section 8 of [`yoccoz_theorem_proof.md`](yoccoz_theorem_proof.md)). Until then only a paper argument shows that the theorem is not vacuous.
  2. Part (B): the parameters that are finitely many times renormalizable. It needs the straightening, or a puzzle adapted to the last level of renormalization. After it Lemma T would be open only at infinitely renormalizable parameters, as in the literature.
  3. An independent reading of the proof, and a literature search for this form of the transfer (energy instead of holomorphic motions).
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* **State:** the next update is 200. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
