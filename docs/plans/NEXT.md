# What to do next

This file names the one plan to work on. It is short on purpose: the mathematics is in the plan. Rewrite it at the end of every session; do not append a history.

* **Plan:** none. The last plan, [`primitive_roots.md`](primitive_roots.md) (question Q41), is finished in update 196: Lemma T holds at every primitive root, and with updates 181, 182 and 184 at **every parameter with an indifferent cycle**
  (`nonempty_parameterRealization_of_indifferent_cycle`, `Mlc/Research/CycleSeparation.lean`, standard axioms).
* **Waiting for the owner:** the next plan. If the owner only says "continue", ask which one. Lemma T is now open only at parameters with all cycles repelling that are not covered by the Misiurewicz results. Proposals:
  1. *(recommended)* The theorem of Yoccoz at the parameters that are not infinitely renormalizable (class `finite` of the case tree in `ROADMAP.md`). It is classical. First compare what `Mlc/Foundations/FDynPuzzle*.lean` has with what is missing in the parameter plane, and write a plan with a stop rule.
  2. An independent reading of [`primitive_roots_proof.md`](primitive_roots_proof.md) against Schleicher's text (<https://arxiv.org/abs/math/9902155>, Section 5), and a shorter Lean proof: updates 185–191 are special cases now.
* **State:** the next update is 197. The branch `lemma_t_misiurewicz` is not merged; the owner opens the pull request.
