# What to do next

**The branch `necklace_unification` is the current work** (2026-12-27); it is not merged into `main`, the owner decides when. Work there, not in `main`.

* **Done.** The necklace statement (NS) is equivalent to MLC, in Lean, and neither direction uses an estimate of the size of a copy (`MlcUnconditional/`, `necklace_iff_locallyConnected`). A criterion reduces NS to fat levels and
  rigidity. The operational forms of Problems 4.3 and 4.4 follow from MLC, so this branch of the work is closed (`Problems.lean`).
* **Texts.** [`../necklace_statement.pdf`](../necklace_statement.pdf) (the preprint), [`../mlc_progress.pdf`](../mlc_progress.pdf) (the report), [`../retrospective.md`](../retrospective.md).
* **Not to be claimed.** A proof of NS or of MLC that is independent of Jaswal and Kurik. NS without hypotheses uses their estimates; only the equivalence and the criterion do not. `scripts/proof_size.lean` checks by name what a theorem uses:
  run it after every change of `MlcUnconditional/`. A lemma of the external project can bring the estimates in through its package `Bd.Out₀` (this happened once, with `Re.two_frontier`).
* **Waiting for the owner:** a human reading of the preprint; its publication; the merge into `main`.
* **Open mathematics:** a shorter or independent proof of the size estimates; the converse of "a tower gives infinitely many simple renormalizations".
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* The procedure of an update of `Mlc/` is in the Rules of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md). Use cores 1 to 21, never core 0.
