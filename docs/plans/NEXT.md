# What to do next

**The branch `necklace_unification` is the current work** (2026-12-27); it is not merged into `main`, the owner decides when. Work there, not in `main`.

* **Done.** The necklace statement (NS) is equivalent to MLC, in Lean, and neither direction uses an estimate of the size of a copy (`MlcUnconditional/`, `necklace_iff_locallyConnected`). A criterion reduces NS to fat levels and
  rigidity. The operational forms of Problems 4.3 and 4.4 follow from MLC, so this branch of the work is closed (`Problems.lean`).
* **Texts.** [`../necklace_statement.pdf`](../necklace_statement.pdf) (the preprint), [`../mlc_progress.pdf`](../mlc_progress.pdf) (the report), [`../retrospective.md`](../retrospective.md).
* **Not to be claimed.** A proof of NS or of MLC that is independent of Jaswal and Kurik. NS without hypotheses uses their estimates; only the equivalence and the criterion do not. `scripts/proof_size.lean` checks by name what a theorem uses:
  run it after every change of `MlcUnconditional/`. A lemma of the external project can bring the estimates in through its package `Bd.Out₀` (this happened once, with `Re.two_frontier`).
* **The task that is open: the hard nests without Jaswal's size estimates** (the owner's request of 2026-12-27). Everything else is proved without them (`locallyConnectedAt_or_hard`). What is left is one statement,
  `DivergentFat` in `MlcUnconditional/Frontier.lean`: for a nest with infinitely many primitive levels (Problem 4.4 and the classes solved on paper), or satellite with unbounded periods (Problem 4.3), the levels are fat with constants of
  divergent sum. Constants like `1/n` are enough, so a loss that grows with the level is allowed; this is weaker than every bound in the literature. No proof is known to us. On paper: Kahn (math/0609045), Kahn, Kapiamba and Lyubich
  (2606.27272), Dudko and Lyubich (2309.02107); claimed and not checked: Redkin (satellites ±1/q, `docs/issues/101-satellite-copies-preprint.md`).
* **The plan is in [`hard_nests.md`](hard_nests.md)**: the reading of Kahn and of Kahn and Lyubich, the windows (`Windows.lean`, done), the fast satellite levels (`Fast.lean`, done), the fast primitive levels for families that do not accumulate on a bad nest (`Primitive.lean`, done), the fast levels of every type (`LargeCopies.lean`, done: `finite_large`, `shrinks_of_fast_levels`; how it is proved is in [`separating_rings.md`](separating_rings.md)), compactness (`Compactness.lean`, `CompactnessModel.lean`, done and closed: the satellite nests are equivalent to one uniform estimate, and a model shows that compactness alone does not prove it), the explicit growth condition (`DeepLevels.lean`, the reduction is done; the condition `q (p/q)² ≥ C n²` is a sketch, [`explicit_growth.md`](explicit_growth.md), its section 6 is a next step), **the links to the external proof** ([`links.md`](links.md): the owner's plan is to take facts from the existing proof, weaken every link and break it where possible; its section 4 is the next step), the rings (`Rings.lean`, done: divergent heights imply NS, and are equivalent to it, so
  this is a second form and not a smaller problem), and the comparison with the outline of Jaswal's proofs. The next step is its section 8.
* **Free of the size estimates is not independent of Jaswal:** the classical facts of the external project use results on nearly neutral cycles from those preprints. Do not write "independent".
* **The graph** of the necklace proof is `docs/necklace_graph.html`, made by `python3 scripts/necklace_graph.py` from the proof terms (about half a minute after `lake build MlcUnconditional`). Run it again after a change of `MlcUnconditional/`;
  the labels of the main statements are the table `MAIN` there. Do not edit the page by hand.
* **Waiting for the owner:** a human reading of the preprint; its publication; the merge into `main`.
* **Open mathematics:** a shorter or independent proof of the size estimates; the converse of "a tower gives infinitely many simple renormalizations".
* **Warning:** `MLC.yoccoz_theorem` in the package `Yoccoz/` is vacuous (`WT1.not_nonRenormalizable`). Do not use it.
* The procedure of an update of `Mlc/` is in the Rules of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md). Use cores 1 to 21, never core 0.
