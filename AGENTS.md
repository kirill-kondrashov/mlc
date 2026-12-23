# Notes for agents and contributors

* The repository is a Lean 4 reduction of the local connectivity of the Mandelbrot set; see `README.md`, `ROADMAP.md`, `scripts/README.md`
  and `docs/ci.md` for the layout, the build and the checks (`make build`, `make check`).
* **The last plan** (Lemma T at Misiurewicz parameters, question Q39, branch `lemma_t_misiurewicz`: closed in update 175 by its stop rule, with infinite
  families; the general case is open) is in [`docs/plans/lemma_t_misiurewicz.md`](docs/plans/lemma_t_misiurewicz.md). Read it before starting a related
  series; update it at the end of every session.
* The plan before it (Lemma T at c = i, question Q38, update 174) is in [`docs/plans/lemma_t_at_i.md`](docs/plans/lemma_t_at_i.md).
* The earlier closed plan (Lemma T at the tip c = −2, question Q37, update 168) is in [`docs/plans/lemma_t_tip_neg_two.md`](docs/plans/lemma_t_tip_neg_two.md); its
  Rules section has the build, registration and report procedure for each numbered update.
* A commit with Lean sources must add a milestone to the progress report, or the hook refuses.
