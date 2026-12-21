# Notes for agents and contributors

* The repository is a Lean 4 reduction of the local connectivity of the Mandelbrot set; see `README.md`, `ROADMAP.md`, `scripts/README.md`
  and `docs/ci.md` for the layout, the build and the checks (`make build`, `make check`).
* **The current plan** (the closure of Lemma T at the tip c = −2, question Q37, the remaining steps G1′–G4 and Step D) is in
  [`docs/plans/lemma_t_tip_neg_two.md`](docs/plans/lemma_t_tip_neg_two.md), together with the build, registration and report procedure for
  each numbered update. Read it before continuing that series; update it at the end of every session (State and Remaining).
* Commits carry no `Co-authored-by` trailer. A commit with Lean sources must add a milestone to the progress report, or the hook refuses.
