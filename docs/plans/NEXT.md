# What to do next

**Branch `main`.** Version 183 was squash-merged on 2027-01-02 (`72a661cd`) and published on Zenodo
as record 25894743, [doi:10.5281/zenodo.25894743](https://doi.org/10.5281/zenodo.25894743). The
branch `two-point-formalization` is deleted; its history is the tag
`archive/two-point-formalization-2027-01`. Start new work on a new branch.

## Where the project stands

* Preprint [main.pdf](../independent/main.pdf): "Local connectivity of the Mandelbrot set by
  comparing two parameters, and prospective routes". Part 1 (§§1–5) is the proof; Part 2 keeps
  other routes for later notes and is kept on purpose, so that it can be cited.
* Theorem 4.1 in Lean by the two-point argument: [theorem41/](../../theorem41/README.md)
  (`lake build && lake env lean Audit.lean`) and [palomar/](../../palomar/README.md)
  (Mathlib only, `scripts/verify_comparator.sh`). Inputs: Kurik's library at commit `77150622`.
* Two self-check rounds in [reviews/](../reviews/).
* Documentation is organized as in [docs/README.md](../README.md). The root of GitHub Pages opens
  the necklace graph (`index.html` redirects to it; Pages publishes `main`).

**Next step.** No plan is open; wait for the owner. A later version goes to Zenodo as in
[guides/zenodo.md](../guides/zenodo.md).

**Open points** (from the reviews): independent review by a specialist; a person's check of the two
`Challenge` files; the status of Jaswal's and Kurik's work; Kurik's report on Lemma 2.2 of
Dudko–Lyubich; an ORCID for the Zenodo record.

**Stop rule.** No merge, no publication and no Palomar submission without the owner's command.

History up to version 182: [history.md](history.md).
