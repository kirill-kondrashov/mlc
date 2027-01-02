# What to do next

**Branch `two-point-formalization`** (version 183, not merged); `main` is version 182.
**Do not merge or publish without the owner's command.**

## Version 183: ready for the owner's decision

* Preprint [main.pdf](../independent/main.pdf): "Local connectivity of the Mandelbrot set by
  comparing two parameters, and prospective routes". Part 1 (§§1–5) is the proof; Part 2 keeps
  other routes for later notes and is kept on purpose, so that it can be cited.
* Theorem 4.1 in Lean by the two-point argument: [theorem41/](../../theorem41/README.md)
  (`lake build && lake env lean Audit.lean`) and [palomar/](../../palomar/README.md)
  (Mathlib only, `scripts/verify_comparator.sh`). Inputs: Kurik's library at commit `77150622`.
* Two self-check rounds in [reviews/](../reviews/).
* Documentation is organized as in [docs/README.md](../README.md). GitHub Pages serves only the
  necklace graph, from the root.

**Next step, on the owner's command.** Squash merge into `main` following
[repo_ref.py](../../scripts/repo_ref.py), rebuild the progress report on `main`, then deposit a new
version of Zenodo record 25882618 as in [guides/zenodo.md](../guides/zenodo.md).

**Open points** (from the reviews): independent review by a specialist; a person's check of the two
`Challenge` files; the status of Jaswal's and Kurik's work; Kurik's report on Lemma 2.2 of
Dudko–Lyubich; an ORCID for the Zenodo record.

**Stop rule.** No merge, no publication and no Palomar submission without the owner. Do not reopen
Part 2 while version 183 waits.

History up to version 182: [history.md](history.md).
