# Notes for agents and contributors

* **The goal is an independent proof of MLC through the necklace statement.** The previous integration with Kurik is archived outside Lake in [archive/kurik](archive/kurik/ARCHIVE.md). Keep it out of the active library `MlcUnconditional`. Exception at the owner's request (2027-01): the standalone project [`theorem41/`](theorem41/README.md) proves MLC in Lean through Theorem 4.1 by the two-point argument and uses Kurik's library, pinned to one commit, as a Lake dependency for the cited inputs. It is not in CI (the build takes hours); check it locally with `lake build` and `lake env lean Audit.lean`. The older proof and Jaswal's papers can be consulted for comparison. Prove the needed steps independently or use other primary sources directly.
  The current state is in [`docs/plans/NEXT.md`](docs/plans/NEXT.md). The work on Problems 4.3 and 4.4 is closed; the notes below on its plans are kept as they were.

* The repository is a Lean 4 reduction of the local connectivity of the Mandelbrot set; see `README.md`, `ROADMAP.md`, `scripts/README.md`
  and `docs/guides/ci.md` for the layout, the build and the checks (`make build`, `make check`). The layout of `docs/` is in
  [`docs/README.md`](docs/README.md).
* With every preprint revision, keep the abstract's project status, §1.5, the §5 status table and AI disclosure (`docs/independent/ch_lean.tex`), and the corresponding README statements current. Distinguish the author's checks of expert replies from independent review of the manuscript and from Lean verification. Rebuild `docs/independent/main.pdf`. The preprint does not print Lean sources (link them on GitHub), numbers its appendices in Roman numerals and has no blank or half-empty pages.
* When drafting or updating a question for an expert, include public GitHub links to the [progress report](https://github.com/kirill-kondrashov/mlc/blob/main/docs/report/progress.pdf) and the [preprint](https://github.com/kirill-kondrashov/mlc/blob/main/docs/independent/main.pdf). Point to the relevant section or results. Include direct raw.githubusercontent.com links to both PDFs and the relevant TeX source for readers who cannot access the GitHub PDF viewer.

* **Do not reinvent the wheel (the owner's rule of 2026-12-24, for all the work).** Before you prove something from scratch or formalize mathematics from a text, look whether a library has it: Tau Ceti (`.lake/packages/TauCeti/TauCeti`),
  Mathlib (`.lake/packages/mathlib/Mathlib`), then other Lean repositories on GitHub. Search by name and by statement, use what is there, and do not duplicate it. Write in the plan of the series what you searched for and what you found.
  The known overlaps are in [`ROADMAP.md`](ROADMAP.md), section "Tau Ceti and Mathlib: use what exists"; the other repositories in [`docs/plans/external_libraries.md`](docs/plans/external_libraries.md).
* **Before you include an external repository**, check the licence, read the statements, and check with `#print axioms` that every theorem that is used depends only on `propext`, `Classical.choice`, `Quot.sound`: no `sorryAx`, no new axiom.
* **What to do next is in [`docs/plans/NEXT.md`](docs/plans/NEXT.md)**: the current plan, the next step and the stop rule. Read it first; if the owner only says "continue", do that step.
  Rewrite it at the end of every session, and when a plan is finished, stopped or replaced. The current plan is named only there.
* **Finished plans are in [`docs/plans/archive/`](docs/plans/archive/README.md).** Do not read them unless the question is about that work. The rules of an update of `Mlc/` (build, registration, report) are in the Rules section of
  [`docs/plans/archive/lemma_t_tip_neg_two.md`](docs/plans/archive/lemma_t_tip_neg_two.md).
* `ROADMAP.md` is long and mostly history: search in it, do not read it.
* A commit with Lean sources must add a milestone to the progress report, or the hook refuses.
