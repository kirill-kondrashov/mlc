# Retrospective

What this project was, how near it came, and why it turned away. The dates are those of the commits and of [`ROADMAP.md`](../../ROADMAP.md). The records of the working sessions before 22 December 2026 are not
kept, so for the decisions of 30 November and 12 December the roadmap is the only witness.

## What it was for

The aim was a proof in Lean 4 that the Mandelbrot set M is locally connected (MLC), or at least an exact account of what is missing.

| Time | Phase |
|---|---|
| June 2025 to March 2026 | A sketch of a proof with many axioms. The axioms are replaced by proofs one by one. |
| May to November 2026 | What is left is reduced to two inputs, our operational forms of Problems 4.3 and 4.4 of [Dudko's survey](https://arxiv.org/abs/2512.24171). |
| 27 November to 2 December | The two problems are split into 237 open statements. **On 30 November the necklace statement is written down.** |
| 9 and 10 December | Nests of satellite copies: they shrink if infinitely often the next copy is small enough. |
| 12 to 22 December | Back to Problems 4.3 and 4.4, then rays and wakes in the parameter plane. |
| 22 to 26 December | Local connectivity at single parameters, then at every parameter without an infinite tower of renormalizations. |
| 26 and 27 December | We learn of the proof of Jaswal and Kurik. The two are joined, and the necklace statement is proved equivalent to MLC. |

## How near we were

On 30 November the repository had, in one file ([`CopyChains.lean`](../../Mlc/Research/CopyChains.lean)) and one paragraph of the roadmap:

* the statement: every nest of little copies of M shrinks to a point;
* the remark that it is equivalent to MLC, with the right idea for the direction from MLC: "the tuned angles of a window of period p lie within 2⁻ᵖ of the two root angles";
* the area argument: if the area of the main component is comparable to the square of the diameter of the copy, only finitely many copies are large, and nests shrink.

**What was original.** The necklace itself, and the decision to work with it. The copies of M are beads, enumerated by period and ordered by angle along the boundary of M; along every nest the centers converge. On this object the owner's line had, by 10
December, the figure Z of the limit points, its symmetries, the shrinking of fast and of generic words, and a law of zero or one (statements N0 to N6 in the [report](../report/progress.pdf)). This is not in the survey.

**What was known.** That the shrinking of all nests is equivalent to MLC (Yoccoz's reduction), and the comparison of sizes: Conjecture 1.2 of [Dudko's survey](https://arxiv.org/abs/2512.24171), on arXiv since 30 December 2025, says that the
diameter of a copy is comparable to that of its main component, and derives MLC by adding areas. Our notes used it from the start, and Jaswal cites it. We found no reference to this repository in Jaswal's preprints.

**The difference that mattered.** We spoke first of the centers of the copies. The proof came from their sizes.

This is the frame in which the conjecture was closed three weeks later. The proof of Jaswal supplies the hypothesis of the area argument for the primitive copies, and an estimate of the same kind for the satellite copies.

What was missing is the content of the frame:

1. the size of the primitive copies (Jaswal, about 70 pages);
2. the size of the satellite copies at large periods (Jaswal);
3. the rigidity of satellite nests with bounded periods (Dudko and Lyubich on paper, Kurik in Lean).

So the question was the right one, and to work with this statement was the right idea. We did not fail at the estimates of the sizes: we turned away before we tried them.

## Why we turned

**The verdict of 30 November.** The roadmap says that the finiteness of the large copies "is equivalent to MLC and no shortcut". The first half is true. The second half does not follow. An equivalent statement can be easier to attack,
because it asks for something else: here for the size of sets in the plane, and not for the degeneration of a dynamical system.

**A borrowed expectation.** The survey expects the size estimate (its Conjecture 1.2) to need the solution of Problem 4.3 first. We took this as a fact and did not look for a direct estimate.

**The turn of 12 December.** The roadmap records a "switch to Problems 4.3 and 4.4" (commit `9b690771`). Its own assessment says that the cost to the first new estimate is "far above one session, and nothing is claimed". The updates that
followed gave no bound of the kind that the problems ask for.

**Who decided.** The necklace was the owner's line, and the assistant led the work away from it. This follows from the documents:

* [`scripts/necklace.py`](../../scripts/necklace.py) of 2 December starts from the statement in its first words, "traverse the boundary of M, record the little copies met, and take the limits of the sequences of their centers"; the work was to make it precise.
* The verdict "no shortcut" and the switch to Problems 4.3 and 4.4 are in the words of the AI assistant that wrote the roadmap. The assistant is a co-author of the commit of the switch, `9b690771`.

<u>**The advice was wrong.**</u>

**The same tools.** Jaswal's preprints state that "the AI models Claude Fable 5.2 (Anthropic) and GPT-6.3 Astra (OpenAI) were used throughout the research, checking and writing of this work". Kurik's proofs are written by AI agents (Claude).
So the estimates were within the reach of work like ours; the direction was what differed.

**A search that was too narrow.** Jaswal's first preprint appeared on Zenodo on 18 December. Our last search of the literature was on 19 December and covered only arXiv.

## What we would do differently

* **Do not reject a statement because it is equivalent to the goal.** Ask what it lets one estimate.
* **Test an expectation from the literature** before a plan depends on it.
* **Give the abandoned line a date for review.** The necklace came back on 19 and 20 December only as numerical evidence for the other problems.
* **Search beyond arXiv.**

## What remains

* The necklace statement is equivalent to MLC, in Lean, and neither direction uses an estimate of the size of a copy.
* Without the estimates of the size of the copies: M is locally connected at every parameter outside the hard nests, those with infinitely many primitive levels or with unbounded satellite periods.
* Hard nests also shrink if they have long windows of bounded satellite types, or satellite levels of large period with respect to the levels before.
* One estimate with constants of divergent sum would close the hard nests that are left.
* A proof of Yoccoz's theorem in the parameter plane by finite graphs of rays, joined to the external proof.
* The operational forms of Problems 4.3 and 4.4 are satisfied, so that branch is closed. The problems themselves, on uniform bounds, stay open.

**Open:** a proof for the hard nests that does not use Jaswal's estimates. We do not have one, and a search on 27 December found only partial results: Kahn (bounded primitive types), Kahn, Kapiamba and
Lyubich (parabolically bounded primitive types), Dudko and Lyubich (bounded satellite types).

**A correction.** "Without the estimates" does not mean "independent of Jaswal". The proofs of the classical facts in Kurik's project use Jaswal's results on nearly neutral cycles.
