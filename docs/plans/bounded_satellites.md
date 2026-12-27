# The bounded types, without the rigidity theorem of the external project

**The task (the owner, 2026-12-27):** the satellite nests of bounded relative periods, with nothing of Kurik's code and Jaswal's results. On paper the theorem is due to Dudko and Lyubich ([2309.02107](https://arxiv.org/abs/2309.02107)); before that it was open for general bounded satellite types. **No promise is made.**

## What the external proof does (`dlfib_of_wave`, 119135 lines with everything it uses)

| Part | Statement | Lines that only this part uses (of the six) |
|---|---|---|
| growth | the widths at the level `l` are at most `2π Δ^l` | 891 |
| towers | the annular covers of depth `m` exist | 109 |
| count | few leaves escape, on average; after Jaswal (`countGoal_53`) | 6103 |
| alignment | a wide canonical rectangle between two neighbouring flowers lifts in a controlled way (`Nc.al`) | 13442 |
| waves | such a rectangle makes the width at the level before or after much larger (`waveBd`) | 14510 |
| two parameters | with bounded widths, two parameters in the same copies are equal (`partB'`) | 19746 |

The first five give **a priori bounds**: the widths of the complement of the small Julia sets are bounded at all levels, by a constant of the bound `b` for the relative periods. A constant that does not depend on the level is the whole difficulty.

## What we have, by rays (`RayRings.lean`, 0 external lines)

* `RayRings c`: rings between nested parameter pieces of copies at `c`, given by functions of energy `≤ E_n` with `∑ 1/E_n = ∞`. **`locallyConnectedAt_of_rings`**: then `M` is locally connected at `c`. This has the place of the last part of the table, and it is short, because it works in the parameter plane from the start.
* `BoundedLink`: rings at the parameters of bounded type (primitive and satellite levels). `UnboundedLink`: the same at the other parameters of the core. **`locallyConnectedSpace_iff_links`**: together they are equivalent to MLC.

So two things are left for the bounded types:

* **(A) The bounds in the dynamical plane**: functions `φ_n`, `1` on the small Julia set of the level `n + 1` and `0` off a neighbourhood of it that does not meet the others, of energy `≤ E(b)`. For bounded primitive types: Kahn (math/0609045), with the Covering Lemma (`covering_lemma.md`). For satellite types: Dudko and Lyubich. Nothing of (A) is in our library.
* **(B) The transfer to the parameter plane with a constant that does not depend on the level.** `ParaFamily.energy_bound` gives a constant for one compact region of the moving plane, so for one level. At the level `n` the region is as small as the small Julia set, and its motion with the parameter has to be compared with the motion of the critical value. The usual tool
  is a holomorphic motion over the parameter domain of the level (the λ-lemma). Not in our library.

(A) without (B), or (B) without (A), proves nothing about `M`.

## The programme: Dudko and Lyubich, stage by stage

**The owner's decision (2026-12-27): it need not be done in one go; if necessary we reproduce the whole paper.** The paper has 41 pages (read on 2026-12-27: the introduction, all statements, the proofs of 2.7 and 7.1, the beginning of 7.2; the other proofs are not read yet). It proves the bounds for *all* bounded types, primitive and satellite together, so it gives (A) for `BoundedLink` in full.

| Stage | In the paper | What it needs | State |
|---|---|---|---|
| 1 | Theorem 7.1, the record argument | sequences only | **Lean**: `RecordArgument.lean`, `bounded_of_records`, `eventually_le_of_records` |
| 2 | §3.2, 3.3.7: rectangles, series law, Grötzsch, widths under coverings | extremal length of families of curves; look in `Mlc/Research/ExtremalLength.lean`, `RectangleModulus.lean` and Tau Ceti first | open |
| 3 | §5: Wave Lemma (Lemmas 5.1, 5.2) | stage 2, coverings of annuli | open |
| 4 | §3.3.4, Theorem 3.1: the thin-thick decomposition | hyperbolic geometry of a sphere with holes; the notes in Kurik's project avoid part of it by universal covers of annuli. The largest analytic stage | open |
| 5 | §2.2-2.4: bushes, arc diagrams, alignment with the Hubbard continuum, expansivity (Lemmas 2.1-2.6) | topology of arcs in a plane domain up to homotopy; our puzzle by rays may replace the Hubbard continuum. The largest combinatorial stage | open |
| 6 | §3.4, 3.5: ψ•-quadratic-like maps and their renormalization | Riemann surfaces over the plane, or universal covers | open |
| 7 | Theorem 4.1 (with the Covering Lemma of Kahn and Lyubich) | stages 2, 4, 5, 6; `covering_lemma.md`, step 5b | open; the Covering Lemma is in Lean for rational self-maps of the half plane |
| 8 | Theorem 6.1 | stages 2, 3, 5, 6 | open |
| 9 | Proposition 2.7, the growth `W = O(Δⁿ)` | quasiconformal conjugacies and the straightening theorem. The owner's port of the measurable Riemann mapping theorem is the natural place | open |
| 10 | Theorem 7.2: from bushes to the small Julia sets | stages 2 to 8 | open |
| 11 | In place of the Rigidity Theorem of Lyubich, which the paper cites: (B), the transfer to the parameter plane, then `locallyConnectedAt_of_rings` | see below | `locallyConnectedAt_of_rings` is in **Lean**; (B) is open |

Stage 1 is stated with the three alternatives of Theorems 4.1 and 6.1 as hypotheses, so it fixes what stages 7 and 8 have to give: a large width `w n` forces `w (n - N) ≥ 2 w n`, or `w (n - 1) ≥ C w n`, or `w (n + 1) ≥ C w n`, with `C > Δ`.

### (B) without the dynamical plane: lemniscates

`Lemniscates.lean`: the rings can be taken between level sets of holomorphic functions of the parameter, and the constant is the degree (`locallyConnectedAt_of_lemniscates`, 0 external lines). The first candidate for the functions **does not work** (`scripts/lemniscates.py`, 2026-12-27): for `G_q(x) = f_x^q(0) (f_x^{q-1})'(x)` the component of the sublevel set at `c` has the full degree `2^q - 1` for `q ≤ 4`, because `|G_q|` is small in the hyperbolic components.
A function that works has to be large on a curve that crosses the main component of the copy before.

## Next

1. Stage 2: search the library for extremal length of curve families; then state the width of a family, the series law and the two transformation rules of §3.3.7.
2. Read the proofs of §4, §5, §6 in full, and write for each what it uses of stages 2 to 6. This comes before stages 4 to 6, because it can make them smaller.
3. Stage 3.

**Stop rule:** at the end of each session this table is brought up to date. If a stage is not closed in five sessions, write here why, and tell the owner.
