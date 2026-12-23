# Every Misiurewicz parameter is good: a paper proof (part B2 of `lemma_t_x1.md`)

Written after update 177. **Not in Lean, not reviewed.** With `GoodParam.nonempty_parameterRealization` it would give Lemma T at every Misiurewicz parameter.
These parameters are countable and the result is classical (Douady–Hubbard, Schleicher), so it does not close Lemma T.

Let f = f_c, and let the critical orbit P = {0, c, f(c), …} be finite, 0 not periodic. "Good" is `GoodParam` (`Mlc/Research/GoodParameters.lean`).

## Classical facts used

* **F1.** All cycles are repelling (in Lean: `deriv_iterate_ne_one`, `exists_landing_repelling_of_preperiodic`), so K = J has no interior.
* **F2.** f is subhyperbolic: there are C, λ > 1 and r > 0 such that every component of f^{-n}(D), D a disc of radius r around a point of J, has diameter at most Cλ^{-n}
  (Milnor, *Dynamics in One Complex Variable*, §19).
* **F3.** K is locally connected, so it is a dendrite: any a, b ∈ K are joined by one arc [a, b] ⊂ K; every point of K is the landing point of a ray; and if v is inside an
  arc [a, b], then a and b are in different sectors at v. A periodic point has finitely many rays.
* **F4.** Let T be the hull of P in K (the Hubbard tree): a finite tree, f(T) ⊂ T, and f is injective on every arc of T without 0 in its interior.

The vertices of T are P and the branch points of T; f maps vertices to vertices. The image of an edge is a path of edges. Write e → e' if f(e) ⊃ e', with multiplicity 1.

## Step 1: growth

*From every edge e there is a path to an edge e\* with two different loops.* Otherwise the loops that can be reached from e are disjoint cycles, so the number of paths of length n
from e is at most polynomial in n. So e is a union of p(n) arcs, each mapped by f^n into one edge of T. Cut the edges of T into m arcs of diameter less than r. Then e is
covered by m·p(n) sets of diameter at most Cλ^{-n} (F2), which tend to 0 in total. But e is connected and not a point.

## Step 2: the marked points

Two loops at e\* of the lengths a, b give, for every word in the two loops, an arc in e\* that an iterate of f maps homeomorphically onto e\*, so it contains a periodic point. Arcs of
different words of one length have disjoint interiors, so there are infinitely many periodic points in e\*. For each of the finitely many edges e\* choose a periodic point y inside e\* with
**y ∉ P**. Marked points: these y, and one point ζ₀ of the cycle on which c falls. All are repelling and are in T. The marked rays: one ray at each of them; p is a common period of all rays at
the marked points.

*A point v with f^N(v) = y is not precritical:* f^i(v) = 0 with i < N would give y = f^{N-i}(0) ∈ P.

## Step 3: every sector at a marked point meets T

Let ζ ∈ T be periodic, and (s, t) a sector at ζ between two consecutive rays, of width w. (With one ray, w = 1.) Its images are the sectors at f^i(ζ), of widths w_i.

* If w_i > 1/2, the side contains 0. If w_i < 1/2, then w_{i+1} = 2w_i. w_i = 1/2 is impossible, since f^i(ζ) ≠ 0.
* The widths are periodic in i, so they cannot double for ever: some w_i > 1/2, and 0 is in the sector i. Then the arc [f^i(ζ), 0] ⊂ T starts in this sector.
* f(T) ⊂ T and f is a homeomorphism near the points of the cycle, so T has a germ of an arc in all later sectors, hence in (s, t).

## Step 4: one cell

Let ζ be marked, (s, t) a sector at ζ, and I = [ζ, x] ⊂ T an arc that starts in it, as short as we want. f^P fixes ζ and the germ of I for some P. The images f^{nP}(I) contain an edge for large n:
otherwise I is covered by m sets of diameter at most Cλ^{-nP}. By Step 1 and transitivity along the paths, some f^N(I) contains an edge e\*, so there is v ∈ I with f^N(v) = y, y a marked point of
Step 2. Since y is not a vertex and f^N(ζ), if it is y, can be avoided by a second preimage (e\* has two loops), v can be taken inside I.

* v is inside the arc I, so ζ and x are in different sectors at v. Let A < B be the two rays at v that bound the sector of ζ, such that the side (A, B) does not contain ζ. Then s < A < B < t.
* A and B fall on rays at y, and v is not precritical (Step 2). So (s, A, B, t) is a pair in the sense of `PairData`.

One pair in each sector at ζ gives a `Cell`.

## Step 5: small cells

Let v_n → ζ in the arc I be points as in Step 4 with the pairs (A_n, B_n), the points v_n in monotone order. Let y ≠ ζ be a point of K in the sector (s, t) and outside the sides (A_n, B_n) for all n. ζ is not on [y, x], as y and x are in one
sector, so [ζ, y] and [ζ, x] have a common first arc. It contains some v_n in its interior, so y is on the side (A_n, B_n): contradiction. So the compact regions of the cells decrease to {ζ}, and `TrivialFibre` holds.
With Step 2 (c falls on ζ₀) c is good. ∎

## Tests by hand (B3)

| c | P | marked points of the proof | in Lean |
|---|---|---|---|
| −2 | 0, −2, 2 | β = 2, and y = α = −1 with the rays 1/3, 2/3 | `TipFamily` |
| i | 0, i, i − 1, −i | a point of the cycle {i − 1, −i}, and y = α with the rays 1/7, 2/7, 4/7 | `ThirdFamily` |
| x₁ | 0, c, f(c), −α, α | α; y ∉ P, so y ≠ α: **y = q**, rays 10/63, 17/63 | `RootNotTip` |
| tip of a primitive copy of period p | …, β' (the β of the renormalization) | β', and y = the α fixed point of the renormalization | no |

The condition y ∉ P is what excludes α at x₁. No case distinction between renormalizable and not renormalizable is needed.

## What a formalization needs

1. F2 and F3. Neither is in the repository for Misiurewicz maps. F2 without orbifold metrics: `TrivialFibre.of_cell` replaces Step 5 if one cell has its region in a domain with an inverse branch; F2 is still used in Steps 1 and 4.
2. F4 and the finite graph of Steps 1 and 2.
3. A cheaper version may work with angles only: replace arcs by the closed sets of angles whose rays are separated from ζ by a pair. Not worked out.

Weak points to check first: the choice of v inside I in Step 4 when y = f^N(ζ), and the order of the rays in Step 4 for a point ζ with one ray (the sector is the whole circle).
