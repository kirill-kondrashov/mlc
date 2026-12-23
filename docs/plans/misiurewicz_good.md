# Every Misiurewicz parameter is good: a paper proof (part B2 of `lemma_t_x1.md`)

Written after update 177. **Superseded by [`misiurewicz_itineraries.md`](misiurewicz_itineraries.md), which is in Lean (update 178).** This proof is **not in Lean.** Checked once step by step by the same author (an AI agent), not independently: Step 4 had a gap, now closed by Step 1b, and Step 2 excluded the
example c = i. With `GoodParam.nonempty_parameterRealization` it would give Lemma T at every Misiurewicz parameter.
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

## Step 1b: every arc grows to an edge

*Let I ⊂ T be an arc, not a point. Then some f^n(I) contains an edge.* Suppose not. The set f^n(I) is connected, so it contains at most one vertex for every n: with two vertices it would contain the arc between them.
If 0 ∈ f^n(I) for some n, take the first one. For j ≥ 1 the set f^{n+j}(I) contains f^j(0) ∈ P, and f^j(0) ≠ 0 because 0 is not periodic; this is its only vertex, so 0 ∉ f^{n+j}(I). Hence 0 is met at one
time only, and up to this time the iterates are injective on I (F4). Cut I at the point that falls on 0. On each of the at most two pieces every f^n is injective, and f^n(piece) is an arc of T, which meets each of the
m small arcs of Step 1 in a connected set. So I is covered by 2m sets of diameter at most Cλ^{-n} for every n: contradiction.

## Step 2: the marked points

Let e\* have two different loops, and take them as first returns to e\*. For every k take the words with k copies of each loop. They are different paths of one length L from e\* to e\*, so they give
arcs in e\* with disjoint interiors, each mapped homeomorphically onto e\* by f^L. Each arc contains a fixed point of f^L, and a point is in at most two of the arcs. The number of words tends to infinity
with k, so there are infinitely many periodic points in e\*. For each of the finitely many edges e\* choose a periodic point y ∈ e\* with **y ∉ P** (y may be an end of e\*). Marked points: these y, and one point ζ₀ of
the cycle on which c falls. All are repelling and are in T. The marked rays: one ray at each of them; p is a common period of all rays at the marked points.

*Many preimages:* in the same way e\* contains, for large k, at least three points v with f^L(v) = y.

*A point v with f^N(v) = y is not precritical:* f^i(v) = 0 with i < N would give y = f^{N-i}(0) ∈ P.

## Step 3: every sector at a marked point meets T

Let ζ ∈ T be periodic, and (s, t) a sector at ζ between two consecutive rays, of width w. (With one ray, w = 1.) Its images are the sectors at f^i(ζ), of widths w_i.

* If w_i > 1/2, the side contains 0. If w_i < 1/2, then w_{i+1} = 2w_i. w_i = 1/2 is impossible, since f^i(ζ) ≠ 0.
* The widths are periodic in i, so they cannot double for ever: some w_i > 1/2, and 0 is in the sector i. Then the arc [f^i(ζ), 0] ⊂ T starts in this sector.
* f(T) ⊂ T and f is a homeomorphism near the points of the cycle, so T has a germ of an arc in all later sectors, hence in (s, t).

## Step 4: one cell

Let ζ be marked, (s, t) a sector at ζ, and I = [ζ, x] ⊂ T an arc that starts in it, as short as we want (Step 3). By Step 1b some f^n(I) contains an edge, by Step 1 a later image contains an edge e\*, and by
Step 2 there are N and three points of I that f^N maps to the marked point y ∈ e\*. One of them is not an end of I. Call it v.

* v is inside the arc I, so ζ and x are in different sectors at v. Let A < B be the two rays at v that bound the sector of ζ, such that the side (A, B) does not contain ζ. Then s < A < B < t.
* A and B fall on rays at y, and v is not precritical (Step 2). So (s, A, B, t) is a pair in the sense of `PairData`.

One pair in each sector at ζ gives a `Cell`.

## Step 5: small cells

Let v_n → ζ in the arc I be points as in Step 4 with the pairs (A_n, B_n), the points v_n in monotone order. Let u ≠ ζ be a point of K in the sector (s, t) and outside the sides (A_n, B_n) for all n. The sector contains one
component of K \ {ζ}, so ζ is not on [u, x], and [ζ, u] and [ζ, x] have a common first arc. It contains some v_n in its interior, so u and ζ are in different sectors at v_n, that is, u is on the side (A_n, B_n):
contradiction. There are finitely many sectors, so the compact regions of the cells decrease to {ζ}, and `TrivialFibre` holds.
With Step 2 (c falls on ζ₀) c is good. ∎

## Tests by hand (B3)

| c | P | possible marked points | in Lean |
|---|---|---|---|
| −2 | 0, −2, 2 | β = 2, and y = α = −1 with the rays 1/3, 2/3 | `TipFamily` |
| i | 0, i, i − 1, −i | a point of the cycle {i − 1, −i}, and y = α with the rays 1/7, 2/7, 4/7 (a branch point of T, so an end of edges) | `ThirdFamily` |
| x₁ | 0, c, f(c), −α, α | α, and y = q, rays 10/63, 17/63; y = α is not allowed, since α ∈ P | `RootNotTip` |
| tip of a primitive copy of period p | …, β' (the β of the renormalization) | β', and y = the α fixed point of the renormalization | no |

At c = i the edges are e₁ = [α, i], e₂ = [α, i − 1], e₃ = [α, 0], e₄ = [0, −i], with e₁ → e₂, e₂ → e₃ e₄, e₃ → e₁, e₄ → e₁ e₂: two loops of length 3 at e₁, which contains α.
At x₁ the edge [α, c] has two loops of length 3, through [α, 0] and [0, −α]; the fixed points of f³ in their arcs are α and q.

The condition y ∉ P is what excludes α at x₁. No case distinction between renormalizable and not renormalizable is needed.

## What a formalization needs

1. F2 and F3. Neither is in the repository for Misiurewicz maps. F2 without orbifold metrics: `TrivialFibre.of_cell` replaces Step 5 if one cell has its region in a domain with an inverse branch; F2 is still used in Steps 1 and 4.
2. F4 and the finite graph of Steps 1 and 2.
3. A cheaper version may work with angles only: replace arcs by the closed sets of angles whose rays are separated from ζ by a pair. Not worked out.
