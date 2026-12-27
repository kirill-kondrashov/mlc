# Plan: finitely renormalizable parameters are ray-separable

**Status: on paper, 2026-12-26, written by an AI agent (Claude); no human reader; in Lean since update 219 are Theorem (S) and Theorem (F), steps N1 to N3; Lemma (T) and Theorem (Q) are in Lean since update 221. So the whole plan is done.** It is candidate A of the last [`NEXT.md`](../NEXT.md): the translation of `RaySeparable` (update 218, section 8.14 of [`preperiodic_rays.md`](preperiodic_rays.md)) into renormalization.
The numerical test is [`separation_check.py`](separation_check.py).

**Result of the session.** The translation needs neither the straightening nor the facts (R1) to (R4) of `preperiodic_rays.md`. It has two parts, and the first one alone already gives a theorem without quadratic-like maps:

1. **Theorem (S), the separation:** for every d ≥ 1 rational rays separate 0 from f^d(0). Its proof is the one that is already in Lean for the points of a parabolic cycle (`CycleSeparation.lean`), with the critical value in place of the point of the cycle.
2. **Lemma (T), the thickening:** a return of the critical piece gives a quadratic-like map. This is only needed for the usual words "quadratic-like".

## 1. Definitions and statements

z_j = f^j(0). A *graph* Γ is a finite set of periodic rays, mapped into itself by doubling, that land at repelling points, at least two at every landing point, with these points. P_n(0) = P_n(0; Γ) is the piece of depth n at 0.

* **p ≥ 1 is a puzzle period of c** if for some graph Γ: z_p ∈ P_n(0) for all n, and for every 0 < j < p some P_n(0) does not contain z_j.
* **p ≥ 1 is a renormalization period of c** if some quadratic-like g : U → V is the restriction of f^p, and 0 is in its filled Julia set. (`QuadraticLike` of `WDYPolyLike.lean`: U, V simply connected, the closure of U compact in V, degree 2. No hybrid equivalence. p = 1 is always one, for c ∈ M.)

**Theorem (S).** Let c ∈ ∂M, let all cycles of f_c be repelling, and let the orbit of 0 not fall on a cycle. Then for every d ≥ 1 there is a *pair* that separates 0 from z_d: two rational rays that land together at a point that falls on a repelling cycle.

**Theorem (F).** Let c ∈ M, and let the puzzle periods of c be bounded. Then Lemma T holds at c. If also c ∈ ∂M, all cycles are repelling and 0 does not fall on a cycle, then c is ray-separable.

**Lemma (T).** Let c ∈ M. Every puzzle period of c is a renormalization period of c.

**Theorem (Q).** Let c ∈ M, and let the renormalization periods of c be bounded. Then Lemma T holds at c.

(Q) follows from (F) and (T).

## 2. Proof of (F) from (S)

If a cycle is not repelling, or 0 falls on a repelling cycle, or c is in the interior of M, then Lemma T is known. Else let D bound the puzzle periods. By (S) there are pairs (a_j, b_j; v_j), 1 ≤ j ≤ D, that separate 0 from z_j.

* **The graph.** Let 2^k a_j, 2^k b_j be periodic for all j. Let Γ be the rays with the angles 2^{k+i} a_j, 2^{k+i} b_j, i ≥ 0. They are finitely many, and they are mapped into themselves. The rays 2^{k+i} a_j and 2^{k+i} b_j land together at f^{k+i}(v_j).
  They are different: 0 does not fall on a repelling cycle, so f^{k+i} is one-to-one near v_j. So at least two rays land at every landing point.
* **It separates.** The two rays (a_j, b_j) with v_j are in f^{−k}(Γ), and P_k(0) is connected and does not meet f^{−k}(Γ). So z_j ∉ P_k(0), for 1 ≤ j ≤ D.
* **The end.** If c is not ray-separable, some z_j is in all P_n(0; Γ). The least such j is a puzzle period, and it is > D. A contradiction. So c is ray-separable, and Lemma T holds by update 218. ∎

## 3. Proof of (S)

**Notation.** Let 𝓡 be the set of the points of K that do not fall on a repelling cycle. f(𝓡) ⊂ 𝓡 and f^{−1}(𝓡) ⊂ 𝓡; 0 ∈ 𝓡 by hypothesis, so all z_j ∈ 𝓡. No landing point of a pair is in 𝓡. So

* every point of 𝓡 is on exactly one of the two sides of a pair, and
* no landing point of a pair is mapped to 0 or to c, so pairs can be pulled back as rays at two different points.

Write x ~ y for x, y ∈ 𝓡 if no pair separates them.

**Step 1: ~ is preserved by f.** Let a pair (a, b; v) separate f(x) from f(y). One of its sides does not contain c. The preimage of this side is bounded by two pairs at the points ±w, f(w) = v, and one of them separates x from y. (`Insep.succ`.)

**Step 2: the classes.** Suppose that (S) is false, and let d ≥ 1 be least with 0 ~ z_d. *Then z_i ~ z_j if and only if i ≡ j mod d.*
* By step 1, z_i ~ z_{i+d} for all i ≥ 0. So z_i ~ z_j for i ≡ j, and it is enough to look at 0 ≤ i < j < d.
* If z_i ~ z_j there, apply f^{d−i}: z_d ~ z_{d+j−i}. As 0 ~ z_d and z_{j−i} ~ z_{d+j−i}, 0 ~ z_{j−i} with 0 < j − i < d, against the choice of d.

*This is the only step that is new.* For a cycle the last point uses that the orbit of ζ is periodic; here the minimality of d does it. From now on ζ_i = z_{i+1}, so ζ_0 = c, and the class of 0 is that of ζ_{d−1}.

**Step 3: rotation is impossible.** (`false_of_rotation`.) Let q = f^d(q) be repelling, and let 2^d fix none of the rays at q in one orbit O of 2^d. Suppose that f^d maps the sector from e to e′ at q that contains c to the sector from 2^d e to 2^d e′ that contains ζ_d, for e, e′ ∈ O. This is a contradiction:
let f₀ ∈ O be the last ray before c, that is, c is in the sector from e to f₀ for every other e ∈ O. Let 2^d e₀ = f₀. Then e₀ ≠ f₀, c is in the sector from e₀ to f₀, so ζ_d is in the sector from f₀ to 2^d f₀, and so is c, as c ~ ζ_d. But c is also in the sector from 2^d f₀ to f₀.

**Step 4: d = 1.** The ray 0 lands at one of the two fixed points; let q be the other one. No ray at q is fixed by doubling. Let c be in the sector S from e to e′ at q. *Then f(c) is in the sector from 2e to 2e′* (`cside_critical`):
* If S is shorter than 1/2, f maps S onto this sector.
* Else the opposite sector S′ is shorter than 1/2 (1/2 itself would give q = 0). f is one-to-one on S′ and maps it onto the sector from 2e′ to 2e. As S′ and −S′ are disjoint, 0 ∉ S′, so c ∉ f(S′). As c ~ f(c), also f(c) ∉ f(S′).

So step 3 gives a contradiction.

**Step 5: d ≥ 2, the good pair.** A pair (a, b; v) is *good* if c is on its side (a, b), no ζ_j with j ≢ 0 mod d is, and no image of a or b is in (a, b). *There is a good pair.* (`exists_outer_charPair`.) A pair with the fewest classes on one side has one class there, that of some ζ_i, i < d; it is pulled back i times, each time with c on the other side. Then one goes to the characteristic pair of its orbit.

**Step 6: the return of a good pair.** (`exists_return_code`.) Pull the side (a, b) back along ζ_d, ζ_{d−1}, …, ζ_0 = c. The first step passes the critical point, as c is on the side; the others do not. The result is a strip that contains c, between a pair (x, y′) with a ≤ x < y′ ≤ b and a pair (y, x′) inside it that does not have c on its side. Here 2^d maps each of the arcs (x, y), (x′, y′) onto (a, b).
The pair (x, y′) is good again. Either it is equal to (a, b), or the limit of the repeated returns is a pair of angles θ, θ′ fixed by 2^d with a < θ < θ′ < b.

* **Equal** (`false_of_equal`). a and b are the only angles in the closed arcs that are fixed by 2^d. *There is a point q = f^d(q) whose rays are all in the open arcs:* since c ∈ ∂M, each word of the length d is the code, with respect to the halves of the circle cut at φ/2 and φ/2 + 1/2 for some φ ∈ (a, b), of the rays at exactly one fixed point of f^d (`exists_fixed_of_code`, a count: there are 2^d words and 2^d such points).
  Take the word of the arc (x, y), with the last digit of the *inner* pair. The rays of this q are in the arcs, and 2^d fixes none of them. The sectors at q are mapped as step 3 asks, because the rays at f^i(q) follow the arcs around ζ_i. Step 3 gives a contradiction.
* **Strictly inside** (`GoodPair.exists_fixed_pair`). c is in the wakes of all the returned pairs, so it is in the wake of (θ, θ′) or at its root. At the root f^d would have a fixed point that is parabolic, against the hypothesis. So the rays θ, θ′ land together, and they are a good pair with ends fixed by 2^d.

**Step 7: the end.** Repeat step 6 with (θ, θ′). "Equal" is impossible, so there is a good pair with fixed ends strictly inside, and so on. But 2^d fixes only 2^d − 1 angles. A contradiction. ∎

**What was checked against the Lean text.** All lemmas of `RepPairs`, `OuterPair`, `CyclePullback`, `ReturnCode` and `CycleSeparation` that are quoted use the cycle of ζ only in the form "the point is in the basin", and of the basin only the two properties of 𝓡 above (`not_inBasin`, `InBasin.of_iterate`). There are two exceptions, and both are trivial for ζ = c:

* `exists_connected_value`: 0 and c are in the basin, and c is not separated from ζ. Here 0 ∈ 𝓡 is a hypothesis, and ζ = c.
* the end of `exists_classes_eq`: f^d has repelling fixed points only, and c is a limit of points off M. Here both are hypotheses.

`SeparatedCycle` and `CycleRay` use the multiplier 1 itself, but only after the separation; they are not needed.

## 4. Proof of (T)

*This is the proof that is in Lean since update 221. The proof on paper before it (discs around the vertices, strips around the rays, five constants in a fixed order) is in the history of this file, commit fb2dcc35; it is not used. The new proof has neither vertices nor strips, and one constant.*

Let Γ be the graph, p its puzzle period, P_n = P_n(0), F = f^p.

**4.1 The orbit.** z_p ∈ P_n for all n, so 0 is in all the domains, and no z_j is on Γ. F(P_{m+p}) = P_m(z_p) = P_m, so z_{kp} ∈ P_m for all k and m. Fix n with z_j ∉ P_n for 0 < j < p. Let Q = closure(P_n), E = closure(P_{n+p}) ⊂ Q. No z_j, 0 < j < p, is in Q. If f^n(x) ∈ Γ, no f^i(x) is 0.

**4.2 E is open in F^{−1}(Q)** (`eventually_mem_closure_piece`). The point is: *near each point g of the closed domain of depth 0, two points of one piece can be joined near g* (`exists_joined_near`).
* If g is a landing point, let S be its star and B′ a small neighbourhood of g off the other stars. Two points u, v near g in one piece are separated neither by S together with the level {G = ρ}, nor by the complement of B′ together with the far part of S. The intersection of these two compact sets is the level with the ends of the rays, which is connected. So their union does not separate u from v (Janiszewski).
* If g is on a ray at a positive potential, use a small box of rays. The two sides of the ray are in different pieces, as a second ray lands together with it.

Pull this back by f^{n+p}, which is one-to-one near x ∈ E: two points near x that F maps into P_n are in one piece, so in P_{n+p}. As F is open, the same holds for the closures.

**4.3 The complement of Q is connected** (`isPreconnected_compl_closure_piece`). A component of it contains a piece of depth n or points above the level ρ/2^n; a piece has a ray with an angle that is not in the graph, and this ray goes on to ∞ without meeting Q.

**4.4 The weight** (`GraphWeight.lean`). *There is a continuous ν > 0 with ν(F(x)) < |F′(x)|·ν(x) at all x with f^n(x) ∈ Γ and G(x) ≤ ρ/2^{n+p}.* First for n = 0 and f: let C be constant on each star with C(f(a)) < |2a|·C(a) at the landing points a, which are repelling. Take ν(y) = C(y)·exp(−K·max(0, G(y) − s₀)).
Near the landing points C alone satisfies the inequality; at the other points, which have G ≥ s₀, the exponential gives the factor e^{−K·G(y)}, since f doubles G. For F and the depth n take ν(f^n(x))/|(f^n)′(x)|, extended from f^{−n}(Γ) to the plane.

**4.5 The domain V** (`FThickening.lean`, `exists_thick_domain`). Let V_ε be the union of the discs of radius ε·ν(q) around the points q ∈ Q.
* *Claim: if u is near E and F(u) ∈ closure(V_ε), then u ∈ V_ε, for small ε.* There is q ∈ Q with |F(u) − q| ≤ ε·ν(q). If u is near an inner point of Q, there is nothing to show. Else u is near an x ∈ E with f^n(x) ∈ Γ. The branch of F^{−1} at x maps q to a point q′ near x with F(q′) = q ∈ Q, so q′ ∈ E ⊂ Q by 4.2.
  By 4.4 |u − q′| ≤ (ε·ν(q)/|F′(x)|)·(1 + small) < ε·ν(q′).
* Let V be V_ε with the bounded components of its complement. By 4.3 it is still in a given neighbourhood of Q for small ε. So V is simply connected and has no z_j, 0 < j < p, and the component U of F^{−1}(V) that contains 0 is near E. ∂U is mapped into ∂V ⊂ closure(V_ε), so ∂U ⊂ V_ε by the claim.
* A point of U that is not in V would be in the unbounded component of the complement of V_ε, which would meet ∂U ⊂ V_ε. So closure(U) ⊂ V.

**4.6 The degree** (`RenormalizationPeriod.lean`, `exists_quadraticLike`). The inverse g of f^{p−1} on V with g(z_p) = c is built by square roots, as z_1, …, z_{p−1} ∉ V. So U = f^{−1}(g(V)), and F : U → V has the degree of f. Let ψ map g(V) conformally onto the unit disc, ψ(c) = 0, s² = ψ(w)/(w − c); then z ↦ z·s(z² + c) maps U conformally onto the unit disc, so U is simply connected.

**4.7** z_{kp} ∈ P_{n+p} ⊂ U for all k, so 0 is in the filled Julia set. ∎

## 5. What is claimed and what is not

* (F) and (Q) have no other hypothesis than the bound on the periods. For real c the restrictive intervals of `RealFinitelyRenormalizable` play the part of the puzzle periods; that the two notions agree is not used and not proved.
* **Quoted, not proved:** that "the renormalization periods are bounded" is the same as "finitely renormalizable" in the usual sense (only finitely many n such that f^n is renormalizable: these are the same words; but often only *simple* renormalizations, or a chain of first renormalizations as in `RenormalizationChain`, are counted). The step from the chain to the periods is McMullen's, quoted from memory, and it was not looked up.
* **Not reached:** the c with unbounded periods. By (F) these are all the c that are left, up to the cases that are known.

**Example and comparison (update 222).**

* *The hypothesis of (Q) is not empty:* if f^{m+n}(0) = f^n(0), all renormalization periods are ≤ m + n (`renormPeriod_le_of_falls`), by counting preimages. At c = −2 the only one is 1 (`renormPeriod_neg_two_iff`).
* **Theorem (Q′)** (`nonempty_parameterRealization_of_isEmpty_tower`): Lemma T holds at every c ∈ M without an infinite *tower* g₀ = f, g₁, g₂, … of quadratic-like maps, each a restriction of an iterate g_k^r, r ≥ 2, with 0 in all the filled Julia sets.
  It contains (Q), as a tower has periods ≥ 2^k. *Proof.* If c is not ray-separable, add to the graph of the level with the period q the pairs that separate 0 from z_1, …, z_q. The new graph has a period q′ > q, and q | q′, since the pieces are smaller;
  take a thickening near closure(P_n(0)) for a large n (`exists_thickening_in`): the first q′/q points of its orbits are in the domain of the last level.
* *`InfinitelyRenormalizable` of `WDYGeometry.lean`* is a tower in which each step is the *first* renormalization (the least r). So it implies a tower and unbounded periods. **The converse is not proved.** One would need: a level that has a tower above it has one also above its *first* renormalization, whatever quadratic-like
  map is chosen for this first step. This is a uniqueness statement on small Julia sets (McMullen, quoted from memory), and nothing of it is in Lean (`UniqueFilledHyp` in `FFormChain.lean` is a hypothesis of this kind).

## 6. The numerical test

`OMP_NUM_THREADS=1 taskset -c 1-20 python3 docs/plans/archive/separation_check.py 20 20 9` (5 s). For every c and d ≤ 9 it takes **only the rays at the fixed points of f^d**, which is less than (S) allows, and looks for a depth at which z_d is not in P_n(0).

| c | cases | separated | largest depth needed |
|---|---|---|---|
| random angle | 180 | 180 | 7 |
| tuned once (2, 3 satellite, 3 primitive, 4) | 720 | 720 | 7 |
| tuned two to four times (seven kinds) | 1260 | 1260 | 0 |
| the Feigenbaum point (infinitely renormalizable) | 9 | 9 | 0 |

*Control:* for a renormalization period p the rays at the fixed points of f^e, e < p, must not separate 0 from z_p: right in all 403 cases. The first version, with 61 bits, failed one control; with 200 bits it is right, so this was rounding, and the script now uses 200 bits.

**Question (not needed):** do the rays at the fixed points of f^d always suffice? The proof of (S) does not say so, as it uses all pairs in steps 1 and 2.

## 7. Steps for Lean

| step | content | where | size, risk |
|---|---|---|---|
| N1 | the predicate `Reg c x` (x ∈ K, no iterate is on a repelling cycle) in place of `InBasin c y N x`, and `Reg c 0` in place of `ParaPt c y N`; the parabolic case is an instance | `RepPairs`, `OuterPair`, `CyclePullback`, `ReturnCode`, `CycleSeparation`; signatures in `SeparatedCycle`, `CycleRay` | changes in about 1900 lines, few of them in proofs; small risk |
| N2 | steps 2 and 4 for the critical orbit, and Theorem (S) | new `Mlc/Research/CriticalSeparation.lean` | about 150 lines; small |
| N3 | the graph of finitely many pairs; `PuzzlePeriod`; Theorem (F) | new `Mlc/Research/FinitePuzzlePeriods.lean` | about 250 lines; small to middle: a pair in f^{−k}(Γ) must be shown to separate the pieces |
| N4a, N4b, N4c, **done** (220, 221) | Lemma (T) and Theorem (Q), by the shorter proof of section 4 | `FThickening.lean`, `GraphWeight.lean`, `PieceClosure.lean`, `RenormalizationPeriod.lean`, `PuzzleThickening.lean` | about 1300 lines |

**Done (updates 220 and 221): N4.** `PuzzlePeriod.renormPeriod` is (T), `nonempty_parameterRealization_of_renormPeriods_le` is (Q), with no other hypothesis. *Used from Tau Ceti:* `filledHull` and its results, `isSimplyConnected_of_filledHull_subset`, `isPathConnected_compl_closedBall`;
from this repository: `janiszewski`, `exists_isConformalOntoDisc`, `level_curve`, `not_mem_piece_of_cut`, `exists_ray_mem_piece`. `InnerFamily.near` was read first, as planned; it describes the pieces that touch Γ by angles, and it was not needed: the closed pieces are treated without angles at the vertices.

**Order:** N1 to N3 are one series and give a theorem without quadratic-like maps. N4 is a separate decision. **Stop rule:** if a lemma of N1 needs more of the basin than the two properties of 𝓡, write down which one, correct section 3, and ask the owner.
