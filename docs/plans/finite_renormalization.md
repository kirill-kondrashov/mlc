# Plan: finitely renormalizable parameters are ray-separable

**Status: on paper, 2026-12-26, written by an AI agent (Claude); no human reader; nothing of it is in Lean.** It is candidate A of the last [`NEXT.md`](NEXT.md): the translation of `RaySeparable` (update 218, section 8.14 of [`preperiodic_rays.md`](preperiodic_rays.md)) into renormalization.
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

**Lemma (T).** Let Γ be a graph, let 0 not fall on a repelling cycle, and let p be the puzzle period of Γ. Then p is a renormalization period.

**Theorem (Q).** Let c ∈ M, and let the renormalization periods of c be bounded. Then Lemma T holds at c.

(Q) follows from (F) and (T): under the hypotheses that are left in the proof of (F), every puzzle period is a renormalization period.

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

Let p be the puzzle period of Γ, P_n = P_n(0), and n so large that z_j ∉ P_n for 0 < j < p. All pieces of the points z_j are in the puzzle, as 0 does not fall on a repelling cycle. From f^p(P_{m+p}) = P_m(z_p) = P_m for all m: z_{kp} ∈ P_m for all k and m.

**The boundary of P_n** consists of parts of an equipotential {G = ρ/2^n} and of rays of f^{−n}(Γ), with their landing points; let X_n be the finite set of these *vertices*. ∂P_n ∩ K = X_n. No z_j is in X_n, and no x ∈ X_n is mapped to 0. At a vertex P_n has one sector only, and it is on one side only of each ray of its boundary: two rays of f^{−n}(Γ) at one point separate the plane.
So the closure of P_n is a closed disc bounded by a Jordan curve.

**The domain V.** Let y ∈ X_n. For x ∈ X_{n+p} with f^p(x) = y let g_x be the branch of f^{−p} near y with g_x(y) = x. *There are arbitrarily small discs D(y), y ∈ X_n, such that the closure of g_x(D(y)) is in D(x) if x ∈ X_n, and in P_n if x ∉ X_n.*
The second is clear for small discs, as X_{n+p} ⊂ closure of P_n. For the first consider f^p as a map from X_n ∩ X_{n+p} to the finite set X_n. Its cycles are repelling cycles of f; choose the discs there first, in the linearizing coordinates, and then those of the points that fall on them, going back; a disc is chosen after the one of its image, which can be made as small as one likes.

Let 0 < τ be so small that each ray of ∂P_n is in the disc of its vertex at all potentials ≤ τ, and then η > 0 so small that the same holds for the angles within η of such a ray at the potentials in [τ/2^p, τ]. Let V be the union of P_n, the discs D(y), and the points with an angle within η of a ray of ∂P_n and a potential in (τ/2^p, ρ/2^n). For small discs and η, V is in any given neighbourhood of the closure of P_n.
Fill V: add the bounded components of ℂ ∖ V. It stays in this neighbourhood, and it is simply connected.

**The domain U** is the component of f^{−p}(V) that contains P_{n+p}. As V shrinks to the closure of P_n, U shrinks to the component E of f^{−p}(closure of P_n) that contains P_{n+p}. *E is the closure of P_{n+p}:* another component P′ of f^{−p}(P_n) with a common boundary point x would be on another side of x, and f^p is one-to-one near x, so P_n would be on two sides of f^p(x).

**The closure of U is in V.** By the last point it is enough to look near the boundary of P_{n+p}. Off the boundary of P_n there is nothing to show. A common boundary point is a vertex x ∈ X_n ∩ X_{n+p}, where the discs were chosen for this, or on a ray of both, at a potential ≤ ρ/2^{n+p}. There U has only angles within η/2^p of the ray, and potentials in (τ/2^{2p}, ρ/2^{n+p}); those ≤ τ are in D(x), by the choice of τ and η, or in g_x(D(y)).
Filling V does no harm: a component of the preimage of an added part is bounded, and its boundary is in V before the filling, so it is in V after it.

**The degree.** f^p : U → V is proper, and V is simply connected. The critical points of f^p in U are the points u ∈ U with f^i(u) = 0, 0 ≤ i < p; then f^p(u) = z_{p−i} ∈ V. But z_1, …, z_{p−1} are not in the closure of P_n, so not in V if V is small. So i = 0 and u = 0, a simple critical point. By the formula of Riemann and Hurwitz χ(U) = deg − 1 ≤ 1, so the degree is 2 and U is simply connected.

**The critical orbit** stays in U: z_{kp} ∈ P_{n+p} ⊂ U for all k. So 0 is in the filled Julia set. ∎

## 5. What is claimed and what is not

* (F) and (Q) have no other hypothesis than the bound on the periods. For real c the restrictive intervals of `RealFinitelyRenormalizable` play the part of the puzzle periods; that the two notions agree is not used and not proved.
* **Quoted, not proved:** that "the renormalization periods are bounded" is the same as "finitely renormalizable" in the usual sense (only finitely many n such that f^n is renormalizable: these are the same words; but often only *simple* renormalizations, or a chain of first renormalizations as in `RenormalizationChain`, are counted). The step from the chain to the periods is McMullen's, quoted from memory, and it was not looked up.
* **Not reached:** the c with unbounded periods. By (F) these are all the c that are left, up to the cases that are known.

*Where an error is most likely:* in section 4 the choice of the constants τ and η, and the filling; in section 3 steps 5 and 6 are short, and the details are in the Lean lemmas that are named. Section 3 as a whole is safer than section 4, because its steps are in Lean for another base point.

## 6. The numerical test

`OMP_NUM_THREADS=1 taskset -c 1-20 python3 docs/plans/separation_check.py 20 20 9` (5 s). For every c and d ≤ 9 it takes **only the rays at the fixed points of f^d**, which is less than (S) allows, and looks for a depth at which z_d is not in P_n(0).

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
| N4 | Lemma (T) and Theorem (Q) | new file | large: simply connected domains, the degree in the form `fiberMult`; Riemann and Hurwitz is only a `Prop` in `WDYFinite.lean` (`RiemannHurwitzDegreeTwo`) |

**Order:** N1 to N3 are one series and give a theorem without quadratic-like maps. N4 is a separate decision. **Stop rule:** if a lemma of N1 needs more of the basin than the two properties of 𝓡, write down which one, correct section 3, and ask the owner.
