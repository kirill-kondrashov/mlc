# Plan: every Misiurewicz parameter is good (question Q39, last part)

**Done in update 178**, with the ray θ₀ as a hypothesis; see "Result" at the end. The text between is the plan as it was. Branch `lemma_t_misiurewicz`, after update 177. Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

**Goal.** Let 0 not be periodic, f_c^{k+p}(c) = f_c^k(c), and let a dynamical ray θ₀ land at c. Then `GoodParam c`, so Lemma T holds at c by `GoodParam.nonempty_parameterRealization`.
The set of these parameters is countable: this closes Q39, not Lemma T. The ray θ₀ is a hypothesis for now; that every repelling periodic point is the landing point of a ray is a separate classical fact (check whether the
repository has it).

**Is it true?** Yes, classically, and [`misiurewicz_good.md`](misiurewicz_good.md) has a paper proof with the Hubbard tree (checked by its author only). That proof needs a subhyperbolic metric, local
connectivity of K and arcs in K; none of them is in the repository for these maps. This plan tries to avoid all three. If it fails at Z2, the tree proof is the fallback.

## Idea

Let P = {0, c, f(c), …} and let y be a point of a cycle that does not meet P, with at least two rays. Call a point v with f^N(v) = y, and any two rays at v, **allowed**: the pair is not precritical.

1. *Geometry.* One cell at ζ is enough, and its region has an inverse branch as soon as the sides of the cell contain P \ {ζ} (Z3). So it is enough to separate ζ from **finitely many** points.
2. *Rays.* Two periodic rays land together if and only if they have the same itinerary with respect to θ₀/2, θ₀/2 + 1/2 (Z1). So the question is about angles only.
3. *Combinatorics.* Every two points of P are separated by an allowed pair (Z2).

## Steps

* **Z0.** Done: the correction of `misiurewicz_good.md` and this plan are committed.
* **Z1. Itineraries at c itself.** Outside M: `landing_eq_of_itinerary`, `landing_ne_of_sides` (`ExteriorItinerary.lean`). The parameter ray θ₀ lands at c (`paraRay_lands_of_dynRay_lands`), so take
  c_r = R_{θ₀}(r) → c and transfer with `eventually_continued_cycle` (w_i = w_j ⇔ Z_i = Z_j), as in `eventually_cycle` of `RootNotTip.lean`. New in Lean:
  * `landing_eq_of_itinerary` is for two rays of one cycle; it is needed for two rays of any two cycles (same proof: the composition of the branches fixes both points, take the product of the periods);
  * the angles of a periodic ray never meet θ₀/2, since θ₀ is not periodic.
  Test: the rays 10/63, 17/63 at x₁ again, now without the strip (θ₀ = 9/56), and 1/3, 2/3 at −2.
* **Z2. Separation, on paper first.** Claim: *for a ≠ b in P there is an allowed pair with a and b on different sides.*
  * *Pull-back.* If a and b are on one side of the critical rays and f(a), f(b) are separated, so are a and b. If they are on different sides, it is enough to separate f(a) from c, or f(b) from c.
    This gives a finite graph on the two-point subsets of P: {a, b} → {f(a), f(b)}, or {a, b} → {f(a), c}, {f(b), c}. The pairs that are **not** separated are closed under →.
  * *Growth.* Different points of P have different itineraries, so every path splits again and again; a point 0 in the pair, which gives no split, occurs only once. So from every pair one reaches a pair with two different
    loops. This replaces Step 1 of the tree proof and needs no metric.
  * **Open: the base.** Two loops at {a, b} give infinitely many periodic itineraries. To show: one of them belongs to a point y with two rays that separate a from b. In the tree this is "y is on the arc
    [a, b]". Candidates: the symbolic definition of "between" (the triod argument of Bruin–Kaffl–Schleicher, *Existence of quadratic Hubbard trees*; look it up, cited from memory), or a count of the rays at the points of one class of points that are not separated.
* **Z3. From separation to one cell.** Let ζ be marked and (s, t) a sector at ζ, p a multiple of the periods.
  * ζ outside P or a point p ∈ P in another position: Z2 has to be stated for P ∪ {the cycles of the marked points}, a finite invariant set as well.
  * For every sector choose one allowed pair with all points of P in this sector on its side: of two allowed pairs in one sector take the outer one, if they are nested; if they are not, a third pair is needed. **Check this on paper.**
    Sectors without a point of P do not exist (Step 3 of the tree proof, only widths of sectors are used; in Lean it is a statement on angles).
  * U = the intersection of the outer sides, V = the part of f^{-p}(U) near ζ. Show that f^p : V → U is bijective without critical point: the critical values of f^p are in P. Models: `StarData.star_domain`, `TipX1.strip_domain`. U must
    contain the landing points of the cell, so U needs pairs slightly inside those of the cell (as T₀ and D₁ at x₁), for example the same pairs one pull-back earlier.
  * Then `TrivialFibre.of_cell`.
* **Z4. Assembly.** `GoodParam c`: marked points = one point of the cycle on which c falls, and the finitely many y used in Z2. The set must be closed: the points y need cells too, and their pairs must fall on marked points. The tree
  proof solves this by choosing the y from the finitely many edges **before** the cells; do the same with the pairs {a, b} that have two loops.
* **Z5.** Register the update; old cases (−2, ±i, x₁) as corollaries; Q39 gets a new status only if the ray θ₀ is not a hypothesis any more.

## Order of work and stop rules

1. Z2 and the two checks of Z3 on paper. **No Lean for Z2–Z4 before the base of Z2 has a written proof.**
2. Z1 in Lean in parallel: it is useful in any case, low risk.
3. If the base of Z2 is not proved in one session: write down what is missing, finish Z1 as an update, and let the owner decide about the tree proof.
4. Then Z3 for one ζ in general form, Z4.

## Evidence (exact rational arithmetic, 2026-12-23)

`python3 docs/plans/archive/misiurewicz_pairs.py` (about one minute; it stops at a time limit). For 32 strictly preperiodic angles θ₀ ≤ 1/2, of preperiod ≤ 3 and period ≤ 3 (not all of them): in all 32 cases the number of paths grows exponentially from every pair of
points of P, and every two points of P are separated by an allowed class of rays (period ≤ 7, preperiod ≤ 6). The itineraries are compared up to length 40. This tests Z2, not Z3, and it is not a proof.

## Traps met in update 177

* `show … ∈ _` does not elaborate: use `rw [mem_preimage, …]`. For numerals under a ring homomorphism give `map_ofNat φ n` explicitly; `simp` does not find it.
* A lemma that nothing uses makes the dependency graph fail: build the graph before the commit, or add the lemma to `NEST_ROOTS`.
* `test_typology.py` takes 150 s alone; run its 19 tests as separate processes on 10 cores.
* Large finite checks: lists of natural numbers and `decide +kernel` (see `RootThirdCycle.lean`); no new axiom.

## Result (update 178)

The proof is in [`misiurewicz_itineraries.md`](misiurewicz_itineraries.md), the Lean sources are `AngleItinerary`, `AngleSeparation`, `ItineraryLanding`, `ItineraryCell`, `MisiurewiczGood` in `Mlc/Research`.

* **Main results.** `nonempty_parameterRealization_misiurewicz` (hypotheses: c is preperiodic, 0 is not periodic, a rational dynamical ray lands at c) and `nonempty_parameterRealization_of_paraRay` (the landing point of a rational
  parameter ray, if f_c^p has no fixed point of multiplier 1; no hypothesis on dynamical rays).
* **Z1** as planned: `landing_eq_of_itineraries` (two cycles), `eventually_continued_points`, `RayAtValue.landing_eq`, and the converse `RayAtValue.same_of_lands`.
* **Z2, the base**: a loop at a pair of angles maps *both* arcs between them into themselves by one monotone branch, so both contain a periodic angle with the same itinerary (`exists_periodic_of_loop`). No triod argument, no count of rays.
* **Z3**: the "third pair" exists by the same lemma for three angles: if x never becomes separated from a and b, the arc between a and b contains a ray of x (`exists_sector_word`). The sides cover the plane two by two, so the domain U is
  connected (`SectorCell.isPreconnected`); f^p is a bijection step by step (`SectorCell.bij_step`).
* **Z4**: one marked ray for each pair (θ, 2^n θ), chosen before the cells (`RayAtValue.exists_family`).
* **Checks**: −2 (ray 1/2), ±i (ray 1/6) and x₁ (ray 9/56) follow from the two main theorems (checked in a scratch file, not in the repository).

**Left of Q39**: that a rational ray lands at c for every Misiurewicz c, that is, that every repelling periodic point is the landing point of a periodic ray. It is not in the repository.
