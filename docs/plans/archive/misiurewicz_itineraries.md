# Every Misiurewicz parameter is good: a proof with angles only

Steps Z2–Z4 of [`lemma_t_all_misiurewicz.md`](lemma_t_all_misiurewicz.md). It uses no Hubbard tree, no metric, no local connectivity and no arcs in K, unlike [`misiurewicz_good.md`](misiurewicz_good.md).

Let 0 be not periodic, let c be preperiodic and let the rational ray θ land at c. All cycles repel. The **bit** of an angle x is ⌊2x − θ⌋ mod 2: the side of the critical rays θ/2, θ/2 + 1/2. The
**itinerary** of x is the sequence of the bits of 2^n x. Write x ~ y for equal itineraries. Θ = {2^n θ : n ≥ 0}.

**Dynamics used.** (B1) Periodic x ~ y land together (exterior parameters R_θ(r) → c). (B2) So do x ~ y that fall on periodic angles: pull back, the sides decide between ±z.
(B3) Angles that land together at a point off the backward orbit of 0 are equivalent. (H) θ ≁ 2^n θ for n ≥ 1, else f^n(c) = c; so θ is not equivalent to a periodic angle.

## 1. Inverse branches on the line

For a bit b let g_b(T) = (T + ⌊T − θ⌋ + b)/2. It is strictly increasing, g_b(T + 1) = g_b(T) + 1, 2g_b(T) ≡ T, and the bit of g_b(T) is b. For a word w let G_w be the composition; G_w(T) starts with w.

**Step.** Follow x with bit b, x = g_b(X). For a in (x, x + 1) let a' be the a' with g_b(a') = a if a has the bit b, and the lift of θ between X and X + 1 if not. Then X < a' < X + 1, g_b maps (X, a') into (x, a) and
(a', X + 1) into (a, x + 1), and a ↦ a' is monotone.

## 2. The base

**Fixed point.** If G_w + m maps an interval (x, y) into itself, w not empty, there is a periodic t in [x, y] with the itinerary w^∞: the iterates of a point are monotone, their limit satisfies 2^{|w|}t ≡ t, and it does not
meet θ, which is not periodic.

**Base.** So a loop w at a pair (x, y), which maps both arcs (x, y) and (y, x + 1) into themselves, gives two equivalent periodic angles t₁ ∈ [x, y], t₂ ∈ [y, x + 1]. If w^∞ is not the itinerary of x or y, they are
inside the arcs: the pair (t₁, t₂) lands together and separates x from y.

**Two loops.** Nodes: the pairs (θ, 2^n θ), n ≥ 1, modulo 1 and with both orientations; they are finitely many. By (H) the two angles of a node have different itineraries, and at the first difference one can follow either angle; the
other one is replaced by θ, so both children are nodes. From every node one reaches a node e from which one can always return to e. Its two children return, which gives two loops with words u, v that differ at a common position. Put
U = u^{|v|}, V = v^{|u|}, of equal length. The loops U^i V give periodic angles with different itineraries, so for some i the pair (t₁, t₂) at e has an itinerary that is not in Θ. Hence its landing point is not in P. **One such
pair is chosen for each node; its ray t₁ is marked.** For a node a with a path w to e and N ≥ 0 the maps G_{w U^N} give pairs that separate a and fall on (t₁, t₂); their itineraries are different for different N, so finitely many can be avoided.

**Periodic x against y ≁ x.** Follow x to the first difference: the pair becomes (x', θ). By (H) x' ≁ θ. At the next difference follow θ: a node.

## 3. One pair for all points of a sector

Let x be periodic and x < a ≤ b < x + 1 with a, b ≁ x, a and b falling on cycles or in Θ. Follow x and let a_n, b_n be the images of a, b by the step.

* If a_n = b_n for some n, the pair (x_n, a_n) is separated by section 2, and the pull-back gives A ∈ (x, a), B ∈ (b, x + 1), A ~ B.
* If not, (x_n, a_n, b_n) is periodic modulo 1 from some n on, and the *middle* arcs (a_n, b_n) are mapped into each other. The fixed point lemma gives a periodic t ~ x in (a, b) after the pull-back.

So if (s, t) is a sector at ζ between consecutive rays, the first case holds for the first and the last angle of any finite set of such angles in (s, t). **There is one pair s < A < B < t with all points of Θ in (s, t) between A and B.** (If there
are none, take any periodic angle in (s, t).) This replaces the "third pair" of Z3. It uses: an angle that is eventually periodic and equivalent to x has the period of x (the first return map is monotone, so its orbits are monotone).

## 4. One cell

Let p be a common period. The pairs of section 3 at a marked point ζ, one in each sector, form a cell S. Its pull-back S' by the word of the first p bits of a ray of ζ has the angles s + (A − s)/2^p, t − (t − B)/2^p, because no angle of Θ is
in (s, A] or [B, t). The same holds after each single step.

Let U be the plane without the closed sides of S, V that of S'. **f^p : V → U is bijective without critical point**: this is a composition of p steps. In one step exactly one pair d* contains θ. The complement of the pull-back of
d* has a width less than 1/2, so f is bijective from it onto the complement of d*. The other pairs do not contain θ, their pull-backs have a width less than 1/2 and are mapped onto their images. U is connected: the
complements of two of the sides cover the plane, so their intersection is connected (`isPreconnected_inter_of_union_eq_univ`). The region of S' is in U. `TrivialFibre.of_cell` applies, also if ζ ∈ P.

Marked rays: one t₁ for each node, and 2^k θ for the cycle on which c falls. ∎
