# Every primitive root: the proof on paper

Part of [`primitive_roots.md`](primitive_roots.md), section "Every primitive root". Written 2026-12-24, before any Lean. **Status: done in Lean (update 196), with standard axioms: `nonempty_parameterRealization_of_primitive`, `nonempty_parameterRealization_of_indifferent_cycle`.** Sections 1 and 2 are in update 192, 3 in update 193, 5 in update 194; 4a–4d and 4f are replaced by the proof of update 195; (R) and (S) of section 4 are in update 196, by the proof in "(R) and (S)" below. The text has no independent reader.
The names in code style exist in the repository; the statements marked **new** did not when this was written.

**Theorem.** Let z₁ have the exact period n ≥ 2 for f = f_{c₀}, with the multiplier 1 over n. Then M has arbitrarily small connected neighbourhoods at c₀, so Lemma T holds at c₀.

With updates 181, 182, 184 this gives Lemma T at every parameter with an indifferent cycle.

## 0. An error in the old plan: the winding

`PairPull` and `PullLimit` ask for 2ⁿθ = θ + m, 2ⁿθ′ = θ′ + **m + 1**. This is false for many primitive roots: for 13/31, 18/31 (real, period 5) the difference is m + 5. The condition `out` fails there too, as the third image of the pair 1 is longer than a full turn.
Of the 11 primitive pairs of period 5, 9 have the winding 1, one has 3 and one has 5 ([`primitive_pairs_check.py`](primitive_pairs_check.py)). So the general case needs 2ⁿθ′ = θ′ + m′ with any m′ > m.

* (L) is already stated for any m, m′ (`PairNest`).
* m′ = m + 1 is really used in `PairPull.chainTop` and in P3 (`sideIn_of_lands_together`). Both get another proof here (sections 1 and 5).
* In `PrimRoot` and P5 only the period of θ′ is used, not m′.

## 1. The shorter arc: done in Lean (`Mlc/Research/CharacteristicPair.lean`)

A *pair* is p = (a, b), a < b < a + 1, of rational angles whose rays land together at a point v; f^i(p) is the pair of 2^i a, 2^i b. Assume that no f^i(v) is 0 or c. Let s_i be the length of the arc of f^i(p) whose sector does **not** contain 0.

* f maps that sector homeomorphically, so its image has the length 2s_i < 1. Hence s_i < 1/2: **it is the shorter arc**, and s_i depends on the angles only. The image does not contain c.
* So f^{i+1}(p) separates 0 from c if and only if 2s_i > 1/2, and then s_{i+1} = 1 − 2s_i. Otherwise s_{i+1} = 2s_i. This depends on the angles only.
* As s_i cannot double for ever, some image of p separates 0 from c.

**Lemma 1 (characteristic pairs; `exists_charPair`).** Let Θ be the set of all images of the two angles of p. Let p₀ = (a, b) be the shortest among **all** pairs of angles of Θ that land together and separate 0 from c, with c in the sector (a, b). Then all s_i of the orbit of p₀ are ≥ b − a, and no image of a, b is in (a, b) (`OffSector`).

*Proof.* s₀ = b − a. By induction s_{i+1} = 2s_i ≥ s₀, or f^{i+1}(p₀) separates 0 from c, and then s_{i+1} ≥ s₀ by the choice of p₀. Let an end t of f^j(p₀) be in (a, b).
If it lands at the same point as a and b, c is in the sector (a, t) or (t, b) (`side_split`), and this pair is shorter. Otherwise both ends of f^j(p₀) are in (a, b), as pairs at different points do not cross, so s_j < b − a, a contradiction. ∎

*Corrected (update 192).* The first version took the shortest among the images of p only. This is false: for the rays k/31 at a fixed point with the rotation number 1/5 and p = (1/31, 4/31), the shortest image that separates 0 from c is p itself, and 2/31 is in (1/31, 4/31), while the other end 8/31 is not.
Two pairs at the *same* point can cross. So "characteristic" below means the conclusion of Lemma 1 (c inside, `OffSector`), not "shortest image"; where a pair is not taken from Lemma 1 (4c), `OffSector` needs its own proof.

**Lemma 2 (one itinerary; `sameHalf_of_side`).** Let p₀ be as in Lemma 1 and φ ∈ (a, b). Then for every i the angles 2^i a, 2^i b are in one open half of the circle cut by φ/2, φ/2 + 1/2.

*Proof.* No 2^i a is φ/2 or φ/2 + 1/2, since 2^{i+1}a is not in (a, b); the same for b. If they are in different halves, the shorter arc of f^i(p₀) contains φ/2 or φ/2 + 1/2, and its double, an arc between the ends of f^{i+1}(p₀), contains φ. By `OffSector` it contains (a, b), so its sector contains c. But it is the image of the sector without 0. ∎

## 2. Parabolic points and parameter rays: done in Lean (`Mlc/Foundations/FDynRayParam.lean`)

**Lemma 3 (`exists_paraRay_lands_of_parabolic`).** Let the ray θ, 2^dθ ≡ θ, land for f_{c₁}, c₁ ∈ M, at a point z with (f^d)′(z) = 1. Then the parameter ray 2^jθ lands at c₁ for some j < d.

*Proof.* Otherwise a disc D about c₁ does not meet the closures of these d parameter rays. Then the point R(c, t) of the ray θ of f_c at the potential t is defined and holomorphic in c ∈ D for every t ∈ (0, 1] (a chain of square roots: the ray 2^{j}θ does not run into c).
The family is bounded, so by Montel a sequence R(·, t_k), t_k → 0, converges on D to a holomorphic w. At c ∈ D ∩ M w(c) is the landing point of the ray, so f_c^d(w(c)) = w(c) there and, as c₁ is a limit point of M, on D; w(c₁) = z. Let λ(c) be the multiplier of w(c). Then |λ| ≥ 1 on D: on M as w is a landing point (`dynRay_lands_periodic`),
and off M as there is no attracting cycle (`mem_mandelbrot_of_attracting`). But λ(c₁) = 1, so λ ≡ 1 by the minimum principle, against `finite_parabolic`. ∎

This needs no transversality and no count of the hyperbolic components.

**Corollary (`not_mem_wake_of_parabolic`).** If the parameter rays a < b land together at y, `OffSector a b` holds, and c ∈ M is in `wake a b y`, then the periodic images of a and b land at *repelling* points of f_c. Otherwise a parameter ray 2^j a or 2^j b lands at c, against `not_mem_wake_of_not_sector`.

## 3. Transfer to the parameter plane: done in Lean (`Mlc/Research/PairTransfer.lean`)

*What changed in Lean (update 193).* No gap was found; the proof is shorter than the one below.

* The hypothesis is on angles only (`PairAngles`): `OffSector` and the property of Lemma 2. So Lemmas 4 and 4′ are one theorem, and section 5 is not used for the openness of S.
* The exceptional set: if the ray θ of f_c, c ∈ M, does not fall on a repelling cycle, or its landing point falls on c, a parameter ray 2^jθ lands at c (`exists_paraRay_of_not_goodRay`). So E is finite and does not meet W, by `not_mem_wake_of_not_sector`.
* The preperiodic part needs no pull-back: at the last step where the images land at different points w, −w, the rays 2^ja and 2^jb + 1/2 land together, also for c′ near c, so 2^ja and 2^jb are in different halves (`not_sameHalf_of_opposite`).
* c₀ ∈ W: the good parameters off cl W are an open bounded set with a finite frontier, so there are none (`PairAngles.mem_wake_of_sideIn`).
* "Pairs do not cross" is not used in this section.

**Lemma 4 (new).** Let c₀ ∈ M, and let p₀ = (a, b) be a characteristic pair of f_{c₀} that falls on a repelling cycle. Then the parameter rays a, b land together at a point y, c₀ ∈ W := `wake a b y`, and **for every c ∈ M ∩ W the rays a, b of f_c land together, on a repelling cycle in the end, with c inside**
(`TailLands`, `SideIn`, `SideData`).

*Proof.* Let the parameter rays land at y, y′. Let E be the finite set of the c ≠ c₀ where an image of a or b lands at a parabolic point, or where an image of a or b lands at c. Let X = ℂ ∖ (the two rays, y, y′, E), and
S = {c ∈ X ∩ M : the rays a, b of f_c land together and c is inside} ∪ {the sector (a, b) of ℂ ∖ M}.

* S is open: `sideOn_eventually_of_mem`.
* X ∖ S is open. Let c ∈ (X ∩ M) ∖ S. If a, b land together at c, then c is outside, which is an open condition. If they land at different points, the rays and their landing points continue to all c′ near c, with different landing points (`eventually_continued_points`).
  If c′ ∉ M is in the sector (a, b), the two rays have one itinerary by Lemma 2 and land together (`landing_eq_of_itineraries`, after a pull-back for the preperiodic part), a contradiction.
* c₀ ∈ S, and the opposite sector is not in S. If y ≠ y′, X is connected (`isPreconnected_diff_two_paraRays`), a contradiction. So y = y′. Now S is clopen in X, it contains the sector (a, b) and no point of the opposite sector, so S = W ∖ E, and c₀ ∈ W.
* E ∩ W = ∅ by the corollary, and as a parameter ray 2^j a does not land in W (`lands_of_dynRay`). ∎

So the data are not needed "only near c₀": they hold over the whole wake, for every characteristic pair of c₀, and **no induction over the wakes is necessary**. For the pull-backs a_k, b_k Lemma 4 is applied to each k separately; this replaces `PairPull.exists_wakeNest`.

**Lemma 4′.** Let θ < θ′ be periodic, with `OffSector` and the property of Lemma 2. Then the parameter rays θ, θ′ land together, at c₁ say, and the dynamical rays land together for all c ∈ M ∩ `wake θ θ′ c₁`. The proof is the same, without c₀: X ∖ S is open, S is open by section 5 below.
This replaces `PullBase.limitRays_land_together` and does not use (L).

## 4. Pairs near z₁ (steps 1 and 2)

### Lemma T from (S) and (R) (update 195)

`nonempty_parameterRealization_of_separated` (`Mlc/Research/SeparatedCycle.lean`): Lemma T at c₀ from two hypotheses on f_{c₀}:

* **(S)** allowed pairs separate any two points of the parabolic cycle (this is d = n of 4e);
* **(R)** a ray fixed by n doublings lands at a point of the cycle.

**A gap in 4f was found: (R) was used there without a proof.** It is the landing theorem of Douady at a parabolic point. In the repository it exists only for repelling points (`exists_ray_lands_of_repelling`), and its proof (counting tracts)
does not carry over: the points g^k(w) come near a parabolic point only like a power of 1/k.

The proof is shorter than 4a–4d below, and it does not use the gaps G_i(j), Fatou components or (L). It uses the points of the cycle instead of the x_i:

1. *One point ζ of the cycle is not separated from c₀* (`exists_connected_value`, `exists_value_point`). Some inverse branch of f^m on a petal takes the value c₀; its image and an image of the petal are a connected set in the basin with ζ in its closure.
2. *A pair with one class on its side* (`exists_single`): take the smallest number of classes on a side; a pair that separates two of them would give a smaller side (`RepPair.split`).
3. *A pair with the class of ζ alone* (`exists_single_value`): if the class on the side is another one, c₀ is not on the side, so the side has two lifts, and one has the class before it alone. **No counting ν(1) ≤ … ≤ ν(d) is necessary.**
   The characteristic pair (a, b) of Lemma 1 is inside this side (`exists_outer_charPair`).
4. *The return* (`exists_return`, `Mlc/Research/CyclePullback.lean`): the component of f^{-i}(side) at the points of the cycle is cut out by two pairs (y, x′), (y′, x + 1), and 2^i maps (x, y), (x′, y′) onto (a, b). For i < d it does not meet (a, b) (`OffSector`), for i = d it is inside:
   a ≤ x < y < x′ < y′ ≤ b. This is (C). It holds for any d ≥ 2 with d | n.
5. *θ < θ′ needs no proof of 4d*: the ends x, y′ have one itinerary, so m′ − m is odd, and m′ − m > −1 (`Return.odd`). `PairAngles θ θ′` follows from the itinerary of x, y′ and (C).
6. *a < θ, θ′ < b* (`Return.ray_eq`): the ray of (R) at ζ is θ or θ′, say θ, and x < θ as the ray x lands at a repelling preperiodic point. If θ′ = b, the rays b and x land together; b is fixed by 2^d, so x is too (`RayPortrait.fixed_of_fixed`), but 2^d x ≡ a.
7. *c₀ = c₁* (step 5 of section 5) without the outer fibre: c₀ is in the wake of (a, b), and a parameter ray 2^jt, j < n, lands at c₀ (Lemma 3), t the ray of (R). By (C) 2^jt ∉ (a, b) for j ≥ 1, so j = 0.

### (R) and (S): done in Lean (update 196)

*Changed against the sketch.* The sketch counted points for c ∉ M by their itineraries. This is used only in step 5, and there for rays, so "the half of a point" is not needed. (R) uses parameters **in** M instead.

1. *One cycle that is not repelling* (`repelling_of_inBasin`, `Mlc/Research/PostCritical.lean`). Let the orbit of 0 converge to a cycle, and let p be another periodic point, f^Q(p) = p. The closure of the orbit of 0 is countable, so some segment from p to a point w ∉ K does not meet it.
   The branches g_k of f^{-Qk} with g_k(p) = p exist on a convex neighbourhood and are bounded. If p is not repelling, |g_k′(p)| ≥ 1, so a limit g is open; its values are in K. But g_k(w) → g(w) and g_k(w) ∉ K, a contradiction.
2. *Parameters near c₀* (`Mlc/Research/ParabolicNear.lean`). The c with a fixed point of f_c^n of the multiplier w are the zeros of a polynomial that is continuous in w. So near c₀ there are c with a multiplier e^{2πi/q}, q large, and next to them c ∈ M with an attracting cycle of the period nq. By 1 all fixed points of f_c^n are repelling there (`exists_all_repelling`).
   Also c₀ is a limit of c ∉ M (`mem_closure_compl_of_parabolic`): otherwise the landing point of a ray near z₀ is holomorphic on a disc, with a multiplier of modulus ≥ 1 that is 1 at c₀.
3. ***(R)*** (`CycleClasses.exists_ray_lands`, `Mlc/Research/CycleRay.lean`). Take c ∈ M of step 2 and the two fixed points near ζ. If (R) is false, θ and θ′ do not land at them, and all rays at them are in (x, y) ∪ (x′, y′). Let u be the largest ray of a point in (x, y). Then u > θ and 2ⁿu ∈ (x′, y′).
   For u < u′ (the other point) 2ⁿu′ > 2ⁿu, but all rays of the other point are between u and 2ⁿu.
4. *The classes* (`exists_classes`): the points f^i(ζ), f^j(ζ) are separated if and only if i ≢ j modulo some d ≤ n. Let d < n. By 1 all fixed points of f^d are repelling.
5. *The count* (`exists_fixed_of_code`, `Mlc/Research/FixedCodes.lean`). f^d has 2^d fixed points, each with a periodic ray. For c′ = R_φ(r) ∉ M near c₀ the rays continue; rays at different points have different codes with respect to φ/2, φ/2 + 1/2. So each word of the length d is the code of one of the points.
6. *No rotation* (`false_of_rotation`). Let f^d(p) = p, and let 2^d fix no ray at p. There is a ray f₀ at p such that ζ is in the sector from e to f₀ for every other ray e. For 2^d e = f₀ the point f^d(ζ) is in the sector from f₀ to 2^d f₀, so ζ is too, against e = 2^d f₀. This replaces the end of 4e; the cyclic order is not used.
   It needs that f^d maps the sectors with ζ to the sectors of the images (`ArcCode.sect`, `Mlc/Research/ReturnCode.lean`): off the critical point by injectivity on a short side, and at the critical point because no pair separates f^d(ζ) from c.
7. *Fixed ends* (`false_of_equal`). If 2^d fixes a and b, take in 5 the word of the arcs with the last digit of the inner cut. The rays at the point p with this word are in the two arcs, and only a and b are fixed there, so 6 applies.
8. *The other pairs* (`GoodPair.exists_fixed_pair`). Otherwise take the return again and again. The ends converge to fixed angles θ, θ′, and the integers m, m′ are constant in the end, so the data of `OddPull` hold and c₀ is in all the wakes. So c₀ is the common root of θ, θ′ or in their wake (`OddPull.eq_root_or_mem_wake`).
   A root has a parabolic point of the period d, which is not possible. In the wake (θ, θ′) is again a pair as in 7, strictly inside. There are finitely many fixed angles, so this ends.
9. *d = 1* (`false_of_one`): of the two fixed points of f one is not on the ray 0; apply 6.

### The first version (sections 4a–4f on paper)

Let x_i = f^{i−1}(c₀), i mod n; x_i is in the Fatou component U_i that has a point z_i of the parabolic cycle on its boundary. *Allowed* pairs are the pairs that fall on a repelling cycle; their images and preimages are allowed. Write i ≡ j if no allowed pair separates x_i from x_j.
This is an equivalence relation. It is kept by f (pull back the pair that separates the images), so it is i ≡ j mod d for some d | n. For i ≢ j the arcs of allowed pairs that contain x_j and not x_i are nested; let G_i(j) be their union, an open arc. Let A_i be the complement of all these arcs.

**4a. The outer gap.** Let d ≥ 2. For i ≢ 0 the doubling maps the different arcs G_i(·) injectively to arcs G_{i+1}(·): an arc without 0 to its double, the arc with 0 to G_{i+1}(1). So the number ν(i) of these arcs satisfies ν(1) ≤ … ≤ ν(d). A finite family of disjoint unlinked sets
has a member with ν = 1. So **ν(1) = 1**: the only arc is G₁ = G₁(0) ∋ 0. It comes back to itself under 2^d, along arcs G_{i}(j) with j ≢ i. Let θ, θ′ be its ends, G₁ = (θ′, θ + 1). They are fixed by 2^d.

**4b. Pairs p₀ near (θ, θ′).** By the definition of G₁ there are allowed pairs (a, b), a ≤ θ, θ′ ≤ b, as close to (θ, θ′) as we like, with x₁ inside and all x_j, j ≢ 1, outside. If b = θ′, then a is fixed by 2^d as well and a = θ when a is close. So either (θ, θ′) is an allowed pair itself, or a < θ, θ′ < b.

**4c. The pull-back.** Let a₀, b₀ be such a pair with a₀ < θ, θ′ < b₀, close enough. Put a_k = θ − (θ − a₀)/2^{dk}, b_k = θ′ + (b₀ − θ′)/2^{dk}. Then a_k, b_k land together: pull the pair back along G₁ ← G_d(·) ← … ← G₁.
At each step the pair that is pulled back has c₀ on a known side, and the lift of the other side joins the two ends that we want (`exists_land_together_of_double`). Moreover

> **(C)** for 1 ≤ j < d the intervals 2^j(a_1, θ) and 2^j(θ′, b_1) do not meet (a₀, b₀) modulo 1,

because they are short and start at the ends 2^jθ, 2^jθ′ of a gap of A_{1+j}, which is in G₁. The pairs a_k, b_k are characteristic: their images are near A_{1+j}, or are earlier pairs.

**4d. θ ≠ θ′, and the rays land together.** If θ = θ′, the arcs (a_k, b_k) shrink to a point. Then f^{d−1} carries them to short arcs with x_d ≡ 0 in their sector, but an arc whose sector contains 0 is longer than 1/2. By (L) (`PairNest.limits_land_together`) θ and θ′ land together at c₀.
The hypothesis on the critical values holds, as x_j is outside (a₀, b₀) for j ≢ 1, and x_j ≡ x₁ is inside all the pairs otherwise.

**4e. d = n.** Suppose d < n; d = 1 is allowed. Then the common landing point w of θ, θ′ has a period that divides d < n, so it is repelling (`parabolic_same_cycle`), and (θ, θ′) is an allowed pair. (For d = 1 there is no pair; put w = β, the landing point of the ray 0, and forget all conditions with θ, θ′.)
Let the *strip* be f⁻¹(sector (θ, θ′)): it contains 0, and is bounded by the pairs at w₀ = f^{d−1}(w) and −w₀. Let strip₁ be its pull-back by f^{d−1} along the cycle of w, on the side of A₁; its angles are (θ, α) ∪ (α′, θ′), and 2^d maps each part onto (θ, θ′).

*There is a second fixed point y of f^d in strip₁, y ≠ w.*
 - Let c ∉ M be in the parameter sector (θ, θ′), and V = {G < G(c)}. The set f⁻¹(V) has two components, each mapped onto V isomorphically. Let χ : V → V be the inverse branch of f^{d−1} with χ(w₀) = w, and g the branch of f⁻¹ with g(w) = −w₀. The contraction χ∘g of V has a fixed point y.
   The set strip ∩ V is connected (it contains 0), and χ maps it into the sector (θ, θ′), since it does not meet the pairs of the orbit of w and has the right side at w. So χ∘g maps V ∩ sector into itself, and y is in the sector, with y ≠ w as χ(−w₀) ≠ w.
 - The set of the c in the wake of (θ, θ′) for which f_c^d has a fixed point y ≠ w with f^i(y) on the correct side of all the pairs of the orbit of w is open, and closed in the wake: a limit of such points y can only leave through w, and then w is a multiple fixed point, against the corollary in section 2.
   The wake is connected and c₀ is in it (Lemma 4), so y exists for c₀. For d = 1, y = α.

*The contradiction.*
 - y is repelling, so a periodic ray lands at it (`exists_ray_lands_of_repelling`). Its angle is in (θ, α) ∪ (α′, θ′), and 2^d fixes no angle there, since it maps each part affinely onto (θ, θ′), with the fixed points θ and θ′. So 2^d permutes the q ≥ 2 rays at y without a fixed ray, and all pairs of them are allowed.
 - Let y₀ = f^{d−1}(y) ∈ strip, and let C be the sector at y₀ with 0 ∈ C. All x_{jd} ≡ 0 are in C, as the pairs at y₀ are allowed. Let C′ be the sector at y with the ends 2·∂C; it contains c₀ (section 1).
 - C′ does not contain G₁. Otherwise C contains both preimages of G₁, all rays at y₀ are in one of the two intervals of the strip, and those at y in one of (θ, α), (α′, θ′). There 2^d is increasing, and an increasing permutation of a finite set is the identity, a contradiction.
 - x₁ ∈ strip₁. Otherwise the second boundary pair of some pull-back of the strip separates x_i from it, and this is an allowed pair with an arc larger than the gap.
 - f^{d−1} maps strip₁ onto the strip and the sectors at y to those at y₀, in their cyclic order. So x_d = f^{d−1}(x₁) is in the image sector T of C′. As x_d ∈ C, T = C. So 2^d fixes the ends of C, a contradiction. ∎

**4f. θ, θ′ land at z₁.** Now d = n ≥ 2. A ray φ of period n lands at z₁, and φ ∈ A₁. As in 4e, the only fixed angles of 2ⁿ in A₁ are θ and θ′, so φ is one of them, and by 4b, 4d both land at z₁. In particular **two rays of period n land at z₁**: this was step 1.
(θ, θ′) is not allowed, so by 4b there are pairs with a₀ < θ, θ′ < b₀.

## 5. The theorem

*In Lean (update 193):* P3 for any winding is `sideIn_of_lands_together_odd`: c is inside if and only if m′ − m is odd (Lean has "if"), and it is odd for a characteristic pair (`PairAngles.odd`).
The pull-backs (a_k, b_k) are characteristic pairs by a proof on angles only (`OddPull.pairAngles`), from (C) and the two pairs (a₀, b₀), (θ, θ′); no ray of f_{c₀} is used. `OddPull.exists_roots` is step 1.

*In Lean (update 194):* steps 1–6 from the data in `OddPull` (`Mlc/Research/OddNest.lean`, `OddPull.nonempty_parameterRealization_of_angles`); the hypotheses are on angles only: `OddPull`, the exact period of θ, and θ′ not in the orbit of θ.
The example 13/31, 18/31 with the pair 5/12, 7/12 is `nonempty_parameterRealization_thirteen` (`Mlc/Research/OddExample.lean`). Changes against the text below:

* **A gap in steps 1 and 6: the root x_0 of W_0 may be parabolic.** `WakeNest` needs x_{k+1} ≠ x_k, and P6 needs that the x_k are Misiurewicz parameters; the pull-back gives the data on W_k, not at x_k.
  *Repair:* the parameter rays a_k, θ, θ′ do not land at one point (`false_of_common_root`: a_k would fall on the parabolic cycle, whose rays are in the orbits of θ, θ′, against `OffSector`). So c₁ ∈ W_k for all k. If x_k = x_0 for all k, step 4 with the exceptional set {x_0} gives x_0 = c₁, a contradiction.
  So some x_K ≠ x_0, and then x_k ∈ W_0 for all k ≥ K: there a_0 falls on a repelling cycle. The nest starts at K (`exists_shift`).
* Step 3 holds for every c ∈ M ∩ W₁ off W, c₁ included: near c₁ ∈ S₂ there would be points of the parameter ray θ, against (C) (`iterate_not_side`). The frontier of S₂ is finite, as f_c^{j+r+q}(c) = f_c^{j+r}(c) there. The openness of S₂ is a new lemma on the point f_c^j(c) (`Mlc/Research/IterateSide.lean`).
* The pairs of (L) start at k = 1, as a_1 is not periodic (`not_per_one`), while a_0 may be.
* Step 5 (c₀ = c₁) is about a given f_{c₀}. In Lean by a shorter proof (update 195, step 7 at the start of section 4).

1. By 4b–4d, 4f and Lemma 4 there are the wakes W_k of (a_k, b_k), with W_{k+1} ⊂ W_k ∋ c₀ and all data of `WakeNest`. By Lemma 4′ θ, θ′ land at one parameter c₁, with the wake W.
2. **P3 for any winding.** If θ, θ′ land together for f_c at a repelling point, c is inside: this means 2s_{n−1} > 1/2 (section 1), which depends on the angles only and is true for c₀.
3. **(L) off cl W.** Let c ∈ M ∩ ⋂W_k, c ∉ cl W. Then f_c^j(c) is not inside the pair 0, for 1 ≤ j < n. Let S₂ be the set of the c ∈ (M ∩ W₁) ∖ cl W with f_c^j(c) inside the pair 0. It is open in ℂ: a point c′ ∉ M near c has an angle φ in (a₁, θ] ∪ [θ′, b₁), and 2^jφ would be in (a₀, b₀), against (C).
   Its frontier is finite: the root of W₁, c₁, and the c with f_c^j(c) at the landing point of the pair 0. So S₂ = ∅ (`eq_empty_of_finite_frontier`). By (L) θ and θ′ land together.
4. As in P4 (`WakeNest.outer_fibre`, with 2 and 3), ⋂(M ∩ cl W_k) ∖ W = {c₁}.
5. **c₀ = c₁.** c₀ ∈ W_k for all k. By 4f and Lemma 3 a parameter ray 2^jθ lands at c₀, so c₀ ∉ W by `OffSector` (`not_mem_wake_of_not_sector`). By 4, c₀ = c₁.
6. So `PrimRoot` holds, and `PrimRoot.inner_nhd` and P6 give the neighbourhoods. The dynamical rays land together over W by Lemma 4′. ∎

## What is weak

* 4e of the first version is replaced by steps 4–9 of "(R) and (S)". The set of c with "y on the correct side of all the pairs of the orbit of w" in 4e is not sufficient as it stands: these pairs do not always separate the critical point from the other points of the cycle.
* 4a–4d of the first version are replaced by the proof that is in Lean (update 195).
* The proof in Lean was not compared with the literature in detail; no source was used.
* The exact check covers the statements on angles in sections 1 and 5.2 (all 487 pairs of the periods 2–9), not the topology.

## Order in Lean

| step | content | size (guess) | risk |
|---|---|---|---|
| E1 | Lemmas 1, 2 (angles) | 420 lines | **done** (update 192) |
| E2 | Lemma 3 | 480 lines | **done** (update 192) |
| E3 | Lemmas 4, 4′; P3 for any winding; remove m′ = m + 1 | 680 lines | **done** (update 193) |
| E4 | section 5 with p₀, (C) as hypotheses: **the theorem from angles alone** | 560 lines | **done** (update 194) |
| E5 | 4a–4d, 4f, step 5 of section 5 | 1100 lines | **done** under (S), (R) (update 195) |
| E6 | (R), then (S) | 2050 lines | **done** (update 196) |

After E4 a primitive root needs only a pair for the one map f_{c₀}. This is a registered result by itself. *Stop rule:* if E2 or the open set X ∖ S of Lemma 4 is not in Lean after one session each, write down where it stops. (E6 did not fail.)
