# The theorem of Yoccoz in the parameter plane: the proof on paper

Part of [`yoccoz_theorem.md`](yoccoz_theorem.md), step Y0. Written 2026-12-24. **Status: complete on paper; read again on 2026-12-25 by an AI agent, without a human reader ([`yoccoz_reading.md`](yoccoz_reading.md)).** In Lean: section 1 and Lemma 7 (update 197), sections 2 and 3 (update 198), and all the rest except section 8 (update 199: `nonempty_parameterRealization_of_yoccoz`, `Mlc/Research/YoccozTheorem.lean`). The names in code style exist in the repository; everything else does not.
The theorem is classical, and a transfer by length and area, without holomorphic motions, is in Hubbard's text of 1993 (section 13); the comparison is in [`yoccoz_reading.md`](yoccoz_reading.md), section 4.

**Theorem (A).** Let c ∈ M satisfy the conditions 1–4 of the plan (≥ 2 rays at the repelling fixed point α; the orbit of 0 does not meet α; no z_j, j ≥ 1, is in all P_n(0); the orbit is not trapped). Then Lemma T holds at c.

## 0. What changed against the sketch in the plan

* **The bound "F_n takes each value at most D_n times" is not needed for every value.** The sketch could not prove it: a fixed z need not stay in the moving piece for all c′. It is needed only for values z₁ **outside** K, where it is a count of angles. Lemma 1 carries the estimate from there to the whole piece.
* So there is no argument principle, no section that moves, no holomorphic motion, and no partition of unity over the parameters.
* The pieces 𝒫_n are defined by the condition on f_{c′}ⁿ(c′), not by wakes.
* The root of the wake needs no separate argument (section 6), and the connectedness of M ∩ 𝒫_n is replaced by a softer one (section 7).

**Notation.** f = f_{c′}, G_{c′} the Green function, Φ_{c′} the Böttcher coordinate, ψ_{c′} its inverse, G_M(c′) = G_{c′}(c′), Φ_M(c′) = Φ_{c′}(c′). Θ is the cycle of angles at α, ρ the potential of depth 0, z_j = f_c^j(0), so z_1 = c.
P_n^{c′}(z) is the piece of depth n of f_{c′}; without the upper index it is for c.

## 1. The local estimate: done in Lean (`Mlc/Foundations/FDynEnergyBox.lean`, `energy_box`)

**Lemma 1.** Let 0 ≤ ε′ < ε, 0 ≤ R′ < R, δ > 0. There is C such that for all open V, all F holomorphic on V with

(P) x ∈ V for every x with |x − c₀| ≤ ε in the closure of {x ∈ V : |F(x) − z₁| ≤ R},

∫ |F′|² over {x ∈ V : |x − c₀| < ε′, |F − z₁| < R′} ≤ C (1 + ∫ |F′|² over {x ∈ V : |x − c₀| < ε, |F − z₁| < δ}).

*Proof.* Let h(z) = (R² − |z − z₁|²)₊^{m+3}. Its Laplacian is ≥ 0 where (m+3)|z − z₁|² ≥ R²; choose m with (m+3)δ² ≥ 2R². Let χ(x) = (ε² − |x − c₀|²)₊³. By (P) the function h∘F, extended by 0, is C² near the support of χ.
So ∫ χ (Δh)(F)|F′|² = ∫ χ Δ(h∘F) = ∫ (h∘F) Δχ ≤ const. The negative part of Δh is supported in |z − z₁| < δ. ∎

The constant does not depend on V and F. This is all that is used.

## 2. The parameter pieces

Let 𝒲 be the wake of the pair of angles of Θ next to c: over 𝒲 the rays of Θ land together at a repelling fixed point α_{c′} that moves holomorphically (`exists_wake_of_landing_pair`, `PairAngles.data_of_mem_wake`; c ∈ 𝒲). Let Γ_{c′} be the union of these rays with α_{c′}. It moves continuously, so

𝒯_N = {(c′, z) : c′ ∈ 𝒲, G_{c′}(f^N z) < ρ, f^N(z) ∉ Γ_{c′}}

is open in ℂ². Its fibre over c′ is the domain of depth N of f_{c′}; its components are the pieces.

**Definition.** Q_n = {c′ ∈ 𝒲 : (c′, c′) ∈ 𝒯_n}, and 𝒫_n is the component of Q_n that contains c (c ∈ Q_n by condition 2).

* Q_{n+1} ⊆ Q_n, as f(Γ) ⊆ Γ. So 𝒫_{n+1} ⊆ 𝒫_n; they are open and connected.
* On 𝒫_n: G_M < ρ 2^{−n}. So E = ⋂ cl 𝒫_n is a compact connected subset of M ∩ cl 𝒲, and c ∈ E.
* The points of M ∩ 𝒲 on the frontier of 𝒫_n satisfy f_{c′}ⁿ(c′) = α_{c′}, so f^{n+1}(c′) = fⁿ(c′): they are finitely many.

For n ≥ N let F_n(c′) = f_{c′}^{n−N}(c′), a polynomial in c′. For c′ ∈ Q_n we have (c′, F_n(c′)) ∈ 𝒯_N.

**Lemma 2 (condition (P)).** If the closed box |x − c₀| ≤ ε, |z − z₁| ≤ R is in 𝒯_N, then V = 𝒫_n and F = F_n satisfy (P).
*Proof.* Let x_j → x, x_j ∈ 𝒫_n, |F_n(x_j) − z₁| ≤ R. Then (x, F_n(x)) is in the box, so in 𝒯_N, so x ∈ Q_n. A component of an open set is closed in it, so x ∈ 𝒫_n. ∎

## 3. The count outside K

Let D_n = D_{n,N} = 2^v, where v is the number of i with 0 ≤ i < n − N and z_{i+1} ∈ P_{n−i}(0).

**Lemma 3.** For w ∈ ℂ, |w| > 1, there are at most D_n points c′ ∈ 𝒫_n ∖ M with Φ_M(c′)^{2^{n−N}} = w.

*Proof.* (a) *If c′ ∈ 𝒫_n ∖ M and ζ = Φ_M(c′), then ψ_c(ζ) ∈ P_n(c).* Let s = log|ζ| and X = {x ∈ 𝒫_n : G_M(x) < 2s}. X is connected: Q_n ∖ M is invariant under moving along parameter rays towards M, so pushing the potentials ≥ s into [s, 2s) maps 𝒫_n continuously onto X.
For x ∈ X the point ψ_x(ζ) is defined, as G_x(0) = G_M(x)/2 < s, and it is in the domain of depth n of f_x (its angle is not in 2^{−n}Θ). Let S = {x ∈ X : ψ_x(ζ) ∈ P_n^x(x)}.

* S is open: a path from ψ_x(ζ) to x in the open set 𝒯_n stays there for nearby parameters (`Star.eventually_mem_piece`).
* X ∖ S is open: points in different pieces stay in different pieces (`Star.eventually_not_mem_piece`), by induction on n. For n = 0 every piece contains a ray above the critical level, and two rays are in one sector or are separated by Γ for every parameter. Let y′, z′ be in one piece of depth n + 1 for parameters x′ → x. By induction f(y), f(z) are in one piece for x, so y is in the piece of z or of −z.
  In the second case −z′ is in the piece of z′ for some x′, so this piece contains 0 (else √(· − x′) has a branch on the image piece), so x′ is in the piece of f(z′); by induction x is in the piece of f(z), so the pieces of z and −z contain 0 and are equal. ∎ The first version used finitely many stars of preimages of α; they are not needed.
* c′ ∈ S, as ψ_{c′}(ζ) = c′. So c ∈ S.

(b) By (a) and the injectivity of Φ_M and ψ_c the number is at most the number of y ∈ P_n(c) with f_c^{n−N}(y) = ψ_c(w). (c) f_c is injective on a piece that does not contain 0 and at most 2-to-1 on the others; the pieces along the orbit are P_{n−i}(z_{i+1}). ∎

## 4. The estimate over a compact set

**Proposition 4.** Let c₀ ∈ E ∩ 𝒲 and (c₀, z₀) ∈ 𝒯_N. There are a neighbourhood B × Q of (c₀, z₀) and a constant C with ∫ |F_n′|² over {x ∈ 𝒫_n ∩ B : F_n(x) ∈ Q} ≤ C(1 + D_n) for all n ≥ N.

*Proof.* Let P be the piece of depth N of f_{c₀} with z₀ ∈ P. The set of the z ∈ P for which the claim holds is open.

* *It is not empty.* P has a point z₁ ∉ K_{c₀}. As c₀ ∈ M, Φ_x(z) is holomorphic in (x, z) near (c₀, z₁), with |∂_zΦ| ≥ κ > 0 and |∂_xΦ| ≤ C₁. If F_n(x) is near z₁, then x ∉ M, and H(x) := Φ_x(F_n(x)) = Φ_M(x)^{2^{n−N}}.
  So |F_n′| ≤ (|H′| + C₁)/κ, and by Lemma 3 ∫|H′|² ≤ D_n · (the area of a bounded set).
* *It is closed in P.* Let z be a limit point in P. A closed box around (c₀, z) is in 𝒯_N, with a radius R in z. The claim holds at some z₁ with |z₁ − z| < R/4. Apply Lemma 1 to a disc about z₁ of the radius R/2 and to a small ε; (P) is Lemma 2. ∎

By compactness: *for every compact A ⊂ 𝒯_N over E ∩ 𝒲 there are a neighbourhood of A and C with the same estimate for {x ∈ 𝒫_n : (x, F_n(x)) in the neighbourhood}.*

## 5. The functions V_n

A depth-1 piece of f_{c′} is *inner* if its closure does not meet Γ_{c′}. As f^{−1}(Γ) = Γ ∪ −Γ and Γ ∩ −Γ = ∅, the inner pieces are the parts of the domain in the sectors at −α that do not contain α. So the set of (c′, z) ∈ 𝒯_1 with z in an inner piece is open and closed in 𝒯_1.
Let 𝒩 be the set of the n with z_{n+1} in an inner piece. It is infinite, because the orbit is not trapped (`not_criticalTrapped_iff`).

**Lemma 5.** Let N be fixed and Y ⊂ 𝒲 closed in ℂ. Let A be the set of the limits of (x_j, F_{n_j}(x_j)) with n_j → ∞, n_j ∈ 𝒩, x_j ∈ 𝒫_{n_j+1}, x_j → x ∈ Y. Then A is compact and A ⊂ 𝒯_N.

*Proof.* A is over E ∩ Y, and it is bounded. Let u_j = f^{n_j}(x_j), with the limit u = f_x^N(z). Its potential is < ρ/2 for every j, so it is ≤ ρ/2 in the limit. The map x′ ↦ (x′, f^{n_j}(x′)) sends the connected set 𝒫_{n_j+1} into 𝒯_1, and c to an inner piece. So u_j is in an inner piece of f_{x_j}.
Suppose u ∈ Γ_x. Near u, and for the parameters near x, −Γ is at a positive distance, so every point near u and off Γ can be joined to Γ inside a depth-1 piece: it is not in an inner piece. This is a contradiction. ∎

Let φ be a C^∞ function on ℂ² with compact support in 𝒯_N and φ = 1 near A. For n ∈ 𝒩 put V_n(x) = φ(x, F_n(x)) on 𝒫_n and V_n = 0 elsewhere. Over a neighbourhood of Y, for all large n ∈ 𝒩:

* V_n is C¹ (it is 0 near the points of 𝒲 on the frontier of 𝒫_n, by the argument of Lemma 2), and V_n = 1 on 𝒫_{n+1};
* |∇V_n| ≤ C(1 + |F_n′|), and ∇V_n = 0 where (x, F_n(x)) is not in the support of φ. So by section 4 **∫|∇V_n|² ≤ C(1 + D_n) ≤ 2C D_n**, with C independent of n;
* the sets {∇V_n ≠ 0} are in 𝒫_n ∖ 𝒫_{n+1}, so they are disjoint.

## 6. E is one point

**Lemma 6.** For a suitable N and an infinite set 𝒩′ ⊆ 𝒩, Σ 1/D_{n,N} over n ∈ 𝒩′ is infinite.

*Proof.* *Not recurrent:* some N and X have z_j ∉ P_N(0) for j ≥ X. If z_{i+1} ∈ P_{n−i}(0) and n − i > N, then i + 1 < X. So D_n ≤ 2^X for all n ∈ 𝒩.
*Recurrent:* use the tableau. Let e be a depth with h(1) < e whose critical ring is genuine, G the set of the descendants of e under `Tableau.Strict`, and m(q) = 2^{−g} for a descendant q of the generation g (unique by `PuzzleTree.Gen.unique`), 0 elsewhere.
`Tableau.tableau_tsum_modulus_top_good` holds for any m : ℕ → [0, ∞] with m p ≤ 2 m(p + N) for strict children; here there is equality. So Σ m(q) = ∞. Put N = e. For q of the generation g ≥ 1 let n = q − 1. Then z_j ∈ P_{q−j}(0), 0 < j < q − e, only at the g − 1 intermediate returns, by the definition of `Strict`. So D_{n,N} = 2^{g−1}.
The rings of the descendants are genuine (`PuzzleBase.NestedAt.of_iterate`), and the ring q is genuine exactly when z_q = z_{n+1} is in an inner piece (`PuzzleBase.nestedAt_iff_interior`). ∎

**Lemma 7: done in Lean (`Mlc/Foundations/FDynEnergyPoint.lean`, `subsingleton_of_small_energy`).** Let E′ be connected. If for every ε > 0 there is a C¹ function that is 1 on E′, 0 off a fixed disc, and has ∫|∇u|² ≤ ε, then E′ is at most one point.

**Proposition 8.** E = {c}.

*Proof.* Let r be the common landing point of the two parameter rays that bound 𝒲. E ⊂ M ∩ cl 𝒲 ⊂ 𝒲 ∪ {r}, and c ≠ r. If E ≠ {c}, the component E′ of c in E ∩ {|x − c| ≤ s}, with a small s < |c − r|/2, is not a point.
Given ε > 0, a point has capacity 0: take a C^∞ function η, 0 ≤ η ≤ 1, that is 0 near r and 1 off the disc of the radius |c − r|/2 about r, with ∫|∇η|² ≤ ε. Use section 5 with Y a closed subset of 𝒲 that contains cl 𝒫_n ∩ supp η for all n ≥ n₀ (it exists: E ∩ supp η is compact in 𝒲).
For a finite J ⊂ 𝒩′ ∩ [n₀, ∞) let S = Σ_{n∈J} 1/D_n and u = η · S^{−1} Σ_{n∈J} V_n/D_n. Then u is C¹, u = 1 on E′ (a point x of E ∩ supp η is a limit of points of 𝒫_{n+1}, so for large n ∈ 𝒩 the point (x, F_n(x)) is where φ = 1, by Lemma 5; so x ∈ 𝒫_n, by Lemma 2, and V_n(x) = 1), u = 0 off 𝒫_{n₀}, and since the gradients of the V_n have disjoint supports

∫|∇u|² ≤ 2ε + 2 S^{−2} Σ_J D_n^{−2} · 2C D_n = 2ε + 4C/S.

(φ is chosen with values in [0, 1], so 0 ≤ V_n ≤ 1.) C depends on η, but not on J. Let S → ∞. By Lemma 7, E′ is a point, a contradiction. ∎

## 7. Lemma T

By Proposition 8 the diameters of cl 𝒫_n tend to 0. Fix a large n, so that cl 𝒫_n ⊂ 𝒲 and M is not inside. Let T be the finite set of the points of M on the frontier of 𝒫_n (section 2), and let X be the component of c in M ∩ cl 𝒫_n.

* M is connected and compact, so every component of M ∩ cl 𝒫_n meets T. So there are finitely many, X is open in M ∩ cl 𝒫_n, and X ∖ T is open in M.
* At y ∈ T the critical orbit falls on the repelling point α_y, so y is a Misiurewicz parameter with a rational ray, and M has a small open connected neighbourhood N_y at y (update 178).
* X ∪ ⋃_{y ∈ T ∩ X} N_y is connected, open in M, contains c, and is small. So `nonempty_parameterRealization_of_openBasis` applies. ∎

## 8. The theorem is not vacuous

*Replaced:* examples are in Lean since update 200, by nested intervals and without the theorem of Milnor and Thurston; see [`yoccoz_example.md`](yoccoz_example.md). The text below is the earlier argument.

There is a real c ∈ (−2, −3/2) with an infinite critical orbit that satisfies 1–4. Write L for x < 0 and R for x > 0. Let ν = L R R R w, where w is a sequence of the blocks LR and LRR that is not periodic in the end and has infinitely many LRR. The longest run of R in ν is the first one and there is no LL, so ν is admissible, and by the theorem of Milnor and Thurston some real c has the itinerary ν of the critical value (*cited, not checked here*). Then Θ = {1/3, 2/3} and α < 0 has the itinerary LLL….

* 2 holds, since ν does not end with L L L…. The orbit is infinite, since ν is not periodic in the end.
* The inner depth-1 piece is x > −α. In a word R R the first R is > −α, since f(x) > 0 > α and f((0, −α)) < α. So z_j is in it infinitely often: 4 holds.
* A letter L of the orbit is < α, because a point of (α, 0) has a negative image and LL does not occur. So a letter R before an L is in (0, −α): its image is < α.
* 3: if z_j is in all the pieces P_n(0), z_{j+1} has the same pieces as c = z_1: it is < α, then two points > −α follow. These would be L R R R in ν, since a point > −α is an R and is followed by an R. But L R R R occurs only at the start. So j = 0.

## 9. The two points "to check" of the plan

* `Tableau.tableau_tsum_modulus_top_good` applies to numbers m that are not moduli: yes, m is any function ℕ → ℝ≥0∞ (Lemma 6).
* `exists_rayData` gives only the datum of the ray 0 at β. The datum at α comes from `exists_rayData_of_periodic_landing` with any periodic ray that lands at α. Such a ray exists for a repelling α (update 179).

## 10. Where an error is most likely

The proof is in Lean, so this list is history. Two places of the text were not complete: Lemma 5 used without a proof that "inner" is a closed condition in the parameter (now `AlphaPair.not_touch_of_inner`, by Janiszewski's theorem), and the limit u may have the potential ρ/2 exactly (now `Star.eventually_touch`). Lemma 6 is simpler in Lean: with N = e − 1 the count of a strict child is at most the count of the parent plus one, and no generations are needed.

The doubt before the Lean proof: section 6: the passage from the depths of the critical rings (q) to the depths of the rings about c (n = q − 1), and the count of the returns.
