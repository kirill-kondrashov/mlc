# Plan: preperiodic rays in the graph, and every finitely renormalizable parameter

**Status: on paper, 2026-12-25, written by an AI agent (Claude); no human reader; in Lean are the steps P1, P2 (update 208), P3 (update 209), P4 (update 210), P5, P6 (update 211), P7 (update 212) and P8 (update 213). Section 8 (real c) is in Lean too (updates 214 and 215, section 9), and so are Lemma (H) (216), 8.13 (217) and Theorem (K) of 8.14 (218).** So Theorem (C) is in Lean with each of the conditions 3, 3* and 3′, and an example with 3. Part I (the transfer) is a complete proof that follows the Lean proof of update 204 line by line. Part II (every finitely renormalizable c has such a graph) uses
classical facts on renormalization that this repository does not have, and one step is a sketch; the places are marked. The numerical test is [`preperiodic_graph_check.py`](preperiodic_graph_check.py). The session starts from [`NEXT.md`](../NEXT.md); the steps for Lean are in section 6.

## 1. The result

**Theorem (C).** Let c ∈ M. Let Γ be the union of finitely many closed rays of f_c, periodic or preperiodic, with f(Γ) ⊆ Γ, such that

* (a) every ray ends, after some iterates, on a ray that lands on a **repelling** cycle, and at least two rays of Γ land at every **periodic** landing point;
* (b) Γ is **saturated**: if a is a landing point of Γ, and a ray of Γ lands at f(a), then its preimage that lands at a is in Γ.

In the puzzle of Γ let 1. 0 be in all the domains, and 2. no z_j = f^j(0), j ≥ 1, be in all P_n(0). For m ≥ 1 let 𝒩_m be the set of the n for which **the closure of P_m(z_n) does not meet Γ**. Let

* 3*. for some m and N: Σ 1/D_{n,N} over n ∈ 𝒩_m is infinite, where D_{n,N} is the degree of f^{n−N} on the piece of c of depth n (`critCount`).

Then Lemma T holds at c. Moreover 3* follows from each of

* 3. 𝒩_1 is infinite (this is the old hypothesis; `exists_divergent_count`);
* 3′. 𝒩_m is infinite for some m, and the critical point is **not recurrent**: for some N no z_n with a large n is in P_N(0). Then D_{n,N} is bounded, so the sum is infinite.

**The answer to the question of the last plan:** "inner stays inner" has a proof for such graphs. `disj` (Γ ∩ −Γ = ∅) and `hper` are not needed. What replaces them is (b), and it is automatic for periodic rays.

**Proposition (D), Part II.** Let c be finitely renormalizable (or not at all) with all cycles repelling, and let the critical orbit not fall on a repelling cycle (else c is known, update 178). Then c has a graph as in (C) with 3 or 3′. With R = f^p the last renormalization, β and α its fixed points, and p ≥ 2:

* **Γ = (all rays at the cycle of β) ∪ f^{−p}(all rays at the cycle of α)** gives 3, if 𝒩_1 is infinite; this holds always when 0 is recurrent;
* else Γ = (all rays at the cycle of β) ∪ (all rays at the cycle of α) gives 3′.

The number of the earlier renormalizations does not matter; no graph of an earlier level is used.

**For real c there is a simpler graph:** section 8 needs only periodic rays, so Theorem (B) is enough, and it does not use the sketch 4.5.

## 2. Two corrections to the earlier texts

1. **"Classically the hypotheses 1 to 3 say: not renormalizable, …" is not right.** Condition 3 can fail at a c that is not renormalizable, if 0 is not recurrent. Test 2: c ≈ −1.9906759305 with z_4 on the repelling cycle {0.6139, −1.6139}. The tail stays below −α, where every piece of depth 1 touches α.
   So 1 and 2 hold and 3 fails. Such c need 3′ (there m = 3 suffices). This does not touch any theorem in Lean; only the comments are wrong.
2. **The preimages belong to the inner cycle, not to the outer one.** Section 5 of [`yoccoz_reading.md`](yoccoz_reading.md) reads Hubbard's graph as (rays at α_Q) ∪ f^{−l}(rays at α_P). In the test the depth-1 condition fails for this kind of graph with l = p (0 of 60 parameters), and holds for the graph of (D) (60 of 60; for 30 of them the list of periods has two or
   more entries). *This says nothing against Hubbard's sketch:* his argument may use other depths, and only l = p was tried. If all rays at α_P stay in the graph, a point z behind −α_Q is in a piece that touches α_P = β for every l, since the preimages of β do not cut the small Julia set.

## 3. Part I: the proof of (C)

**Systems.** `RaySystem c σ θ E A` allows every map σ of a finite set I. So Γ is `sysGraph σ θ c`, now without σ^[p] = id. Let l be such that σ^l(i) is periodic for all i, and q a common period.

**3.1 Existence and stability at one parameter.** `exists_raySystem` needs |(f^P)′(A_i)| > 1 with one P for all i. For a preperiodic i the derivative is a fixed number ≠ 0 (the orbit of A_i misses 0, by 1.) times a high power of the multiplier; take P large. `RaySystem.stable`, `unique`, `exists_weights` and `exists_raySystem_of_exterior` do not use periodicity.

**3.2 The pattern** (`stable_pattern`). The proof shows for A⁰_i = A⁰_j, A_i ≠ A_j that |A_{σⁿi} − A_{σⁿj}| / w(σⁿi) is strictly increasing in n. It then uses σ^p = id. **Instead:** I × I is finite, so (σⁿi, σⁿj) takes one value at two times n < n′, and there the number is the same: a contradiction. ∎

**3.3 The domain 𝒲.** Let Γ⁰ ⊆ Γ be the periodic rays, and 𝒲⁰, Y⁰ the domain and the finite set of `exists_domain_of_raySystem` for Γ⁰ (here (a) is used). Let 𝒲 be the component of c in

V = {x ∈ 𝒲⁰ : f_x^j(x) ∉ Γ⁰_x for 0 ≤ j ≤ l}.

* c ∈ V by 1. V is open, because the graph is closed jointly in (x, z) (`joint`).
* *The rays exist over V.* For x ∈ M: the ray θ_i of f_x lands at a point a with f^k(a) = A⁰_{σ^k i}(x), k ≤ l, by pulling back the landing of the periodic ray. If f^j(a) = 0 for some j < k, then f_x^{k−j−1}(x) ∈ Γ⁰_x, which is excluded. So (f^P)′(a) ≠ 0, and 3.1 applies.
  For x ∉ M with the external angle ξ: `exists_raySystem_of_exterior` needs θ_i ≠ ξ mod 1 for all i ∈ I. If θ_i = ξ, then 2^kξ ∈ Θ⁰ for some k ≤ l, so f_x^k(x) ∈ Γ⁰_x, which is excluded (its potential is above the critical level, so `ray` applies).
* *The pattern is constant on 𝒲*, by 3.2 and connectedness. So (b) holds over all of 𝒲, as it is a property of σ, θ mod 1 and the pattern.
* *Finitely many points bound 𝒲 in M:* a point of M ∩ cl 𝒲 off 𝒲 is in Y⁰, or f_x^j(x) = A⁰_i(x) for some j ≤ l; the second set is in `tailP l q`, which is finite. Let Y be the union.
* *Off M, V is a union of whole parameter rays*, because f_x^j(x) ∈ Γ⁰_x says 2^jξ ∈ Θ⁰, and 𝒲⁰ has this property.

So `raySystemFamily` gives a `GraphFamily` over 𝒲. The count outside K, the energy, `injOn_piece` and the rules of the tableau are proved for every `GraphFamily` or `PuzzleBase`: nothing to do.

**3.4 The local lemma that replaces `odd` and `disj`.** Let S_a be the star of a landing point a: all rays of Γ at a, with a.

* *(i) S_a ∩ −S_a = ∅.* If g and −g are in S_a, they have the same potential. If it is 0, then a = −a, so a = 0, against 1. Else g = E_i(s), −g = E_j(s), A_i = A_j = a. The rays E_i and −E_j have the image E_{σi} near s, and they agree at one point, so they agree; so a = −a. ∎
* *(ii)* **For x ∈ 𝒲 and g ∈ Γ_x: for all (x′, w) near (x, g), f_{x′}(w) ∈ Γ_{x′} implies w ∈ Γ_{x′}.** Let g ∈ S_a, a = A_i(x). Near f(g) and for x′ near x, Γ_{x′} is only the star of A_{σi}(x′). So f_{x′}(w) is on a ray j with A_j = A_{σi} (or is this point). By (b) there is i′ with A_{i′} = A_i and σi′ = j modulo equal angles.
  So a point w′ of the ray i′, or its end, has f(w′) = f(w), and w = w′ or w = −w′. In the first case w ∈ Γ_{x′}. In the second case −w ∈ the star of A_i(x′); for (x′, w) → (x, g) this gives −g ∈ S_a, against (i). ∎
* *(iii)* By induction the same holds for f^m in place of f.
* *(iv) Periodic rays are saturated:* i′ = σ^{p−1}(j) has σi′ = j and A_{i′} = f^{p−1}(A_{σi}) = A_i.
* (b) is necessary: if a ray at a is in f^{−1}(Γ) but not in Γ, it cuts a sector of S_a, and a piece in the new sector can touch Γ only at a. Then `near` is false. Saturating Γ makes it only larger; f^{−l}(Γ⁰) and its parts "all preimages of some of the stars" are saturated.

**3.5 `near` at the depth m.** Let Q be a piece of depth m of f_x that touches Γ at a point g with G(g) < ρ/2^m. *Then Q contains the points of a ray η next to Γ*: Θ(θ₀), θ₀ < η, and no angle 2^m u with θ₀ < u ≤ η is in Θ.
*Proof.* Let S be the star with g ∈ S, and R = f^{−m}(Γ) ∖ S. R is closed: by (iii) f^{−m}(Γ) is Γ near S, and Γ ∖ S is a finite union of stars that miss S. The domain of depth m is {G < ρ/2^m} ∖ (S ∪ R).
Now the proof of `RaySystem.near` applies word for word, with `component_unique_of_touch` for the level ρ′ = ρ/2^{m−1} in place of ρ (it uses only ρ′/2 and a ring above it). It takes for θ₀ the angle of S next to the angle of Q. ∎

**3.6 Pieces near Γ touch Γ** (`touch_eventually`). For (x′, w) near (x, g), g ∈ Γ_x, G(g) ≤ ρ/2^m, w in the domain of depth m: the piece of w touches Γ_{x′}. The proof goes along a segment from w to a point of Γ_{x′} (`lower`) and stops at the first point on Γ_{x′}; before it the segment is off f^{−m}(Γ_{x′}) by (iii). ∎ This is the only place where `disj` was used.

**3.7 Inner stays inner.** *If the closure of P_m(z_{n+1}) misses Γ for c, it does so for f_x^n(x), x ∈ 𝒫_{n+m}.* As `not_touch_of_not_touch`: the relations "in one piece of depth m" between f_x^n(x) and rays of a fixed level s = e^{ρ/(3·2^{m−1})} do not depend on x ∈ 𝒫_{n+m} (`mem_piece_eventually`, `not_mem_piece_eventually`; they hold at every depth, and need (x, x) in the
domain of depth m). If the piece touches for some x, it is that of a ray η next to Γ by 3.5; so it is that of η also for c, and it touches. ∎ Over 𝒫_{n+m}: G_x(0) < ρ/2^m, as needed in 3.5.

**3.8 The end.** V_n = φ(x, F_n(x)) on 𝒫_n is 1 on 𝒫_{n+m} for large n ∈ 𝒩_m, by 3.6 and 3.7. Its gradient lives in 𝒫_n ∖ 𝒫_{n+m}. For m > 1 these sets are not disjoint. **So keep in the mean only the n of one residue class modulo m**: the sum of 3* is infinite over one of the m classes, and for it the sets are disjoint. The rest of the proof of ⋂ cl 𝒫_n = {c} does not change.
On the frontier of 𝒫_n in M the point f_x^n(x) is a landing point of Γ, so f_x^{n+l}(x) is on a repelling cycle: finitely many x (`tailP (n+l) q`), all good (`exists_rayAtValue_of_falls_repelling` allows every number of steps). ∎

**3 ⟹ 3*:** `exists_divergent_count`, for every `PuzzleBase`. **3′ ⟹ 3*:** if z_j ∉ P_N(0) for j ≥ X, then `critCount N k` ≤ X for all k; this is the second case of the same proof. ∎

## 4. Part II: the graph of (D)

**Classical facts that are used and are not in the repository** (Douady–Hubbard; Milnor; McMullen, *Complex dynamics and renormalization*, chapters 7 and 8; quoted from memory, to be checked before use):

* (R1) R = f^p : U → U′ quadratic-like about 0 with the connected small Julia set K₀; K_j = f^j(K₀), 0 ≤ j < p; β_j, α_j ∈ K_j the images of the fixed points; K₀ is a component of f^{−p}(K₀); two K_j meet at most in points β_j.
* (R2) For p ≥ 2 at least two rays land at β_j. The characteristic sector U_1 at β_1 contains K_1 ∖ {β_1} and no point of the cycle of β. Its preimage U_0 ∋ 0 is bounded by rays at β = β_0 and at −β, contains K_0 ∖ {±β}, and all K_j, j ≠ 0, are off it.
* (R3) α_0 is repelling, at least two rays land there, and −β is in the sector of the critical value of R, β is behind −α_0 (in a sector at −α_0 that does not contain α_0).
* (R4) If R is not renormalizable: no z_{ip}, i ≥ 1, is in all the pieces P_n(0) of the graph; and R^i(0) is behind −α_0 for some i ≥ 1.

Let x_t = R^t(0), V ⊂ U_0 the part of U_0 behind −α_0 (at −α_0 there are q′ − 1 such sectors), T the part of V whose closure contains β, and Γ = Γ_β ∪ f^{−p}(Γ_α).

**4.1 The conditions (a), (b), 1, 2.** (a) and (b) are clear. 1 holds, since the critical orbit does not fall on a repelling cycle. 2: if z_j is in all P_n(0), then p | j by (R2), and (R4) is contradicted.

**4.2 A point where the piece of depth 1 is inner.** *Let y = x_t with R(y) ∈ V, and not (R(y) ∈ T and y in the component T₂ of f^{−p}(T) next to β). Then the closure of P_1(y) misses Γ.*

*Proof.* Let V′ be the component of V ∖ (the rays at −α_0, ±β) with R(y), and D the component of f^{−p}(V′) with y.
* The closure of V′ meets no ray of Γ_α: the star of α_0 is on the other side of −α_0, the stars of α_j, j ≠ 0, are off cl U_0. So **cl D misses f^{−p}(Γ_α)**.
* The critical values of f^p are z_1, …, z_p; z_j ∈ K_j is off U_0 for j < p, and z_p = R(0) is in the sector of −β at α_0. So V′ has none, and D → V′ is one-to-one.
* If V′ ≠ T, then β ∉ cl V′, so cl D misses Γ_β = f^p(Γ_β), and ∂D ⊂ f^{−p}(−S_{α_0}) ⊂ f^{−(p+1)}(Γ_α).
* If V′ = T, exactly one star of ∂D lies over the star of β; let δ be its landing point. The part of K_0 in T, with β, is connected; its lift that begins at y is in K_0, as K_0 is a component of f^{−p}(K_0). So δ ∈ K_0, R(δ) = β, δ = ±β. The case δ = β is y ∈ T₂ and is excluded, so δ = −β.
  So cl D meets no ray at β, and by f^p(Γ_β ∩ cl D) ⊂ S_β no ray of Γ_β.
* In both cases ∂D ⊂ f^{−1}(Γ) (this contains −S_β and f^{−(p+1)}(Γ_α)). So P_1(y) ⊂ D, and cl D ∩ Γ = ∅. ∎

**4.3 If x_t ∈ V for infinitely many t, there are infinitely many such y.** Else for all t ≥ t₀: x_{t+1} ∈ V implies x_{t+1} ∈ T and x_t ∈ T₂ ⊂ T. Go down from the infinitely many t with x_t ∈ V: x_t ∈ T₂ for all t ≥ t₀. But R : T₂ → T is one-to-one and fixes β; near β it expands, and the iterates of the inverse branch T → T₂ shrink to β. So x_{t₀} = β,
against 1. ∎ So 3 holds. *(The shrinking: the argument of 4.5 at β.)*

**4.4 If 0 is recurrent, x_t ∈ V infinitely often.** By (R4) x_i ∈ V for some i. Infinitely many z_n are in P_N(0), N large; then p | n by (R2), and x_{n/p + i} ∈ V, as −S_{α_0} ⊂ f^{−1}(Γ_α) does not cut f^{ip}(P_N(0)). ∎

**4.5 If x_t ∉ V for all t ≥ t₀** (so 0 is not recurrent). Take Γ = Γ_β ∪ Γ_α. *(Replaced by Lemma (H) in 8.12, which has a full proof and does not need the hypothesis on V.)* *Sketch:* let Z be the part of U_0 between α_0 and −α_0, and g = R^{q′}, where q′ is the number of the sectors at α_0 that R permutes. An x_t ∈ Z goes once around α_0 and is in Z or in V after q′ steps, so g^i(x_t) ∈ Z for all i.
Let Z^{(j)} = {z ∈ Z : g^i(z) ∈ Z for i ≤ j}. By (R4) 0 ∉ Z^{(j)} for j ≥ j₀. So no component of Z^{(j₀)} touches both stars S_{α_0} and −S_{α_0}: only one touches the first (Janiszewski, as in 3.5), so one that touches both is symmetric and contains 0. Let C^{(j)} be the component that touches S_{α_0}.
* If x_t ∈ C^{(j₀)} for all large t with x_t ∈ Z, then x_t ∈ C^{(j)} for all j, since the preimages of α_0 under g in cl Z are ±α_0. *The C^{(j)} shrink to α_0:* the pieces of a depth n around α_0 with the star form an open disc N_n on which the inverse branch of g at α_0 is defined and maps N_n to N_{n+pq′}; the
  closure of N_{n′} is in N_n for a large n′, else pieces of all depths touch α_0 and another preimage of α_0, and an iterate gives pieces of all depths that touch α_0 and −α_0. So x_t = α_0, against 1.
* So infinitely many x_t ∈ Z are not in C^{(j₀)}. The component of such an x_t in Z^{(j₀)} is off a neighbourhood of S_{α_0}, and cl Z meets no other star of Γ. It contains P_m(x_t) for m = p(q′j₀ + 1). So 𝒩_m is infinite, and 3′ holds. ∎

**4.6 No renormalization (p = 1).** Γ = Γ_α alone (the ray 0 at β is single, and it is not needed). If z_t ∈ V infinitely often, 𝒩_1 is infinite; if not, 4.5.

**Where an error is most likely:** 4.2 for the q′ > 2 sectors and for a satellite R, where several K_j meet at β; 4.5, which is a sketch. The numerical test sees neither the stars off the real line nor q′ > 2.

## 5. The numerical test

`python3 docs/plans/archive/preperiodic_graph_check.py` (6 s, floating point, real c only). 60 random real c with a chaotic critical orbit, 1450 steps, last renormalization of a period ≤ 16. The number of the good n:

| graph | c with at least one good n |
|---|---|
| cycle(α) | 17 of 60: the 16 with the only period 3, and one with the periods 2, 6 (the last renormalization is primitive) |
| cycle(β) ∪ cycle(α) | 0 of 60 |
| cycle(α) ∪ f^{−p}(cycle β) | 0 of 60 |
| **cycle(β) ∪ f^{−p}(cycle α)** | **60 of 60**, from 6 to 199 times |

Parameters at which R is renormalizable again with the period 2 are skipped (R²(0) is not behind −α); without this filter 3 of 24 had no good n, and all three were of this kind.

## 6. Steps for Lean (Part I only)

| step | content | where | size (guess) | risk |
|---|---|---|---|---|
| P1, **done** (208) | `stable_pattern` without `hper` (3.2); `RaySystem.repelling` for σ^l(i) | `RaySystem.lean`, `RaySystemTheorem.lean` | 40 lines changed | low |
| P2, **done** (208) | `InnerFamily`: replace `odd` and `disj` by `sat`: ∀ c ∈ W, ∀ g ∈ Γ c, ∀ᶠ q in 𝓝 (c, g), fc q.1 q.2 ∈ Γ q.1 → q.2 ∈ Γ q.1 (3.4 (ii)); repair `touch_eventually_of_lt`; `mem_domain_one_iff` is then only "fc c v ∉ Γ" | `GraphFamilyInner.lean`, `YoccozCut.lean`, `YoccozInner.lean` | 80 lines changed | low |
| P3, **done** (209) | `Saturated` (on σ, θ, A); (i), (ii), (iv); `near` with R = f^{−1}(Γ) ∖ S; `raySystemInner` for saturated systems | `RaySystemInner.lean` | 200 lines | medium: (ii) |
| P4, **done** (210) | the domain 𝒲 of 3.3 | new `RaySystemPreperiodic.lean` | 300 lines | was the largest; the landing over M is `exists_lands_of_per` |
| P5, **done** (211) | the frontier: `hrep` with "after l steps" in `falls_of_frontier`, `exists_nhd`, `InnerFamily.nonempty_parameterRealization`, and in `GraphFamily.allCyclesRepelling` | `YoccozTheorem.lean`, `CyclesRepelling.lean` | 60 lines changed | low |
| P6, **done** (211) | **(C) with the old condition 3** (m = 1): `nonempty_parameterRealization_of_preperiodic_rays`, and that all cycles are repelling | new `PreperiodicTheorem.lean` | 80 lines | low |
| P7, **done** (212) | the depth m (3.5 to 3.8) and 3′ | `GraphFamilyInner.lean`, `YoccozCut.lean`, `YoccozPoint.lean`, `YoccozSum.lean` | 250 lines changed | medium: many places say "depth 1" |
| P8, **done** (213) | an example: real c in the satellite copy of the period 2, with 8 rays of f^{−2}(cycle α). *That (B) does not reach it was wrong*, see section 7 | new `RealPreperiodicSystem.lean`, `RealTwoOrbit.lean` | 800 lines | medium |

P1 to P3 and P5 keep the old theorems as special cases, by (iv). One update per step or per pair of steps (P1+P2, P3, P4, P5+P6, P7).

**Update 208.** P1: `RaySystem.stable_pattern` has no `hp`, `hper`. P2: `InnerFamily.sat`; `GraphFamily.sat_of_odd` gives it from `odd` and `disj` for the two old families; `mem_famDom_one` (the domain of depth 1 is {G < ρ/2} without f^{−1}(Γ)) replaces `mem_domain_one_iff`.
Not done of P1: `RaySystem.repelling` for σ^l(i) (`RaySystemTheorem.lean`); it is needed first in P5 (done in update 210: `RaySystem.repelling_tail`).

**Update 209.** P3: `Saturated σ θ A` with `Saturated.congr` (it depends only on the pattern); (i) `RaySystem.neg_not_mem_star`; the preimage of a star `mem_star_or_neg`; (ii) `RaySystem.sat`; (iv) `saturated_of_periodic`.
`RaySystem.near` needs `sat` at the one parameter and no periodicity; `raySystemInner` takes `Saturated σ θ A₀` in place of `hp`, `hper`. `RaySystem.eventually_not_mem_sub` (`RaySystemFamily.lean`): every part of the graph (the rays of the indices in a set P) is closed jointly in (x, z); this gives (ii) without sequences.
The two theorems that use it (`nonempty_parameterRealization_of_rays`, `allCyclesRepelling_of_rays`) have the same statements as before.

**Update 210.** P4: `exists_domain_of_preperiodic`, with the hypotheses σ^p(σ^l i) = σ^l i for all i, the repelling and the "at least two" condition only for the periodic i (σ^p i = i), and f^n(c₀) ≠ A_i for n ≤ l and periodic i.
The conclusion has the form of `exists_domain_of_raySystem`, so P5 and P6 can use it in its place. The finite set is Y = Y⁰ ∪ (`tailP l p` ∩ M ∖ 𝒲). `exists_raySystem_of_orbit` is the system at one parameter, in M or not;
`exists_pow_repelling_of_lands` gives the one power P for `exists_raySystem`; `RaySystem.pattern_of_isPreconnected` (`RaySystemWake.lean`) is the constant pattern, taken out of the old proof.
Searched and used from the repository: `exists_lands_of_per` (a preperiodic ray lands; no pull-back is needed), `Lands.iterate`, `finite_tailP`, `iterate_dynRay`, `exists_paraRay_of_not_mem`; from Mathlib `HasDerivAt.iterate`. Tau Ceti and Mathlib: nothing on preperiodic points of a finite map by name.

**Update 211.** P5: `hrep` says "f^l of a graph point of potential 0 is on a repelling cycle"; the old uses give `l := 0`. The finite set of the frontier is `tailP (n + l) q`. P6: `nonempty_parameterRealization_of_preperiodic_rays` and
`allCyclesRepelling_of_preperiodic_rays` (`PreperiodicTheorem.lean`). Besides (a), (b) and 1 to 3 they have the hypothesis A_i ≠ 0: it is needed to write the puzzle (`exists_raySystem_of_preperiodic`), and it follows from 1 by hand.
Nothing new was needed from the libraries: the two steps only join P1 to P4.

**Update 212.** P7. *Where the depth 1 was used:* `FamTouch`, the field `near`, `mem_closure_of_near`, `touch_eventually`, `ray_piece_one`, `not_touch_of_not_touch` (`GraphFamilyInner.lean`); 𝒯_1 and 𝒫_{N+k+1} in `exists_limit_compact` (`YoccozCut.lean`);
`exists_cut_functions` and the disjoint gradients in `exists_small_energy` (`YoccozPoint.lean`); the genuine rings (`YoccozSum.lean`, `YoccozTheorem.lean`). All of them now have the depth m as an argument; the old theorems are m = 1, with the same statements.
*A change to the plan:* the field `near` of `InnerFamily` is replaced by the fields `star` and `finite` (every point of Γ is in a star: closed, with a closed rest in Γ, connected below every level). Then `InnerFamily.near` is one proof for every m and for both families, with `sat_iterate` (3.4 (iii));
`RaySystem.near` and `Star.touch_unique` are gone. The level of 3.7 is s = e^{2ρ/(3·2^m)}. In 3.8 the residue class is `exists_class_tsum_eq_top`. 3′ ⟹ 3* is `exists_divergent_of_not_recurrent`.
*A small gain:* with 3* or 3′ the hypothesis 2 is not used. The theorems are `nonempty_parameterRealization_of_divergent_preperiodic_rays` and `nonempty_parameterRealization_of_not_recurrent_preperiodic_rays`.
Searched: Mathlib `Nat.sumByResidueClasses` (it needs a group, so not for `ℝ≥0∞`), `Nat.modEq_iff_dvd'` (used).

**Update 213.** P8: `not_countable_two_parameterRealization`; the proof on paper is in section 7. The general part is `PreSystem` with `PreSystem.IsCut` (a real point b with rays ±φ whose image is in Γ): it does not use −Γ, and a cut need not be in ±Γ.
Used from the repository: `exists_lands_of_per` with `Lands.im_sign` for the preimage of a ray (`Lands.half_real`), `IsExtCoord.isClosed_rayGraph`, `PuzzleBase.image_piece_iterate_le`, `BlockFamily`. The combinatorics of the 8 rays is by `decide`. Nothing new was needed from Mathlib or Tau Ceti; no general lemma was added.

**Start from:** in P2 `sat` follows from the old `odd`, `disj`, `joint` in three lines, so that the star at α (`YoccozInner.lean`) needs no new proof. In P3 write (ii) with sequences or with `RaySystem.stable`: the star of A_i moves uniformly.
In P4 look first for a lemma that the pull-back of a landing ray lands (`Lands`, `MisiurewiczRays.lean`, `GoodRay` has a preperiod k already: `exists_paraRay_of_not_goodRay`).

**Libraries searched (2026-12-25):** Mathlib `Finite.exists_ne_map_eq_of_infinite` (`Mathlib/Data/Fintype/Pigeonhole.lean`) for 3.2; `Function.mem_periodicPts`, `Function.isPeriodicPt_factorial_card_of_mem_periodicPts` (`Mathlib/Dynamics/PeriodicPts/`) for the common period of the periodic indices.
Tau Ceti: nothing on eventually periodic points of a finite map was found by name, so l comes from the pigeonhole lemma. For Part II neither was searched for quadratic-like maps; do it before any step of Part II.

**Stop rules.** P4: two sessions; if the landing over M needs more than `GoodRay` and the pull-back, write what is missing here and ask the owner. No axiom; no hypothesis on the parameter plane. **Part II is not to be formalized without a decision of the owner**: it needs quadratic-like renormalization.

## 7. The example of P8

c real in [−1.5436, −1.5], R = f². Let b > 0 > b₁ be the cycle of period 2 (b² + b + c + 1 = 0, b ≈ 0.38), −d < 0 with f(−d) = −b, e > 0 with f(e) = −d; so b < 0.6 < e.

**Γ:** the rays 1/5, 4/5 at b; 2/5, 3/5 at b₁; 3/10, 7/10 at −b; 7/20, 13/20 at −d. This is a part of f^{−2}(cycle α) of (D); it is saturated, because it has both rays at every point. The rays at β = α_f and the other preimages are not needed here.

* *Condition 3.* e is not in ±Γ, but the rays ±7/40 at e are in f^{−1}(Γ), and all four landing points are on the left of e. So for a point t = f^n(0) > e the closure of P_1(t) misses Γ. If t = R^k(0) > b and R(t) < −b, then f(t)² < d², so f(t) > −d, so t > e.
* *Condition 2.* The points R^k(0) have letters with respect to ±b, and some letter differs after k steps; the points of an odd time are on the left of −b.
* *Condition 1.* The critical orbit misses ±b (`BlockFamily.Itin.ne_neg`, `ne_pos`), and so b₁ and −d.
* The parameters: y_k = −R^k(0) is a `BlockFamily` (`BlockItinerary.lean`) with the blocks C A and C A B; the letter A in C A B gives the t above.

**(B) reaches these c too, numerically.** `test3` of [`preperiodic_graph_check.py`](preperiodic_graph_check.py): 14 random c with a chaotic critical orbit in the copy. The number of the good n is 0 for cycle(α), at least 42 for the 8 rays, and also at least 42 for the **periodic** graph cycle(α) ∪ (the cycle of R of period 2).
So the table of section 5 says only that the cycles of α and β do not suffice; it does not say that preperiodic rays are needed.
**Question:** can every finitely renormalizable c be treated by periodic rays at more cycles? Then Theorem (B) is enough, and Part II needs another graph. For real c a sufficient condition is that two neighbours on the line in Γ ∪ −Γ are both in Γ, with a point of −(critical orbit) between them infinitely often. **Answer for real c: yes, section 8.** For complex c it is open; numerically also yes (8.10).

## 8. Real c: periodic rays suffice

*Written 2026-12-26 by an AI agent (Claude); no human reader; it is in Lean (section 9). Re-read line by line on the same day, also by an AI agent: no error found; 8.6 had left out two steps, which are now written out.*

**Proposition (E).** Let c ∈ M be real and at most finitely renormalizable, with all cycles repelling, and let 0 not fall on a repelling cycle. Then the hypotheses 1 to 3 of Theorem (B) hold for a graph of all rays at finitely many real **periodic** cycles. So for real c Part II needs no preperiodic rays, no 3′, and not the sketch 4.5.

**8.1 Notation.** R = f^p is the last renormalization (p = 1 if there is none), on the real interval K = [−B, B], where B or −B is the fixed point β of R. Take the coordinate u = ±x in which the other fixed point is α = −a < 0, and write Q for R in it. Q is even, decreasing on [−B, 0] and increasing on [0, B]. Let x_t = Q^t(0).

* (F1) −a is the only fixed point in (−B, B), and Q(t) < t on (−a, B). *On [−B, 0] Q decreases. The last fixed point before B in [0, B) would have a derivative in [0, 1], so it would not be repelling.*
* (F2) x_1 < −a and x_2 > a. *If x_2 < a, then Q² maps [−a, a] into itself and Q[−a, a] = [x_1, −a], so R is renormalizable with the period 2. If x_2 = a, then 0 falls on α.*
* (F3) Q² : [−a, 0] → [−a, x_2] is an increasing homeomorphism, and Q²(t) > t on (−a, 0]. *The first fixed point after −a would have a derivative in [0, 1].* Let ψ be its inverse. So ψ(t) < t for t > −a, and ψ^i(t) ↓ −a.
* Let e_i = ψ^i(a) and e = e_1 < 0. Q² : [−e, a] → [−a, a] is a decreasing homeomorphism, as Q is even. Q² maps [e, −e] into [a, x_2]. On the positive side Q(t) ≥ a if and only if t ≥ |Q(e)|, and |Q(e)| > a.

**8.2 What is needed.** Γ is periodic, so f^{−1}(Γ) = Γ ∪ −Γ, and a real piece of depth 1 touches only the stars at its two neighbours on the line. So 3 follows from:

(∗) there are two neighbours u < v in Γ ∩ K with (−v, −u) ∩ Γ = ∅, and x_t ∈ (−v, −u) for infinitely many t.

The points of an f-cycle in K that are not in the R-cycle are in the other intervals f^j(K); these and their negatives are off the interior of K, so only the R-cycles count in (∗). At every real periodic point in (−B, B) two conjugate rays land.

**8.3 The cycles O_m.** On [−e, a] the function Q² − ψ^m is positive at −e and negative at a. So there is x_m^* ∈ (−e, a), written x below, with Q²(x) = ψ^m(x). Its Q-cycle O_m is x, ψ^m(x), …, ψ(x) and their images under Q. For m → ∞: Q²(x) → −a, so x → a, and ψ^i(x) ↑ e_i for a fixed i.

* The only point of O_m in (0, B) is x; the points ψ^i(x) are in (−a, e); the images under Q are < −a.
* Let Γ_m = cycle(α) ∪ O_m.

**8.4 Case 1: ω(0) has a point y in G = (−e, a) ∪ (a, |Q(e)|).** Here ω(0) is the limit set for Q. Then (∗) holds for Γ_m with m large.

* *y ∈ (−e, a):* −y ∈ (−a, e), and for a fixed i and all large m the point −y is in the gap (ψ^{i+1}(x), ψ^i(x)), since ψ^i(x) ↑ e_i strictly. The only point of Γ_m that could be in the reflected gap is x; but x → a and −ψ^{i+1}(x) → −e_{i+1} < a.
* *y ∈ (a, |Q(e)|):* −y ∈ (Q(e), −a), and Qψ^i(x) → Q(e_i). So for a large m the point −y is between two neighbours in Γ_m, both ≤ −a, by the same strictness. The reflected gap is in (a, B), where Γ_m has no point. ∎

**8.5 Case 2: ω(0) ∩ G = ∅.** *(i) Every point of ω(0) lands on −a, and some y ∈ ω(0) is in [e, −e].*
* ω(0) is infinite: a finite one is a repelling cycle, and 0 would fall on it.
* A point > a goes down until it is in [a, |Q(e)|), so it lands on a. A point in [e, −e] goes to a point ≥ a. A point in (−a, e) goes up under Q² until it is in [e, a), so in [e, −e]. A point < −a goes to a point > −a. This gives the first claim, and −a ∈ ω(0).
* So some x_t are as near to −a as we like, but not equal; one step later if necessary they are above −a. They go up under Q² and pass [e_2, e]. So ω(0) meets [e_2, e] ⊂ (−a, a), and then [e, −e].

y ≠ 0, since 0 does not fall on α. *(ii)* Let j be the first time with Q^j(y) = a. The points Q^i(y), 1 ≤ i ≤ j, are off (−a, a). Q^j is a local homeomorphism at −y, because 0 does not fall on α.
Let I be a small closed interval with one end −y, on either side of it. For k = j + 1 or j + 2, Q^k maps I to an interval [−a, −a + δ]. For m large h = (Q^k|_I)^{−1} ∘ ψ^m maps I into I without the end −y; so it has a fixed point x ∈ I, x ≠ −y, and x → −y for m → ∞. The Q-cycle of x is:
* x, near −y ≠ y; then points near Q^i(y), off a neighbourhood of [e, −e], or near −a;
* ψ^i(x), 1 ≤ i ≤ m, all ≤ ψ(x), which is near ψ(−y) ≤ ψ(−e) < e; and their images under Q, all < −a.

So these cycles miss one neighbourhood D of y for all large m. Take one such x on each side of −y, both in −D. With Γ = cycle(α) ∪ the two cycles, −y is not in Γ (it falls on −a and is not periodic), so it is between two neighbours in −D, and D ∩ Γ = ∅. This is (∗). ∎

**8.6 The conditions 1 and 2.** 1: 0 does not fall on a repelling cycle. 2: let z_j ∈ P_n(0) for all n. As 0 is in the interior of K and α is in Γ, the pieces of 0 are in the end in the strip between the stars at ±α, so z_j is in the interior of K, and j = pi. Take i least. Let I be the intersection of ℝ with all P_n(0): an interval with 0 and Q^i(0) ≠ 0.
i ≠ 1, since x_1 < −a and I ⊂ (−a, a). No point of I falls on Γ, so Q^k(I) is in all the pieces of Q^k(0), and Q^i(I) ⊂ I.

* *The intervals Q^k(I), 0 ≤ k < i, are disjoint.* If Q^k(I) meets Q^l(I), k < l < i, then Q^k(0) and Q^l(0) are in the same pieces of every depth. Apply Q^{i−l}: Q^{i−l+k}(0) is in the pieces of Q^i(0), so in I, and 0 < i − l + k < i, against the choice of i. So Q^i is unimodal on I, and I = −I.
* *Q^i maps the ends of I to ends of I.* Let b be an end. If b falls on Γ, so does Q^i(b), so it is not in I. If not, points that fall on Γ accumulate at b from outside; if Q^i(b) were in the interior of I, their images would be in I, but they fall on Γ too (all but finitely many fall on Γ only after more than pi steps).

So the closure of I is a restrictive interval and R is renormalizable with the period i ≥ 2, a contradiction. Here "renormalizable" is meant on intervals; that this is the same as with quadratic-like maps for real c is classical and is not proved here. ∎

**8.7 The numerical test.** `python3 docs/plans/archive/preperiodic_graph_check.py 4 20` (4 s on 20 cores): for each period p = 1, …, 7 of the last renormalization 60 random real c with a chaotic critical orbit, in all the windows of the period p that were found (22 in all, p = 1 included).
For cycle(α) alone 200 of the 420 have no good n. **For Γ_m none, already for each single m = 1, …, 6**; the best m gives at least 41 good n of 1451. So the proof takes a large m, but m = 1 was enough in the test. Case 2 has measure zero in such a test and was not seen.

*Case 2 apart (added in the re-reading):* `python3 docs/plans/archive/preperiodic_case2_check.py m` tests the construction of 8.5 (ii) for p = 1: 150 random c, 414 points y ∈ [e, −e] that land on −a through a. The cycles on both sides of −y give the gap of (∗) in all 414 cases for m = 8, 16, 32.
For m = 1, 2, 4 the map h is not defined for 73, 28, 2 of them (I is too short); the others are good. That such a y is in ω(0) was not tested, it is the proof (i).

**8.8 Complex c: what is missing.** The same idea: find y ∈ ω(0) and cycles that cut −y from the rest near it and miss the reflected piece around y. Two steps use the line:

1. *Where the cycles are.* A periodic point with two rays (not β) is in the hull T of the critical orbit in the Julia set of R (the analogue of the core [x_1, x_2]). So −y has to be cut off by points of T. On the line Case 1 and Case 2 always find a y with −y in the core. Off the line −y can be on a branch of the Julia set that meets T in one point t only.
   Then the cycles must surround t and miss a neighbourhood of the whole reflected branch at −t; whether such cycles exist was not decided.
2. *Periodic cut points on an arc.* A return map that is monotone on an arc and covers it has a fixed point there, with at least two rays. On the line every interval is such an arc. In a tree the image can leave the arc at a branch point; it has to be shown that suitable return maps cover the arc one-to-one.

The first test, with the pieces found from external angles, is in 8.10: periodic rays never failed.

**8.9 If it is to be formalized** (a decision of the owner). For real c (E) uses only one-dimensional facts on Q: monotone branches, the intermediate value theorem, and that all cycles are repelling. No quadratic-like map and no straightening is needed; "renormalizable" can be the statement on intervals. Not checked in the repository or the libraries: which of these facts exist already.

*Found in the re-reading:* the passage from the plane to the line is already in Lean. `RealSystem.parameterRealization_and_repelling` (`Mlc/Research/RealRaySystem.lean`) gives Lemma T at a real c from a system of rays at real cycles and three statements on the order of real points:

* `h0`: the critical orbit misses Γ;
* `hf`: for every j ≥ 1 some z_n and z_{n+j} are separated by a point of Γ ∪ −Γ (this is 8.6);
* `hB`: infinitely often −z_n is cut off from every point of −Γ by a point of Γ. This is (∗): −z_n ∈ (u, v), and −Γ has no point in [u, v].

So what is left for Lean is 8.1 and 8.3 to 8.6 on the line, and a `RealSystem` for given real repelling cycles (update 179 gives the rays; that they come in conjugate pairs is to be checked).

**8.10 The first test for complex c** (2026-12-26, by an AI agent; no human reader). `python3 docs/plans/archive/complex_rays_check.py 150 20 11` (one minute on 20 cores).

*Method.* c is given by an external angle θ of the critical value; no c and no Julia set is computed. Two periodic rays land together if and only if they have the same itinerary for the partition by θ/2, θ/2 + 1/2 (classical if all cycles are repelling; quoted, not proved here).
A piece of depth 1 is a gap of the stars of ±Γ, and n is good if the gap of z_n has no edge in Γ. Γ = cycle(α) of the last renormalization, alone or with **one** more cycle; at least 3 good n in the second half of an orbit of 4000 steps (40000 in the long search) are asked for.
The parameters: the limbs 1/3, 1/4, 2/5, 1/2, not renormalized and in five copies (periods 2, 3 satellite, 3 primitive, 4, 6), with random, Sturmian and Thue–Morse words in random letters, so that also small and minimal sets ω(0) occur.

| 14400 parameters | number |
|---|---|
| cycle(α) alone suffices | 11388 |
| one more periodic cycle suffices, rays of the inner period ≤ 11 | 2890 |
| one cycle suffices after the long search (periods ≤ 130) | 71 |
| not tested: renormalizable again inside the copy, so the α of the test is the wrong one | 51 |
| **periodic rays fail** | **0** |

*Checks of the test.* A second definition (no other star separates z_n from a star of Γ) agrees in 702 of 702 cases. In the limb 1/2 cycle(α) alone always failed in the satellite copy of the period 2, as in section 7. *What the test does not say:* infinitely many good n are not proved by a finite orbit, and random words do not look for a counterexample.

**What is really open is smaller than 8.8 says.** Let V be the part behind −α_0, as in section 4.

* *p = 1.* If z_n ∈ V infinitely often, Γ = cycle(α) has the condition 3: the piece of depth 1 is a sector at −α, and it touches no other star. If not, 4.5 gives 3′ with the same Γ. So no other rays are needed (this is 4.6).
* *p ≥ 2 and x_t ∈ V only finitely often:* 4.5 gives 3′ with cycle(α) ∪ cycle(β), which are periodic rays. Both uses of 4.5 rest on a sketch.
* **Open: p ≥ 2 and x_t ∈ V infinitely often** (in particular 0 recurrent). There 4.2 uses the preimages f^{−p}(cycle α).

**A sufficient condition in the open case, if 0 is recurrent.** Then x_1 ∈ ω(0), so y = x_1 may be taken in 8.8. It suffices to have a repelling cycle O with at least two rays at each point and a point s ∈ O such that, for Γ = cycle(α) ∪ O:

(∗∗) −x_1 is behind s, that is, s separates it from −s and α_0, and no star of Γ is behind −s.

*Proof.* A star of −Γ behind s would be the negative of a star of Γ behind −s. So the gap of −x_1 in the stars of ±Γ is behind s and has only edges in Γ. By the symmetry the gap of x_1 has only edges in −Γ, and it contains x_t for infinitely many t. ∎

So the critical value x_1 has to be cut off by −s from the whole of Γ. Such an O must avoid a fixed neighbourhood of 0, but have a point near the place where −x_1 branches off from T. On the line the cycles O_m of 8.3 and those of 8.5 do the corresponding work; whether such an O always exists in a tree was **not decided**: the two steps of 8.8 are not proved.
(∗∗) was not tested by itself. *Settled in 8.11: (∗∗) fails for every real c, and another y works. The whole open case is settled in 8.12.*

**8.11 The recurrent case: periodic rays suffice** (2026-12-26, on paper, by an AI agent; no human reader; not in Lean). *Re-read line by line on the same day, also by an AI agent: the result stands; step 3 had three steps left out (the shrinking, the two rays at v_i, the times j > k) and step 4 a wrong reason for β. They are written out now.*

*(∗∗) is the wrong condition.* It fails for every real c: if w = −s cuts off x_1 and O has no point behind w, then O ⊂ [w, B), so its largest point is at most R(w) = R(s) < s, but s ∈ O. The point y = x_1 has to be replaced; the choice of y below comes out of the proof.

**Proposition (G).** Let c ∈ M be finitely renormalizable (or not at all) with all cycles repelling, R = f^p the last renormalization, and let 0 be recurrent. Then there are two repelling cycles C, O of R such that Γ = cycle(α) ∪ C ∪ O (periodic rays only; C = cycle(α) is possible) has the condition 3.

*Notation.* Work in U_0 with K_0 and x_t = R^t(0). The *strip* between two stars is the part of U_0 that touches both. A *characteristic* point p_1 is a point of a repelling cycle C of R with a sector S_1 ∋ x_1 at p_1 that contains no point of C. Its two rays have the period m under R (m is a multiple of the period of p_1). Let p_0 ∈ C, R(p_0) = p_1, and
Z = R^{−1}(S_1), the strip between p_0 and −p_0; 0 ∈ Z = −Z. No point of C is in Z. Let A_0 = Z, and A_j the component of R^{−j}(Z) that touches the point p_{−j} of C on the side that R^j maps to the side of Z at p_0.

*Step 1: the strips A_j.* A_j contains no point of C, as R^j maps such a point into Z. If x_1 ∈ A_j, then A_j meets S_1 and does not cross the star of p_1, so A_j ⊂ S_1 touches p_1, and j ≡ m − 1 mod m. So for j < m: 0 ∉ A_j if j ≥ 1, and R^j : A_j → Z is one-to-one. (The critical values z_i, 0 < i < p, of f^p are off U_0.) A_j is the strip between p_{−j} and a point b_j with R^j(b_j) = −p_0.
For 1 ≤ j < m, A_j does not meet Z (it does not cross the stars of ±p_0, and inside Z it would touch p_0 from Z), and A_j ∩ −A_j = ∅.

Call p_1 **good** if x_1 ∉ A_{m−1}.

*Step 2: a good p_1 exists.* Let H_1 be the component with the root point α (the satellite of the main cardioid whose limb contains the parameter of R). All cycles are repelling, so c is not in the closure of a hyperbolic component; so in the wake of H_i it is in a satellite limb of H_i, with the component H_{i+1}.
Let p^{(i)} be the characteristic point of H_i, with the ray period m_i; m_i divides m_{i+1}, and m_i → ∞. Let q = m_1. The rays of p^{(i)} are tuned from those of α, so R^{ql}(p^{(i)}_1) is in the closure of A_{q−1}(α) for all l.
Suppose no p^{(i)} is good. Then R^r(x_1) is in the strip A_{m_i−1−r}(p^{(i)}) for r < m_i. No star of α or of a preimage of α of a depth ≤ q is in such a strip for r < m_i − q, else a point of cycle(α) is in Z(p^{(i)}). So R^{ql}(x_1) is, like R^{ql}(p^{(i)}_1), in A_{q−1}(α) for all l with ql < m_i − q, so for all l, as m_i → ∞.
Then R^{ql}(0) is in the strip between α and −α for all l, and R is renormalizable with the period q (R4). A contradiction. ∎

*Step 3: the cycles O_i.* Let p_1 be good. Then no critical value of R^m is met when Z is pulled back along C, so there is a branch ψ of R^{−m} on Z with ψ(p_0) = p_0; ψ(Z) ⊂ Z, since the orbit of p_0 misses Z, and ψ(Z) is the strip between p_0 and ψ(−p_0). The ψ^i(Z) shrink to p_0: ψ extends to W = Z ∪ D, D a small disc about p_0 with ψ(D) ⊂ D, and W is a bounded domain with the attracting fixed point p_0, so ψ^i → p_0 uniformly on compact sets of W.
The closure of ψ^i(Z) (below a fixed potential) meets the boundary of Z only in the star of p_0, at potentials that tend to 0, so it is in W for a large i.
The map h_i = −ψ^{i+1} maps Z onto the strip between −p_0 and −ψ^{i+1}(−p_0) in Z, and exchanges the two sides. Its fixed point v_i is the intersection of nested strips, each of which touches both stars of the one before in turn; the two angular intervals of these strips shrink to two rays at v_i.
*In detail:* the closure of h_i²(Z) is compact in Z, so h_i has one fixed point v_i in Z, and h_i^n(Z) shrinks to it. The strip h_i^{n+1}(Z) has both rays of one of the two boundary stars of h_i^n(Z) on its own boundary, and these two rays are ends of *different* angular intervals of h_i^n(Z).
So each of the two intervals of h_i^n(Z) contains one of h_i^{n+1}(Z). The sum of their lengths is divided by 2^{m(i+1)} in every step, so each sequence shrinks to one angle. The two limits are different, periodic, and their rays land at v_i. So v_i is a repelling periodic point with at least two rays, it separates −p_0 from p_0, and v_i → −p_0.
Let O_i be its cycle. By construction every point of O_i is in Z or in an A_j, 1 ≤ j < m.
**O_i does not meet −A_j, 1 ≤ j < m:** let o be such a point. It is not in Z, so in some A_k, 1 ≤ k < m. Also R^j(o) = R^j(−o) ∈ Z.
If j ≤ k, then R^j(o) ∈ A_{k−j} gives k = j. If j > k, then z = R^k(o) ∈ O_i ∩ Z, and R(z) ∈ A_{m−1} for every such z (−v_i ∈ ψ(Z), and the other z are in ψ(Z)); so R^{j−k}(z) is in A_{m−(j−k)}, not in Z. So k = j; but A_j ∩ −A_j = ∅.

*Step 4: the point y.* As 0 is recurrent, x_t ∈ Z for some t ≥ 1. Go back from it: as long as the point before is in A_1, A_2, …, A_{m−1}, and then again in Z (R^{−1}(A_{m−1}) ⊂ Z), start anew. If this never fails it ends at x_0 = 0; 0 is in no A_j, 1 ≤ j < m, so it ends in Z, and x_1 ∈ A_{m−1}, against "good". So there is an x_n =: y in −A_j for some 1 ≤ j < m.
−A_j is the strip between −p_{−j} and −b_j. For i large the star of w = −o separates y from −b_j, where o ∈ O_i ∩ A_j has R^j(o) = v_i, since v_i → −p_0. The strip G ∋ y between −p_{−j} and w is in −A_j. It contains no star of Γ:
* not of C (R^j maps it into Z) and not of O_i (step 3);
* not of cycle(α): else R^j maps a point of cycle(α) into Z, but α is not in the strip Z;
* the points of the cycles in the other K_j are off U_0 ⊃ G; β is off G, since R^j maps −A_j into Z, and β ∉ Z (S_1 does not contain β).

The star of −p_{−j} is not in Γ (else it is p_{−j}, as R is one-to-one on C), nor is that of w. So the piece of depth 1 with y is in G and touches no star of Γ, and x_t is in the same piece for infinitely many t, as 0 is recurrent. This is 3. ∎

The conditions 1 and 2 hold as in 4.1 (cycle(α) is in Γ; the separation of the K_j from each other needs cycle(β) for p ≥ 2, which has periodic rays too and does not meet G). So take Γ = cycle(β) ∪ cycle(α) ∪ C ∪ O_i for p ≥ 2.

*What is quoted, not proved:* the decomposition of a wake into the closure of the component and its satellite limbs; that the rays of the satellites are tuned; (R1)–(R4); that a point of a cycle of R other than β has the same rays for f as for R, tuned.
*Step 2, checked:* with a, b the two words of the length q of the rays of α_1, the rays of p^{(i)}_1 and all their images under R^{ql} are infinite words in a and b. These angles are in [a^∞, ab^∞] ∪ [ba^∞, b^∞], which are the two angular intervals of A_{q−1}(α) with their ends.

*The test.* `python3 docs/plans/archive/satellite_chain_check.py 600` (17 s on 20 cores) builds the chain of step 2, takes the first good point and the cycle O_i with the itinerary e^i e_1 … e_{m−1}(1 − e_m), and counts the good n for Γ = cycle(α) ∪ C ∪ O_i. No search over cycles is made. In the limbs 1/3, 1/4, 2/5, 1/2, without tuning, so p = 1:

| 9600 parameters | number |
|---|---|
| Γ of (G) has good n (i = 1 in 9536 cases, i ≤ 6 in all) | 9569 |
| renormalizable, so (G) does not apply | 24 |
| O_i with i ≤ 6 fails | 3 |
| the satellite limb has a denominator > 40 | 4 |

The 7 exceptions were looked at with larger limits (i ≤ 40, denominators ≤ 130). The three failures have a non-recurrent 0 (the late critical orbit follows the kneading sequence for at most 5 steps), so (G) does not apply; for one of them i = 9 suffices all the same. Of the other four one is good; three are close to a root and are **not decided** by the test.
*In the copies* (`satellite_chain_check.py 100 20 2,3s,3p,4,2*3s`; Γ with cycle(β), only the times n = pt are counted): 7975 of 8000 parameters have good n, always with i ≤ 3; 10 are renormalizable again, and 15 (three words, each in all five copies) are the kind of exceptions as above:
for two words O_i fails, and their 0 is not recurrent; for one the denominator is > 40. (The first run gave 0 good n: the script took the points in K_1 in place of K_0. That was an error of the script, not of (G).)

**Not recurrent, p ≥ 2, x_t ∈ V infinitely often:** the rest of the open case of 8.10; see 8.12.

**8.12 The case that is not recurrent, and the end of the question** (2026-12-26, on paper, by an AI agent; no human reader). *Lemma (H) is in Lean since update 216 (`InnerFamily.exists_depth_inner` in `CornerPieces.lean`), also for saturated preperiodic rays; Proposition (I) is not.*

**Lemma (H).** Let Γ be a finite union of periodic rays with f(Γ) ⊆ Γ that land at repelling points, at least two at every point, and let the conditions 1 and 2 of Theorem (C) hold; let 0 not fall on a repelling cycle. Then **𝒩_m is infinite for some m**.

So the first half of 3′ is automatic, and the only thing 3′ asks beyond 1 and 2 is that 0 is not recurrent *in the sense of the puzzle*: for some N no z_n with a large n is in P_N(0). No renormalization theory is used in (H).

*Notation.* A *corner* is a pair (a, s): a landing point a of Γ and a sector s at a between two neighbouring rays of Γ. Γ is saturated (3.4), so near a the set f^{−m}(Γ) is the star S_a, and exactly one piece of depth m touches a in s; call it P_m(a, s). It touches a in one sector only, as two rays at a separate the sectors.
A piece of depth m whose closure meets Γ is some P_m(a, s) (3.5). The P_m(a, s) decrease with m, and f(P_{m+1}(a, s)) = P_m(f(a), f(s)). Let T be a common period of all rays of Γ; f^T fixes every corner.

*Step 1: 0 leaves the corners.* There is m₀ with 0 ∉ P_m(a, s) for all corners and m ≥ m₀. Else 0 ∈ P_m(a, s) for one corner and all m. Then P_m(0) = P_m(a, s), and z_T ∈ f^T(P_{m+T}(0)) = P_m(a, s) = P_m(0) for all m, against 2.
So for m ≥ m₀ the map f^T : P_{m+T}(a, s) → P_m(a, s) is one-to-one. Fix a corner, write P_m for P_m(a, s), and let g : P_{m₀} → P_{m₀+T} be the inverse. Then g^k(P_m) = P_{m+kT} for m ≥ m₀.

*Step 2: for a large M the closure of P_M meets the boundary of P_{m₀} only in S_a.* The boundary of P_{m₀} is in the stars of f^{−m₀}(Γ) and in an equipotential, which cl P_M misses for M > m₀. If the claim is false, there is one landing point b ≠ a of f^{−m₀}(Γ) that all the P_m touch.

* Take kT ≥ m₀. Then a′ = f^{kT}(b) is a landing point of Γ, and P_m = f^{kT}(P_{m+kT}) touches a′ for all m ≥ m₀.
* a′ ≠ a: else f^{kT} maps the points of P_{m+kT} near b and those near a both onto the points of P_m near a (there is only the sector s), but it is one-to-one.
* So the P_m touch a and a′, and f^T fixes both corners. Let D and D′ be small discs about a and a′ that the local inverses of f^T map into themselves. As P_{m₀} meets D in the sector s only, and D′ in one sector only, g extends to the bounded domain W = P_{m₀} ∪ D ∪ D′, and g(W) ⊂ W.
  So g has two attracting fixed points in W. This is impossible: by the lemma of Schwarz and Pick the iterates of g tend to one point on all of W.

*Step 3: the corners shrink.* The closure of P_M meets S_a at potentials ≤ ρ/2^M only, so it is a compact set in W = P_{m₀} ∪ D for a large M. There g^k → a uniformly. So **the diameter of P_m(a, s) tends to 0**, for each of the finitely many corners.

*Step 4: the end.* Suppose every 𝒩_m is finite. Then for every m and all n ≥ n(m) the piece P_m(z_n) is one of the P_m(a, s). By step 3 the distance of z_n to the finite set X of the landing points tends to 0. X consists of repelling cycles, and an orbit that stays near a repelling cycle is on it. So 0 falls on a repelling cycle, a contradiction. ∎

*The proof in Lean (update 216) is shorter: steps 2 and 3 are not needed.*

* A corner is given by one ray i: P_m(i) is the piece of depth m of the rays with an angle slightly larger than θ_i. So f(P_{m+1}(i)) = P_m(σi) is a calculation with angles, and no sectors at a are used. That two different i can give the same pieces does no harm.
* Suppose every 𝒩_m is finite. For a large M two corners of depth M are equal at all depths or disjoint. So from some time on z_{n+1} is in the corner of σi if z_n is in that of i. As f is one-to-one on the periodic corners of depth ≥ M (step 1), one z_N is in P_m(i) **for all m**, with i periodic.
* The inverse branches g_k of f^{pk} on U = P_M(i) are bounded, and z_N = g_k(z_{N+pk}). On the rays next to θ_i they tend to a = A_i; the set of the points of U with this property is open and closed (lemma of Schwarz, and f^p expands at a). So they tend to a on U.
* If the z_{N+pk} accumulate at a point of U, then z_N = a. If not, they accumulate only at points of f^{−M}(Γ) of potential 0. After M + l more steps these are finitely many repelling fixed points of f^p, and an orbit that accumulates only there falls on one of them. Both contradict 1. ∎

*Searched:* Tau Ceti has two fixed points of a self-map of the disc (`eqOn_id_of_isFixedPt_of_isFixedPt`); not needed in the end. Used from Mathlib: `Complex.dist_le_div_mul_dist_of_mapsTo_ball`, `IsCompact.exists_mapClusterPt_of_frequently`, `subseq_tendsto_of_neBot`;
from the repository: `InnerFamily.near`, `value_mem_piece`, `iterate_expansion`, `differentiableOn_invFunOn`. Nothing on orbits that accumulate on repelling cycles was found by name.

**Proposition (I).** Let c ∈ M be finitely renormalizable (or not at all) with all cycles repelling, and let 0 not fall on a repelling cycle. Then finitely many **periodic** cycles of rays give a graph with 1, 2 and one of 3, 3′. So Lemma T holds at c by Theorem (C) with l = 0; no preperiodic ray is needed.

*Proof.* Let C be the good cycle of 8.11 (step 2 there does not use that 0 is recurrent), and Γ_C = cycle(α) ∪ C, with cycle(β) added for p ≥ 2. 1 and 2 hold as in 4.1, for this graph and for every larger one. "Recurrent for Γ" means: for every N infinitely many z_n are in P_N(0).

* *0 is not recurrent for Γ_C:* 3′ by (H).
* *0 is recurrent for Γ_C:* P_1(0) ⊂ Z, and z_n ∈ U_0 only for p | n, so some x_t, t ≥ 1, is in Z. Step 4 of 8.11 gives y = x_n ∈ −A_j, and then i and Γ = Γ_C ∪ O_i. If 0 is not recurrent for Γ, 3′ by (H). If it is, z_k ∈ P_{pn+1}(0) gives z_{k+pn} ∈ P_1(y) for infinitely many k, so 3 holds. ∎

*Remarks.*

* The two meanings of "recurrent" need not be compared: the proof uses only the one of the puzzle.
* (H) replaces the sketch 4.5 in Proposition (D). With Γ = cycle(α) ∪ cycle(β) alone, (H) gives every c for which 0 is not recurrent for this Γ, and there neither (G) nor quadratic-like maps enter except through 2.
* *Quoted, not proved:* (R1) to (R4), and the facts listed at the end of 8.11. (H) itself quotes only the lemma of Schwarz and Pick and what is proved in section 3.
* *Where an error is most likely:* step 2, that P_{m₀} ∪ D ∪ D′ carries one map g (the local inverse at a′ is the same branch, because P_{m₀+T} touches a′ in the same sector and f^T is one-to-one on it).

*The test of (H).* [`depth_check.py`](depth_check.py)` 150 3 80 <copy>`, the six kinds of copies side by side (33 s). Γ = cycle(α) ∪ cycle(β) (cycle(α) for p = 1); the least m ≤ 80 with at least 3 times n = pt in 𝒩_m in the second half of 4000 steps of R. No other cycle is used, and 0 may be recurrent.

| copy | p | c tested | renormalizable again, left out | m = 1 | the other values of m | fails |
|---|---|---|---|---|---|---|
| none | 1 | 2382 | 18 | 2368 | 3 to 7 | 0 |
| 2 | 2 | 2378 | 22 | 1661 | 3 to 17 | 0 |
| 3, satellite | 3 | 2373 | 27 | 1669 | 2 to 13 | 0 |
| 3, primitive | 3 | 2374 | 26 | 1651 | 4 to 28 | 0 |
| 4 | 4 | 2378 | 22 | 1635 | 3 to 21 | 0 |
| 2 ∗ 3 | 6 | 2378 | 22 | 1650 | 7 to 37 | 0 |

So m is not bounded by a function of p in the test, as one expects from the proof (m₀ depends on c). An older version of the script, which built all the pieces of the depth m, gave the same table on 1680 parameters with m ≤ 14 or 16. As in 8.10, a finite orbit does not prove that 𝒩_m is infinite.

**8.13 The case p = 1 without conditions** (2026-12-26; in Lean since update 217, `AlphaPuzzle.lean`; no human reader). Let Γ be the rays of one cycle, p ≥ 2 of them, at a repelling fixed point α, with 1 and 2.

**Lemma (J).** The closure of P_1(z_j) misses Γ for some j ≥ 1.

*Proof.* Suppose not. Let P_m(i) be the corner of depth m at the ray i (8.12). Two rays at α separate the corners, so two corners that meet are the same at all depths. So z_{j+1} is in P_1(σi) if z_j is in P_1(i).
c = z_1 is in P_1(i₁) ⊂ P_0(i₁) = f(P_1(i₀)) with σi₀ = i₁, so 0 ∈ P_1(i₀), and z_j ∈ P_1(σ^j i₀) for all j ≥ 0. *Then z_j ∈ P_n(σ^j i₀) for all n ≥ 1:* let this hold for n. z_{j+1} ∈ f(P_{n+1}(σ^j i₀)), so z_j or −z_j is in P_{n+1}(σ^j i₀).
If 0 ∉ P_1(σ^j i₀), then f is one-to-one there, and it is z_j. If 0 is in it, it is P_1(i₀); as z_1 ∈ P_n(i₁), 0 ∈ P_{n+1}(i₀) = P_{n+1}(0), which is symmetric. For j = p: z_p ∈ P_n(i₀) = P_n(0) for all n, against 2. ∎

So this replaces 4.4 and the use of V for p = 1. If 0 is recurrent, z_k ∈ P_{1+j}(0) for infinitely many k gives z_{k+j} ∈ P_1(z_j), so 3 holds; if not, (H).

**Theorem.** Lemma T holds at every c ∈ M that is not `AlphaRenormalizable`: for no cycle of at least two rays at a repelling fixed point is some z_n, n ≥ 1, in all P_N(0). No other hypothesis: a fixed point that is not repelling, and a critical orbit that falls on α, are earlier results;
the rays at α exist, because the ray 0 lands at the other fixed point β, and every repelling fixed point has a periodic ray.

* The hypothesis is not empty: it holds at c = −2 (`not_alphaRenormalizable_neg_two`), since always c ∉ P_0(0). All parameters of `yoccoz_theorem.md` satisfy the hypotheses of `nonempty_parameterRealization_of_yoccoz_puzzle`, which are those of the old theorem without 3.
* The parameters of section 2, point 1 (3 fails and 0 is not recurrent) are now covered in the form 1 and 2; that a given one has 2 is not in Lean.
* Not proved: that `AlphaRenormalizable` is the same as "renormalizable" (classical, for parameters with repelling cycles).

**8.14 Every p, without renormalization theory** (2026-12-26, by an AI agent; no human reader; in Lean since update 218: `FDynTableauDepth.lean`, `YoccozSum.lean`, `RaySeparable.lean`).

**Theorem (K).** Let c ∈ M, and let Γ be finitely many periodic rays that land at repelling points, at least two at every point, with the conditions 1 and 2 of Theorem (C). Then Lemma T holds at c.

So 3, 3* and 3′ are not needed for any graph, and neither is (G): no good satellite, no cycle O_i, no quadratic-like map. The same proof works for saturated preperiodic rays. What is left of "finitely renormalizable" is only 2: *some* finite graph of rays separates every z_j, j ≥ 1, from 0.

*Proof.* By (H) there is m ≥ 1 with 𝒩_m infinite. If 0 is not recurrent for Γ: 3′. Let 0 be recurrent: every P_n(0) contains z_j with j as large as we like. We show 3* for this m: Σ w(q) over q ∈ 𝒩_m is infinite, where w(q) = 2^{−#{1 ≤ j ≤ q−e : z_j ∈ P_{q−j}(0)}} with a fixed e (this is `countS`).
Then Theorem (C) with 3* applies. This is the counting of Branner, Hubbard and Yoccoz for the rings P_p(0) ∖ P_{p+m}(0) in place of P_p(0) ∖ P_{p+1}(0).

*Notation.* V = P_p(0), V′ = P_{p+m}(0). N ≥ 1 is a **child time** of p, and q = p + N a **child**, if z_N ∈ V′ and z_j ∉ P_{q−j}(0) for 0 < j < N. p is **excellent** if no z_j, j ≥ 1, is in V ∖ V′. *Shadow rule* (`RuleT`): z_i ∈ P_s(0), t ≤ s implies P_{s−t}(z_{i+t}) = P_{s−t}(z_t).
By 2 there is p₀ ≥ 1 with **z_r ∉ P_{p₀}(0) for 0 < r < m**. This is the only new point against m = 1. Let p ≥ p₀.

*(A) Preimages.* Let z_j ∉ P_{q−j}(0) for 0 < j < N, q = p + N; z_N ∈ P_e(0), e ≥ p; w = z_i ∈ P_q(0), and z_{i+N} ∈ P_e(0). Then w ∈ P_{e+N}(0). *(f^{N−1} is one-to-one on P_{q−1}(c), so f(w) and c are in one piece of depth e+N−1; its preimage is P_{e+N}(0).)* From `RuleA`, by induction on e.

*(B) The first return N₁ to V′ is a child time.* Let 0 < j < N₁ and z_j ∈ P_{p+N₁−j}(0). If N₁ − j ≥ m, then z_j ∈ V′, against the choice of N₁. If r = N₁ − j < m, then by the shadow rule z_r ∈ P_p(z_{N₁}) = P_p(0), against p ≥ p₀.

*(C) Children.*
* w(q) ≥ w(p)/2: for j < N nothing is counted, j = N counts one, and for j > N the shadow rule gives the count of p.
* A child has one parent: if p + N = p′ + N′ and N < N′, then z_N ∈ P_p(0) = P_{q−N}(0), against the condition for N′.
* If p ∈ 𝒩_m, then q ∈ 𝒩_m: z_N ∈ P_{p+m}(0) gives P_m(z_{N+p}) = P_m(z_p).
* If p is excellent, so is q: let z_i ∈ P_q(0). Then z_{i+N} ∈ P_p(z_N) = V, so it is in V′, and (A) with e = p + m gives z_i ∈ P_{q+m}(0).

*(D) If the child q = p + N, N = N₁, is not excellent, p has a second child.* Let j ≥ 1 be least with z_j ∈ P_q(0) ∖ P_{q+m}(0). By the shadow rule z_{j+N} ∈ V, and by (A) z_{j+N} ∉ V′. Let t > j be the first time after j with z_t ∈ V′.
* *t > j + N.* Let 0 < i < N and z_{j+i} ∈ V′. If N − i ≥ m, then z_i ∈ V′ by the shadow rule, against the choice of N. If r = N − i < m, then z_i ∈ P_{p+r}(0), so z_N ∈ P_p(z_r), so z_r ∈ V, against p ≥ p₀.
* *(∗) t − j − N is not in (0, m), if z_{j+N} ∈ P_{p+r}(0) with r = t − j − N:* else z_t ∈ P_p(z_r), so z_r ∈ V.
* Let i < t be the largest i ≥ 0 with z_i ∈ P_{p+t−i}(0) (i = 0 is allowed), and s = t − i. Then z_l ∉ P_{p+s−l}(0) for 0 < l < s, by the shadow rule and the choice of i.
* *i ≤ j:* let j < i < t. If t − i ≥ m, then z_i ∈ V′, against the choice of t; if r = t − i < m, then z_r ∈ P_p(z_t) = V. Contradiction.
* *i ≠ j:* else z_j ∈ P_{p+t−j}(0). If t − j ≥ N + m, then z_j ∈ P_{q+m}(0), a contradiction. If t − j = N + r, 0 < r < m, then z_{j+N} ∈ P_{p+r}(z_N) = P_{p+r}(0), against (∗).
* *i = 0:* suppose 0 < i < j, and let j′ = j − i. Then z_j ∈ P_{p+t−j}(z_{j′}), and t − j > N, so z_{j′} ∈ P_q(0). As j′ < j, z_{j′} ∈ P_{q+m}(0). If t − j ≥ N + m, then z_j ∈ P_{q+m}(0), a contradiction. If t − j = N + r, 0 < r < m, then z_j ∈ P_{q+r}(0), so z_{j+N} ∈ P_{p+r}(0), against (∗).

So i = 0 and s = t: t is a child time, and t > N.

*(E) If p is excellent, it has two children.* All visits to V are in V′, so t is a child time if t is a return to V and no return t′ < t has z_{t′} ∈ P_{p+t−t′}(0). Let N be the first return, and suppose that it is the only child time. *Claim: for all k ≥ 1 the first k returns are N, 2N, …, kN, and z_N ∈ P_{p+(k−1)N}(0).* Then z_N is in all P_n(0), against 2.
* k = 1 is clear. Let the claim hold for k, and let t be the next return. As t is no child time, there is 1 ≤ i ≤ k with z_{iN} ∈ P_{p+s}(0), s = t − iN. So up to the time s the returns of z_{iN} are those of 0. Those of z_{iN} are N, …, (k−i)N, s; those of 0 are the multiples of N up to kN ≥ (k−i+1)N. So s = (k−i+1)N and t = (k+1)N.
* Let V_a = P_{p+aN}(0). z_{iN} ∈ V_{k−i+1}. By the claim and the shadow rule z_{aN} ∈ V_{k−a} ⊆ V_1 for a ≤ k − 1. So (A) with w = z_{(i−1)N}, e = p + (k−i+1)N gives z_{(i−1)N} ∈ V_{k−i+2} for i ≥ 2 (z_N ∈ V_{k−1} ⊆ P_e(0)). After i − 1 steps z_N ∈ V_k. ∎(E)

*The end.* Take p ∈ 𝒩_m, p ≥ p₀. If some p ∈ 𝒩_m, p ≥ p₀, is excellent, all its descendants are excellent and in 𝒩_m, and each has two children by (E). If none is, each has two children by (D), as its first child is in 𝒩_m and not excellent.
The children are different and have one parent, and the weight of a generation does not go down by (C). So the sum over 𝒩_m is infinite (`tsum_modulus_eq_top_of_binary_family`). ∎

**What follows.** Call c *ray-separable* if some finite graph Γ as in (K) satisfies 2. Then **Lemma T holds at every ray-separable c ∈ M**: if a cycle is not repelling, or 0 falls on a repelling cycle, this is known; else 1 holds, and (K) applies.
* This contains 8.13 (one cycle of rays at α), Proposition (I), and for real c update 215 up to the translation of "renormalizable".
* Classically every finitely renormalizable c with repelling cycles, whose 0 does not fall on a cycle, is ray-separable: cycle(α) ∪ cycle(β) of the last renormalization, by (R1), (R2), (R4) and 4.1. **This is now the only place where the theory of renormalization enters**, and it is only a translation of the hypothesis.
* c that is not ray-separable (infinitely renormalizable, classically) is out of reach of this method.

*Where an error is most likely:* (D), the cases with r < m. They are the only difference from the proof for m = 1, which is in Lean (`tableau_second_child_of_witness`).

*The test.* [`tableau_depth_check.py`](tableau_depth_check.py)` 40 3 <copy>`, the six kinds of copies side by side (39 s): Γ = cycle(α) ∪ cycle(β), m the least depth of 8.12, all depths below 240. Of 3840 parameters 33 are renormalizable again and 217 reached the cut-off (some z_j in P_240(0)); **3590 were tested, 899 of them with m ≥ 2, and no statement failed**:

| statement | cases |
|---|---|
| (B) the first return is a child time | 81859 |
| (C) weight, and one parent | 268208 each |
| (C) a child of an excellent p is excellent | 220723 |
| (C) a child of p ∈ 𝒩_m is in 𝒩_m | 17915 |
| (D) a second child not later than t | 3447 |
| (E) a second child not later than the return number ⌊h/N⌋ + 2, h the number of n with z_N ∈ P_n(0) | 48231 |

The divergence of the sum is not tested: only finitely many depths are seen.

*The proof in Lean (update 218)* follows this text; no statement had to be corrected. Differences:

* (D): i need not be the largest one. For every 0 < i < t with z_i ∈ P_{p+t−i}(0) the three cases give a contradiction directly.
* (E): the claim is kept as "for 0 < i ≤ kN, z_i ∈ V if and only if N divides i, and z_N ∈ P_{p+(k−1)N}(0)".
* `exists_divergent_count` is now stated for every m; the genuine rings are the case m = 1, so the old counting with `Strict` is no longer used in the parameter plane.
* `RaySeparable` does not ask that the landing points are repelling or that 0 is in all the domains: both failures are earlier results.
* New: `raySeparable_of_not_alphaRenormalizable` (with repelling fixed points), and from it c = −2.

*Searched (2026-12-26):* Mathlib and Tau Ceti have no puzzle and no critical tableau by name ("tableau" there means Young tableaux); used from the repository: `tsum_modulus_eq_top_of_binary_family`.

## 9. Section 8 in Lean

Decided by the owner on 2026-12-26: first p = 1, then every finitely renormalizable real c.

| step | content | where |
|---|---|---|
| E1, **done** (214) | the system of all rays at finitely many real cycles, without their angles; cuts at every depth; Lemma T from the order on the line | new `RealCycleGraph.lean`: `exists_realSystem`, `RealSystem.not_mem_piece`, `parameterRealization_of_real_cycles` |
| E2, **done** (214) | 8.1 for p = 1: f(t) = t² − a − a², the branch ψ, ψ^m → −a | new `RealNotRenormalizable.lean`: `CoreData`, `psiR`, `tendsto_iter` |
| E3, **done** (214) | 8.3 to 8.5: a limit point in (−a, a), the cycles, the two cases | `exists_clust`, `exists_cyc`, `good_inner`, `good_outer`, `good_center`, `good` |
| E4, **done** (214) | 8.6 | `RealRenormalizable`, `exists_cut_of_not_renormalizable` |
| E5, **done** (214) | the theorem for p = 1, and without the hypothesis on the cycles | `nonempty_parameterRealization_of_real_not_renormalizable`, `nonempty_parameterRealization_of_not_realRenormalizable` |
| E6, **done** (215) | every finitely renormalizable real c: E2 to E4 for Q = ±f^p on the last interval | new `RealCoreMap.lean` (`CoreMap`, `CoreMap.good`: E2 and E3 for an abstract map) and `RealFinitelyRenormalizable.lean` (`RestrictiveInterval`, `exists_coreMap`, `exists_cut`, `nonempty_parameterRealization_of_realFinitelyRenormalizable`); `RealNotRenormalizable.lean` is now the corollary p = 1 |

**Changes to the proof on paper.**

* *`hf` of `RealSystem.parameterRealization_and_repelling` is stronger than the condition 2* and does not follow directly from 8.6: it asks for a separation by ±Γ at depth 1, but a point s between 0 and z_j can fall on Γ after n steps while z_n and z_{n+j} are on one side of ±Γ (f^n folds the segment).
  So E1 has the cuts at every depth: the pair of rays at s, from `exists_lands_of_iterate`. The remark at the end of 8.9 is corrected by this.
* 8.5 (ii) uses the intermediate value theorem for f^k − ψ^m on each side of −y, in place of the inverse branch h and its fixed point. It needs only one point w near −y with f^k(w) > −a. The same lemma gives the cycles O_m of 8.3 (r = a, k = 2).
* In Case 1 the neighbours are not needed: u < v in Γ with no point of Γ in (−v, −u) suffice. In 8.5 (i) it is not needed that ω(0) is infinite.
* 8.6: Q^i(b) = ±b for the end b follows from f(Γ) ⊆ Γ alone; no accumulation argument.
* (F1) and (F3) are identities for a quadratic polynomial at p = 1. For E6 they need that the cycles are repelling, as in 8.1.

**Libraries searched (2026-12-26).** Mathlib: `Function.IsPeriodicPt`, `isFixedPt_of_tendsto_iterate`, `tendsto_atTop_ciInf`, `IsCompact.exists_mapClusterPt_of_frequently`, `intermediate_value_uIcc`, `Set.Finite.preimage'` (all used). Nothing on unimodal maps, kneading sequences or renormalization of
interval maps in Mathlib or Tau Ceti by name. From the repository: `exists_ray_lands_of_repelling`, `exists_lands_of_iterate`, `RealSystem`, `mandelbrot_real_slice`, `exists_cycle_continuation`, `mem_mandelbrot_of_attracting`, `nonempty_parameterRealization_of_falls_repelling`, `nonempty_parameterRealization_of_indifferent_cycle`.

**E6 (update 215).** `CoreData` of update 214 is replaced by the structure `CoreMap g ψ a B`, so the names `CoreData`, `psiR` and `exists_cut_of_not_renormalizable` in the rows E2 to E4 are now `CoreMap`, its argument ψ, and `exists_cut`.
The hypothesis is on the line only: the periods of the restrictive intervals are bounded (`RealFinitelyRenormalizable`). Changes to the proof on paper:

* *The return times that are not multiples of p* (8.6) need no argument of their own. `exists_cut` works with f and not with f^p: if 0 is not cut off, it gives a restrictive interval of the period i, the first return time. As f^i(0) ∈ (−a, a), i is not in
  1, …, p − 1 (the images of the interval are disjoint) and not p (|Q(0)| > a). So i > p, against the choice of p. That p divides i is not needed.
* (F1) and (F3) are one lemma (`lt_of_monotoneOn`): an increasing map with a fixed right end and only repelling fixed points on [s, r] satisfies h(s) < s.
* (F2): if x_2 ≤ a, then [−a, a] is restrictive of the period 2p. That the images are disjoint uses that f^k, k < p, is one-to-one on each half of the last interval (`RestrictiveInterval.abs_eq`).
* ψ is defined on the line as the inverse of an extension of Q² (`exists_inverse`), so its iterates need no domain.

Libraries searched: Mathlib has `StrictMono.orderIsoOfSurjective`, `hasDerivAt_iff_tendsto_slope`, `HasDerivAt.comp_ofReal`, `Nat.findGreatest` (all used); nothing on unimodal or renormalizable interval maps by name (as in update 214).

**What is left on the real line:** the infinitely renormalizable real c. There no finite set of rays suffices for the puzzle to separate the critical orbit from 0, so nothing here applies; the known proofs use complex bounds.
