# A second reading of the proof of updates 199 and 204, and the literature

Written 2026-12-25. The reader is an AI agent (Claude) in a new session, not a mathematician: **the proof still has no human reader.**

## 1. Result

1. **No error was found** in [`yoccoz_theorem_proof.md`](yoccoz_theorem_proof.md). One sentence was missing (section 2).
2. **The statements in Lean say what the plans say** (section 3).
3. **The strategy is not new.** Hubbard's text of 1993 already has a transfer to the parameter plane without holomorphic motions and without quasiconformal maps, and a sketch of the finitely renormalizable case
   without straightening, by a larger graph. The plans said that the usual proof needs both; this was wrong and is corrected. The way the area is estimated here was not found in the literature (section 4).
4. **For the doubt about condition 3 of (B) there is a published remedy**, but it does not fit our theorem as it stands, and as written it seems to cover only one renormalization (section 5).

## 2. The proof on paper

| place | checked by hand | remark |
|---|---|---|
| Lemma 1 | yes | Δ(R² − r²)^k = 4k (R² − r²)^{k−2} (k r² − R²), so the choice of m is right; k ≥ 3 gives C² |
| section 2, Lemma 2 | yes | – |
| Lemma 3 | yes | the openness of X ∖ S was read, not proved again |
| Proposition 4 | yes | the radii fit: the disc of the radius R/2 about z₁ is in the box, and z is in the smaller disc |
| Lemma 5, V_n | yes | – |
| Lemma 6 | the non-recurrent case | the recurrent case was only read; it is in Lean in a simpler form |
| Proposition 8 | yes | the order of the choices is right: η, then C, then J. **Missing:** E is in the closures of the 𝒫_n, so "u = 1 on E′" needs that no point of E ∩ supp η is on the frontier of 𝒫_n for large n ∈ 𝒩. It follows from Lemma 5 and Lemma 2; the sentence is now in the text |
| section 7 | yes | – |

(B) has no proof text of its own; sections 2 to 3b of [`finitely_renormalizable.md`](finitely_renormalizable.md) were read as the list of the changes, and no contradiction was found. The proof of (B) is the Lean file.

## 3. The statements

* `#print axioms` for `nonempty_parameterRealization_of_yoccoz`, `nonempty_parameterRealization_of_rays` and `InnerFamily.exists_open_connected`: only `propext`, `Classical.choice`, `Quot.sound` (run on 2026-12-25).
* The hypotheses speak of f_c only; none is about the parameter plane.
* `ParameterRealization` alone hides what is proved. The proof gives more, `InnerFamily.exists_open_connected`: c has arbitrarily small open U with U ∩ M connected. A statement for readers should be this one.
* `PuzzleBase` allows any closed forward invariant Γ, but the two theorems build Γ from the rays, so this freedom is not used.
* "0 is in all the domains" says that the orbit of 0 does not meet Γ. "No f^j(0), j ≥ 1, is in all P_n(0)" says that the critical tableau is not periodic. Both agree with Hubbard's Proposition 11.1.

## 4. The literature on the transfer

| source | tool in the parameter plane |
|---|---|
| Hubbard 1993, *Local connectivity of Julia sets and bifurcation loci: three theorems of J.-C. Yoccoz*, sections 12 to 14, <https://pi.math.cornell.edu/~hubbard/Yoccoz.pdf> | **length and area, no holomorphic motion**; ideas credited to Douady and Faught. Yoccoz's own proof is "substantially different" (his words); it was not seen |
| Shishikura; Roesch, *Holomorphic motions and puzzles* (not seen); the argument as repeated in Petersen–Roesch, <https://arxiv.org/abs/2107.09407>, section 9 | a holomorphic motion of one annulus, lifted with the same dilatation |
| Lyubich, <https://arxiv.org/abs/math/9606219> | holomorphic motions, transversally quasiconformal |
| Kahn, <https://arxiv.org/abs/math/9812164>, section 4.1 | no annuli in the parameter plane: the Julia set is removable, so the combinatorics determine c |
| Avila–Kahn–Lyubich–Shen, <https://webusers.imj-prg.fr/%7Eartur.avila/akls.pdf> | rigidity; finitely renormalizable maps by straightening |

**Hubbard's Proposition 13.2 against ours.** The same: one estimate with a constant that does not depend on the depth; the map c ↦ f_c^k(c); the area of a parameter annulus is at most C times the degree, so its modulus is at least C′/degree; then the divergence of the tableau.
Also the same difficulty: he does not know whether c ↦ f_c^k(c) is injective near the points of M on the frontier of the piece, so the area is not bounded by a count.

* **He** restricts the metric |d log(f_c^k(c) − α_c)| to a measurable section, on which the map is injective, and uses the metric of log Φ_M elsewhere.
* **Here** the energy of the whole map is bounded: the count is made outside K only, and Lemma 1 carries it over K. There are no annuli and no curves in the parameter plane, but functions with small energy (Lemma 7).

So Lemma 1 with Lemma 3 is another way through the same step. The searches (Dirichlet energy, capacity, cut-off, extremal length, with parapuzzle and Yoccoz) did not find it; this is no proof that it is new. No other formalization of the theorem was found.

## 5. Condition 3 of (B): Hubbard's graph

Hubbard, sections 11 and 14.3, also keeps f and changes the graph. Let α_Q be the α-fixed point of the last renormalization and α_P the one of f. His graph is Θ′ ∪ Θ″: Θ′ is the rays at the cycle of α_Q, and Θ″ is f^{−l}(the rays at α_P), with l so large that Θ″ separates the star next to the
critical value from the other stars of Θ′. This is the remedy for the doubt of section 3 of `finitely_renormalizable.md`: a piece of depth 1 can no longer touch another star. Both places are sketches in his text ("leave to the reader", "only sketching the arguments").

* **It does not fit `nonempty_parameterRealization_of_rays`.** For l ≥ 1 the graph has preperiodic rays, and it contains α_P and −α_P. So σ^[p] = id fails, and so does Γ ∩ −Γ = ∅ (`InnerFamily.disj`).
* **More than one renormalization (argument by hand, not in Hubbard):** let K₁ be the small Julia set of the first renormalization. The rays at the preimages of α_P do not separate K₁: if it is primitive, K₁ contains none of these points; if it is satellite, they are preimages of the β-fixed point of the
  renormalization, and these do not cut K₁. If f is twice renormalizable, K₁ contains at least two points of the cycle of α_Q, so no l exists. The remedy should be to add the preimages of the α-fixed points of all the levels before the last. *Not checked.*
* Kozlovski and van Strien, <https://arxiv.org/abs/math/0609710>, section 2.1, choose the rays at the separating fixed points of an iterate, for polynomials of any degree. They work in the dynamical plane only.

## 6. What follows

* The next mathematical step for (B): preperiodic rays in the graph. **Done on paper on 2026-12-25: [`preperiodic_rays.md`](preperiodic_rays.md).** `disj` and `hper` are not needed. The graph that works there has the preimages of the rays at the *inner* cycle, not at the outer one as in section 5.
* The docstrings of `Mlc/Research/YoccozTheorem.lean` and `RaySystemTheorem.lean`, and Q42 in `docs/programme/questions.json`, cite sections 13 and 14.3 of Hubbard since update 207.

## 7. The classical translation of the hypotheses (update 207, 2026-12-25)

Classically the hypotheses 1 and 2 of update 199 say: every cycle is repelling, c is not renormalizable, and the critical orbit does not fall on α. *Corrected on the same day:* hypothesis 3 is an extra condition. It can fail if the critical point is not recurrent; an example is in section 2 of [`preperiodic_rays.md`](preperiodic_rays.md).

* **Done:** hypotheses 1 and 2 imply that every cycle is repelling (`GraphFamily.allCyclesRepelling` in `Mlc/Research/CyclesRepelling.lean`), for the puzzle at α and for the rays at finitely many repelling cycles. Hypothesis 3 is not used.
  The case of equality in the lemma of Schwarz is not needed, nor that the pieces are simply connected: some iterates of the inverse branch converge to the identity (`exists_iterates_tendsto_id` in `Mlc/Foundations/FDynSelfMap.lean`).
* **Searched:** Tau Ceti has `TauCeti.montel` (used) and the equality case in the disc (`SchwarzPick/Rigidity.lean`, not needed); Cartan's uniqueness theorem was not found in Tau Ceti or Mathlib.
* **Not done:** (a) if some f^j(0), j ≥ 1, is in all P_n(0), then c is renormalizable, and the converse; there is no definition of a quadratic-like restriction for this puzzle in Lean. (b) *Answered on paper:* hypothesis 3 does not follow from the others; a weaker one (pieces of a depth m in place of 1) replaces it if the critical point is not recurrent.
