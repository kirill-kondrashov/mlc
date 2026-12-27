# Plan: the theorem of Yoccoz in the parameter plane

**Status: Y0 is done on paper: [`yoccoz_theorem_proof.md`](yoccoz_theorem_proof.md) (no independent reader). Y1 is in Lean (update 197), Y2 and Y3 too (update 198), Y4, Y5 and Y6 as well (update 199). THE PLAN IS FINISHED; read section 6, "Result".** The proof replaces the sketch of section 3; read the proof, not the sketch. The theorem is classical (Yoccoz; Hubbard, *Local connectivity of Julia sets and bifurcation loci*;
Milnor, *Local connectivity of Julia sets: expository lectures*, <https://arxiv.org/abs/math/9207220>, for the dynamical part). Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

## 1. The goal

**(A)** Lemma T at every c ∈ M such that, for the puzzle of the rays at the fixed point α:

1. at least two rays land at α, and α is repelling;
2. the orbit of 0 does not meet α (`0 ∈ domain N` for all N). If it does, c is a Misiurewicz parameter, and Lemma T is known;
3. no z_j = f^j(0), j ≥ 1, is in all the pieces P_n(0);
4. the orbit of 0 is not trapped (`¬ CriticalTrapped`): infinitely many critical rings are genuine annuli.

Classically these are the parameters that are not renormalizable, with all cycles repelling. **This is not proved, and it is not needed for (A).** *Corrected 2026-12-25:* if 3 fails, c is renormalizable, by the usual theory; but 4 can fail at a c that is not renormalizable and whose critical point is not recurrent ([`preperiodic_rays.md`](preperiodic_rays.md), section 2).

**(B)** later, not in this plan: the parameters that are finitely many times renormalizable. This needs the straightening or a puzzle adapted to the last level. After (B) Lemma T would be open only at infinitely renormalizable parameters, as in the literature.

## 2. What the repository has

* **The package `Yoccoz/` does not have the theorem.** Its `yoccoz_theorem` is vacuous: its `modulus` is a weighted area of finite total mass, so `NonRenormalizable c` is false for every c (`WT1.not_nonRenormalizable`). Use only its definitions (`fc`, `K`, `green_function`, `MandelbrotSet`).
* **The dynamical part is done** for the critical nest: `puzzle_shrinks_of_critical_orbit_single` (`Mlc/Foundations/FDynPuzzleSingle.lean`): under 1–4 a connected subset of ⋂ P_n(0) is a point. It uses the tableau (`FDynTableauComb.lean`) and extremal length of the curves that join the two boundaries (`ringMod`).
* The count of the descendants is abstract in the moduli: `tsum_modulus_eq_top_of_binary_family` (`FDynPuzzleTree.lean`) and `Tableau.tableau_tsum_modulus_top_good` need m p ≤ 2 · m q for a child q of p. They apply to any numbers m p, not only to moduli (checked).
* The ray datum at a fixed point: `exists_rayData` (`FDynRayDatum.lean`). It gives only the ray 0 at β (checked); for α use `exists_rayData_of_periodic_landing`.
* **The parameter plane:** Φ_M is conformal off M; rational parameter rays land; a pair of rational rays of one f_c on a repelling cycle gives a wake with its data over the whole wake (`exists_wake_of_landing_pair`, `PairAngles.data_of_mem_wake`, `Mlc/Research/PairTransfer.lean`); parts of M cut by wakes are connected (`isPreconnected_diff_of_frontier`);
  the interface is `nonempty_parameterRealization_of_openBasis`.
* **Missing:** the parameter pieces, and the transfer of moduli. `ParaTransfer` (`FDynParaTransfer.lean`) is only a hypothesis, and nothing constructs it.

## 3. The first idea for the transfer (replaced by the proof)

**The doubt at the end of this section is removed, not answered:** the number of the preimages is needed only for values outside K (section 0 of the proof).

One usual proof (Shishikura; Roesch) moves the annuli A_n(c) holomorphically and uses quasiconformal maps (the λ-lemma, not in the repository). *Corrected 2026-12-25:* Hubbard's proof of 1993 does not; it uses length and area ([`yoccoz_reading.md`](yoccoz_reading.md)). **Proposal: only one annulus moves, and only a cut-off function of it is needed.**

Let 𝒫_n be the parameter piece of depth n with c ∈ 𝒫_n: the c′ for which the critical value c′ is in the piece of f_{c′} with the angles of P_n(c). Let n be a depth such that f^k maps the ring P_n(c) ∖ P_{n+1}(c) onto a genuine ring P_N(x) ∖ P_{N+1}(x) of a fixed depth N, with the degree D_n.
There are finitely many rings of the depth N, so fix one. Put F_n(c′) = f_{c′}^k(c′).

* The set E = ⋂ cl 𝒫_n is compact, and over a neighbourhood O of E the two pieces of the depths N, N + 1 move continuously. Choose finitely many discs B_i that cover E and functions u_i(z), equal to 0 near the inner piece and to 1 off the outer piece for all c′ ∈ B_i. With a partition of unity let u(c′, z) = Σ χ_i(c′) u_i(z): a C¹ function, with the same property for every c′.
* Let U(c′) = u(c′, F_n(c′)) on the ring 𝒫_n ∖ 𝒫_{n+1}. It goes from 1 to 0 between the two boundaries, so |∇U| is a metric in which every joining curve has length ≥ 1. So the modulus of the parameter ring is at least 1/∫|∇U|².
* |∇U| ≤ C(1 + |F_n′|) where u is not constant, and ∫|F_n′|² over the points with F_n in a bounded set is at most (area) × (number of preimages). If F_n takes each value at most D_n times, ∫|∇U|² ≤ C′(1 + D_n) ≤ 2C′D_n, **with C′ independent of n**.
* So the moduli of the parameter rings are at least const/D_n, and Σ 1/D_n = ∞ is the count of the tableau with m p = 1/D_p. Then E is one point, by the argument that is used for the dynamical pieces.

**The step to doubt: F_n takes each value at most D_n times.** Sketch: for a value on an exterior coordinate, Φ_M(c′)^{2^k} = w, the solutions in 𝒫_n are counted by angles, and the number is the dynamical one, D_n. Then use the argument principle: the number of solutions of F_n(c′) = s(c′) does not change when the section s moves without
meeting the boundary values. This is needed only for values between the inner and the outer piece. *Not checked:* the boundary of 𝒫_n at the landing points, and that a fixed value z can be moved to an exterior section for all c′ at once.

## 4. Steps

The sections are those of [`yoccoz_theorem_proof.md`](yoccoz_theorem_proof.md).

| step | content | section | size (guess) | risk |
|---|---|---|---|---|
| Y0 | the proof on paper: **done** | all | – | – |
| Y1 | the local estimate (`energy_box`) and the end (`subsingleton_of_small_energy`): **done, update 197** | 1, 6 | 570 lines | – |
| Y2 | Γ_{c′} moves continuously over 𝒲; 𝒯_N is open; Q_n, 𝒫_n: **done, update 198**; the inner pieces are open and closed in 𝒯_1: moved to Y4 | 2, 5 | 1000 lines | – |
| Y3 | the count outside K: the angles of 𝒫_n are angles of P_n(c), and the degree of f_c^{n−N} on P_n(c): **done, update 198** | 3 | 900 lines | – |
| Y4 | the estimate over a compact set, the inner pieces, the functions V_n: **done, update 199** | 4, 5 | 1150 lines | – |
| Y5 | Σ 1/D_n = ∞: **done, update 199** | 6 | 135 lines | – |
| Y6 | E = {c}, Lemma T: **done, update 199**; an example is not in Lean | 6, 7 | 850 lines | – |

**Order:** finished.

**Stop rules.**

* If a step of the proof fails, write down where in section 10 of the proof and ask the owner.
* Do not add an axiom. Do not state (A) with a hypothesis on the parameter plane: with `ParaTransfer` such a theorem exists already.

## 5. Not checked

The literature search was made on 2026-12-25: [`yoccoz_reading.md`](yoccoz_reading.md). The sizes are guesses. The admissibility of the example in section 8 of the proof is cited from the theory of Milnor and Thurston.

## 6. Result

`nonempty_parameterRealization_of_yoccoz` (`Mlc/Research/YoccozTheorem.lean`, update 199, standard axioms): Lemma T at every c ∈ M such that at least two rays of one cycle land at a repelling fixed point α, and in the puzzle of these rays the conditions 2–4 of section 1 hold. The statement has no hypothesis on the parameter plane.

**Not in Lean:**

* that these are the parameters that are not renormalizable, with all cycles repelling, and whose critical orbit does not fall on α (the classical translation);
* **(B)**, the parameters that are finitely many times renormalizable: the theorem for the rays at finitely many cycles is in Lean (update 204), an example is not; the plan is [`finitely_renormalizable.md`](finitely_renormalizable.md).

That some c satisfies the hypotheses is in Lean since update 200: c = −2, and uncountably many real c with an infinite critical orbit ([`yoccoz_example.md`](yoccoz_example.md)).

The proof has no human reader; a second reading by an AI agent is in [`yoccoz_reading.md`](yoccoz_reading.md). The files, in order: `YoccozStar`, `YoccozStarOut`, `YoccozStarWake`, `YoccozDepth`, `YoccozJoint`, `YoccozCount`, `YoccozEnergy`, `YoccozInner`, `YoccozCut`, `YoccozSum`, `YoccozTools`, `YoccozMean`, `YoccozPoint`, `YoccozTheorem`. Since updates 203 and 204 most proofs are stated for a family of graphs (`GraphFamily`, `GraphFamilyInner`); the star at α is an example.
