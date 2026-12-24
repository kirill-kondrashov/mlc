# Plan: the theorem of Yoccoz in the parameter plane

**Status: a plan, written 2026-12-24; nothing of it is in Lean yet.** The idea for the transfer (section 3) is a sketch without an independent reader. The theorem is classical (Yoccoz; Hubbard, *Local connectivity of Julia sets and bifurcation loci*;
Milnor, *Local connectivity of Julia sets: expository lectures*, <https://arxiv.org/abs/math/9207220>, for the dynamical part). Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

## 1. The goal

**(A)** Lemma T at every c ∈ M such that, for the puzzle of the rays at the fixed point α:

1. at least two rays land at α, and α is repelling;
2. the orbit of 0 does not meet α (`0 ∈ domain N` for all N). If it does, c is a Misiurewicz parameter, and Lemma T is known;
3. no z_j = f^j(0), j ≥ 1, is in all the pieces P_n(0);
4. the orbit of 0 is not trapped (`¬ CriticalTrapped`): infinitely many critical rings are genuine annuli.

Classically these are the parameters that are not renormalizable, with all cycles repelling. **This is not proved, and it is not needed for (A):** if 3 or 4 fails, c is renormalizable, by the usual theory.

**(B)** later, not in this plan: the parameters that are finitely many times renormalizable. This needs the straightening or a puzzle adapted to the last level. After (B) Lemma T would be open only at infinitely renormalizable parameters, as in the literature.

## 2. What the repository has

* **The package `Yoccoz/` does not have the theorem.** Its `yoccoz_theorem` is vacuous: its `modulus` is a weighted area of finite total mass, so `NonRenormalizable c` is false for every c (`WT1.not_nonRenormalizable`). Use only its definitions (`fc`, `K`, `green_function`, `MandelbrotSet`).
* **The dynamical part is done** for the critical nest: `puzzle_shrinks_of_critical_orbit_single` (`Mlc/Foundations/FDynPuzzleSingle.lean`): under 1–4 a connected subset of ⋂ P_n(0) is a point. It uses the tableau (`FDynTableauComb.lean`) and extremal length of the curves that join the two boundaries (`ringMod`).
* The count of the descendants is abstract in the moduli: `tsum_modulus_eq_top_of_binary_family` (`FDynPuzzleTree.lean`) and `Tableau.tableau_tsum_modulus_top_good` need m p ≤ 2 · m q for a child q of p. *To check:* that they apply to numbers m p that are not moduli.
* The ray datum at a fixed point: `exists_rayData` (`FDynRayDatum.lean`). *To check:* that it gives α with all its rays, not only the ray 0 at β.
* **The parameter plane:** Φ_M is conformal off M; rational parameter rays land; a pair of rational rays of one f_c on a repelling cycle gives a wake with its data over the whole wake (`exists_wake_of_landing_pair`, `PairAngles.data_of_mem_wake`, `Mlc/Research/PairTransfer.lean`); parts of M cut by wakes are connected (`isPreconnected_diff_of_frontier`);
  the interface is `nonempty_parameterRealization_of_openBasis`.
* **Missing:** the parameter pieces, and the transfer of moduli. `ParaTransfer` (`FDynParaTransfer.lean`) is only a hypothesis, and nothing constructs it.

## 3. The idea for the transfer: energy, no holomorphic motions

The usual proof moves the annuli A_n(c) holomorphically and uses quasiconformal maps (the λ-lemma, not in the repository). **Proposal: only one annulus moves, and only a cut-off function of it is needed.**

Let 𝒫_n be the parameter piece of depth n with c ∈ 𝒫_n: the c′ for which the critical value c′ is in the piece of f_{c′} with the angles of P_n(c). Let n be a depth such that f^k maps the ring P_n(c) ∖ P_{n+1}(c) onto a genuine ring P_N(x) ∖ P_{N+1}(x) of a fixed depth N, with the degree D_n.
There are finitely many rings of the depth N, so fix one. Put F_n(c′) = f_{c′}^k(c′).

* The set E = ⋂ cl 𝒫_n is compact, and over a neighbourhood O of E the two pieces of the depths N, N + 1 move continuously. Choose finitely many discs B_i that cover E and functions u_i(z), equal to 0 near the inner piece and to 1 off the outer piece for all c′ ∈ B_i. With a partition of unity let u(c′, z) = Σ χ_i(c′) u_i(z): a C¹ function, with the same property for every c′.
* Let U(c′) = u(c′, F_n(c′)) on the ring 𝒫_n ∖ 𝒫_{n+1}. It goes from 1 to 0 between the two boundaries, so |∇U| is a metric in which every joining curve has length ≥ 1. So the modulus of the parameter ring is at least 1/∫|∇U|².
* |∇U| ≤ C(1 + |F_n′|) where u is not constant, and ∫|F_n′|² over the points with F_n in a bounded set is at most (area) × (number of preimages). If F_n takes each value at most D_n times, ∫|∇U|² ≤ C′(1 + D_n) ≤ 2C′D_n, **with C′ independent of n**.
* So the moduli of the parameter rings are at least const/D_n, and Σ 1/D_n = ∞ is the count of the tableau with m p = 1/D_p. Then E is one point, by the argument that is used for the dynamical pieces.

**The step to doubt: F_n takes each value at most D_n times.** Sketch: for a value on an exterior coordinate, Φ_M(c′)^{2^k} = w, the solutions in 𝒫_n are counted by angles, and the number is the dynamical one, D_n. Then use the argument principle: the number of solutions of F_n(c′) = s(c′) does not change when the section s moves without
meeting the boundary values. This is needed only for values between the inner and the outer piece. *Not checked:* the boundary of 𝒫_n at the landing points, and that a fixed value z can be moved to an exterior section for all c′ at once.

## 4. Steps

| step | content | size (guess) | risk |
|---|---|---|---|
| Y0 | on paper: section 3 in full, above all the bound D_n; the two points "to check" in section 2; one c with an infinite critical orbit that satisfies 1–4, so that (A) is not vacuous | – | **high** |
| Y1 | the energy estimate: F holomorphic with at most D preimages, u as above, gives extremal length ≥ 1/(C(1 + D)); a statement without puzzles | 250 lines | low |
| Y2 | the parameter pieces 𝒫_n: cut by the finitely many wakes of the pairs that fall on α; they are nested, 𝒫_n ∩ M is connected, and c ∈ 𝒫_n is an inner point | 700 lines | middle |
| Y3 | the pieces of a fixed depth N are stable over O; the function u | 400 lines | middle |
| Y4 | F_n takes each value at most D_n times | 500 lines | **high** |
| Y5 | Σ 1/D_n = ∞ from the tableau (recurrent), or D_n bounded for infinitely many n (not recurrent) | 300 lines | middle |
| Y6 | E = {c}, small connected neighbourhoods, Lemma T; registration | 300 lines | low |

**Order:** Y0 first and completely. Then Y1 and Y4, as they decide the plan; then Y2, Y3, Y5, Y6.

**Stop rules.**

* If the bound D_n fails on paper in Y0, write down where. The alternative is the usual proof with holomorphic motions; this is a much larger plan, and the owner decides.
* If Y4 is not in Lean after two sessions, stop and register Y1 and Y2 alone.
* Do not add an axiom. Do not state (A) with a hypothesis on the parameter plane: with `ParaTransfer` such a theorem exists already.

## 5. Not checked

No literature search for the idea of section 3 was made; it may be known. The sizes are guesses. The statements of section 2 were read in the sources (file headers and the statements that are named), but no new Lean code was tried.
