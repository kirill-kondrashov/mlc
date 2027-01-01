# The Covering Lemma, in Lean, without the external project

**The goal (the owner, 2026-12-27):** a proof of the necklace statement that uses neither the code of Kurik nor the results of Jaswal, from general facts, with Mathlib and Tau Ceti wherever they have what is needed. The target is `DetachedLink` (`MlcUnconditional/Detached.lean`).
The Covering Lemma of Kahn and Lyubich (Annals 2009) is the first general tool. It does not close the links by itself. No promise is made on the rest: it is open mathematics.

**Source:** K. Drach, *A hyperbolic area proof of the Kahn–Lyubich Covering Lemma and its generalization* ([arXiv:2611.17326](https://arxiv.org/abs/2611.17326), read in full on 2026-12-27). The plan below changes four steps so that harmonic functions, level curves and hyperbolic convexity are not needed.
The changes are on paper only, except where the table says "Lean". The constants are worse than in the paper.

**Rule:** the files of this line import only Mathlib, Tau Ceti and `Mlc`. `scripts/proof_size.lean` must show no line `external/MLC`.

## The statement

`cap(K, U)` is the infimum of `∫ |∇h|²` over `C¹` functions `h : U → [0, 1]` with compact support in `U` and `h = 1` on `K`; it is `1 / mod(U ∖ K)`. Let `f : U → V` have degree `D`, let `f : Λ' → B'` and `f : Λ → B` be proper, the first one of degree `d`. With

    X = cap(Λ, U),   W = cap(B, V),   W' = cap(B, B')

the aim is `X² ≤ C d² · W' · (W + C(D)) + C`, with an absolute constant `C`. For `W' ≤ X/η` and `X` large with respect to `D` this gives `X ≤ (C d²/η) · W`, which is the lemma.

## The steps

| | In the paper | Here | State |
|---|---|---|---|
| 1 | Lemma 4: the hyperbolic area of `{h > t}` is at most `cap / t`, for the harmonic `h` | **Hardy's inequality** in the half plane, `∫ v²/y² ≤ 4 ∫ \|∇v\|²`, for every test function; so the area of `{v ≥ t}` is at most `4 E(v) / t²` | **Lean**: `CoveringHardy.lean`, `hardy`, `area_le_energy` |
| 2 | Lemma 3 and the co-area formula: a short closed curve around `Λ` bounds `cap(Λ, U)` by its length | Dyadic tiles `2^j([k, k+1] × [1, 2])`. If many tiles meet the outer boundary of `{u > t}` for most `t`, then on many circles around the tiles `u` takes all these values, so `∫ \|∇u\|/y` is large. If few, the maximum of few bump functions is a test function | **Lean**: `CoveringRing.lean`, `exists_ring`: `E(h) ≤ C (1 + (b − a)⁻¹ ∫_{a<u<b} \|∇u\|/y)` with an absolute constant, for `u ≥ b` on a connected `Λ`; with discs in place of tiles, and `θ(∑ φ_i)` in place of the maximum (`CoveringDiscs`, `CoveringLevel`, `CoveringCircles`, `CoveringBumps`) |
| 3 | Lemmas 2 and 5: a puncture adds at most `2π` to the hyperbolic area; so `Area_U(E) ≤ d · Area_V(f(E)) + 2πdD` | For `f(z) = az + b − ∑ c_j/(z − ξ_j)` on the half plane, `Im f / Im z = a + ∑ c_j/\|z − ξ_j\|²`. The difference of the two densities is a sum over pairs `i < j`, and each pair is the spherical area of a Möbius map, at most `π`. So the gain is at most `C D²` | **Lean**: `CoveringGain.lean`, `area_gain` (the identity has no logarithms: `P² − \|∑ g_k²\|² = ∑ 2 Im(g_k ḡ_l)²`); `CoveringArea.lean`, `area_le_of_multiplicity`: `area(E) ≤ d · area(F) + 2π(n+1)²` |
| 4 | The maximum principle, `v ≥ b` | the product `b · v`: its energy is at most `2 (W + W')`, and `{bv > 1/2} ⊂ {v > 1/2}` | **Lean**: `CoveringLemma.lean`, `energy_mul_le`, `energy_pull_le` |
| 5a | Assembly | The same, by Cauchy and Schwarz, for the explicit maps of step 3: `X ≤ C (1 + d √((W + W') (W + (n+1)²)))`, and from it `X ≤ C d² W / η` | **Lean**: `CoveringLemma.lean`, `exists_test`, `covering` |
| 5b | General domains |  every proper holomorphic self-map of the half plane has the form of step 3 (finite Blaschke products; Tau Ceti has `Analysis/Complex/Conformal/BlaschkeProduct.lean`) and the general domains by the Riemann map | **Lean**: `FiniteBlaschke.lean` (`Inner.exists_blaschke`, own proof, no multiplicities), `RealRational.lean` (`exists_partial_fractions`), `ProperHalfPlane.lean` (`exists_ratMap`), `CoveringDomains.lean` (**`covering_proper`**) |

**All steps are done (2026-12-28): the Covering Lemma is in Lean** for proper holomorphic maps between domains conformal to the disc (`MLC.Covering.covering_proper`). In the same file: the Quasi-Additivity Law in such domains (`quasi_additivity_domain`). **Stop rule:** if a step is not closed in two sessions, write here why, and tell the owner the same day.

## What is searched for in the libraries

* Hardy's inequality in the half plane, hyperbolic area of plane domains, co-area for level curves of `C¹` functions in the plane, moduli of annuli as capacities: nothing in Mathlib. Tau Ceti has Dirichlet energy on Riemannian manifolds and a co-area file; not used, the language is far from ours.
* `integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable` (Mathlib) is used for the integration by parts in step 1.
