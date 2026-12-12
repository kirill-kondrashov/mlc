# Wave 3, agent `num`: numerical experiments on doubtful register entries

Numerics suggest, they do not prove. Core: `mand.py` (centres, roots, internal rays, cycle continuation; double or mpmath). Data in `*.json`.

**Validation.** Main-cardioid roots agree with e^{2πit}/2 − e^{4πit}/4 to 1e-16. The p/q-bulb diameter·q²/sin(πp/q) converges to 2.09 (1/q, q ≤ 100) and to 2.30 (Fibonacci p/q ≤ 34/89), which reproduces the known sin(πp/q)/q² scaling. Copy tips τ(−2) match known values: −1.5436890127 (1/2), −1.4303576 (1/2,1/2), −0.101096+0.956287i (1/3). Double and 34-digit runs differ by ≤ 2e-12 in α and ≤ 2e-11 in Q. The main error is sampling: only centres, Feigenbaum-type points and copy tips.

**R36: evidence against.** For real centres the Hubbard tree is [c, c²+c], and the transition matrix follows from the kneading sequence. They match numerically computed ones for p ≤ 9. Take the family with kneading L R^{p−2} C, the centres closest to −2. Its matrices are primitive (checked for p ≤ 320) and contain a chain of p−2 intervals near β, each with out-degree 1. So D = p−2 and λ → 2, which makes D·log λ/log p ≈ p·log2/log p unbounded. The right PF eigenvector distortion is 2^{p−2}. An exhaustive search over all real centres with p ≤ 18 finds this family as the maximiser. The "hub and long chain" occurs inside the Hubbard class. The matrices are exact integers, so this family looks like a hand-checkable counterexample to R36 as stated.

**R82: evidence for.** We computed 146 satellite towers (q_i ≤ 89, depth ≤ 10, k_i ≤ 512) and the tips of 111 copies. At each one we found the multiplier ρ_i of the level-i dividing cycle by continuation and set α_i = log ρ_i/2πi. Over all samples T_i = q_i|α_i − p_i/q_i| ≤ 0.189 and Q_i = q_i(−Im α_i)/|q_iα_i − p_i|² ≥ 5.29. This is slightly better than the level-1 PLY constants log2/π, π/log2, with no dependence on k_i (`r82_rotation_vs_k.png`). At tips of (1/a,1/b), Q_2 depends on b only (within 15%, a = 2…34): no CS loss k_i. Caveat: we did not cover all of M(⟨p_i/q_i⟩).

**g1–g3, q-uniformity (proxy): evidence for.** Q_i is q_i times the modulus of the maximal annulus in the quotient torus of the dividing cycle. It lies in [5.3, 550], governed by q_i alone. Flower and width constants were not computed.

**R154: evidence for (renormalizable analogue only).** For model centres c_s, the ratio |c_s − root of next limb| / (sin(πp/q)/q²) is about 6.2/q_{s+1}, identical for first steps 1/2, 1/5 and 1/21 (right panel of `validation_and_r154.png`). This suggests δ_0(P_0) ≈ 6.2/P_0 in copy units, uniform over levels. Virtual levels (c ∉ M) were not tested.

**R123: inconclusive.** In the simplest analogue, the hull of the q rays landing at α (M = q sides), the shortest side is exactly 1/(2^q−1), so "ℓ_min ≥ 1/M" fails exponentially. The covering time, however, is q+1 = O(p). The budget may hold, but the doubling estimate overshoots badly.

**R77: inconclusive (no computation).** Jung (math/0312279) describes the Branner–Douady image Φ_A(M_{1/2}) as M_{1/3} with a countable family of decorations cut off. If the attachment points accumulate at tail parameters, the image is no neighbourhood there, so the literature leans towards "no".

**R56: inconclusive.** Along bounded-type towers the proxy converges level by level (Q → 5.812 at Feigenbaum copy tips). Consistent with W_{k+1} ≤ Δ_P W_k, inf W_k > 0; KL and non-pinching untested.

**R4, R6, R66: inconclusive, not tested.** Flowers, dams, Ẑ and virtual-level collar charts have no computable definition; a modulus computed for them would be an artefact.

**Not done.** No finite-element or circle-packing moduli; the only modulus used is the exact flat-torus formula.

**R35: the diameter is trivial, the primitivity exponent is the quantity (real centres).** The diameter `D` of the transition graph (the largest shortest-path distance) is at most the number of states minus one, so `D ≤ 2p − 1` for every irreducible Hubbard matrix: the claim "diameter at most `C·p`" of the entry holds with no tree structure, and it does not improve on Wielandt's `O(p²)`, which bounds the *exponent of primitivity* (the least `N` with `A^N > 0`), a different quantity. The exponent is the one that controls the eigenvector distortion (`λ^exponent`). For the real centres of period `p ≤ 16` (all of them, `r35_exponent.py`) the largest exponent is `2p − 4` for odd `p` (kneading `L R L^{p−3} C`) and between `p + 3` and `p + 5` for even `p` (`p = 12, 14, 16`), so it grows linearly, not quadratically. The branch points of the entry do not exist for real centres (the tree is an interval), so the argument by a branch point cannot be the one that gives the linear exponent there. Complex centres are not covered: they need the Hubbard tree of a non-real center, which this script does not build. Together with R36 the finding is that the polynomial eigenvector distortion hoped for in the entry is false already for real centres (`2^{p−2}`), whatever the exponent.

