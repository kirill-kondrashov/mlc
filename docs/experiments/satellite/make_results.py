import json
R = [
 {"entry": "R36", "verdict": "evidence against", "figures": ["r36_diameter_entropy.png"],
  "summary": "Real centres with kneading L R^(p-2) C: primitive Hubbard matrix, diameter D = p-2, lambda -> 2 (exact integer matrices, p <= 320), so D log lambda / log p ~ p log2/log p is unbounded; the right eigenvector distortion is 2^(p-2). Exhaustive over real centres p <= 18: this family gives the maximum."},
 {"entry": "R82", "verdict": "evidence for", "figures": ["r82_rotation_vs_k.png"],
  "summary": "146 satellite towers (q_i <= 89, k_i <= 512) plus 111 copy tips: T_i = q_i|alpha_i - p_i/q_i| <= 0.189 and Q_i >= 5.29 at every sampled level, independent of k_i (no k_i/q_i loss). Precision error < 1e-10. Only centres, Feigenbaum-type points and copy tips sampled."},
 {"entry": "R154", "verdict": "evidence for", "figures": ["validation_and_r154.png"],
  "summary": "Renormalizable analogue only: for model centres c_s the distance to the root of the next limb, in units of sin(pi p/q)/q^2, is about 6.2/q_{s+1}, the same at every level. So delta_0(P_0) is about 6.2/P_0, positive and level-independent. The virtual case (c outside M) was not tested."},
 {"entry": "g1-g3 (q-uniformity)", "verdict": "evidence for", "figures": ["r82_rotation_vs_k.png"],
  "summary": "Proxy only: the quotient-torus annulus of the dividing cycle at level i has q_i*modulus in [5.3, 550] and depends on q_i alone; earlier relative periods (up to 55) change it by at most 15%. This geometry is q-uniform; the flower and width constants themselves were not computed."},
 {"entry": "R77", "verdict": "inconclusive", "figures": [],
  "summary": "Not computed (needs the surgery map). Jung (math/0312279) describes Phi_A(M_1/2) as M_1/3 with a countable family of decorations cut off. If their attachment points accumulate at tail parameters, the image is not a neighbourhood there, so the literature leans towards no."},
 {"entry": "R123", "verdict": "inconclusive", "figures": [],
  "summary": "In the simplest analogue (the hull of the q rays at alpha, M = q) the shortest side is exactly 1/(2^q - 1), so l_min >= 1/M fails. The covering time is q+1 = O(p), however, so the budget itself is not refuted. Virtual-level hulls were not built."},
 {"entry": "R56", "verdict": "inconclusive", "figures": [],
  "summary": "Widths W_k of quadratic-like germs were not computed. The proxy (dividing-cycle torus moduli along towers of bounded type) converges level by level, e.g. Q -> 5.812 at Feigenbaum copy tips. This is consistent with W_{k+1} <= Delta_P W_k and inf W_k > 0, but does not test KL or non-pinching."},
 {"entry": "R4", "verdict": "inconclusive", "figures": [],
  "summary": "No faithful computable model: pseudo-Siegel flowers and geodesic dams have no computable definition here. Not tested."},
 {"entry": "R6", "verdict": "inconclusive", "figures": [],
  "summary": "W_bullet = W(V minus bush) could be computed with a finite-element solver, but W^ps needs the regularized flower, which has no computable definition. Not tested."},
 {"entry": "R66", "verdict": "inconclusive", "figures": [],
  "summary": "Dilatations of collar charts of virtual levels are not computable without the virtual-level construction (R99). Not tested."},
]
json.dump(R, open("results.json", "w"), indent=1)
for r in R: assert len(r["summary"].split()) <= 60, (r["entry"], len(r["summary"].split()))
