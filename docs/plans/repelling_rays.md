# Plan: every repelling periodic point is the landing point of a periodic ray (question Q39, last hypothesis)

**Done in update 179**; see "Result" at the end. The text between is the plan as it was. Branch `lemma_t_misiurewicz`, after update 178. Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

**Goal.** Let c ∈ M, f = f_c, f^q(z) = z, |(f^q)'(z)| > 1. Then there are θ and m ≥ 1 with 2^m θ ≡ θ (mod 1) such that the dynamical ray θ lands at z.

**Corollary.** If f^k(c) falls on a repelling cycle, a rational ray lands at c, so Lemma T holds at c without a hypothesis on rays. This is the wording of Q39, so Q39 is closed.
It does not close Lemma T: these parameters are countable.

**Status of the proof.** The theorem is classical (Douady; Milnor, *Dynamics in One Complex Variable*, §18). The proof below is written for this repository: no hyperbolic metric, no linearization, no subharmonic
functions. It is checked by its author only (an AI agent). The circle inequality of R2 is proved in Lean and R2 is tested numerically, see "Feasibility".

## Feasibility (checked 2026-12-23)

**Verdict: worth doing, one session with the stop rule below.** The check follows the working rules in J. Shallit, *LLM's and Combinatorics on Words*, <https://cs.uwaterloo.ca/~shallit/Talks/llm.pdf>: a report in three passes
(slides 21–23), a search for prior work and for a simpler proof (slide 20), simple examples and checkable steps in Lean (slide 16), no long empirical runs (slide 31).

1. *Correctness.* The steps were read again; no gap found. The step with the highest risk was tried first: **the circle inequality of R2 is proved in Lean**, `le_circleAverage` in
   [`repelling_rays_probe.lean`](repelling_rays_probe.lean) (127 lines, standard axioms, no `sorry`). What is left of R2 is the integration over the radius.
   The inequality M(r) ≤ a·M(2r) and the bound 4 for the sum of the a's were tested on a grid at 8 repelling points (c = −2, i, −1, 0.2, x₁, the rabbit), 8 scales each
   ([`repelling_rays_tract.py`](repelling_rays_tract.py)): the ratio M(r)/(a·M(2r)) is at most 0.27, the sum at most 4.00. It finds the 3 and 2 tracts at α of the rabbit and the basilica; where K has no interior the grid
   does not separate the tracts, so there the test says little. This tests R2, not R3–R5.
2. *Value.* The theorem is classical and nothing here is new mathematics; the gain is the formalization. It removes the last hypothesis of Q39. It holds for every c ∈ M, so it is also an input for Q36 (Yoccoz inequality), which
   starts from the rays that land at the repelling fixed point α. It does **not** close Lemma T, and it does not count as progress on MLC itself.
3. *Prior work.* The converse landing theorem is due to Douady and Yoccoz (repelling or parabolic points); see Milnor's lectures <https://arxiv.org/abs/math/9201272>, and Petersen–Zakeri, *Periodic points and smooth rays*,
   <https://arxiv.org/abs/2009.02788>, for a recent version. A web search found no formalization; it was one short search. The counting in R3 is of the Denjoy–Carleman–Ahlfors type; no source with exactly this proof was looked up, so do
   not call it new.
4. *A simpler proof?* The Montel argument of R5 works without R3 along the angles of g^n(w₀), but then one has to exclude an infinite invariant set of angles, which is not easier. So R2–R3 stay.

**Not checked:** R3–R5 in Lean; an independent reader.

## Proof

Notation: G the Green function, ψ the inverse Böttcher map on {|w| > 1}, Φ = ψ⁻¹ on ℂ \ K, E(u) = ψ(e^u) on H = {Re u > 0}. So G(E(u)) = Re u and f^n(E(u)) = E(2^n u). The ray θ is s ↦ E(2πiθ + s).

**R1. Local set-up.** There are κ < 1, R > 0 and an inverse branch g of f^q on D = B(z, R), holomorphic, with g(z) = z and |g(x) − z| ≤ κ|x − z|. So g(D) ⊂ D, g maps D \ K into itself, and G(g(x)) = 2^{−q} G(x).
Also z is in the closure of ℂ \ K: otherwise the iterates f^{qn} are bounded near z, against |(f^{qn})'(z)| → ∞ (Cauchy).

**R2. The tract inequality.** Let W be a component of D \ K, and B = B(x, r) with closed ball in D, x ∈ W. Then *G(x) ≤ (area(W ∩ B)/πr²) · sup over W ∩ B of G*.

* It is enough to show G(x) ≤ mean over |y − x| = ρ of v, for 0 < ρ < r, where v = G on W and v = 0 on D \ W (v is continuous); then integrate over ρ.
* Given ε, trigonometric polynomials are dense, so there is a polynomial P with v < Re P < v + ε on the circle. Then |e^{−P}| ≤ 1 on the circle, hence on the disc.
* On W' = W ∩ {|y − x| < ρ} ∩ {G > ε} the function Φe^{−P} is holomorphic, and continuous on the closure, which is in ℂ \ K. On the frontier either G = ε or |y − x| = ρ, so |Φe^{−P}| = e^{G − Re P} ≤ e^ε. By the maximum
  principle G(x) ≤ Re P(x) + ε if G(x) > ε, and Re P(x) is the mean of Re P, at most the mean of v plus ε. Let ε → 0.

**R3. Recurrence.** *There are w ∈ D \ K and m ≥ 1 such that w and g^m(w) are in one component of D \ K.* Take w₀ ∈ D \ K near z, w_n = g^n(w₀), and W_n the component of w_n. Suppose that all W_n are different, hence disjoint.

* Let M_n(r) = sup of G over W_n ∩ B̄(z, r). For x in this set, B(x, r) ⊂ B(z, 2r); so by R2 M_n(r) ≤ a_n(r) M_n(2r), a_n(r) = area(W_n ∩ B(z, 2r))/πr². The sets are disjoint: for N of them the sum of the a_n(r) is ≤ 4.
* Use the scales r = 2^{−j}R/2, j = 1, …, L, and N of the sets. The product of all a_n(2^{−j}R/2) is ≤ (4/N)^{NL} (arithmetic and geometric mean at each scale), so for one of the n: M_n(2^{−L}R/2) ≤ C(4/N)^L, C = sup of G on D.
* Choose a ≥ 1 with κ^a ≤ 1/2. The N indices n = a(L + 1), …, a(L + 1) + N − 1 have |w_n − z| ≤ 2^{−L}R/2, so M_n(2^{−L}R/2) ≥ G(w_n) ≥ 2^{−q(a(L + 1) + N)} G(w₀).
* So 2^{−q(a(L + 1) + N)} G(w₀) ≤ C(4/N)^L for all L. Fix N > 4·2^{qa} and let L → ∞: contradiction.
* If W_i = W_j, i < j, take w = w_i and m = j − i.

**R4. The invariant path.** Put Q = qm, h = g^m. Let γ be a path in the component from w to h(w). Its image Φ∘γ has a continuous logarithm γ̃ : [0, 1] → H, E∘γ̃ = γ. Let u₀, u₁ be its ends. Since f^Q(E(u₁)) = E(u₀) and ψ is injective,
2^Q u₁ = u₀ + 2πij for an integer j. Let A(u) = (u + 2πij)/2^Q, so A(u₀) = u₁ and f^Q∘E∘A = E on H.

*Claim:* E(A^n(γ̃(t))) = h^n(γ(t)) for all n and t. By induction it is enough that E∘A = h∘E on A^n(γ̃). Both sides are lifts of E by f^Q along a path, they are equal at one point (at u₀ for n = 0, at the common end A^n(u₀) = A^{n−1}(u₁) after that), and
f^Q is locally injective at every point off K, since the critical point 0 is in K. So the set of equality is open and closed.

**R5. Landing.** The functions E∘A^n on H are bounded on every {0 < Re u < B}, because G ≤ B there. On the path γ̃ they tend to z, by the claim and R1. The path is not constant, since h(w) ≠ w. By Montel and the identity theorem
every limit function is z, so E(A^n(u)) → z for every u ∈ H. Let θ = j/(2^Q − 1). Then 2πiθ is the fixed point of A, and E(2πiθ + 2^{−Qn}) = E(A^n(2πiθ + 1)) → z. The ray θ is periodic, so it lands (`exists_lands_of_per`);
its landing point is the limit along this sequence, which is z. ∎

**R6. From z to c.** If the ray φ lands at f(x), one of the rays φ/2, φ/2 + 1/2 lands at x: they land, at the two points ±x (`Lands.neg`). After k steps back from f^k(c) a ray θ lands at c, and 2^kθ is periodic.

## Steps in Lean

| step | new file (proposed) | uses | size (guess) | risk |
|---|---|---|---|---|
| R1 | `Mlc/Foundations/FDynRepelling.lean` | `iterate_expansion`, `iterate_local_inverse`, `ball_subset_image_of_expanding`, `exists_differentiable_inverse`, `fc_mem_K_iff`, `green_iterate` | 150 lines | low |
| R2 | `FDynTract.lean` | `bottcher_global_theorem` (Φ, log‖Φ‖ = G); Mathlib: `span_fourier_closure_eq_top`, maximum principle on a bounded set, mean value of a holomorphic function, polar coordinates | 250 lines, 127 of them done in the probe | low, except the integration over ρ: medium |
| R3 | `FDynTractCount.lean` | R1, R2; Mathlib: `geom_mean_le_arith_mean_weighted` | 200 lines | **highest** (components, areas, scales) |
| R4 | `FDynInvariantPath.lean` | `MLC.Foundations.Wind.exists_continuous_log`, `IsInvBottcher.sq`, `IsInvBottcher.inj`, `deriv_iterate_fc_eq_zero_iff` | 200 lines | medium |
| R5 | `FDynRepellingLanding.lean` | `montel_of_bounded`, `norm_le_of_green_le`, `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq`, `exists_lands_of_per` | 150 lines | low |
| R6 | `Mlc/Research/MisiurewiczAll.lean` | `Lands.neg`, `fc_eq_fc_iff`, `iterate_ne_zero_of_repelling` (0 is not periodic), `RayAtValue.nonempty_parameterRealization` | 80 lines | low |

`exists_lands_of_per` and `Lands.neg` are in `Mlc/Research`; a file in `Foundations` cannot import them. Either use the lemmas behind them (`extRay_lands_rat`, `tendsto_extRay_add_half`), or put R5 in `Research`.

Statements to prove (names proposed):

```lean
theorem exists_ray_lands_of_repelling (hc : c ∈ MandelbrotSet) (hq : 1 ≤ q) (hz : (fc c)^[q] z = z)
    (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) : ∃ (θ : ℝ) (m : ℕ), 1 ≤ m ∧ (∃ j : ℤ, 2 ^ m * θ = θ + j) ∧ Lands c θ z

theorem nonempty_parameterRealization_of_falls_repelling (hq : 1 ≤ q) (hz : (fc c)^[q] z = z)
    (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) (hk : (fc c)^[k] c = z) (b : ReturnBudget) :
    Nonempty (ParameterRealization MandelbrotSet c b)
```

## Order of work and stop rules

1. **R2**: start `FDynTract.lean` from the probe, then integrate over ρ (area form). Keep it general, without dynamics.
2. R1, then **R3**, now the step with the highest risk.
3. R4, R5. They are independent of R1–R3 if the recurrence (w, m, a path in D \ K) is a hypothesis.
4. R6 and the registration as update 179. Q39: change the status by the description in `questions.json`, and remove its "missing" item.
5. Stop rule: if R3 is not in Lean after one session, commit R4–R6 with the recurrence as a hypothesis, and write down what is missing.
6. At the end one more pass over the finished text: can a step be removed or stated more generally? State the result with its limits.

**Fallbacks.** For the integration over ρ in R2: prove the circle inequality only, and use Fubini in polar coordinates centred at x (`Complex.integral_comp_polarCoord_symm`). For the density of trigonometric polynomials: the Poisson integral in
`Mathlib/Analysis/Complex/Poisson.lean`; its boundary values were not found in Mathlib, so this is worse. For the whole of R2–R3: the length–area estimate (Ahlfors); it needs more geometry.

## Points to check while writing

* R2: v is continuous on D. A frontier point of W inside D is in K, since W is a component of the open set D \ K, so G = 0 there. The closure of W' stays in W for the same reason. If W' is empty, G(x) ≤ ε and nothing is to prove.
* R2: Re P > 0 on the disc is not needed on the frontier part G = ε beyond Re P ≥ 0; this is where |e^{−P}| ≤ 1 on the disc is used.
* R3: the closed ball B̄(x, r) must be in D. With r ≤ R/4 and |x − z| ≤ r this holds; the scales above start at R/4.
* R3: C is finite only on a compact set. Take D inside a larger disc on which g is defined.
* R4: h(w) ≠ w, because G(h(w)) = 2^{−Q}G(w) < G(w).
* R5: A^n maps H into H, and G(E(A^n(u))) = 2^{−Qn} Re u.

## What this does not give

That a cycle on which the critical value falls is repelling. Q39 has "repelling" in its text, so it is not needed there. If c is only assumed preperiodic with 0 not periodic, one has to exclude attracting and indifferent cycles; the repository has only
"no multiplier is 1" (`deriv_iterate_ne_one`). Then the hypothesis |(f^q)'(z)| > 1 stays in the statement.

## Result (update 179)

All steps R1–R6 are in Lean, with the standard axioms only; the stop rule was not used.

| step | file | main statements |
|---|---|---|
| R2 | `Mlc/Foundations/FDynTract.lean` | `le_circleAverage` (from the probe), `lintegral_ball_mono_of_circles`, `tract_le` |
| R3 | `Mlc/Foundations/FDynTractCount.lean` | `le_prod_share`, `exists_same_component` |
| R1 | `Mlc/Foundations/FDynRepelling.lean` | `exists_repelling_branch`, `mem_closure_compl_K_of_repelling`, `exists_recurrent_path` |
| R4, R5 | `Mlc/Research/RepellingRays.lean` | `RepBranch.lift_unique`, `RepBranch.exists_lands`, `exists_ray_lands_of_repelling` |
| R6 | the same file | `exists_lands_of_iterate`, `nonempty_parameterRealization_of_falls_repelling` |

**Changes against the plan.**

* R1: the inverse branch is only Lipschitz, by the expansion; that it is holomorphic is not used.
* R2: the integration over ρ compares two integrals over the disc, G(x) and 1_W G, circle by circle in polar coordinates; no value of an integral over the radius is computed.
* R3: no choice of one n and no suprema. The bound G ≤ C ∏ a_n(j) is proved by induction on the scale, and the product over the N indices is compared with (4/N)^{NL}.
* R4: injectivity of f^Q near a point is not needed. If p = g^m(s) at t₀ and h^m(p) = s, the points h^i(p(t)), i ≤ m, are in D for t near t₀, so p = g^m(s) near t₀. The critical point does not occur.
* The hypothesis 1 ≤ q is dropped: it follows from |(f^q)'(z)| > 1.

**Check.** c = i follows from `nonempty_parameterRealization_of_falls_repelling` with q = 2, k = 1 and no hypothesis on rays (scratch file, not in the repository).

**Limits.** The theorem is classical. It is proved for c ∈ M only. The number of rays at z and their common period are not given. "The cycle is repelling" stays a hypothesis: it is not proved that a preperiodic c with 0 not
periodic satisfies it. Q39 is answered, Lemma T is not closed, since the parameters are countable.
