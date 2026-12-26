# Lemma T at Misiurewicz parameters (question Q39): closed in update 175 by the stop rule

For the next agent or contributor. Earlier closed cases: c = −2 ([`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md), its **Rules** section applies here) and
c = ±i ([`lemma_t_at_i.md`](lemma_t_at_i.md)).

**Original goal.** For every c₀ with f^{k+p}(c₀) = f^k(c₀) for some p ≥ 1 and with 0 not periodic (f = f_{c₀}), and every budget b,
`Nonempty (ParameterRealization MandelbrotSet c₀ b)`. **Reached for infinite families, not for every c₀.** These parameters are countable, so this does not close
Lemma T; mathematically it is classical (Douady–Hubbard, Schleicher), new only as a formalization.

## State (2026-12-23)

Done in Lean, without `sorry` and with the standard axioms only:

* **A1, the converse landing theorem**, `Mlc/Foundations/FDynConverseLanding.lean`: `paraRay_lands_of_dynRay_lands`. Simpler than planned: no holomorphy in c. With
  P(c) = f_c^{k+p}(c) − f_c^k(c) and E_c the continued ray 2^kθ, solve P(c) = f_c^p(E_c(s)) − E_c(s) by `exists_eq_of_perturbation` (Rouché for a continuous
  perturbation, by winding numbers); expansion gives f_c^k(c) = E_c(s).
* **Chains of pairs**, `Mlc/Research/RayChain.lean`: `paraRays_land_of_chain`, `chain_of_wake`, `ChainAngles.bij`.
* **Theorem A for one ray**, `Mlc/Research/RayNest.lean`, `RayNestOpen.lean`: `NestBase`, `NestInner` (hypotheses), `NestBase.exists_nest`, `RayNest.iterate_eq` (rigidity),
  `RayNest.shrink`, `RayNest.locallyConnectedAt` (weak form), **`RayNest.nonempty_parameterRealization`** (Lemma T).
* **Families** (A6.1–A6.3):
  * `DyadicTips.lean`: `nonempty_parameterRealization_dyadic` (all dyadic angles in (9/56, 15/56)), `infinite_setOf_parameterRealization`,
    `locallyConnectedAt_dyadic` (weak form, all dyadic angles in (1/7, 2/7));
  * `TipFamily.lean`: `nonempty_parameterRealization_dyadic_half` (dyadic, (5/12, 7/12)), which contains −2;
  * `ThirdFamily.lean`: `nonempty_parameterRealization_third` (2^kθ₀ ≡ 1/3, (9/56, 15/56)), which contains ±i; here p = 2.

* **Update 176, several rays** (A4–A5 in general form): `GoodParameters.lean`, `GoodParam.nonempty_parameterRealization`; `BranchPoints.lean`,
  `exists_branch_point` (three rays). Here the certificate of the original plan is back, as a condition on one map (`TrivialFibre`), and it is enough for any
  number of rays. See [`lemma_t_x1.md`](lemma_t_x1.md).

* **Update 177, x_1** (A6.4): `RootNotTip.lean`, `nonempty_parameterRealization_x1`.

**Not done:** Part B. At the time B4 had no written proof (now there is one, not reviewed: [`misiurewicz_good.md`](misiurewicz_good.md)), so the stop rule of the plan applies: the series ends with Theorem A
(one ray) and the families.

## What changed against the plan

The plan controlled the dynamical pairs near c₀ by a finite certificate at c₀ and by stability (A2, A3). This is not needed. Let u = θ₀ − a/2^n, u' = θ₀ + b/2^n.

1. The pair (2^n u, 2^n u') is around ϑ = 2^kθ₀ (modulo 1). It must land together for all c ∈ M in one wake Ω ∋ c₀. In the families it lands at −α or at a preimage of it.
2. Its n pull-backs along 2^iθ₀ need c outside the pairs (2^i u, 2^i u'), 1 ≤ i ≤ n. If the parameter ray u lands at y, then in the plane of f_y the point y is the landing point of its
   own ray u, so its side is read from the angles. The converse landing theorem gives the parameter ray u'. **Only positions of angles are used.**
3. Over the wake of u, u' the sides are constant, by `side_clopen`; this gives the data for the rigidity.
4. If a landing point is the root x₀ of Ω, both rays land there; this case disappears for large n, since the limbs shrink to c₀ ≠ x₀.

Consequence: for a new family one has to give only a pair around ϑ that lands together on a wake (`NestBase.good`), the pairs inside it (`NestInner`), and the condition on the angles
(`dyadic_apart`, `third_apart` are models; the argument is that 2^iθ₀ ≢ θ₀).

## What is left

* **Several rays at c₀**: done in update 176, and at x_1 in update 177, see [`lemma_t_x1.md`](lemma_t_x1.md).
* **More dyadic angles.** The weak form holds on (1/7, 2/7). The open form needs inner pairs at α for c outside C_0 = (9/56, 15/56); the star `StarData` is special to C_0. A smaller first gap e_0
  would do for c in C_k; the shape of the pull-back A_{k+1} depends on the position of c.
* **Part B** (every Misiurewicz parameter): rational pairs close to every ray that lands on a repelling cycle of f_{c₀}.
  * B1. Expansion of f on J in a suitable metric; int K = ∅.
  * B2. The rays land uniformly, γ : ℝ/ℤ → J is continuous and onto.
  * B3. In each sector there are landing pairs close to both sides.
  * B4. They can be chosen rational and non-precritical. A possible reduction, **not proved**: call the points of K not separated from x by a rational pair the fibre of x. A nontrivial fibre Y that
    is periodic, f^q(Y) = Y, should contain a periodic point that cuts Y; periodic points are not precritical here and at least two rays land at a periodic cut point, a contradiction. Missing: that a nontrivial fibre
    can be taken periodic, and the cutting periodic point in Y (for a renormalizable f_{c₀} it is the α fixed point of the renormalization).

## Method

J. Shallit, *LLM's and Combinatorics on Words* (One World Combinatorics on Words Seminar, 2026-12-22), slides at <https://cs.uwaterloo.ca/~shallit/Talks/llm.pdf>, linked from
<https://cs.uwaterloo.ca/~shallit/talks.html>. No mathematics for this problem; useful are the working rules of slides 16–23. Applied here:

* do not stop at the first proof, ask for a simpler or stronger one (slide 20): A1 without holomorphy, then A2–A3 removed;
* simpler examples first, and techniques from other areas (slides 16, 19): dyadic angles before general ones; an algebraic-integer argument shows that c₀ is not the root of the 1/3-limb (`root_iterate_ne`);
* checkable steps in Lean, then an independent check of the result (slide 16): full build, `#print axioms`, old theorems (−2, ±i) recovered as special cases;
* a result has to be stated with its limits and its history (slides 22, 31): see "Not done" above.

The parallel agents of slide 16 were not used.

## Checked numerically only (double precision, 2026-12-23)

* The parameter rays 9/56, 11/56, 15/56 approach x_1 (spread 1.4·10⁻³ at the last level computed), and so do the dynamical rays of f_{x_1} of these angles.
* The parameter ray 1/4 lands at the root −0.2281555 + 1.1151425i of c³ + 2c² + 2c + 2. (1/4 is in (9/56, 15/56), so Lemma T holds at the landing point of this ray; its value is not in Lean.)
* At x_1 the pair (15/112, 65/112) lands at the critical point 0, so the star `StarData` cannot be used there.
