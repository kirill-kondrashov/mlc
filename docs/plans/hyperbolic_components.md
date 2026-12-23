# Plan: Lemma T at every parameter with an irrationally indifferent cycle

**Done in update 181**; see "Result" at the end. The text between is the plan as it was. Branch `lemma_t_misiurewicz`, after update 180. Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

**Goal.** Let f_{c₀}ⁿ(z₀) = z₀ with the multiplier λ₀, |λ₀| = 1, λ₀ not a root of unity. Then c₀ has arbitrarily small open neighbourhoods U with U ∩ M connected, so Lemma T holds at c₀.

**What this covers.** All points of the boundaries of all hyperbolic components of M at which the multiplier is not a root of unity. Hyperbolic components do not occur in the statement or in the proof, so nothing about them has to be proved
(no uniformization by the multiplier, no λ′ ≠ 0 on the boundary). The case n = 1 is update 180. The theorem is classical (Yoccoz); it does not close Lemma T, see the last section.

## What changes against the main cardioid

| in update 180 | for a cycle of period n |
|---|---|
| α(c) and its multiplier are defined on all of M | z(c) and λ(c) exist only near c₀: the retraction σ is local |
| `mult` has an explicit inverse | λ may have a critical point at c₀; only "λ is open and c₀ is isolated in its fibre" is used |
| the rays at α have a common period (`dynRay_periodic_landing_period`, only for fixed points) | not needed: p/m is the same for all rays at z, also if their periods differ (H3) |
| p is unique, because the discs of the inequality are disjoint | **false for n ≥ 5**: the inequality gives only \|Im\| ≤ n log 2, and n log 2 > π. So p must be defined by the ray, not by the inequality (H3, H4) |
| W̄ ⊂ M by one inverse branch | by the composition of n branches (H2) |
| the fibre of a root has one point in W̄ | no such hypothesis: a clopen piece is excluded directly (H5) |

The inequality itself, `yoccoz_inequality`, is already proved for every period.

## Notation

* n is the exact period of z₀ (pass to it first: a power of a number that is not a root of unity is not one either). B is a disc about c₀; it is made smaller a finite number of times.
* z(c), λ(c): the continuation of z₀ and its multiplier on B. L(c) = L₀ + log(λ(c)/λ₀), a continuous logarithm of λ on B. W = {c ∈ B : |λ(c)| ≤ 1}.
* F(s) = ψ(e^{2πiθ + e^s}), s real, is the ray θ (`rayF`). T = nm log 2, nm the exact period of θ.

## Proof

**H1. Continuation.** λ₀ ≠ 1, so by the implicit function theorem there are holomorphic z, λ on B with z(c₀) = z₀, fⁿ(z(c)) = z(c), and z(c) is the only solution near z₀. The exact period stays n on a smaller B. *λ is not constant*: for |w| = 1 only finitely
many c have a point with fⁿ(z) = z and multiplier w. This is `finite_parabolic` with w in place of 1: the resultant of fⁿ(z) − z and (fⁿ)′(z) − w is a polynomial in c, and at c = 0 the multipliers have modulus 0 or 2ⁿ. So λ is open on B, and λ ≠ λ₀ on a closed disc B̄
about c₀ except at c₀.

**H2. W ⊂ M.** Let c ∉ M, fⁿ(z) = z with multiplier λ ≠ 0 (if λ = 0, then 0 is periodic and c ∈ M). On D = {G < G(c)} there is a holomorphic root q of x − c. For each point z_i of the cycle one of ±q takes z_{i+1} to z_i and maps D into itself.
The composition of the n branches fixes z and has the derivative 1/λ there; its iterates are bounded, so |1/λ| ≤ 1. Hence |λ| < 1 implies c ∈ M. If |λ(c)| = 1, c ∈ B, then c is a limit of points with |λ| < 1, as λ is open; M is closed.

**H3. The turning number of a ray.** Let c ∈ M, |λ| > 1, and let θ of exact period nm land at z. Let Λ be a continuous logarithm of F(s) − z. *There is an integer p = p(θ) with Λ(s) − Λ(s − T) → mL + 2πip as s → −∞, and |mL + 2πip|² ≤ 2mn log 2 · Re L.*
This is the integer in the proof of `yoccoz_inequality_strip`: there φ(x)/(x − z) → 1 for the linearization φ. So p does not depend on h.

*If θ₁, θ₂ land at z, then p₁/m₁ = p₂/m₂.* Pass to the common period M = m₁m₂. The curves η_j = φ∘F_j tend to 0, are disjoint, and η_j(s − T) = a η_j(s), a = λ^{−M}. Let Λ(s, t) be a continuous logarithm of η₁(s) − η₂(t) on a square. The number Λ(s, t) − Λ(s − T, t − T) is
constant, as its exponential is 1/a. For t near −∞ it is the turn of η₁ over one period, for s near −∞ the turn of η₂. So the turns are equal, and M L + 2πi m₂p₁ = M L + 2πi m₁p₂. No cyclic order, no Jordan curve.

**H4. The local retraction.** On M ∩ B put σ(c) = λ(c) on W, and σ(c) = e^{−2πip/m} off W, for any periodic ray at z(c) (`exists_ray_lands_of_repelling`; its period is a multiple of n, since z(c) has the exact period n).

* *σ is locally constant off W.* The same ray θ lands at z(c′) for c′ ∈ M near c (as in `lands_alpha_eventually`). For p: the quotient (f^{nm}(x) − z)/(x − z) is close to λ^m for x near z, uniformly in c′; by `dynRay_tail_uniform` the end of the ray, s ≤ s₀, is in this disc for all c′.
  So the turn over [s − T, s] is mL + 2πip up to an error < 1 for every s ≤ s₀, and at s = s₀ it is continuous in c′. Hence p(c′) = p(c).
* *σ is continuous at W*: |L + 2πip/m|² ≤ 2n log 2 · Re L → 0, as in `LimbPt.norm_sub_le`.
* σ(c) = λ₀ only for c = c₀ (c ∈ M ∩ B̄), since λ₀ is not a root of unity.

**H5. The neighbourhoods.** By compactness of M ∩ B̄ there is δ such that |σ(c) − λ₀| < δ implies |c − c₀| < ε. Let V = {|x| ≤ 1, |x − λ₀| < δ} and N = σ⁻¹(V). N is open in M. *N is connected:* let A ⊂ N be open and closed in N, not empty, c₀ ∉ A.

* A ∩ W = ∅. The set λ(A ∩ W) is open in V (λ is open, and points of B̄ near c₀ with λ ∈ V are in N by H2) and closed in V (compactness). V is convex, so λ(A ∩ W) is empty or V; in the second case λ₀ ∈ λ(A ∩ W) and c₀ ∈ A.
* Let a ∈ A, T_a = σ⁻¹(σ(a)). Then A ∩ T_a is closed in M, and open in M, as σ is locally constant off W. It does not contain c₀. But M is connected.

Then `nonempty_parameterRealization_of_openBasis` gives Lemma T at c₀. ∎

## Feasibility (checked 2026-12-23)

1. *The new step is in Lean.* The equality of the turns in H3 is `turn_eq_of_disjoint` in [`hyperbolic_components_probe.lean`](hyperbolic_components_probe.lean) (standard axioms, no `sorry`).
2. *In the repository* (names looked up): the inequality for every period, landing at repelling points, `lp_eventually`, `dynRay_tail_uniform`, `continuousOn_dynRay`, the resultant argument, `exists_sqrt_sub`, M connected. In Mathlib: `implicitFunctionOfBivariate`,
   `AnalyticAt.eventually_constant_or_nhds_le_map_nhds` (open mapping).
3. *Not checked*: H1, H2, H4, H5 and the limit in H3 are not in Lean, and the proof has no independent reader. No numerical test was made; the inequality is a theorem in Lean, and the claim on n ≥ 5 is only that this inequality does not give uniqueness.
4. *Sources.* Not opened. A web search showed the statement "if P_c has an indifferent cycle, M is locally connected at c" in lecture notes; find the reference before the text of the report is written.

## Steps in Lean

| step | new file (proposed) | uses | size (guess) | risk |
|---|---|---|---|---|
| H3, turns | `Mlc/Foundations/FWindTurn.lean` | the probe | 130 lines, done | none |
| H3, p of a ray | `Mlc/Research/RayTurn.lean`, and a change of `YoccozInequality.lean` | `yoccoz_inequality_strip`, `exists_linearization` | 200 lines | medium |
| H4, local constancy of p | `Mlc/Research/RayTurn.lean` | `dynRay_tail_uniform`, `continuousOn_dynRay` | 200 lines | **highest** (uniformity in c) |
| H1 | `Mlc/Foundations/FDynCycleContinuation.lean` | `implicitFunctionOfBivariate`, `FDynParabolicFinite` | 200 lines | medium |
| H2 | the same file | the proof of `paramOfMultiplier_mem_of_lt` | 120 lines | low |
| H4, σ | `Mlc/Research/IndifferentCycle.lean` | `CardioidRetraction.lean` as a model | 200 lines | medium |
| H5 | the same file | `isConnected_mandelbrot_set`, `nonempty_parameterRealization_of_openBasis` | 150 lines | low |

Main statements (names proposed):

```lean
/-- the turn of the ray `θ` about its landing point `z` over one period is `m L + 2πip` -/
def RayTurn (c z : ℂ) (θ : ℝ) (n m : ℕ) (L : ℂ) (p : ℤ) : Prop

theorem RayTurn.div_eq (h₁ : RayTurn c z θ₁ n m₁ L p₁) (h₂ : RayTurn c z θ₂ n m₂ L p₂) : p₁ * m₂ = p₂ * m₁

theorem mem_mandelbrot_of_attracting (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h : ‖deriv ((fc c)^[n]) z‖ < 1) : c ∈ MandelbrotSet

theorem nonempty_parameterRealization_of_indifferent (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h1 : ‖deriv ((fc c)^[n]) z‖ = 1)
    (hroot : ∀ k, 1 ≤ k → deriv ((fc c)^[n]) z ^ k ≠ 1) (b : ReturnBudget) : Nonempty (ParameterRealization MandelbrotSet c b)
```

## Order of work and stop rules

1. H3, then the local constancy of p in H4. This is the part that can fail; it does not need H1: state it for any z, λ, L continuous in c.
2. H1, H2, H5 (independent of 1 and of each other), then σ.
3. Registration as update 181 with a new question Q40 in `questions.json` (status `subclass`: the parameters with an irrationally indifferent cycle; parabolic parameters are *not* in it).
4. Stop rule: if the local constancy of p is not in Lean after one session, commit H1, H2, H5 with it as a hypothesis, or the case n ≤ 4, where the inequality gives uniqueness; there the common period must then be proved or replaced by `RayTurn.div_eq`. Do not add an axiom.
5. At the end one more pass: derive `nonempty_parameterRealization_cardioid_irrational` from the new theorem, and remove from `CardioidRetraction.lean` what is then not used. Keep the retraction of M onto the main cardioid if it is of interest by itself.

**Fallback for the local constancy of p.** Repeat the argument of the turns with the two curves F_c − z(c) and F_{c′} − z(c′) over one period at s₀ only; it needs the quotient (f^{nm}(x) − z)/(x − z) near z, but no linearization uniform in c.

## Points to check while writing

* H1: the implicit function theorem gives uniqueness only near (c₀, z₀); in H4 the landing point of the ray must be shown to be z(c′), by `iterate_expansion` at c, not by H1.
* H2: branches are chosen along the cycle in the order z = z_n → z_{n−1} → … → z₀ = z; the derivative of the composition is ∏ 1/(2z_i) = 1/λ.
* H3: the sign: the turn is mL + 2πip, so the root of unity is e^{−2πip/m}; `yoccoz_inequality` has the other sign.
* H3: two rays with θ₁ ≡ θ₂ mod 1 are the same curve, not disjoint; then p₁/m₁ = p₂/m₂ is clear.
* H3: the probe works on (−∞, 0]; shift s so that both ends of rays are in the disc of φ.
* H3: m₁, m₂ are periods in units of n; over T = n m₁m₂ log 2 the turn of θ₁ is m₂ times its turn over one period.
* H4: L is one continuous function on B; σ does not depend on the choice of L₀, but p does.
* H5: N is open in M, not only in M ∩ B̄: this needs ε smaller than the radius of B̄.
* H5: the closedness of λ(A ∩ W) in V uses B̄ compact and M closed; a limit point a has σ(a) = λ(a) ∈ V, so a ∈ N.

## What this does not give

The parabolic parameters: at the roots of the limbs, of satellite and of primitive components, σ⁻¹(V) contains a whole limb or the cusp, and another argument is needed. The parameters with all cycles repelling, except those done before: finitely renormalizable ones need the
parameter puzzle, and infinitely renormalizable ones are the open part of the conjecture. That a parameter of the theorem is on the boundary of exactly one hyperbolic component.

## Result (update 181)

All steps H1–H5 are in Lean, with the standard axioms only; the stop rule and the fallback were not used.

| step | file | main statements |
|---|---|---|
| H3, turns | `Mlc/Foundations/FWindTurn.lean` | `turn_eq_of_disjoint` (from the probe) |
| H3, turn of a ray | `Mlc/Research/YoccozInequality.lean` | `RayTurn`, `RayTurn.unique`, `RayTurn.of_log`, `exists_rayTurn` |
| H3, H4 | `Mlc/Research/RayTurn.lean` | `RayTurn.mul_eq_mul`, `lands_eventually`, `RayTurn.eventually_near` |
| H1, H2 | `Mlc/Foundations/FDynCycleContinuation.lean` | `exists_cycle_continuation`, `isOpen_image_multiplier`, `mem_mandelbrot_of_attracting` |
| H4, H5 | `Mlc/Research/IndifferentCycle.lean` | `CycleRoot`, `continuousAt_cycleMap`, `isPreconnected_of_openMap`, `nonempty_parameterRealization_of_indifferent` |

**Changes against the plan.**

* Neither L nor p occurs. The turn is the number w = mL + 2πip itself, and σ(c) = λ e^{−w/m} off W. So no logarithm of λ on B is needed, and nothing depends on its choice.
* H4: the turn is continuous in c, and σ(c) is an m-th root of unity with a fixed m; so σ is locally constant. The integer p is not followed.
* H4: the bound f^Q(x) − f^Q(y) ≈ a(x − y), uniform in c, was inside the proof of `iterate_expansion`; it is now the lemma `iterate_sub_near`.
* H1: `finite_multiplier` (any multiplier w ≠ 0, |w| ≠ 2ⁿ) replaces the special case w = 1, which is now a corollary (`finite_parabolic`).
* Order of work, point 5: the irrational points of the main cardioid and `paramOfMultiplier_mem` are now cases of the general theorems. `CardioidRetraction.lean` keeps only the
  retraction of M onto the main cardioid; its map is `cycleMap` for the fixed point α.

**Source.** D. Schleicher, *On fibers and local connectivity of Mandelbrot and Multibrot sets*, <https://arxiv.org/abs/math/9902155>, Corollaries 4.2 and 5.3: the fibers are trivial at all boundary
points of hyperbolic components, the roots included. This is stronger than the theorem here. Only the statements were read, not the proofs.

**Limits.** The theorem is classical. It says nothing at the parabolic parameters. That the parameters of the theorem are the points of the boundaries of hyperbolic components with such a multiplier is not
proved in Lean. No numerical test was made. The proof is checked by Lean; the text has no independent reader.
