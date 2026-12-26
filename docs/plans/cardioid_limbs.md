# Plan: Lemma T at the irrational points of the main cardioid (question Q36)

**Done in update 180**; see "Result" at the end. The text between is the plan as it was. Branch `lemma_t_misiurewicz`, after update 179. Rules (builds, registration, report): the **Rules** section of [`lemma_t_tip_neg_two.md`](lemma_t_tip_neg_two.md).

**Goal.** Let θ be irrational, ω = e^{2πiθ}, c_θ = ω/2 − ω²/4. Then c_θ has arbitrarily small open neighbourhoods U with U ∩ M connected, so Lemma T holds at c_θ.

**Why this one.** All parameters of ∂M where Lemma T is proved so far are countably many. This class is uncountable, it contains the parameters with Siegel discs and Cremer points, and it is Q36 as it is posed.
The new input is update 179: a periodic ray lands at the fixed point α whenever α is repelling. It is a classical theorem (Yoccoz; Hubbard 1993), not new mathematics, and it does not close Lemma T: the roots of the limbs, and
all of ∂M off the cardioid except the parameters done before, stay open.

**Shape of the proof.** The inequality of Yoccoz gives a continuous retraction σ of M onto the closed main cardioid W̄, constant (= the root) on each limb. The neighbourhoods are the sets σ⁻¹(small piece of W̄).
No wake p/q, no landing of parameter rays, no rotation number of α and no boundary bumping is needed.

## Notation

* λ(c) = 1 − √(1 − 4c), principal root: the multiplier of the fixed point α(c) = λ(c)/2. It is continuous on M, since M ∩ (1/4, ∞) = ∅ (`RealSlice.lean`), and c = λ/2 − λ²/4. W̄ = {c : |λ(c)| ≤ 1} (as Re λ ≤ 1).
* E(u) = ψ(e^u) on Re u > 0, as in `RepellingRays.lean`; g the inverse branch of f at α, `RepBranch` with q = 1.

## Proof

**P1. Linearization.** Let |λ| > 1. On a disc D about α there is an injective holomorphic φ with φ(α) = 0 and φ(g(x)) = φ(x)/λ.
g is holomorphic, |g(x) − α − (x − α)/λ| ≤ C|x − α|², and κ²|λ| < 1 after D is shrunk. So φ_n = λⁿ(gⁿ − α) converges uniformly on D. Each φ_n is injective and the limit has derivative 1 at α, so it is injective (`hurwitz_injOn`).

**P2. The sector.** Let the ray θ land at α, with *exact* period Q, and F(v) = E(2πiθ + v). For every h < π/2 there is X such that F(e^s) ∈ D if Re s < X and |Im s| < h.
F(v/2^{Qn}) is bounded on strips, and every limit function is α on the positive axis, hence everywhere (Montel and the identity theorem, as in `RepBranch.exists_lands`). So the convergence to α is uniform on the compact set
{e^s : Re s ∈ [X₀ − Q log 2, X₀], |Im s| ≤ h}, and its images under v ↦ v/2^{Qn} cover the end of the sector.

**P3. The inequality.** *There is an integer p with |log λ − 2πip/Q|² ≤ (2 log 2/Q) Re log λ.* (log is any fixed branch; p depends on it.)

* On the half strip of P2 the function φ(F(e^s)) has no zero, so it has a holomorphic logarithm ζ. Since F(v/2^Q) = g^Q(F(v)), we get ζ(s − Q log 2) = ζ(s) − w with w = Q log λ − 2πip, p constant.
* Let S = {a < Re s < a + Q log 2, |Im s| < h}, a very negative. **ζ is injective on S modulo the lattice 2πiℤ + (log λ)ℤ.** If ζ(s) − ζ(s') = 2πik + b log λ, b ≥ 0, then g^b(F(e^s)) = F(e^{s'}), so f^b(F(e^{s'})) = F(e^s), and
  2^b(2πiθ + e^{s'}) = 2πiθ + e^s + 2πik'. The number (2^b − 1)θ − k' is a multiple of 1/(2^Q − 1), and it is small because Re e^s is small and |Im v| ≤ tan(h) Re v on the sector; so it is 0. Hence Q divides b and s = s' + b log 2;
  the width of S is Q log 2, so b = 0 and s = s'.
* So area ζ(S) ≤ 2π Re log λ, the area of the torus (`volume_le_of_lattice`), and 2h|w|² ≤ Q log 2 · area ζ(S) (`length_area`). Let h → π/2 and divide by Q².

**P4. The period is locally constant.** For c ∈ M \ W̄ a periodic ray lands at α(c) (`exists_ray_lands_of_repelling`). All rational periodic rays at α(c) have the same exact period Q(c), by `dynRay_periodic_landing_period` used in both
directions (α ≠ 0 and α ≠ c, since c ≠ 0). The same ray lands at α(c') for c' ∈ M near c: it lands at a point near α(c) (`lp_eventually`), and f^Q has only one fixed point there (`iterate_expansion`). So Q is locally constant on M \ W̄.

**P5. The retraction.** For one Q the discs {|Λ − 2πip/Q|² ≤ (2 log 2/Q) Re Λ}, p ∈ ℤ, have the radius (log 2)/Q and their centres are 2π/Q apart; so they are disjoint, and p mod Q is unique and locally constant too.
Put σ(c) = λ(c) for c ∈ W̄ and σ(c) = e^{2πip/Q} for c ∈ M \ W̄. Then σ : M → {|λ| ≤ 1} is continuous: off W̄ it is locally constant, and if c_n → x ∈ ∂W̄ from M \ W̄, then |log λ(c_n) − 2πip_n/Q_n|² ≤ 2 log 2 · log|λ(c_n)| → 0.

**P6. W̄ ⊂ M.** M is closed, so |λ| < 1 is enough. If c ∉ M, the ray through c is connected, unbounded and off {G < G(c)}; so z − c has a holomorphic root there (`exists_sqrt_sub`, `isPreconnected_sublevel_green`), and one of its signs
is an inverse branch of f that fixes α and maps this bounded domain into itself. Its iterates are bounded, so by Cauchy |1/λ| ≤ 1.

**P7. The neighbourhoods.** For δ > 0 let V = {|λ| ≤ 1, |λ − ω| < δ} and N = σ⁻¹(V) ⊂ M.

* N is open in M, since σ is continuous.
* N is connected. The part N ∩ W̄ is the image of the convex set V under λ ↦ λ/2 − λ²/4. Any other point of N is in a fibre T = σ⁻¹(x), x a root of unity in V, and T contains the point c_x of N ∩ W̄. **T is connected**: otherwise
  T = A ⊔ B, both closed and not empty, c_x ∈ A; B is closed in M, and it is open in M since σ is locally constant off W̄. But M is connected (`isConnected_mandelbrot_set`).
* N is small. If c ∈ N \ W̄, then e^{2πip/Q} is near ω; θ is irrational, so Q → ∞ as δ → 0, and |log λ(c) − 2πip/Q| ≤ (2 log 2)/Q.

Then `nonempty_parameterRealization_of_openBasis` gives Lemma T at c_θ. ∎

## Feasibility (checked 2026-12-23)

1. *The step with the highest risk is in Lean.* Both parts of the area argument of P3, `length_area` and `volume_le_of_lattice`, are proved in [`cardioid_limbs_probe.lean`](cardioid_limbs_probe.lean) (standard axioms, no `sorry`).
2. *Numerics.* [`cardioid_limbs_check.py`](cardioid_limbs_check.py): at 20000 random points of M \ W̄ some p/Q satisfies the inequality of P3 (0 violations). At c = −2, p/Q = 1/2, there is equality; at c = i, p/Q = 1/3, the ratio of
   the sides is 0.745. This tests the inequality, not that Q is the period of the rays, nor P4–P7.
3. *Parts in the repository* (the names above were looked up): the ray at α, the common period of the rays at α, the stability of landing, Hurwitz, Montel, the root off a ray, M compact and connected, the last reduction. *Not* in the
   repository: a linearization, the multiplier of α as a function on M, W̄ ⊂ M.
4. *Not checked*: the proof has no independent reader; P1, P2 and P4–P7 are not in Lean. The classical sources (Hubbard, *Local connectivity of Julia sets and bifurcation loci: three theorems of J.-C. Yoccoz*, 1993; Petersen, *On the
   Pommerenke–Levin–Yoccoz inequality*, 1993) are named from memory and were not opened. No search for another formalization was made. Do both before the text of the report is written.

## Steps in Lean

| step | new file (proposed) | uses | size (guess) | risk |
|---|---|---|---|---|
| P3, abstract part | `Mlc/Foundations/FKoebeTorusArea.lean` | the probe | 130 lines, done | none |
| P1 | `Mlc/Foundations/FDynLinearize.lean` | `RepBranch`, `exists_differentiable_inverse`, `hurwitz_injOn` | 200 lines | medium |
| P2, P3 | `Mlc/Research/YoccozInequality.lean` | P1, `contrA`, `montel_of_bounded`, a logarithm on a convex set | 300 lines | **highest** |
| P6 | `Mlc/Foundations/FDynCardioid.lean` (with λ, α, W̄) | `exists_sqrt_sub`, `isPreconnected_sublevel_green` | 150 lines | low |
| P4, P5 | `Mlc/Research/CardioidRetraction.lean` | `exists_ray_lands_of_repelling`, `dynRay_periodic_landing_period`, `lp_eventually` | 250 lines | medium |
| P7 | the same file | `isConnected_mandelbrot_set`, `nonempty_parameterRealization_of_openBasis` | 150 lines | low |

Main statements (names proposed):

```lean
theorem yoccoz_inequality (hc : c ∈ MandelbrotSet) (hlam : 1 < ‖mult c‖) {θ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q) (hper : ∃ j : ℤ, 2 ^ Q * θ = θ + j)
    (hmin : ∀ m, 1 ≤ m → m < Q → ¬ ∃ j : ℤ, 2 ^ m * θ = θ + j) (hl : Lands c θ (mult c / 2)) :
    ∃ p : ℤ, ‖log (mult c) - 2 * π * I * (p / Q)‖ ^ 2 ≤ 2 * Real.log 2 / Q * Real.log ‖mult c‖

theorem nonempty_parameterRealization_cardioid {θ : ℝ} (hθ : Irrational θ) (b : ReturnBudget) :
    Nonempty (ParameterRealization MandelbrotSet (exp (2 * π * I * θ) / 2 - exp (2 * π * I * θ) ^ 2 / 4) b)
```

## Order of work and stop rules

1. P1, then P2–P3. This is the part that can fail; P4–P7 need only the statement of P3.
2. P6 (independent of the rest), P4–P5, P7.
3. Registration as update 180. Q36: status `subclass`, the irrational points of the boundary of the main cardioid; the roots are *not* in it.
4. Stop rule: if P3 is not in Lean after one session, commit P4–P7 with the inequality as a hypothesis of the theorem, and write down what is missing. Do not add an axiom.
5. At the end one more pass: can a step be removed or stated more generally?

**Fallbacks.** For P1: use log(F − α) directly, without φ, over many periods; the errors are bounded and the main terms grow linearly. For the exact period in P3: any period Q' of the ray gives a weaker inequality only if the count of the
sheets is kept, so do not drop the word "exact".

## Points to check while writing

* P3: the case b < 0 is the case b > 0 with s and s' exchanged.
* P3: 2^b θ − θ − k' is a multiple of 1/(2^Q − 1) because θ = j/(2^Q − 1).
* P4: `dynRay_periodic_landing_period` wants rational angles; a periodic angle is rational.
* P5: Q = 1 is allowed (the ray 0 at α); nothing has to be excluded, since Q → ∞ in P7.
* P5: log on M \ W̄: λ can be on the negative axis (c = −2, λ = −2). State σ and the discs with e^{Λ} = λ for some Λ, or with p mod Q, not with the principal branch.
* P7: Q → ∞ needs only that for each Q₀ the finitely many e^{2πip/Q}, Q ≤ Q₀, have a positive distance from ω.
* P7: N is open in M; U is an open set of the plane with U ∩ M = N, intersected with the ball B(c_θ, ε).

## What this does not give

Local connectivity at the roots p/q of the limbs: there σ⁻¹(V) contains the whole limb. The other hyperbolic components: the same proof needs a repelling cycle in place of α and is a possible next plan. That a limb is the part of M in
a wake, or that p/Q is the rotation number of α.

## Result (update 180)

All steps P1–P7 are in Lean, with the standard axioms only; the stop rule was not used.

| step | file | main statements |
|---|---|---|
| P1 | `Mlc/Foundations/FDynLinearize.lean` | `exists_linearization` |
| P3, abstract part | `Mlc/Foundations/FKoebeTorusArea.lean` | `length_area`, `volume_le_of_lattice` (from the probe) |
| P2, P3 | `Mlc/Research/YoccozInequality.lean` | `exists_halfstrip`, `eq_of_sheet`, `yoccoz_inequality` |
| P6 | `Mlc/Research/MainCardioid.lean` | `mult`, `continuousAt_mult`, `paramOfMultiplier_mem` |
| P4, P5 | `Mlc/Research/CardioidRetraction.lean` | `LimbPt.unique`, `LimbPt.eventually`, `continuous_cardioidMap` |
| P7 | the same file | `isPreconnected_preimage_of_retraction`, `exists_open_connected_cardioid`, `nonempty_parameterRealization_cardioid_irrational` |

**Changes against the plan.**

* P1: a general lemma for an attracting fixed point of a holomorphic map. Hurwitz' theorem is not used: φ has the derivative 1 at the point, so it is injective on a smaller disc.
* P3: proved for a repelling cycle of any period q and a ray of exact period qm: |mL − 2πip|² ≤ 2mq log 2 · Re L. This is the form that the other hyperbolic components need.
* P3: p depends on h at first; the integer nearest to m Im L/2π serves for every h.
* P6: the file is in `Research`, since the map λ ↦ λ/2 − λ²/4 was there already (`paramOfMultiplier`).
* P7: "Q → ∞" is not needed. The fibre of ω under σ is one point and M is compact, so small preimages are small. The connectedness is a lemma of general topology.
* P7: the theorem holds for every |l| ≤ 1 that is not a root of unity (`nonempty_parameterRealization_cardioid`); for |l| < 1 this is not new.

**Sources.** The papers of Hubbard and Petersen (1993) were not opened. The inequality is quoted with the constant 2 log d/(Nq), N the number of cycles of rays, in <https://arxiv.org/abs/2504.19081>; the one here is the case d = 2
without the factor N. A short web search found no other formalization; <https://github.com/girving/ray> has the connectedness of M in Lean.

**Limits.** The theorem is classical. It says nothing at the roots of the limbs. p is not identified with the rotation number of α, and a limb is not identified with the part of M in a wake. The proof is checked by Lean; the text has no independent reader.

**Later (update 181).** The theorem is now derived from the case of a cycle of any period ([`hyperbolic_components.md`](hyperbolic_components.md)). `LimbPt`,
`isPreconnected_preimage_of_retraction`, `exists_open_connected_cardioid` and `nonempty_parameterRealization_cardioid` were removed; the retraction
(`continuous_cardioidMap`) is kept.

**Later (update 182).** `isPreconnected_preimage_of_retraction` and `exists_open_connected_cardioid` are back, in `Mlc/Research/Cusp.lean`, for the cusp 1/4
([`parabolic_parameters.md`](parabolic_parameters.md)).
