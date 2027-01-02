# MLC research roadmap

> **Closed on 26 December 2026.** MLC is proved in Lean by another project, [KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc); see [`README.md`](README.md).
> This roadmap is kept as it was and is not continued.

## Goal and current invariant

The target is an unconditional theorem

```lean
LocallyConnectedSpace MLC.mandelbrotSet
```

with an axiom frontier limited to Lean's standard foundations. The active proof
must retain the invariant that every declaration is connected to
`MLC.mlc_conjecture`. The graph currently exposes two open mathematical
inputs, the operational forms of Problem 4.3 and Problem 4.4 (the survey states that the problems,
together with the arguments of its §4.1–§4.4, should imply MLC, and does not state them in this
form; `Mlc/Dudko.lean`), and the fourteen lemmas into which
`Mlc/ProgrammeRoot.lean` decomposes them (see the programme tree below).

Problem 4.3 requires pseudo-Siegel a priori bounds and a realization for all
remaining unbounded satellite quadratic-like cases. Problem 4.4 requires
virtual-Molecule completion, which the survey approaches through partially invariant virtual
Julia sets, and a phase-parameter transfer; the programme asks of the virtual Julia sets only
the parameter nest that they are to give (Lemma VT), and checks them as one route to it. The
graph, axiom audit, and absence of
`sorry`/`admit` remain hard validation gates.

## Research method

Each iteration follows the same cycle:

1. Reach the exact boundary of available mathematics and identify the next
   missing theorem or construction.
2. Search the current literature and isolate the closest published theorem,
   definition, and proof dependency.
   Search Tau Ceti and Mathlib for the theorem and for every general lemma of its
   proof before writing Lean (see "Tau Ceti and Mathlib: use what exists").
3. Formalize the smallest reusable interface and prove every generic
   consequence from that interface.
4. Restrict the unresolved parameter class with an independently checkable
   predicate.
5. Add one class to coverage only after its parameter realization has been
   proved and all graph checks pass.

A successful cycle must replace a mathematical
field or open predicate by a proof, a theorem constructor, or a strict logical
classification.

Method notes from Alpöge's remark on his Lean proof of the Riemann hypothesis
(https://alpo.ge/remark.pdf; a narrative, the proof itself is the Lean development):

- **A model situation first.** The remark starts from a setting where the method is known to
  work and transports its mechanism, with the technical work done by the machine. Here the
  model situation is the neutral case (Theorem 4.2, the left loop of Figure 14) and the
  transported mechanism is PS1–PS4 for the right loop (the satellite case, Problem 4.3).
- **The formal development is the artifact.** The statement of every component is a named
  Lean declaration, and the open parts are an explicit list: the 15 fields of
  `ProgrammeInput` and nothing else (`make check` audits the axioms of the root).
- **A timeline of components.** The programme tree and the Progress table play the role of
  the timeline: each lemma has a source, a status and an attack plan.
- **Independent verification.** The remark relies on a full compile, an axiom list, a kernel
  replay and a second checker. For this repository the analogue is a replay of the grid
  certificates and of the programme theorems by an independent kernel; it is not done yet.

## Class hierarchy

The final coverage argument should organize every `c ∈ M` into disjoint or
prioritized classes:

| Class | Expected route | Status |
| --- | --- | --- |
| Hyperbolic/interior parameters | Convex subspace neighborhoods | Handled by the topological kernel |
| Non-renormalizable and positive-core-entropy parameters | Primitive pull-off and principal/puzzle expansion | Published literature; substantial Lean work remains |
| Bounded-type primitive and satellite ql parameters | Uniform ql bounds plus parapuzzle shrinkage | Published literature; substantial Lean work remains |
| Anti-Molecule primitive parameters | Puzzle levels and phase-parameter transfer | Published literature; substantial Lean work remains |
| Satellite types of quadratic growth (`QG_N`) | Near-parabolic renormalization (Cheraghi–Shishikura, Theorem D) | Published preprint; substantial Lean work remains |
| Remaining unbounded satellite ql parameters | Pseudo-Siegel a priori bounds | Problem 4.3 |
| Virtual bounded-period satellite chains | Virtual-Molecule width amplification | Problem 4.4 |
| Virtual near-neutral chains | Pseudo-Siegel regularization and interpolation | Problem 4.4 |
| Exceptional unclassified boundary points | Contradiction or an explicit singleton/control theorem | Must be empty at completion |

Every class definition must use dynamical data such as first-return type,
relative period, renormalization phase, or geometric control. A class may not
be defined by the local-connectivity conclusion itself. The classes of the
table are refined, with their lemmas, in the programme tree below.

The Progress page draws this hierarchy after the table of the updates (`scripts/typology.py`),
next to the typing of the characteristic fragments of `M` (the valleys, the rabbit, the airplane,
a Misiurewicz parameter, the Feigenbaum point), the objects that the formalization adds, and the
dimension ladder. The hierarchy is the geometric role of a parameter: the interior of `M` contains
the hyperbolic components (that they exhaust it is the hyperbolicity conjecture, a consequence of
MLC that is open); the boundary splits by dimension into a skeleton (the boundaries of the
components, countably many analytic curves, of dimension at most `1`) and a wild part (relative to
the skeleton, of dimension `2`, `BoundarySplit.lean`), and, crossing it, by the renormalization of
the parameter into the eight classes above; the parabolic parameters belong to the class of the
finitely renormalizable parameters and the irrationally indifferent parameters form the class
`neutral`. The wild part depends on the family of curves and differs from the set of Problems 4.3
and 4.4: it contains parameters for which MLC is known, such as the Misiurewicz parameter `c = i`
(an end point of a filament of `M`). The status of every statement of a class
is computed from the Lean sources: proved (a Lean theorem proves it), reduced (a Lean theorem of
`LevelGeometry.lean`, whose statement is the lemma, derives it from a geometric statement about
the level sets, which is itself open), literature-motivated (a theorem of the literature suggests
it and the development takes it as a hypothesis; the dictionary is a parameter of every statement,
so it is a hypothesis about the dictionary, and the bridge from the published theorem is not
formalized) or open (a proposed reading). At
present none is proved, seven are reduced (`T`, `G`, `D`, `VG2`, `VD1`, `VD2`, `VT`), six are
literature-motivated and one is open (`VT1`, the exponential bound for the virtual levels of bounded
type). The lemma `TC′`, the contraction for the pseudo-Siegel degeneration, was the second open one
until update 52, when it became redundant (see "The record argument and the trees of the problems"
below). The
fragments are placed
in the three regimes
that the survey describes after Question 3.1 (the Tan Lei regime, where every hyperbolic component
is small against the scale; the near-neutral regime, where a component of size `≫ δ` reaches the
scale; the quadratic-like regime, where the components of size comparable to `δ` dominate); the
matching of a named fragment with a regime and a class is a reading of the survey.
Each object (tower, level set, nest, collar, stacked annuli, Yoccoz criterion, virtual hull,
dimension, Peano parametrization, ...) is the family of Lean definitions behind one kind of
milestone of the ledger; the timeline of the page is the first update at which each reached each
milestone, and the dots of the table mark the objects on which a statement of the class, or the
Lean theorem that reduces it, depends (computed from the dependency graph of the declarations; the
certified grid, the Yoccoz criterion, the dimension objects and the Peano parametrization lie in
no cone, and the page says so). The tower is an abstract model of the nest of
copies: a sequence of relative periods, kinds and degenerations that the dictionary may assign to
a parameter (an optional tower), and the copies themselves are not constructed.

## Workstreams

### 1. Combinatorial renormalization

Formalize:

- satellite and primitive Mandelbrot copies;
- the finite chain `M = M^(0) ⊋ M^(1) ⊋ ...`;
- relative periods and cumulative first-return times;
- `1/2`-decorations and the primitive exit copy;
- bounded-period and unbounded-period profiles;
- virtual bounded-type and virtual near-neutral predicates.

The output is a total, independently testable classification interface.

### 2. Dynamical first-return geometry

Formalize:

- genuine small Julia cores and their Cantor alternatives;
- phase-indexed first-return domains;
- finite critical-orbit windows;
- local degree and branch multiplicity;
- partially invariant domains and restricted return maps;
- connected hulls inside the ambient Julia set.

The repository already checks compactness and connectedness of `K_c`, the
inclusion `J_c ⊆ K_c`, minimal connected-hull existence, and the transfer from
a dynamical separation estimate to a parameter-puzzle estimate. The next
theorem must construct the required hull inside `J_c` for a real parameter
class and prove its partial invariance.

### 3. Width and modulus estimates

Replace numerical placeholders with proved geometric quantities:

- conformal annulus modulus;
- collar contribution;
- total and local degree;
- distortion or quasiconformal loss;
- vertical, horizontal, and wave width;
- topology- and degree-dependent thresholds.

The principal target is an alternative:

- amplification to a shallower scale; or
- a uniform lower bound on the accumulated parameter separation cost.

The second branch must make the current harmonic-budget sequence diverge under
an explicit loss control.

### 4. Phase-parameter transfer

Formalize:

- moving puzzle domains;
- holomorphic motions;
- the critical-value section;
- winding-number-one and properness arguments;
- transfer of collars or annulus modulus to parameter pieces;
- connectedness of every transferred parameter piece;
- preservation of the finite return-window error.

The target object is
`ParameterRealization M c b`, including the exact
`ConnectedNest.SeparationEstimate`.

### 5. Virtual-Molecule interpolation

Split Problem 4.4 into two independent branches:

1. long virtual bounded-period satellite chains;
2. virtual near-neutral chains.

Each branch must prove a `VirtualMoleculeAPrioriControl` for its class.
Uniform hyperbolicity may provide an a posteriori explanation, but it may not
replace the a priori control required by the construction.

The final coverage theorem must prove

```lean
∀ c ∈ M,
  c ∈ interior M ∨ A.Eligible c ∨
    Nonempty (VirtualMoleculeAPrioriControl c)
```

for the actual candidate system `A`.

## The programme tree: Problems 4.3 and 4.4 as lemmas

`Mlc/ProgrammeRoot.lean` decomposes the two open inputs of `RootInput` into fourteen
lemmas, the fields of `MLC.Research.ProgrammeInput`, and `MLC.mlc_of_programme` proves in
Lean that the lemmas give `RootInput` and hence MLC, for every geometric dictionary
`G : Geometry` (the assignment of a class, a tower and a virtual tower to each parameter).
The lemmas are hypotheses; what is proved is the logic that joins them. The graph shows
each lemma as a node, and `scripts/programme.py` is the catalogue. Conversely, MLC gives the
lemmas for the dictionary with the class `finite` and no tower, so MLC holds exactly when some
dictionary satisfies the programme (`mlc_iff_exists_programme`, `Mlc/Research/Consistency.lean`):
the programme is consistent, and the existence of a dictionary carries no content; the content is
the faithfulness of the dictionary to the dynamics of `f_c`.

### The case tree

Dudko's argument reduces local connectivity at a boundary parameter `c` to a priori bounds
for the quadratic-like renormalization tower of `c`, case by case. The eight classes, equal
in weight in the profile, and the lemmas that each needs:

| Class (`BoundaryClass`) | Type of the renormalization | Source | Lemmas |
| --- | --- | --- | --- |
| `finite` | not infinitely renormalizable | Yoccoz, Hubbard | Y |
| `neutral` | irrationally indifferent | Theorem 4.2 | N |
| `boundedType` | bounded relative periods | Theorem 4.1 (Kahn; Dudko–Lyubich) | TC, B, T |
| `antiMolecule` | primitive levels far from the Molecule | Kahn–Lyubich, §4.2 | A, T |
| `quadraticGrowth` | satellite types of quadratic growth, `QG_N` | Cheraghi–Shishikura, Theorem D | QG |
| `unboundedSatellite` | unbounded relative periods at satellite levels, outside `QG_N` | **Problem 4.3** | G, D, T |
| `virtualBounded` | virtual satellite chain of bounded periods, `n ≫ 1` | **Problem 4.4** | VT1, VD1, VT |
| `virtualNearNeutral` | virtual near-neutral step | **Problem 4.4** | VG2, VD2, VT |

### What is proved

The skeleton of §4.1–§4.3 is checked in `Mlc/Research/Degeneration.lean`, with the
degeneration `W_k` of the levels as abstract positive numbers and the geometric
inputs as hypotheses. For the towers of the quadratic-like classes `W_k = W(f_k)` is the
degeneration of (4.1); for the class of Problem 4.3 it is the pseudo-Siegel degeneration
(see "What is read into the survey").

* `aPrioriBounds_of_jumpCap`: a cap on the jumps of the degeneration (`JumpCap C₀ B₀`: a jump
  `W_{m+1} ≥ C₀ W_m` lands below the ceiling `B₀`) and the dichotomy (4.6) with an additive
  error at most linear in the period, `E(p) = A p`, give `sup_k W_k < ∞` for every tower,
  whatever its relative periods. In the second alternative of the dichotomy, a jump by `C₀`,
  the deeper degeneration is below the ceiling, so `W_{k+n₀} ≤ B₀/C₀`; the first alternative,
  iterated at a distance `n₀` with `c 2^{n₀} ≥ 2`, gives `2 W_{k+n₀} ≤ W_k + 2A/c`; both
  bound the sequence.
* `aPrioriBounds_iff_jumpCap`: given the linear dichotomy, a priori bounds hold if and only
  if the jumps are capped, so the cap is the weakest hypothesis of its shape. A uniform
  growth bound (`aPrioriBounds_of_uniform`, the earlier form of Lemma G) is a stronger one:
  it caps the jumps (`jumpCap_of_growth`).
* `aPrioriBounds_of_tails`: the Teichmüller contraction caps the jumps at the levels of
  relative period at most `P₀` (`jumpCap_of_teichmuller`), so the cap is needed only at the
  levels of relative period above `P₀`. The open content of Problem 4.3 is the tail, at large
  relative period, of two estimates that the survey proves for bounded periods.
* `uniformities_necessary`: both ingredients are needed. (i) By `exists_unbounded_of_superlinear`,
  for every monotone, positive, unbounded `h`, the tower with relative periods `k + 2` and
  widths `h(k+1)` satisfies the Teichmüller contraction (the factor `h(P)/h(1)` for relative
  periods up to `P`), a uniform growth bound when `h` grows by a bounded factor, and the
  amplification with the error `p h(p)` (so the dichotomy, with its first alternative at
  every pair of levels), and its degeneration is unbounded. With `h(x) = x + 1` (growth
  factor 2, quadratic error) this is `exists_unbounded_of_growth_dichotomy`: linear is the
  threshold of the error, even with a uniform growth bound. (ii) The tower with relative
  periods `k + 2` and widths `(k+1)!` (jump factor `k + 2` at every level, which the
  Teichmüller contraction allows) satisfies the dichotomy with a linear error, because for
  every threshold `C` the jump alternative covers all levels above `⌈C⌉` and the finitely
  many lower levels need a small `c` only (`exists_unbounded_of_teichmuller_linearDichotomy`):
  its jumps are uncapped (`factTower_not_jumpCap`), and a cap is needed even with a linear
  error. So the inputs of Theorem 4.1 with period-dependent constants leave a gap exactly at
  unbounded relative periods, and Lemmas G and D are the two halves of it, neither redundant.
* `aPrioriBounds_of_bounded`: for relative periods bounded by `P`, the one-step Teichmüller
  contraction and the dichotomy with a period-dependent error suffice (the error takes
  finitely many values): the argument behind Theorem 4.1. The programme runs on the weaker,
  published form (`aPrioriBounds_of_expGrowth`, below).
* `aPrioriBounds_of_strongAmplification`: the primitive levels, (4.3) with (4.5).
* `ReturnBudget.ofBound`: a bound `B` on the degeneration is a return budget with constant
  loss, so that the existing kernel (`ParameterRealization`) consumes it.
* `Mlc/Research/ExtremalLength.lean`: the extremal length of a family of curves, each given by
  its length measure, for an area measure; no topology on the underlying space is needed.
  Proved: comparison (`extLength_mono`); the series law, that is Grötzsch's inequality
  (`extLength_series`: curves that cross two disjoint regions in succession have extremal
  length at least the sum); the parallel law (`extWidth_parallel`, and for finitely many
  families `extWidth_parallel_finset`: widths in pairwise disjoint regions add up, which is
  the term `p W(f₁)` of (4.1)); the arithmetic of (4.6) (`extWidth_ge_of_series`: if the
  lift `G′` carries the fraction `1 − δ` of the extremal length of `G`, the subcurves
  `G ∖ G′` have width at least `δ⁻¹ W(G)`, so `C_δ = δ⁻¹ → ∞`); and the pullback law
  (`extWidth_pullback_le`: if `φ` carries the curves of `ΓX` to curves of `ΓY` with area
  multiplicity at most `d`, then `W(ΓX) ≤ d W(ΓY)`, the shape of the growth bound of the
  Teichmüller contraction, and the monotonicity of the width under a conformal map for `d = 1`).
  This is the conformal
  foundation of PS4, of the amplification (4.3) and of TC; the dynamical families remain
  open, and the widths of the towers are not yet extremal widths of such families.
* `Mlc/Research/AnnulusModulus.lean`: the model case of the theory, the round annulus
  `{r < |z| < R}` of the plane with Lebesgue measure, in polar coordinates. The family of radial
  segments, which join the boundary circles, has extremal length `log (R / r) / (2π)`
  (`extLength_radialFamily`); the family of circles, which separate them, has `2π / log (R / r)`
  (`extLength_circleFamily`); the two are reciprocal (`extLength_radialFamily_mul_circleFamily`).
  So the abstract definition is the classical modulus, and the series law of
  `ExtremalLength.lean` gives Grötzsch's inequality for concentric annuli
  (`extLength_radialFamily_add_le`). The upper bounds are the
  Cauchy–Schwarz inequality in polar coordinates, the lower bounds the metric `1 / |z|`.
* `Mlc/Research/RectangleModulus.lean`: the second model domain, the rectangle
  `(x₀, x₁] × (y₀, y₁]` with Lebesgue measure. The family of horizontal segments, which join the
  vertical sides, has extremal length `(x₁ − x₀) / (y₁ − y₀)` (`extLength_horizFamily`) and
  extremal width `(y₁ − y₀) / (x₁ − x₀)` (`extWidth_horizFamily`): the widths of the rectangles
  `G ⊃ G′` of the survey (Figure 13, the estimate (4.6)) are computed, not assumed. The upper
  bound is Cauchy–Schwarz along a segment with Fubini, the lower bound the characteristic
  function of the rectangle.
* `Mlc/Research/NestModulus.lean`: the geometric half of Lemma T, the Grötzsch–Teichmüller
  estimate for the annuli of a nest. For a nest of connected parameter pieces `P₀ ⊇ P₁ ⊇ …`
  around `c`, the loops of the annulus `Pⱼ ∖ cl P_{j+1}` are the `C¹` closed curves in it that
  separate `cl P_{j+1}` from the complement of `Pⱼ` (every path from the first to the second
  meets the loop), recorded by their arc-length
  measures (`ConnectedNest.loops`); their extremal width is the modulus of the annulus.
  `ConnectedNest.sum_extWidth_loops_le`: if `P₀ ⊂ B(c, R)` and the closure of `Pₙ` contains a
  point at distance `δ` from `c`, the moduli of the first `n` annuli add up to at most
  `2π log (4 (R + δ) / δ) / (log 2)²`. The proof is the parallel law for the disjoint annuli and
  the metric `1/|z − c|` on the ring `δ/2 ≤ |z − c| ≤ R + δ`, whose area is at most
  `2π log (4 (R + δ) / δ)`: a loop that stays outside the disk of radius `δ/2` meets every ray
  from `c`, so it has length at least `2π` (the argument of `γ − c` sweeps `(−π, π)`), and a loop
  that enters the disk and reaches distance `δ` crosses the ring and has length at least `log 2`
  (the function `log |γ − c|` sweeps `[log δ/2, log δ]`); both are the area inequality
  `λ(f(S)) ≤ ∫_S |f′|` of Mathlib in dimension one. So pieces with `DivergentModuli` (moduli that
  add up to infinity) shrink to `c` and have the `SeparationEstimate` of every cost
  (`ConnectedNest.nonempty_parameterRealization`).
  `ConnectedNest.sum_extWidth_loops_le_coarse` is Grötzsch's inequality for a coarsening: the
  modulus of `Pₙ ∖ cl P_m` is at least the sum of the moduli of the annuli `Pⱼ ∖ cl P_{j+1}`,
  `n ≤ j < m`, because their loops are loops of the thick annulus and they are disjoint; so
  grouping the levels of a nest (for instance in blocks around the micro-copies of `M`) can only
  increase the moduli. *Faithfulness:* the separating `C¹` loops of an annulus are separating
  curves, so their extremal width is at most the classical modulus (the extremal width of all
  separating curves), with equality expected for annuli with piecewise smooth boundary, as the
  parapuzzle pieces have, which is not proved here. So `DivergentModuli` implies that the classical
  moduli add up to infinity, and, by `transfer_iff_phaseParameter` below, it is equivalent to
  Lemma T itself.
* `Mlc/Research/PhaseParameter.lean`: `Geometry.PhaseParameter`, the phase–parameter relation in
  moduli form (an a priori bound on the tower of `c` gives a nest in `M` around `c` with
  divergent moduli), and `Geometry.transfer_iff_phaseParameter : Transfer ↔ PhaseParameter`. The
  direction `PhaseParameter → Transfer` is the geometric half above; the converse takes the nest
  of `Transfer`, which shrinks because its separation estimate has a divergent budget, and passes
  to a subnest (`DivergentNest.lean`). So the moduli form is a lossless reformulation of Lemma T,
  and what is open is the construction of the nest from an a priori bound.
  `ProgrammeInput.transfer` keeps the hypothesis `Transfer`.
* `Mlc/Research/DivergentNest.lean`: nests with moduli bounded below. The nest of the disks
  `B(0, 2⁻ʲ)` has annuli of modulus at least `log(3/2)/2π`, because the circles of an annulus are
  loops of its family (`loopMeasure_circleLoop`, `extWidth_loopFamily_ge`) and the extremal length
  of the circles is known (`extLength_circleFamily`); so `concentricNest_divergentModuli` shows
  that the definition of the moduli of a nest is satisfiable. More generally, every shrinking nest
  has a subnest with `DivergentModuli` (`ConnectedNest.exists_divergentSubnest`): each piece
  contains a disk around `c` and a later piece lies in the half of it, so the annulus between them
  contains round annuli of modulus at least `log(3/2)/2π`.
* `Mlc/Research/AreaMultiplicity.lean`: the hypothesis of the pullback law, proved for the quadratic
  polynomials. `AreaMultiplicity mX mY φ J d` says that the area `J² mX`, pushed forward by `φ`, is
  at most `d mY`; it is additive over a measurable partition of the domain and multiplicative under
  composition. An injective map that is differentiable on a measurable set has multiplicity `1`
  there with `J = |φ′|` (the area formula of Mathlib, with the determinant `|w|²` of the
  multiplication by `w`), and `z ↦ z² + c` is injective on each of the two half planes that
  `z ↦ −z` swaps, so `f_c` has multiplicity `2` and `f_c^p` has `2ᵖ`
  (`areaMultiplicity_fc_iterate`). So, if `f_c^p` carries the curves of `ΓX` to curves of `ΓY`,
  then `W(ΓX) ≤ 2ᵖ W(ΓY)` (`extWidth_le_pow_two_mul_fc_iterate`, and for loops
  `extWidth_le_pow_two_mul_fc_iterate_of_loops` with `loopMeasure_comp`): the width of a
  pulled-back family grows by at most `2ᵖ`, which has the exponential shape of the Teichmüller
  contraction of the survey (§4.3: growth at most exponential in the relative period). In the
  source of that contraction (Dudko–Lyubich, arXiv:2309.02107, §2.5, Proposition 2.7) it is the
  contraction of the renormalization operator on Teichmüller space, so the multiplicity bound is a
  heuristic of the same shape and differs from that mechanism. The
  families of the renormalization levels to which it applies, and the quadratic-like restrictions
  of `f_c^p` to domains, are open.
* `Mlc/Research/VirtualShrinking.lean`: what the dynamical estimate of the survey's route to
  Lemma VT says, and why the route chooses its nest. For a cost
  with non-negative terms and divergent partial sums, such as the canonical cost of a degeneration
  bound, `VirtualJuliaNest.SeparationEstimate` is equivalent to the shrinking of the virtual hulls to
  their origins (`VirtualJuliaNest.separationEstimate_iff`), and `Geometry.virtualTransfer_hulls_shrink`
  derives that shrinking from `VirtualHullRoute`. So the dynamical content of the route is that
  the diameters of the virtual hulls tend to zero, the analogue of the shrinking of the parameter
  pieces for T; the nest and the phase–parameter chart are the rest. The estimate cannot be asked
  of every virtual Julia nest: `VirtualJuliaNest` ties its small Julia sets to nothing but `J_c`,
  and the constant nest of one Cantor set `S ⊆ K_c` with one-point windows
  (`VirtualJuliaNest.constant`) has two points in every hull, which violates the estimate
  (`VirtualJuliaNest.not_separationEstimate_of_two_points`). So the statement for every nest is
  false at each `c ∈ M` whose filled Julia set has empty interior and contains a Cantor set
  (`not_forall_virtualJuliaNest_separation`; the first hypothesis holds when `f_c` has no
  attracting or parabolic cycle and no Siegel disk, and the second because `J_c` is perfect; both
  are classical and not formalized here). At `c = -2`, where the filled Julia set is the interval
  `[-2, 2]`, the hypotheses are checked and the refutation is unconditional
  (`not_forall_virtualJuliaNest_separation_neg_two`, `Mlc/Research/ChebyshevWitness.lean`: the
  orbit of `u + u⁻¹` under `f_{-2}` is `u^(2ⁿ) + u^(-2ⁿ)`, so the points of the filled Julia set
  have `|u| = 1`, are real and lie in `[-2, 2]`, and a real point of `[-2, 2]` has a bounded orbit:
  `neg_two_K_eq`, and the filled Julia set has no interior; the scaled Cantor set of Mathlib lies in
  `[-2, 2]`). The
  parameter `-2` is a Misiurewicz parameter, so a faithful dictionary classes it as `finite` and
  not as virtual: the witness shows that the refutation applies to some parameter, and says
  nothing about the virtual classes. The programme once had this form as a field (see the
  caveats).
* `Mlc/Research/Problem44.lean` and `Mlc/Research/VirtualNest.lean`: the virtual transfer without
  virtual Julia sets. The root consumes only the parameter nest of the virtual transfer, so Lemma
  VT (`Geometry.VirtualTransfer`) is a statement of the same shape as Lemma T: a degeneration bound
  on the virtual levels gives a parameter realization of the canonical budget. The survey's route,
  the partially invariant virtual Julia sets, is one way to prove it, and is checked as a theorem:
  `Geometry.VirtualHullRoute` says that at each boundary parameter of the virtual Molecule some
  virtual Julia nest has its hulls inside `J_c` and partial invariance, and that a degeneration
  bound then gives a nest, a phase–parameter chart into the hulls and the separation estimate of
  the hulls; it gives Lemma VT (`Geometry.virtualTransfer_of_hullRoute`), and with VT1, VD1, VG2,
  VD2 the a priori-control package of the virtual Molecule (`Geometry.virtualControl`). The nest is
  chosen (`∃ V`): the statement for every nest is false (`VirtualShrinking.lean`). The route is no
  lemma of the programme, which is `ProgrammeInput` with a weaker VT. As for Lemma T, VT is
  equivalent to its moduli form (`Geometry.VirtualNest`: a connected nest in `M` around `c` whose
  moduli add up to infinity, `Geometry.virtualTransfer_iff_virtualNest`).
* `Mlc/Research/QuasiInvariance.lean`: the quasi-monotonicity of the extremal width under a change
  of chart.
  `QcEmbedding Ω φ K` is a `C¹` embedding of an open set with invertible derivative and dilatation
  `‖Dφ‖² ≤ K |det Dφ|` at most `K`; an injective holomorphic map with non-vanishing derivative has
  `K = 1` (`QcEmbedding.of_holomorphic`). The area formula of Mathlib gives the hypothesis of the
  pullback law with multiplicity `K` and stretching `‖Dφ‖` (`QcEmbedding.areaMultiplicity`), so
  `extWidth_le_of_qcEmbedding`: if `φ` carries every curve of `ΓX` to a curve that dominates a curve
  of `ΓY`, then `W(ΓX) ≤ K W(ΓY)` (monotonicity of the width under a conformal embedding for
  `K = 1`; invariance for a biholomorphism, by applying it to the inverse). `Separates.image`: a map that
  is continuous and injective on the compact closure of `O`, with `φ '' O` open, carries a loop
  that separates `K` from the complement of `O` to a loop that separates `φ '' K` from the
  complement of `φ '' O` (the first exit time of a path from `φ '' O`). The modulus of an annular
  region (the extremal width of the `C¹` loops in it that separate `K` from the complement of `O`)
  is therefore at most `Kd` times the modulus of every annular region that contains the image
  (`extWidth_loopFamily_le_map`). So the image of a nest is a
  nest (`ConnectedNest.map`), the modulus of each annulus of the image is at least `1/K` times that
  of the original (`extWidth_loops_le_map`), and divergent moduli are transported
  (`ConnectedNest.DivergentModuli.map`). This is the tool that the transport of the moduli between
  the dynamical and the parameter plane needs, for a `C¹` correspondence; a quasi-conformal
  homeomorphism is in general only absolutely continuous on lines, and neither a chart between a
  phase nest and a parameter nest nor the phase nest is constructed.
* `Mlc/Research/Collar.lean`: a quasi-round annulus has a definite modulus. For a level
  `f : U → V` of a renormalization tower with filled Julia set `E = K_f`, the modulus of `V ∖ E`,
  the extremal width of the separating `C¹` loops, is the `C¹` version of `mod⁺(f)`, the reciprocal
  of the degeneration `W(f)` of the survey (4.1): at most the classical modulus and equal to it for
  round annuli, the identification in general belonging to the dictionary; for the annuli of a nest
  it is `D.loops j`. `IsCollar E V Kd r R`: a
  `C¹` embedding `ψ` of dilatation at most `Kd` of a neighbourhood of the closed disk of radius `R`
  such that `E` lies in `ψ(B̄(w₀, r))` and `ψ(B̄(w₀, R))` lies in `V`. The circles of the round
  annulus bound its modulus below by `log (R/r) / 2π` (`extWidth_loopFamily_ge_radii`), the loops
  go to loops of `V ∖ E`, and so the modulus of `V ∖ E` is at least `log (R/r) / (2π Kd)`
  (`IsCollar.ofReal_le_extWidth`): Grötzsch's monotonicity with the quasi-invariance. A nest whose
  annuli all have collars of dilatation at most `K₀` and modulus at least `μ₀/2π` has moduli
  bounded below by `μ₀/(2π K₀)`, hence divergent moduli and shrinking pieces
  (`ConnectedNest.divergentModuli_of_collars`): the form that bounded geometry takes here. The
  collars of the levels of a tower are not constructed.
* `Mlc/Research/RoundAnnulus.lean`: the modulus of the round annulus, exactly. For `0 < r < R` the
  extremal width of the `C¹` loops in `B̄(c, R) ∖ B̄(c, r)` that separate `B̄(c, r)` from the
  complement of `B(c, R)` is `log (R/r) / 2π` (`extWidth_loopFamily_round`): the circles bound it
  below (`extWidth_loopFamily_ge_radii`), and the metric `1/|z − c|` on the ring, of area
  `2π log (R/r)` (`rhoArea_ringMetric_eq`, equal almost everywhere to the metric of the annulus
  off a null circle), in which every separating loop has length at least `2π`
  (`ofReal_two_pi_le_minLength_round`), bounds it above. The same holds for the open ring
  `r < |z − c| < R` (`extWidth_loopFamily_round_open`, a limit of the circles of radius `s < R`),
  the annulus of a round level of a `LevelTower`, whose degeneration is therefore
  `2π / log (R/r)` (`LevelTower.width_eq_of_round`). So the `C¹` modulus agrees with the classical
  one on the round annuli, the model that the collars compare with.
* `Mlc/Research/NestRate.lean`: the rate of the shrinking. A Teichmüller-type estimate, with the
  non-optimal constants of the metric `1/|z − c|`, in the form
  of a theorem about nests (`ConnectedNest.closure_piece_subset_closedBall_of_sum`): if the
  closure of the first piece lies in `B̄(c, R)` and the first `n` annuli have total modulus at
  least `s`, with `κ s ≥ log 8` and `κ = (log 2)² / 2π`, then the closure of the piece `n` lies in
  `B̄(c, 8 R e^(−κ s))`. Hence moduli bounded below by `μ` give the pieces `n ≥ N` radius at most
  `8 R e^(−κ μ n)` (`closure_piece_subset_closedBall_of_uniform`), and uniform collars give the
  geometric decay `exp(−κ μ₀ n / (2π K₀))`
  (`closure_piece_subset_closedBall_of_collars`). The statement that a nest of divergent moduli
  shrinks (`DivergentModuli.shrinking`) becomes quantitative; the rate is that of bounded
  geometry, and the geometric bound is what the construction of the nest has to supply.
* `Mlc/Research/LevelTower.lean`: the degeneration as the reciprocal modulus of an annulus, and what
  follows. `LevelTower` extends `WidthTower` by the filled Julia sets `K_k` and the range domains
  `V_k` of the levels, with `W_k = 1 / mod(V_k ∖ K_k)` (the survey (3.2), (4.1)), the modulus being
  the extremal width of the `C¹` loops that separate `K_k` from the complement of `V_k`: at most the
  classical modulus, and equal to it for round annuli. The sets are data of the dictionary: nothing
  ties them to the dynamics of `f_c`, and every width tower is realized by round levels
  (`WidthTower.exists_levelTower` in `RoundTower.lean`), so the structure has no dynamical content by
  itself and the hypotheses below are meaningful for the sets that the dictionary provides (the
  filled Julia sets and range domains of quadratic-like restrictions, or the regularized sets of the
  pseudo-Siegel levels). A collar of the
  annulus of a level bounds its degeneration by `2π Kd / log (R/r)` (`LevelTower.width_le_of_collar`),
  so Lemma G follows from collars at the jump levels: if at every level that follows a jump by the
  factor `C₀` the annulus has a collar of dilatation at most `K₀` and modulus at least `μ₀/2π`, the
  jumps are capped by `2π K₀ / μ₀` (`LevelTower.jumpCap_of_collars`), and with a linear dichotomy
  the tower has a priori bounds (`LevelTower.aPrioriBounds_of_collars`). This is the reading of PS4
  ("bounded by the uniform quasi-conformal geometry of the pseudo-Siegel disks") as a precise
  geometric hypothesis with a proved consequence; that the pseudo-Siegel disks give such collars at
  the jumps is proposed and open, and the same theorem serves the virtual levels of Lemma VG2.
  `Geometry.PhaseParameterComparison` is the form in which the phase–parameter relation is used at
  the renormalization levels: from a degeneration bound on the tower of `c`, a realization of the
  tower by the annuli of its levels and a nest in `M` around `c` such that the modulus of each level
  is at most `Kd` times the modulus of the corresponding annulus of the nest. With it Lemma T
  follows (`Geometry.transfer_of_comparison`): the moduli of the levels are at least `1/B`, so the
  moduli of the nest are at least `1/(B Kd)`, they add up to infinity and the pieces shrink. A
  quasi-conformal chart between the annuli gives the comparison (for a `C¹` chart this is
  `extWidth_loopFamily_le_map`); the realization, the nest and the chart are what is open. The
  comparison is a statement about the dictionary: it is vacuous for a dictionary without towers.
* `Mlc/Research/CollarCriterion.lean`: the chain from the annuli of a nest to the local connectivity
  at its center, closed at a point. A set is locally connected at the center of a connected nest
  whose moduli add up to infinity (`ConnectedNest.locallyConnectedAt_of_divergent`, the Yoccoz
  criterion). With a uniform lower bound `w` for the moduli and the first piece in the disk of
  radius `R` around `c`, for every `ε > 0` some piece of depth at most
  `max (log 8, log (8R/ε)) / (κ w) + 1`, `κ = (log 2)² / 2π`, is a connected neighbourhood of `c`
  inside the disk of radius `ε` (`exists_relativePiece_of_uniform`): a logarithmic bound on the
  depth, not on the size of the neighbourhood. Uniform collars give `w = μ₀ / (2π K₀)`
  (`locallyConnectedAt_of_collars`,
  `exists_relativePiece_of_collars`); the phase–parameter comparison with a degeneration bound `B`
  gives `w = 1 / (B Kd)` (`Geometry.locallyConnectedAt_of_comparison`,
  `Geometry.exists_relativePiece_of_comparison`). The whole chain is
  `Geometry.locallyConnectedAt_of_collars_and_comparison`: collars of dilatation at most `K₀` and
  modulus at least `μ₀/2π` at the jumps of a level tower of `c`, the linear dichotomy for it, and the
  comparison give the local connectivity of `M` at `c`. The collars, Lemma D and the comparison are
  the explicit geometric statements that are open; the concentric nest has uniform collars
  (`concentricNest_collars`), so the hypotheses of the criterion are satisfiable.
* `Mlc/Research/Stacking.lean`: Lemma D as a geometric statement. Grötzsch's inequality for
  pairwise disjoint measurable sub-annuli (`sum_extWidth_loopFamily_le`: the moduli of the
  sub-annuli add up to at most the modulus of the annulus that contains them, for the loops that
  separate the same `K` from the complement of the same `O`). `LevelTower.StackedAnnuli L C c' A'`:
  for every pair of levels `k`, `k + n`, either the degeneration jumps by the factor `C` at the level
  `k + n`, or the annulus of the level `k + n` contains `p = period k n` pairwise disjoint
  measurable sub-annuli, each of modulus at least `c' / (W_k + A' p)`. This is a proposed sufficient
  form of the amplification, an analogue of the quasi-additivity mechanism of §4.2 (the deeper
  annulus collects the moduli of `p` sub-annuli, with an additive loss in the degeneration that is
  linear in the period); the survey does not state it, and the code encodes measurable regions whose
  loops separate the same set, not pullbacks or the geometry of the orbit. If it holds for every
  threshold, the linear dichotomy holds (`LevelTower.linearDichotomy_of_stacked`): the moduli add up,
  so `c' p W_{k+n} ≤ W_k + A' p`. In the round model the converse holds, the sub-annuli being
  concentric, so Lemma D is equivalent there to the stacked annuli for every threshold
  (`WidthTower.linearDichotomy_iff_stacked`): the geometric form is exact where the geometry is
  trivial. A loss `A'` that does not grow with `p`, `c' / (W_k + A')`, would be strictly stronger and
  fails for a tower of constant degeneration without jumps. With the collars of Lemma G this gives
  `Geometry.locallyConnectedAt_of_collars_stacked_and_comparison`: the one-step Teichmüller contraction,
  collars at the jumps at large relative period, stacked annuli and the comparison give the local
  connectivity of `M` at `c`. The last three are statements about sets of the plane (collars,
  sub-annuli, a nest) and their moduli, while the contraction is an inequality between
  the widths of consecutive levels, which the programme no longer needs
  (`WidthTower.aPrioriBounds_of_unbounded_cap`); that the levels of the dynamical towers satisfy
  the others is open.
* `Mlc/Research/LevelGeometry.lean`: the geometric form of the programme. `LevelGeometry` is a
  `Geometry` together with the level towers behind its towers (`levels c`, `vlevels c`: the sets
  that define the degeneration of the levels, with the widths of the dictionary: the filled Julia
  sets and range domains of quadratic-like restrictions of `f_c` for the quadratic-like classes, the
  regularized sets of the pseudo-Siegel disks for the class of Problem 4.3, whose widths are the
  pseudo-Siegel degenerations); like `Geometry` it is
  a parameter of the statements, and that the sets are the dynamical ones is the faithfulness of the
  dictionary, which the structure does not contain. The statements are dictionary-dependent: for a
  dictionary with no towers the six geometric statements are vacuous and `Yoccoz` carries the whole
  content, and the comparison is more than a bound on widths (for round level sets of constant
  width it asserts a nest in `M` with moduli bounded below, which gives the local connectivity at
  `c`). The virtual level sets are not linked to the virtual Julia hulls of the survey's route.
  For these sets, Lemma G is stated as collars at the large-period jumps
  (`UnboundedCollars`, `VirtualCollars`), Lemma D as stacked annuli (`UnboundedStacked`,
  `VirtualStacked`, the latter for the virtual towers of both subcases: with the error `A' p` a
  function of the period it gives the dichotomy VD1 of the bounded subcase as well as the linear
  dichotomy VD2, `WidthTower.LinearDichotomy.toDichotomy`), and Lemmas T and VT as the
  phase–parameter comparison of the moduli of the levels (`Comparison`, `VirtualComparison`); the
  abstract fields `UnboundedJumpCap`, `UnboundedDichotomy`, `VirtualJumpCap`, `VirtualDichotomy`,
  `VirtualLinearDichotomy`, `Transfer` and `VirtualTransfer` are derived from them. `MLC.mlc_of_levelGeometry`: MLC from the six published lemmas,
  the exponential bound for the virtual levels of bounded type (VT1), and these
  six geometric statements.
* `Mlc/Research/Consistency.lean`: the programme is consistent with MLC. A locally connected set has
  around each of its points a nest of connected open pieces that shrinks to the point
  (`exists_shrinkingNest_of_locallyConnectedSpace`: a decreasing basis of connected open
  neighbourhoods in `S`, thinned so that the `n`-th lies in the ball of radius `1/(n+1)`, and open
  sets of the plane that cut them out), and the pieces of a shrinking nest satisfy the separation
  estimate of every budget (`ConnectedNest.separationEstimate_of_shrinking`), so a locally
  connected set realizes every budget at each of its points
  (`nonempty_parameterRealization_of_locallyConnectedSpace`). The statements of the programme that
  conclude with a parameter realization, T, Y, N, QG and VT, therefore follow from MLC for every
  dictionary (`Geometry.realizations_of_mlc`): no dictionary refutes them unless MLC fails. The
  dictionary with the class `finite` and no tower at every parameter (`Geometry.towerless`) makes the
  other statements vacuous, so MLC gives `ProgrammeInput Geometry.towerless`
  (`programmeInput_towerless`),
  and with `mlc_of_programme` MLC is equivalent to the existence of a dictionary that satisfies the
  programme (`mlc_iff_exists_programme`) and to the existence of a root input
  (`mlc_iff_nonempty_rootInput`). This is a consistency check and no progress on the lemmas: for the
  towerless dictionary the programme is MLC itself, so the content of the programme is in the
  faithfulness of the dictionary.
* `Mlc/Research/Dimension.lean`: the dimension of the fractal against the smooth curves of the
  moduli. The image of a `C¹` loop has Hausdorff dimension at most `1` (`IsLoop.dimH_range_le`), so
  countably many loops cover no set of larger dimension. A `C¹` embedding with invertible
  derivative is locally bi-Lipschitz, so it preserves the dimension of every subset of its domain
  (`QcEmbedding.dimH_image`), whatever its dilatation, and no `C¹` chart carries a smooth curve onto
  a fractal. A `K`-quasi-conformal map distorts the dimension within the bound of Astala (1994:
  dimension `d` goes to at most `2Kd/(2 + (K−1)d)`; not formalized), which is below `2` for `d < 2`,
  so a quasi-conformal map of finite dilatation never carries a set of dimension below `2` onto a
  set of dimension `2`. The charts of `QuasiInvariance.lean` and `Collar.lean` compare the moduli of
  annuli, which are open sets, and say nothing about the dimension of the sets that the annuli go
  around. An
  `α`-Hölder parametrization of a set of dimension `d` by an interval has `α d ≤ 1`
  (`holder_mul_le_one`). `ShishikuraDimension` states Shishikura's theorem (the boundary of `M` has
  Hausdorff dimension `2`; published, a hypothesis here), and gives that the boundary is not covered
  by countably many `C¹` loops, is not the `C¹` image of a set of dimension below `2`, and has no
  parametrization by an interval that is `α`-Hölder with `α > 1/2`
  (`ShishikuraDimension.holder_exponent_le_half`). For the kernel of a nest: divergent
  moduli leave a point, of dimension `0` (`ConnectedNest.dimH_kernel_eq_zero_of_divergent`), and a
  kernel of positive dimension contains a point other than the center, so the moduli add up to a
  finite bound (`ConnectedNest.sum_extWidth_loops_bounded_of_dimH_kernel_pos`); the kernel of a
  given nest need not be the fiber of the parameter (Schleicher), which the dynamics defines.
* `Mlc/Research/BoundarySplit.lean`: the boundary of `M` against families of smooth curves.
  `wildPart E γ` is `E ∖ ⋃ i, range (γ i)`, the part that the loops of a family miss (all of `E`
  for the empty family). `dimH_wildPart_eq`: a set of dimension `d > 1` keeps the dimension `d`
  outside every countable family of loops (countable stability of `dimH`, with the dimension `≤ 1`
  of the loops). `ShishikuraDimension.dimH_wildPart_eq_two`, `wildPart_nonempty` and
  `not_countable_wildPart`: the wild part of the boundary has dimension exactly `2` for every
  countable family, so it is nonempty and uncountable. The skeleton: the boundary of a hyperbolic
  component is a Jordan curve, real-analytic away from its root, and a parameter with an
  indifferent cycle lies on the boundary of a hyperbolic component, so the parameters with an
  indifferent cycle (`HasIndifferentCycle`: the parabolic, Siegel and Cremer parameters) lie on
  countably many analytic images of the circle; this fact of the literature is not formalized and
  enters as the hypothesis `hskel`. `ShishikuraDimension.dimH_noIndifferentCycle_eq_two`: with
  `hskel`, the boundary parameters with no indifferent cycle (a set that does not depend on the
  family) have dimension `2`. The wild part depends on the family (a larger family has a smaller
  wild part) and differs from the set of Problems 4.3 and 4.4: it contains parameters for which
  MLC is known, such as the Misiurewicz parameter `c = i` (an end point of a filament of `M`).
  `frontier_mandelbrot_eq_unresolved`: the
  boundary is the unresolved set `R` of the grid certificate, the same set for every depth of the
  grid, which lowers only the certified bound on its area; `wildPart_subset_unresolved`.
  `ShishikuraDimension.exists_class_dimH_eq_two`: for every dictionary the classes of boundary
  parameters partition the boundary into finitely many sets, so some class has dimension `2` (the
  dimension of a finite union is the largest of the dimensions of its parts). This
  is a statement about the finite partition and holds for every dictionary, for example one that
  labels the whole boundary `neutral`; for the intended dictionary the class `neutral` lies in the
  skeleton, of dimension at most `1`, so other classes carry the dimension, and which ones is not
  determined here.
* `Mlc/Research/PeanoObject.lean`: the same in the category of compact Hausdorff spaces, next to
  the categorical root. `IsPeanoObject X`: `X` is an epimorphic image of the interval (the
  epimorphisms of `CompHaus` are the surjections), and, the epimorphisms being effective, a regular
  quotient: the coequalizer of its kernel pair, a closed equivalence relation on the interval
  (`IsPeanoObject.exists_regularEpi`; for `M` it is the kernel pair of the chosen parametrization,
  and the landing relation of the rays, which lives on the circle of angles and gives the
  pinched-disk model, is a different statement that is not formalized). A Peano object is locally
  connected
  (`IsPeanoObject.locallyConnectedSpace`: a surjection of a compact space onto a Hausdorff space is a
  quotient map, and quotients of locally connected spaces are locally connected). Given the
  Hahn–Mazurkiewicz theorem (`HahnMazurkiewicz`, the converse for metrizable continua; published,
  not formalized) and the connectedness of `M` (Douady–Hubbard), `Categorical.MLCConjecture` holds
  exactly when `mandelbrotCompHaus` is a Peano object, exactly when it is a regular quotient of the
  interval (`mlc_iff_peano`, `mlc_iff_regularEpi`). For the boundary no hypothesis is needed
  (`mlc_iff_peano_boundary`): `Categorical.MLCConjecture` holds exactly when `boundaryCompHaus` is a
  Peano object, the parametrization being the landing map of the parameter rays, from
  Carathéodory's theorem (`Mlc/Foundations/FCaraExtension.lean`, `FCaraMandelbrot.lean`:
  `mandelbrot_locallyConnected_tfae`, `exists_landing_map`; analytic part from Tau Ceti). Given Shishikura's
  theorem, no epimorphism from the interval onto `boundaryCompHaus` is `α`-Hölder with `α > 1/2`
  (`ShishikuraDimension.holder_exponent_le_half_of_epi`): the parametrization of the boundary that
  MLC provides is wild.
* `Mlc/Research/CopyChains.lean`: nests of little copies of `M` and the limits of their centers
  (the necklace statement; see "The nests of copies" below). `Nest.isConnected_compl_iInter`: the
  kernel of a nest of full continua is a full continuum; `Nest.exists_unique_limit` and
  `Nest.tendsto_diam_zero_iff`: the centers of a nest converge exactly when the diameters tend to
  `0`, and then to the only point of the kernel (invariant under homeomorphisms,
  `Nest.tendsto_diam_zero_iff_of_homeomorph`). `copyChain_const_or_shrinks`,
  `finite_large_iff_exists_period`, `finite_large_iff_chains_shrink`: finitely many copies of
  diameter at least `ε` (`P₀`) makes every chain constant or shrinking, and is equivalent to the
  diameter of the copy of a window tending to `0` with its period; the converse from the
  shrinking of every chain needs a laminar family of fat sets with finite ancestors.
  `finite_large_of_fat_cores`, `exists_unique_limit_of_fat_cores`: the area argument of the
  survey's Conjecture 1.2 (disjoint cores of area at least `κ` times the square of the diameter of
  the copy give `P₀`, hence the shrinking of every nest), with the conjecture as a hypothesis;
  `tendsto_diam_zero_iff_volume_kernel_zero`: a fat nest with a kernel of zero area shrinks. The
  monoid of tunings acts (`exists_unique_fixedPoint_of_shrinking`: a shrinking nest has a unique
  fixed point of the tuning; `not_tendsto_orbit_skewSquare`: shrinking cannot be dropped, an
  injective continuous map of the square with nested images has orbits that do not converge;
  `units_eq_one_of_proper_copies`: a tuning with a proper copy as image is not invertible), and in
  the traversal no copy is the first one met when the roots are dense
  (`not_exists_first_of_dense`) while the enumeration by period is injective
  (`encounterIndex_injective`).
* `Mlc/Research/TuningWords.lean`: Douady's tuning of angles as a substitution of binary words.
  The substitutions form a monoid whose only invertible elements are the identity and the exchange
  of the digits (`TuningWords.eq_id_or_swap_of_inverse`, `TuningWords.card_units`: the group of
  units has order `2`, complex conjugation of angles), a substitution of blocks of one length with
  the first smaller than the second preserves the lexicographic order
  (`TuningWords.lex_substList`), and the third iterate of the period doubling is the prefix
  `01101001` of the Thue–Morse word (`TuningWords.period_doubling_prefix`).

The assembly (`ProgrammeInput.completion`, `.problem43`, `.problem44`, `RootInput.ofProgramme`,
`mlc_of_programme`) uses only the three kernel axioms.

### What is read into the survey

The survey states the cases, Theorems 4.1 and 4.2, the two problems, and, for Problem 4.4,
the strategy of partially invariant virtual Julia sets. It does not state the lemmas
G, D, VT1, VD1, VG2, VD2, VT (nor the lemma TC′ of the earlier programme). They are the reading
proposed here, from the place where the proof of
Theorem 4.1 stops: its two uniformities fail for unbounded relative periods, the base
`Δ_p` of the Teichmüller contraction (§4.3: "Alternative (ii) is prevented by the Teichmüller
contraction"; the exponent is the index of the level, `O(Δ_p^m)`) and the additive error `O_{p_n}(1)` of (4.3) (§4.2: "the period `p_n` is
assumed to be big but still bounded"). The pseudo-Siegel disks of Theorem 4.2 are the
survey's tool for the near-neutral case, and the right loop of Figure 14 is its strategy for
the satellite case. Whether pseudo-Siegel disks give the jump cap and the linear
dichotomy is the question that Problem 4.3 asks.

A literature pass (arXiv sources, read in the text) sharpened the reading:

* **The widths of Problem 4.3 are pseudo-Siegel widths.** The quadratic-like degeneration
  `W(f_k)` is unbounded in some classes of unbounded satellite type: Sørensen's examples,
  and the class `QG_N` of Cheraghi–Shishikura (arXiv:1509.07843, abstract and §1.4), lack
  a priori bounds. A bound on `W(f_k)` for every unbounded satellite tower would be false.
  The survey asks for *pseudo-Siegel* a priori bounds, with the invariant degeneration of the
  parabolic fjords consumed by the disks (§4, before §4.1). So the tower of the class carries
  the pseudo-Siegel degeneration, and Lemmas G and D are about it (and TC′ was, until update 52). In the neutral case
  the bounds are uniform in the size of the continued-fraction entries (Dudko–Lyubich,
  arXiv:2210.09280, Theorems 1.1–1.3).
* **The Teichmüller contraction is published for bounded periods, in an exponential form.**
  Dudko–Lyubich, arXiv:2309.02107, Proposition 2.7, gives `W(Y_n ∖ X_n) = O(Δ_P^n)` with `Δ_P`
  depending on the bound `P` of the relative periods (the exponent is the index of the level, not
  the period; two docstrings and an earlier version of this file misread it); no source gives a
  factor uniform over unbounded periods. Lemma TC is therefore stated for bounded type, in the
  exponential form, and Lemma TC′, the version for the pseudo-Siegel degeneration, is redundant
  (see "The record argument and the trees of the problems").
* **The error of the dichotomy is not given as a function of the period.** The thresholds
  (`M(p)` in Kahn's Theorem 3.1, `C_{δ,P}` in the Wave Lemma estimate, the threshold of the
  Covering Lemma, `C ≫_{p_n} 1` in §4.1 of arXiv:2309.02107) depend on `p` implicitly. A
  decomposition with a linear topological error exists (Kahn–Lyubich, arXiv:2601.21905,
  Theorem 3.9: `W(S) − O(|χ(S)|) ≤ 2 ∑ W(α) ≤ W(S)`, an error `O(p)` for a disk with `p`
  holes), which is the evidence for the linear error of Lemma D, but it is not the dynamical
  dichotomy. By `uniformities_necessary`, a superlinear error does not suffice, so the rate
  in `p` is a genuine part of Problem 4.3.
* **Partial results.** The class `QG_N` (Cheraghi–Shishikura, Theorem D; for example
  `p_i = ±1`, `q_{i+1} ≥ q_i²`) has local connectivity of `M` by near-parabolic
  renormalization, and is the published class `QG`; Levin proves rigidity under a faster
  growth of the denominators. Dudko–Lyubich (arXiv:2309.02107, Theorems A–B) treat all
  bounded relative periods. For Problem 4.4, Kahn–Kapiamba–Lyubich (arXiv:2606.27272,
  "MLC for parabolically bounded primitive renormalization", Theorems A and C) prove a
  priori bounds and MLC for primitive types that can approach the cusp of `M`, and describe
  the general virtual renormalization as forthcoming. The sector bounds of Variation I (the
  source [19] of the survey) are cited as a manuscript and were not found on arXiv; Variation
  II (arXiv:2509.23031) extends the pseudo-Siegel bounds to `ψ^•`-quadratic-like Siegel
  maps.

### The record argument and the trees of the problems

Update 52 decomposed Problems 4.3 and 4.4 further, with a breadth-first search at every node: the
literature that adjoins the definitions, and analogies from group theory, combinatorics, algebraic
topology and other areas (Kleinian groups and Bers slices, the Masur–Minsky distance formula and
hierarchical hyperbolicity, Perron–Frobenius and entropy, fixed-point and shape theory, potential
theory, the Schwarz lemma). The trees are in `docs/problems/*.json`, five clusters of 144 nodes
(G, D, T, TC and V; update 53 below extends them), each with a statement, how its children combine (AND, OR), a status, the
sources (read or only named), the analogies with a verdict (transfers as a theorem, template only,
caution, irrelevant) and the pitfalls; `scripts/problems.py` wires them into the two problems and
adds what the formalization knows, and the page of the proof spine shows them as the views
`#p43` and `#p44`, with the process log of the ledger below each tree. The agents' claims are
labelled as read or named, and a node counts as proved only when a Lean theorem listed on it exists
(`scripts/test_problems.py`). The findings that changed the formalization:

* **Lemma TC′ is redundant** (`WidthTower.aPrioriBounds_of_unbounded_cap`,
  `Mlc/Research/RecordArgument.lean`). A cap on the jumps at the levels of relative period above
  `P₀`, the linear dichotomy and infinitely many levels of relative period above `P₀` give a priori
  bounds, with no contraction. At a record (a level where the degeneration exceeds every earlier one
  and a threshold) the amplification is impossible, since it would give an earlier level with twice
  the degeneration, so the level jumps; the cap forbids a jump at a large period, so the record has
  relative period at most `P₀` and the next level is a record again; all later levels then have
  period at most `P₀`, which contradicts the supply of large levels. `Geometry` records that the
  relative periods of the class of unbounded satellite type are unbounded
  (`unboundedSatellite_spec`), and `ProgrammeInput` loses the field `unboundedTeichmuller`: the
  open content of Problem 4.3 is G and D. For the virtual near-neutral class the dictionary does
  not say whether the virtual periods are bounded (the survey describes the subcase by `n = 0`,
  one virtual step of large period): `VirtualTeichmuller` (VT1) is stated for every virtual tower of
  bounded relative periods, of either subcase, and `virtual_hasBound` splits the cases, the record
  argument covering the unbounded ones and VT1 the bounded ones. A review of the first version of
  this update, which assumed unbounded virtual periods for the class, found that the assumption
  excluded a possible case; the version here has none.
* **The published contraction is exponential in the level** (Dudko–Lyubich, arXiv:2309.02107,
  Proposition 2.7: `W(Y_n ∖ X_n) = O(Δ_p^n)`, the exponent being the index of the level), and
  not one level to the next. For a tower of bounded relative periods the field that the programme
  had, `W_{k+1} ≤ Δ_P W_k`, is stronger (`expGrowth_of_teichmuller`; a width that is `1` at even
  levels and `Δ^k` at odd levels satisfies the exponential bound and no one-step bound), while for
  unbounded periods the two are incomparable (the factorial tower satisfies the one-step form and
  has no exponential bound); `TeichmullerContraction` and `VirtualTeichmuller` are now the
  exponential form, and the recursion runs on it
  (`aPrioriBounds_of_expGrowth`: a record that jumps by `C` above the base makes the next level a
  record, so the degeneration grows like `C^j`, which beats `Δ^j`). Docstrings that read the
  exponent as the period (`Degeneration.lean`,
  `Published.lean`, `Problem43.lean`, `AreaMultiplicity.lean`) are corrected.
* **Lemma D is an abstract uniform threshold.** The linear error is equivalent, in the model of
  the towers, to a threshold independent of the period, the analogue of the threshold `M(p)` in
  Kahn's theorem on the loss of weight
  (`linearDichotomy_iff_uniformThreshold`; the model has widths only, and not Kahn's maps,
  geodesics or the uniformity across maps), and a super-optimistic form, with a threshold
  independent of the period, already gives the bounds (`aPrioriBounds_of_superOptimistic`, the
  form that Kahn–Kapiamba–Lyubich use, arXiv:2606.27272). Stacked annuli are the amplification
  alternative for splittable annuli (no new content, `linearDichotomy_iff_stacked`). The published
  thresholds depend on `p` without a rate, and none of the sources proves the statement for the
  satellite levels of unbounded period.
* **Lemma G has no source that proves or refutes it.** For the quadratic-like widths G and D cannot
  both hold at the parameters whose Julia set is not locally connected (Levin; Sørensen; the
  refutation is conditional on D), so the widths must be the pseudo-Siegel ones, and PS1
  and PS4 are the hard core. The collar form is a restatement of the width bound for simply
  connected targets. The neutral case is published (Dudko–Lyubich, arXiv:2210.09280; with Lyubich,
  arXiv:2609.37383 for the rigidity of the attractor; with Lim, arXiv:2609.15500 for the uniform
  bounds of pseudo-bubbles).
* **Lemma T is local connectivity.** For every dictionary, `Transfer` is equivalent to the
  phase–parameter relation in moduli form, and the agents' reading is that it is open local
  connectivity of `M` at the parameters with a bounded tower, so that T and VT are MLC at those
  parameters and the content is rigidity. The route from a priori bounds to rigidity passes through
  the strong local connectivity of the puzzles or a bounded Teichmüller diameter (Kahn–Kapiamba–Lyubich,
  arXiv:2606.27272, §1.1 and Theorem B, which relies on a manuscript in preparation): a hidden
  hypothesis of the survey's route.
* **Problem 4.4.** The definitions of the virtual objects are in manuscripts in preparation (the
  survey states a strategy), the case split is per parameter while the survey argues per level, and
  the hull route holds only for a chosen nest. Kahn–Kapiamba–Lyubich cover the parabolically
  bounded primitive families.

New in the formalization, besides `RecordArgument.lean`: `ContractionModel.lean` (the Schwarz–Pick
lemma, from Mathlib's Schwarz lemma, and the linear escape of a renormalization orbit with the
exponential bound of the width: the arithmetic behind the published contraction, with no dynamics)
and `HarmonicSums.lean` (an inequality of the kind that closes the quasi-additivity law). Newer
sources named by the searches, whose abstracts were read: Drach, arXiv:2611.17326 (a hyperbolic
area proof of the Covering Lemma, with a version for maps of infinite degree); Ye, arXiv:2609.23834
(the hyperbolic area method for wandering domains); Wang, arXiv:2610.11793 (local connectivity of
the filled Julia set bundle); Lomonaco–Petersen, arXiv:2504.16195 (quasiconformal compatibility of
satellite copies). Problems 4.3 and 4.4 stay open.

### The gap theorem: bounded, or the degeneration runs away

`Mlc/Research/RunawayGap.lean` reads the record argument by itself. Under a dichotomy the first
level above a threshold jumps, and so does every level after it.

* **What Lemma D is, in the model of widths** (`linearDichotomy_iff_bounded_or_runaway`): a tower
  has the linear dichotomy exactly when it has a priori bounds or `W_{k+1}/W_k → ∞`. So D excludes a
  moderately unbounded degeneration and says nothing about a runaway; for bounded relative periods
  the dichotomy with any error `E(p)` is the same statement (`dichotomy_iff_linear_of_bounded`).
* **Given D, the cap G is the absence of runaway** (`unboundedJumpCap_of_noRunaway`,
  `unboundedNoRunaway_of_jumpCap`): infinitely many levels grow by less than a fixed factor.
* **Problem 4.4:** given VD1 and VD2, the two lemmas VT1 and VG2 together are equivalent to the
  absence of runaway of the virtual towers (`virtual_lemmas_iff_noRunaway`).
* **Average type** (the passage from uniform to non-uniform hyperbolicity): given D, an
  exponential bound at infinitely many levels is enough (`aPrioriBounds_of_frequently_le_pow`);
  if the degeneration grows from a level to the next by at most `D k`, bounded geometric means of
  the `D k` along a subsequence are enough (`aPrioriBounds_of_average_growth`), and so are
  independent identically distributed levels with `E log D < ∞`
  (`ae_aPrioriBounds_of_integrable_log`). If the degeneration of a level is polynomial in its
  period, relative periods with bounded geometric means are enough
  (`aPrioriBounds_of_period_bound`), which allows unbounded type.

* **Sparse thresholds** (`width_le_linear_of_sparse_thresholds`): the error of the dichotomy may be
  an arbitrary function `E(p)` of the period, if at the windows of the word it is at most linear
  in the level (the large periods are sparse compared with `E`), and the degeneration is
  exponentially bounded at infinitely many levels; then `W_k ≤ B'(k+1)` and the moduli have a
  divergent sum (`not_summable_one_div_width`). So for such words the linear error of Lemma D is
  replaced by the error that the published dichotomy has (`uniformities_necessary` shows that a
  superlinear error does not suffice for every word).

*What is not claimed.* The growth bounds in terms of the combinatorics are hypotheses that no
source states: the published exponential bound is for periods bounded by `p̄`, with an unspecified
dependence of the base on `p̄`. Reading the proof of Proposition 2.7 (arXiv:2309.02107, §2.5): the
dilatation of the hybrid conjugacy is a product over the levels, one factor from a compactness
constant of the copy of that level, so the growth is one factor per level with a constant of a
finite window of the word, which is the shape of the hypotheses above; the constants of
Theorems 4.1 and 6.1 there are stated for a bound `p̄` on the periods of the whole tower, so their
window-local form is a hypothesis too. **The question of how that base depends on `p̄` is answered,
negatively, by the text:** every constant of the paper is qualitative. Proposition 2.7 takes
`Δ = Δ_p̄` from the compactness of the finitely many maximal copies of period at most `p̄`;
Theorems 4.1 and 6.1 hold for `n ≫_{p̄,δ} 1` and `K ≫_{p̄,δ,n} 1` (the dichotomy there is
"`W•(F) ≥ 2K`, or the `n`-th renormalization is satellite and the previous level has a
`δ`-almost periodic rectangle of width `≥ K/20`"); the beau bounds have a `μ` that depends only on
`p̄`. No rate in `p̄` is stated or follows from a compactness argument, so a base polynomial in the
periods of a window is not published, and the hypothesis `∀ P ∃ C` of `WindowGrowth` (no rate) is
exactly the published shape. Bounds on the geometric means of the periods therefore need a new
quantitative input, not a re-reading of the paper.

- **Bounded windows** (`Mlc/Research/BoundedWindows.lean`). The product over levels in the proof of
  Proposition 2.7 has, at the level `k`, a compactness constant of a *window* of the word: the
  copy of the level `k` and, because the parameter must stay away from the cusp of a satellite
  copy, the next letter. The hypothesis `WindowGrowth m` records exactly this: for every `P` a
  constant `C_P` with `W_{k+1} ≤ C_P W_k` at every level whose `m` relative periods are at most `P`.
  Given the linear dichotomy, **infinitely many bounded windows give a priori bounds**
  (`aPrioriBounds_of_frequently_bounded_window`: this is `aPrioriBounds_iff_frequently_growth` with
  the growth at a bounded window), and so a tower without a priori bounds has a period above `P`
  in every window from some level on, for every `P` (`eventually_large_window_of_not_aPrioriBounds`).
  In the dictionary this is a **reduction of Lemma G to the fast words**
  (`Geometry.unboundedJumpCap_iff_fastNoRunaway`): given D and the window-local growth, the jump
  cap of Problem 4.3 is equivalent to the absence of runaway for the towers in which every window
  contains a large period from some level on; the other towers of the class have a priori bounds.
  The same holds for Lemmas VT1 and VG2 of Problem 4.4
  (`Geometry.virtual_lemmas_iff_fastNoRunaway`). The window length `m` is arbitrary throughout,
  since it is not known how many neighbouring periods the published constants depend on.
  Two measure-theoretic and topological corollaries, both with no moment condition:
  for independent relative periods that are not concentrated at infinity (every law, if they are
  identically distributed: some `P` has positive probability) two adjacent periods at most `P`
  occur infinitely often almost surely, by the second Borel–Cantelli lemma on the disjoint blocks
  `{mk, …, mk+m-1}` (`ae_frequently_bounded_window`), so **almost every tower has a priori bounds**
  (`ae_aPrioriBounds_of_independent_periods`); and the words with infinitely many bounded windows
  form a residual set of the Baire space of words, jointly with the shrinking words
  (`generic_shrinking_and_bounded_windows`). The words left out are those in which every window
  contains a large period, a null and meagre set, and they are where the pseudo-Siegel bounds
  are needed. This is a soft reduction, in the model: it shows what the two missing dynamical
  inputs (the dichotomy D and the window-local constants for windows of unbounded periods) would
  imply, not that they hold.

- **The fast words against the published criteria** (`Mlc/Research/PublishedCriteria.lean`; the
  statements below are read from arXiv:1509.07843 and arXiv:0710.4406). For satellite parameters of
  unbounded type three growth criteria for the denominators `q_k` of the rotation numbers are
  published. *Cheraghi–Shishikura, Theorem D*: if `b_{1,1} ≥ N`, `b_{i,j+1} ≥ b_{i,j}²`,
  `b_{i+1,1} ≥ q_i²` for all `i`, then `diam M(⟨p_i/q_i⟩_{i≤n}) ≤ Cλⁿ`, so `M` is locally connected
  at `c` (the maps lack a priori bounds, by the authors). *Levin, Theorem 1(2)*: if along
  satellite renormalizations of absolute period `n_m` one has `limsup log q_m / n_m > 0`, then `M`
  is locally connected at `c`; it is a condition at infinitely many levels. *Levin, Theorem 2*
  (and 7): `limsup |t_{m+1}|^{1/q_m} < 1` with `q_m → ∞` (for `t = ±1/q`: `log q_{m+1} ≥ ε q_m`)
  gives local connectivity of `M` at `c` and a non-locally connected Julia set. The map of the
  space of period sequences, proved in Lean:
  * infinitely many bounded windows (any length `m`) ⇒ a priori bounds, given D and the
    window-local growth; this contains the criterion on bounded geometric means, because a
    tower without bounded windows has `L ^ n < period 0 n` for every `L`
    (`lt_period_of_not_hasBoundedWindows`);
  * quadratic growth ⇒ fast (`quadGrowthTail_not_hasBoundedWindows`), the extreme of the fast
    part, where Cheraghi–Shishikura's near-parabolic method replaces a priori bounds;
  * Levin's Theorem 1(2) has the form of `FastSatellite.lean` (infinitely often the next window is
    below the threshold of its prefix) with the explicit threshold `exp(−ε·period)`, and it
    needs only infinitely many levels;
  * **the tower `q_k = k + 2` is fast, has an infinite geometric mean, and satisfies none of
    the three published criteria** (`exists_fast_tower_outside_published`). By the same
    inequalities `q_{k+1} ≈ q_k^{3/2}` and the alternating towers `2, H_1, 2, H_2, …` with
    `H_{k+1} = H_k³` lie outside them (not formalized). So the part of Problem 4.3 that nothing
    published reaches contains the polynomial and the moderately fast towers, and a priori bounds
    there would need the window-local constants with a rate that the source does not give
    (above).

**A claimed route for the tower `k + 2` (issue 101).** Two Zenodo preprints of D. Redkin
(doi:10.5281/zenodo.25247529 and 25251537; AI-assisted, not verified, first check in
`docs/issues/101-satellite-copies-preprint.md` and `docs/redkin/README.md`) claim the shrinking of the
nested satellite copies with angles `±1/q_j`, `q_j` nondecreasing to infinity, by a comparison of the
logarithms of the multipliers of marked cycles under straightening, started by Kapiamba's finite-height
estimate; they say that this gives neither Lemma G nor Lemma D. Three modules formalize it, built against the real
imports and depending on the three standard axioms only. `Mlc/Research/RedkinLogs.lean` proves outright, over the
complex numbers, the algebra (2.6)–(2.7) of the comparison of the logarithms and Lemma 2.3 (`one_level_transfer`, with the
order of the constants that prevents a loss at every step). `Mlc/Research/RedkinScheme.lean` formalizes the scheme over the
`WidthTower` (the one-step transfer derived from the pointwise readings of Propositions 2.1 and 2.2, the backward induction,
the gap conditions (2.12) and (2.13) with the example of unbounded ratios, the shrinking, the unique common point, the
preliminary tuning, `polyTowerFrom_redkin_shrinks` for the towers `k + m + 2`), with the analytic estimates as hypotheses of
those theorems only; the estimates are not in the tree, and their proofs are not verified.
`Mlc/Research/NecklaceNest.lean` is the phase–parameter step for chains with a scale law: pieces that are round at the scales
`s_j`, with `s_{j+1} q_{j+1}² ≤ C s_j`, have divergent moduli (`divergentModuli_of_scale_law`); the roundness of the parameter
pieces, uniform in the denominators, is the one analytic input (question Q28).

### The decomposition wave: fifteen levels and the referee pass

Update 53 split the open leaves of the trees much further, by the process that the project
follows: split a statement into statements that together imply it, close those that Lean or the
literature closes, and split the others again. Eleven research agents took one part each of the
trees (the satellite route of Lemma G; its routes B, C and D; the amplification of D; the Wave Lemma
and the pseudo-Siegel degeneration of D; the transfer T; the Teichmüller contraction; the virtual
tower and its rigidity; the virtual widths along a chain; the virtual Covering and Wave Lemmas; the
alternative routes of a breadth search; the foundations of the dictionary) and added 2046
statements, in `docs/problems/ext/*.json`. The trees of Problems 4.3 and 4.4 are now 15 and 13
levels deep (1416 and 777 statements below the roots; the earlier maximum depth was 5), and the
agents wrote 122 Lean modules (`Mlc/Research/Wave/`, about 24 000 lines, the three ground axioms
only, checked by `make check`; `scripts/wave.py` names the clusters, and the graph of the proof
reaches them through side roots).

**What Lean closes there** is the arithmetic, the order theory and the combinatorics of the
sub-lemmas, the logic of the abstract towers, and the equivalences between the statements: for
every dictionary Lemma T is the open local connectivity of `M` at the parameters with a bound
(`transfer_iff_phaseParameter_iff_openLC`), and Lemma VT is the same at the virtual parameters
(`virtualTransfer_nest_openLC`); the linear dichotomy is the trichotomy at the records
(`linearDichotomy_iff_recordTrichotomy`); estimate (4.6) is an equivalence with the constant
`(1 − δ)/δ` (`grotzsch46_iff`); in a compact space the rigidity of the members with a priori bounds
is the shrinking of the prefix classes (`rigidBounded_iff_shrinks`). The geometry stays in the
hypotheses: quasiconformal maps, the Riemann mapping theorem, the Jordan curve theorem, hyperbolic
metrics of annuli, holomorphic motions and Fatou coordinates are absent from Mathlib, and each
leaf that needs them is marked as needing new definitions.

**The referee pass.** A claim that Lean closes a node is the claim of the agent that wrote the
Lean, so a second set of agents re-read, in every cluster, each closed node, the statement of its
theorem and the definitions that it uses, with Lean probes where a reading had to be tested. Of
498 closed nodes, 68 were flagged (56 abstractions, 6 vacuous, 1 about something else, 5 unclear),
33 were demoted to partial, 13 edges did not have the shape that the author claimed, and 103 claims
were questioned (`review` and `claims` in the extension files, notes on the nodes in the page).
Most closed nodes are real arithmetic or logic in the planar model of towers and nests, and about
a third of the closures in some clusters restate their target (a model equivalent to its
conclusion) or duplicate the theorem of another node. `scripts/problems.py` applies three rules to the
state of a node: a node that Lean proves exactly while a statement below it is still to do is shown
as open (its theorems prove an abstraction and are listed as bearing on it; an OR node keeps its
closure), a provable node that a non-partial edge theorem proves from closed children is closed,
and the routes to the retired lemma are moot.

Findings (the page lists them with their evidence, `FINDINGS` in `scripts/problems.py`):

* **The package `yoccoz-theorem` is vacuous.** Its `modulus` is the integral of `exp(−|z|²)`, of
  total mass `π`, so the moduli of disjoint annuli are summable, `NonRenormalizable c` is false
  for every `c`, and `yoccoz_theorem` and its Grötzsch criterion prove nothing about Julia sets
  (`WT1.not_nonRenormalizable`; the repository does not use them).
* **Two routes that looked independent are reformulations.** For one tower the exponential bound
  and a priori bounds are equivalent under the halving dichotomy, and so is the cap at the records
  under the linear dichotomy: uniformity in the period needs a family of towers, and is open.
* **The model closures that restate their target** (referees, by Lean probes): the three inputs
  of the virtual comparison are equivalent to the relative exponential form, the virtual
  contraction model is equivalent to VT1, the weakened comparisons of Lemma T assume the
  phase–parameter relation, `UniformHyperbolicity` and the attractor and scaling data contain
  the conclusions that they give.
* **The dictionary is not tied to the dynamics.** `FaithfulDictionary` constrains four of the
  eight classes and has no completeness clause: the dictionary with the class of quadratic growth
  everywhere and no towers is faithful, and satisfies the programme exactly when MLC holds. The
  open content of Problems 4.3 and 4.4 includes the faithfulness of the dictionary to `f_c`, whose
  chains the library constructs for lengths 0 and 1 only.
* **Corrections:** the threshold of the loss of weight, in the form of the published bookkeeping,
  is unbounded along the periods of a tower of unbounded relative periods
  (`published_threshold_not_bounded`); the alternatives of the pull-offs with the contraction do
  not bound a tower (`pullOffs_not_enough`); closure by convergent approximants is circular
  (`tendsto_all_selections_iff`); the pitfall that the dichotomy fails off the records is void.

**The frontier.** After the pass Problem 4.3 has 644 live leaves, of which 186 are proved in Lean,
248 are published (literature, not formalized) and 210 are to do; Problem 4.4 has 502, of which
133, 166 and 203. The leaves that are open, unclear or provable and not formalized number 449
(the foundations included): 179 are open statements of the literature type, 81 are open and need
new definitions, 80 provable ones need new definitions, 48 are unclear statements of the literature
type, and the rest is small (29 provable and formalizable now, each with a Lean theorem that
proves an abstraction of its text, and 32 others). They concern pseudo-Siegel degeneration at the satellite
levels (uniform Wave Lemma and near-rotation constants independent of the period, absolute
thresholds, welding and regularization), the rigidity inputs of Lemma T (puzzle diameters,
holomorphic motions of tilings), the virtual objects of Problem 4.4 (virtual hulls, the virtual
width and the virtual renormalization operator, whose definitions are in manuscripts in
preparation), and the faithfulness of the dictionary. Closing every leaf of a lemma leaves the
lemma open until its edge theorem is faithful, and Problems 4.3 and 4.4 stay open.

### The register of the open statements

The 449 leaves that stay open, unclear or provable and not formalized after the referee pass are
many, and many of them are the same statement in different clusters, a routine piece, or a restatement
of a sibling. A third set of agents read them in seven slices and grouped them into distinct
statements, and a merging pass joined the duplicates across slices: `docs/problems/register.json`
holds 237 statements in 14 groups, each leaf of the frontier in exactly one statement
(`scripts/test_problems.py` checks the coverage). An entry has the statement with its objects and
quantifiers, its kind, the lemmas that need it, the leaves that it covers, a difficulty, the closest
published result and what is missing, what would close it, and whether it is irreducible (no split with
content is known; otherwise the pieces are named, which is the next level of the decomposition). The
page shows the entries under each tree (a leaf links its statement), and the report lists the
irreducible ones.

By kind: 84 analytic estimates, 40 statements of planar geometry, 34 literature gaps (a theorem is
known in another setting: bounded or high type, primitive, neutral, and a generalization is open), 25
definitions that the library lacks (virtual hull, pseudo-Siegel hull, virtual width), 17 foundations
absent from Mathlib, 15 routine formalization tasks (from about a hundred lines to a few hundred),
12 statements that are ill-posed as stated (the entry gives the corrected form) and 10
combinatorial ones; 78 are irreducible. The core of Problem 4.3 is the first group: pseudo-Siegel a
priori bounds for unbounded satellite towers, the nested pseudo-Siegel flowers of the satellite
levels with constants independent of the relative period (the largest entry, 13 leaves), and the
definition of the width of a pseudo-Siegel level; then the amplification theorem and the uniform Wave
Lemma for flowers (Lemma D), the satellite Welding Lemma, the Log-Rule and the absorption bound that
give the cap (Lemma G), and the relative inequality of Pommerenke–Levin–Yoccoz and the comparison
constants at satellite levels (Lemma T). The core of Problem 4.4 is the definition of the virtual
objects (the virtual width, the canonical virtual hull, the virtual levels as marked generalized
quadratic-like maps) and the uniform constants of VG2 and VD2 over the virtual families. Twelve
entries correct a statement of the trees (for example, the monotonicity of the widths of a finite
hull over the Cantor hull is reversed, and the route through zero area of the Julia sets contradicts
a node that records positive area at bounded satellite parameters); these corrections are the claims
of the agents and of the referees, and the sources are cited in the entries.

The register is the explicit list of what remains: none of its statements is solved, and every route
of the trees to Problems 4.3 and 4.4 passes through some of them. The next levels of the
decomposition are the 159 statements that are not irreducible (each names its pieces), and the 15
formalization tasks are Lean work that needs no new mathematics.

### The foundations that Mathlib lacks

Many leaves of the register were blocked by classical theory that Mathlib does not have, so update
54 builds it in the repository, as a library written as if for Mathlib (`Mlc/Foundations/`, 104
modules, about 19 500 lines, the three ground axioms only, checked by `make check`): eight areas,
each from the standard textbook definitions, with non-vacuity lemmas for every new notion.

* **Hyperbolic geometry** (`FHyp*`): the pseudo-hyperbolic and hyperbolic distances of the disc with
  their triangle inequalities and a metric space (the Cayley map is an isometry with Mathlib's
  upper half plane), the automorphisms of the disc, Schwarz–Pick in its three forms with the cases of
  equality, the hyperbolic metric of a domain with a Riemann map (independent of the map, monotone
  under inclusion), the metric of a strip and of a round annulus, whose core circle is the closed
  geodesic of length 2π²/log R.
* **The Riemann mapping theorem** (`FRiem*`): Montel's theorem, both forms of Hurwitz's theorem,
  holomorphic logarithms and square roots on simply connected domains (by Mathlib's lifting through
  coverings), the equivalence of simple connectivity with the square-root property, holomorphic
  inverses of injective maps, and the Riemann mapping theorem with its normalized uniqueness, by
  Koebe's proof.
* **Quasiconformal maps** (`FQc*`): the modulus of families of simple curves, measured by the
  Hausdorff length of their traces (equal to Väisälä's infimum over admissible metrics), the moduli
  of the rectangle and of the round annulus, the geometric definition of K-quasiconformal maps
  (closed under inverses, composition and restriction; C¹ maps of bounded dilatation and conformal
  maps are examples), Grötzsch's extremal problem for rectangles, the distortion of the moduli of
  annuli, and the Teichmüller distance of marked rectangles. The equivalence with the analytic
  definition is not built.
* **Winding numbers and planar topology** (`FWind*`): the winding number of a loop by lifting through
  `exp` (homotopy invariance, additivity, the dog-on-a-leash lemma, agreement with the integral), the
  argument principle and Rouché's theorem for analytic functions on discs, Brouwer's fixed point
  theorem in the plane, the crossing of paths between interleaved boundary points, Eilenberg's
  criterion, Janiszewski's theorem, the non-separation of the plane by arcs, and the separation half
  of the Jordan curve theorem for every Jordan curve (the winding number is nonzero exactly on the
  bounded components). The other half (exactly two components) is not built.
* **Univalent functions** (`FKoebe*`): the class S, Grönwall's area theorem, Bieberbach's theorem
  |a₂| ≤ 2 with its case of equality, the Koebe one-quarter theorem, the distortion and growth
  theorems, and the collar of a set inside the image of a smaller disc.
* **The register** (`FForm*`, `FIll*`, `FNew*`): the routine formalization tasks, the ill-posed
  statements (three refuted by explicit counterexamples, among them the thickening estimate, through
  the first off-centre annulus modulus of the repository), and new results on open entries, among
  them Wielandt's theorem for primitive matrices with its sharpness (the bound of the Wave Lemma).

The closures are in `docs/problems/closures/*.json` (an entry, its leaves, the Lean names, a verdict
`closed`, `partial` or `refuted`, a note), and `scripts/problems.py` applies them to the trees: a
closed entry proves its leaves, a partial one adds its theorems as bearing on them, and a refuted
one makes them false. Update 55 combines the areas (`FGlue*`): the Riemann mapping theorem with the
modulus estimates and Koebe closes R59 (a full continuum of modulus at least m₀ in a simply connected
domain lies, under a Riemann map, in the disc of radius 1 − e^{−2π/m₀}, so it has round collars),
the hyperbolic estimates hold in every simply connected domain without a chart, and the integer
matrices of the real centres with kneading L R^{p−2} C refute R36 (primitive, diameter p − 2,
Perron root in (3/2, 2); the Hubbard tree of a real centre being [c, c² + c] is cited). Ten
entries are decided (six closed, four refuted) and 37 are proved in part; the notes say what is
missing, most often a piece of another area: the Grötzsch inequality for a continuum through two
points (circular symmetrization), the uniformization of general ring domains, the analytic
definition of quasiconformal maps, the other half of the Jordan curve theorem.
Numerical experiments on the doubtful entries are in `docs/experiments/satellite` (validated on
known scalings of the limbs and of the copies): they give a family of integer Hubbard matrices with
diameter p − 2 and spectral radius tending to 2 against entry R36, evidence for the location of the
complex rotations without the loss k_i (R82) and for a level-independent gap at the limb root (R154);
the register shows them as evidence, which proves nothing. Problems 4.3 and 4.4 stay open: the
library removes obstacles of foundations, and the irreducible statements of the register remain.

### Tau Ceti and Mathlib: use what exists

A standing part of the programme, for all the work (the owner's rule of 2026-12-24): study the two libraries, so that the
repository proves only what they do not have. Tau Ceti is large (more than 30 000 files) and grows, so much of
`Mlc/Foundations/` may be there by now. Three files import it today (see `README.md`).

**The rule.** Before a general lemma or a new file of foundations: search both libraries by name and by statement. If the
theorem is there, import it. If only a part is there, prove the difference. Write the result of the search in the plan of the
series, also when nothing was found.

**First look (2026-12-24, by a text search in the pinned versions `v4.36.0`; the statements were compared only where this is said):**

| Topic | In Tau Ceti (`TauCeti/Analysis/Complex/…`) or Mathlib | Here |
| --- | --- | --- |
| Janiszewski's theorem | `PlaneSeparation/Basic.lean`, `janiszewski`: the same statement (compared) | `FWindSep.lean`, `janiszewski` |
| Jordan curve theorem | `PlaneSeparation/JordanCurve.lean`, `Inside.lean` | used in `FWindJordanFull.lean`; own parts in `FWind*` |
| Montel, Vitali, normal families | `Conformal/Montel/`, `Vitali.lean`, `NormalFamilies.lean` | `FRiemMontel.lean` |
| Riemann mapping | `Conformal/RiemannMapping/`; Mathlib has `Analysis/Complex/RiemannMapping.lean` | `FRiemMap.lean`, `FRiemKoebe.lean` |
| Rouché, argument principle, Hurwitz | `Conformal/Rouche.lean`, `ArgumentPrinciple.lean`, `Hurwitz.lean` | `FWindHolo.lean` |
| Hyperbolic metric, Schwarz–Pick | `Conformal/Hyperbolic/`, `Poincare/`, `SchwarzPick/` | `FHyp*` |
| Length–area, crosscuts, prime ends | `Conformal/LengthArea.lean`, `Crosscut/`, `PrimeEnd/` | `FCaraExtension.lean` uses a part |
| Beltrami equation, Beurling transform | `Beltrami/`, `Wirtinger/Beurling/` | hypotheses on quasiconformal maps only: a possible new tool |
| Extremal length, modulus of an annulus, the Mandelbrot and Julia sets | no file found | own development |

**Steps.**

1. *Inventory.* For every area of `Mlc/Foundations/` list the theorems that Tau Ceti or Mathlib also has, with the two statements side by side. Result: the table above, complete and compared.
2. *Replace or keep.* Where the statements agree, derive ours from the library and delete our proof, one area at a time, with all the checks. Keep ours if the replacement costs more than it saves (an import that slows the
   build, a different definition), and write why. Start with Janiszewski's theorem, because it is short and the statements agree.
3. *New tools.* Look for what the open statements need and the repository lacks: the Beltrami equation first (straightening, quasiconformal surgery), then prime ends and length–area. Write for each what is proved there and what is
   missing, and correct the claims "absent from Mathlib" of this roadmap that Tau Ceti makes obsolete.
4. *Repeat* at every update of the two pinned versions.

Other Lean repositories (among them one with the measurable Riemann mapping theorem), the conditions for including them and the
steps are in [`docs/plans/external_libraries.md`](docs/plans/external_libraries.md).

### Attack plans

Each lemma is attacked separately; its proof lowers the uncertainty of every class that
needs it, by its share of the class (a class with `m` lemmas gains `1/(8m)` of the classes
component per proved lemma). Statements marked *heuristic* are the proposal of this
roadmap, not claims of the survey.

* **T, VT (transfer).** The Kahn–Lyubich quasi-additivity law turns a priori bounds into
  lower bounds on the moduli of the annuli between nested pieces, and Grötzsch's inequality
  shrinks the pieces when the moduli add up (`ConnectedNest.SeparationEstimate` with a
  divergent budget is already checked). Grötzsch's inequality is proved for the extremal
  length of abstract length measures (`ExtremalLength.lean`: series and parallel laws).
  First step (done, `AnnulusModulus.lean` and `RectangleModulus.lean`): the moduli of the round
  annulus and of the rectangle in the plane as extremal lengths, in polar and in Cartesian
  coordinates (the Yoccoz package uses
  a Gaussian weighted area as a proxy, which changes under conformal maps). Second step (done,
  `NestModulus.lean`, `PhaseParameter.lean`): the Grötzsch–Teichmüller estimate for the annuli of
  a nest of parameter pieces, so that T follows from the phase–parameter relation in moduli
  form (`Geometry.PhaseParameter`, a nest in `M` whose moduli add up to infinity) and, by a
  subnest, is equivalent to it (`transfer_iff_phaseParameter`); the proof
  is checked for general open pieces, with the area inequality in dimension one for the
  argument and the logarithm of `γ − c`, with no Teichmüller bound for a general annulus and no
  conformal invariance needed. Third step (done, `QuasiInvariance.lean`): the extremal width, and
  the moduli of a nest, are quasi-monotone under `C¹` embeddings of dilatation at most `K` (the
  width of a family is at most `K` times that of a family containing the images of its curves;
  `K = 1` for a holomorphic embedding), with divergent moduli transported
  (`ConnectedNest.DivergentModuli.map`). Fourth step (done, `Collar.lean`): a level whose annulus
  has a collar, a quasi-round annular chart of dilatation `Kd` and modulus `log (R/r) / 2π`, has
  modulus at least `log (R/r) / (2π Kd)` (`IsCollar.ofReal_le_extWidth`), and a nest with uniform
  collars has divergent moduli (`ConnectedNest.divergentModuli_of_collars`), with the modulus of
  the round annulus exactly `log (R/r) / 2π` (`RoundAnnulus.lean`) and the pieces shrinking at the
  geometric rate `exp(−κ μ₀ n / (2π K₀))` (`NestRate.lean`, a Teichmüller-type estimate). Fifth step (done,
  `LevelTower.lean`): the degeneration of a level is the reciprocal modulus of its annulus, collars
  at the jump levels cap the jumps (Lemma G in the reading of PS4), and the phase–parameter
  comparison of the moduli of the levels with the moduli of a parameter nest gives Lemma T
  (`Geometry.transfer_of_comparison`). Sixth step (done, `Dimension.lean`): the dimension of the
  fractal against the smooth curves: `C¹` charts preserve the Hausdorff dimension, quasi-conformal
  maps of finite dilatation distort it within Astala's bound and never carry a set of dimension
  below `2` onto a set of dimension `2`, and the boundary of `M` has no parametrization by an
  interval better than `1/2`-Hölder (given Shishikura's theorem). Seventh step (done,
  `CollarCriterion.lean`): the chain closes at a point, collars at the jumps, the linear dichotomy
  and the comparison give the local connectivity of `M` at `c` with a logarithmic depth bound
  (`Geometry.locallyConnectedAt_of_collars_and_comparison`). Eighth step (done, `Problem44.lean`,
  `VirtualNest.lean`, `LevelGeometry.lean`): the virtual transfer VT has the same shape as T, a
  degeneration bound on the virtual levels gives a parameter realization of the canonical budget
  (`Geometry.VirtualTransfer`), equivalent to a nest with divergent moduli
  (`Geometry.virtualTransfer_iff_virtualNest`) and, by the same step as for T, implied by the
  virtual phase–parameter comparison (`LevelGeometry.virtualTransfer`); the survey's route
  through the virtual Julia hulls (`Geometry.VirtualHullRoute`: a chosen nest of hulls with a
  chart) gives it too (`Geometry.virtualTransfer_of_hullRoute`) and is not needed. Next:
  `PhaseParameter` itself (the
  phase–parameter
  relation of Lyubich (§3.9) with the quasi-additivity law), which compares the moduli of the
  dynamical annuli of the tower with the parameter annuli; that correspondence is
  quasi-conformal and comes with no `C¹` chart, so the construction of the nest from the bound
  is what stays open, for the virtual levels as for the others. Risk: the conformal geometry is not
  in Mathlib.
* **Y, TC, B, A, N, QG (published).** Formalize the cited theorems in the form of a parameter
  realization or of the estimate. Y is Yoccoz's puzzle theorem; TC is the Teichmüller
  contraction of §4.3; B, A and N are long research papers; QG is the 71-page theorem of
  Cheraghi–Shishikura. They are listed so that the size of the formalization gap is visible;
  they are not near-term targets.
* **TC′ (retired in update 52).** *Heuristic, before it left the programme:* at the levels of
  relative period at most
  `P` the pseudo-Siegel degeneration is the quadratic-like one (no regularization away from
  rotation number 0, §4.4), so TC′ is TC applied level by level; the new content is the
  compatibility of the regularization of a level with the preceding level (PS1). The
  pullback estimate for extremal widths is proved (`extWidth_pullback_le`: `W(ΓX) ≤ d W(ΓY)`
  for a map of area multiplicity at most `d`), and its hypothesis is proved for the iterates of
  `f_c` (`extWidth_le_pow_two_mul_fc_iterate`: multiplicity `2ᵖ`); the next step (proposal) is its
  application to the families of the renormalization levels, with `d = 2^p`. That bound is a
  heuristic of the same exponential shape as the contraction: the source of the contraction
  (Dudko–Lyubich, §2.5) obtains it from the renormalization operator on Teichmüller space (see
  VT1, VD1 below), a mechanism that differs from the pullback of a family along `f_c^p`.
  None of this is needed any more: for a tower of unbounded relative periods the cap G and the
  linear dichotomy D give the a priori bounds by a record argument.
* **G (jump cap).** In alternative (ii) of §4.3 the degeneration of the deeper level jumps by
  `C_δ`. The Teichmüller contraction excludes the jump while its base `Δ_p` stays below
  `C_δ`, which fails for unbounded `p`. The recursion needs only that a jump lands below a
  ceiling (`aPrioriBounds_iff_jumpCap`). *Heuristic:* alternative (ii) comes from the
  combinatorially invariant rectangles (Figure 13), and in the neutral case the pseudo-Siegel
  disks are constructed to consume the invariant degeneration (Theorem 4.2, the left loop of
  Figure 14), so that the deeper degeneration in a jump is bounded by the uniform
  quasiconformal geometry of `Ẑ^{-1}` and `Ẑ^0`. The neutral case is the model situation, and
  the satellite case is the right loop of Figure 14, the antirenormalization relative to `β`
  (PS1–PS3). First step (proposal): the almost-invariance with a geometric error (PS2) for a
  sequence of holomorphic self-maps of a disk, where Mathlib's Schwarz lemma applies; then
  the absorption (PS4) as an inequality between extremal widths, whose arithmetic (4.6) is
  proved (`extWidth_ge_of_series`).
* **D (linear dichotomy).** The survey attributes the additive error `O_p(1)` to a variant
  of the thin–thick decomposition (§4.1) and says that pseudo-Siegel disks are built to
  consume most of the invariant degeneration (§4, near-neutral levels; PS4). *Heuristic:*
  the invariant degeneration is the part that the decomposition cannot bound uniformly in
  `p`, and the rest is controlled by the Wave Lemma. The statement asks for an error at most
  linear in `p` (each of the `p` small Julia sets contributes a bounded error), the sharp
  threshold of the recursion. First step (proposal): state PS4 as an inequality between
  extremal widths and check that it gives the linear error by the argument of §4.3. The
  main term `p W(f₁)` of the amplification is the parallel law (`extWidth_parallel_finset`);
  what remains is the error, that is the thin–thick decomposition with a linear error in the
  dynamical setting. The quasi-additivity form of the main term is checked in `Stacking.lean` as a
  proposed sufficient analogue: `p` disjoint sub-annuli of the deeper annulus, each of modulus at
  least `c'/(W_k + A' p)`, give the linear dichotomy (`LevelTower.linearDichotomy_of_stacked`), and
  in the round model the two are equivalent; that the annuli of the dynamical levels contain such
  sub-annuli, pullbacks of the shallower annulus along the critical orbit with the additive loss, is
  the dynamical statement that is open.
* **The virtual Julia sets (the survey's route to VT; no longer a lemma).** The minimal connected
  hull in `K_c` of the Cantor small Julia set and the critical return window exists in Lean
  (`VirtualJuliaNest.carrier`). The route (`Geometry.VirtualHullRoute`) says that some virtual
  Julia nest has its hulls inside `J_c` and partial invariance and, for a degeneration bound, a
  nest, a chart and the shrinking of the hulls; it gives VT. The nest has to be chosen: for every
  nest the statement is false (`not_forall_virtualJuliaNest_separation`), because
  `VirtualJuliaNest` ties its small Julia sets to nothing but `J_c`. First steps (proposal): tie the
  structure to the dynamics (small Julia sets that are the filled Julia sets of quadratic-like
  restrictions of an iterate of `f_c`, windows that are the first returns), which rules out
  degenerate nests such as the constant one; and test the route on the real parameters, where the
  MLC is known (§4.3 with §4.2, [14]).
* **VT1, VD1.** *Heuristic:* the virtual levels of a bounded chain behave like the satellite
  levels of Theorem 4.1, so that the exponential bound (VT1, now stated for every virtual tower of
  bounded relative periods, the analogue of Lemma TC for another tower) is proved for a partially invariant
  system. VD1 has the geometric form of VD2: stacked annuli of the virtual levels
  (`LevelGeometry.virtualDichotomy`; the error `A′p` of the stacked annuli is a function of the
  period, and `aPrioriBounds_of_expGrowth` needs it only over the finitely many periods
  `p(k, n₀) ≤ P^{n₀}` at its fixed distance `n₀`).
  First step (proposal): the first return map to the virtual hull and its degree. The source of
  the Teichmüller contraction has no chart between consecutive annuli: in Dudko–Lyubich
  (arXiv:2309.02107, §2.5, Proposition 2.7) it is the contraction of the renormalization operator
  on Teichmüller space; the renormalization orbits escape at most linearly in the Teichmüller
  distance, so the widths grow at most exponentially (`W(Y_n ∖ X_n) = O(Δ^n)`; the arithmetic of
  this is checked in `Mlc/Research/ContractionModel.lean`), and VT1 has no geometric reduction of
  the kind of G, D and T here.
* **VG2, VD2.** The near-neutral step is a big relative period in the virtual chain; the
  cap at large relative period and the linear error are those of G and D for the virtual hull,
  after the pseudo-Siegel regularization (Figure 14, left loop). They wait for G and D.

The abstract extremal length, its laws, the moduli of the round annulus and of the rectangle, the
Grötzsch–Teichmüller estimate for nested annuli, and the quasi-invariance of the moduli under `C¹`
embeddings of bounded dilatation exist (`ExtremalLength.lean`, `AnnulusModulus.lean`,
`RectangleModulus.lean`, `NestModulus.lean`, `QuasiInvariance.lean`). What the lemmas that depend
on conformal geometry still need is the link between them and the dynamics: the correspondence
that carries the moduli of the dynamical annuli of a tower to the parameter plane
(`Geometry.PhaseParameter`), then the families of curves of a quadratic-like map. That is the
first real step of every route.

### Rays, the lamination and tuning

The formalization proves local connectivity through connected parameter nests (the Yoccoz
scheme: nested connected neighbourhoods that shrink to the point), and no external ray enters it.
Rays and laminations are classical and are not formalized (they need the Riemann map of the
complement of `M`, which Mathlib does not have). They give equivalent forms of the goal and a
precise description of the points that stay open.

**Equivalent forms of MLC** (Carathéodory; Douady–Hubbard; Thurston; Schleicher):

1. *Rays.* The inverse of the Douady–Hubbard map `Φ_M : ℂ ∖ M → ℂ ∖ closed unit disk` extends
   continuously to the circle, so every parameter ray `R_M(t)` lands and the landing map is
   continuous.
2. *Lamination.* `M` is homeomorphic to the quotient of the closed disk by the quadratic minor
   lamination: `t ∼ t'` exactly when `R_M(t)` and `R_M(t')` land at the same point. On rational
   angles the relation is known (Douady–Hubbard, Thurston); MLC says that the lamination is the
   whole landing relation.
3. *Fibers.* The fiber of `c` is the set of the points that no pair of rational rays landing
   together separates from `c`. `M` is locally connected exactly when every fiber is a point
   (Schleicher, *On fibers and local connectivity of Mandelbrot and Multibrot sets*).
4. *Peano parametrization.* `M` is locally connected exactly when it is a continuous image of the
   interval (Hahn–Mazurkiewicz, given that `M` is a continuum); the landing map of the rays then
   parametrizes the boundary. In `CompHaus` this is an
   epimorphism from the interval onto `M` (`Mlc/Research/PeanoObject.lean`, `mlc_iff_peano`, given
   Hahn–Mazurkiewicz and the connectedness of `M`; `mlc_iff_peano_boundary` for `∂M`, with no
   hypothesis).

**The fractal against the smooth curves.** The boundary of `M` has Hausdorff dimension `2` and
topological dimension `1` (Shishikura, 1998), and a `C¹` or Lipschitz curve has dimension at most
`1`. Two consequences are checked in `Mlc/Research/Dimension.lean`, given Shishikura's theorem as a
hypothesis: the boundary is not a countable union of smooth arcs, and a parametrization of it by
the interval, such as the landing map of the rays, is at best `1/2`-Hölder, so any Hölder control
of the landing map has an exponent at most `1/2` (`ShishikuraDimension.holder_exponent_le_half`,
and `holder_exponent_le_half_of_epi` for the epimorphisms of `CompHaus`). The moduli of the
development are measured with `C¹` loops, which see a fractal kernel only as a set that is not a
point: divergent moduli leave a point of dimension `0`, and a kernel of positive dimension forces a
finite total modulus. `C¹` charts preserve the Hausdorff dimension (`QcEmbedding.dimH_image`), and
quasi-conformal maps of finite dilatation distort it within Astala's bound (1994; not formalized),
which is below `2` for a set of dimension below `2`: no such map carries a smooth curve, or any set
of dimension below `2`, onto a fractal of dimension `2`. The comparisons of the programme relate
annuli, which are open sets, and say nothing about the dimension of the sets that the annuli go
around. Dimension `2` is compatible with area `0` and with
positive area, so the dimension decides neither the area of the boundary nor the shrinking of the
nests, which is the content of Problems 4.3 and 4.4.

**Which landing points stay open.** The fibers of the parameters that are not infinitely
renormalizable are points (Yoccoz, Hubbard), and the lemmas Y, N, B, A and QG give the same for
the other published classes, so the rays whose impressions meet those classes land. A ray that
fails to land has an impression that is a non-trivial continuum, contained in a non-trivial
fiber, and a non-trivial fiber consists of infinitely renormalizable parameters of the classes
`unboundedSatellite`, `virtualBounded` and `virtualNearNeutral`. So the rays land at points where
local connectivity is known, except possibly at the parameters of Problems 4.3 and 4.4. This is
what the tree decomposes: Lemmas G, D (and VT1, VD1, VG2, VD2) bound the degeneration, Lemma
T turns the bound into shrinking nested parameter pieces, shrinking pieces make the fiber a
point, and a trivial fiber is the landing of the ray. The ray form adds no hypothesis; it
locates the lemmas in the plane of angles (the open angles are those of the infinitely
renormalizable parameters outside the published classes, a set of unknown measure) and it is the
form in which the final statement would be read.

**Tuning: exact combinatorial similarity, no metric one.** Tuning `τ_w : M → M_w ⊂ M` by a
hyperbolic center `w` (Douady–Hubbard straightening) is a homeomorphism onto a little copy, and
the copy is cut out of `M` by a renormalization window, so `M` is locally connected at a point of
`M_w` other than its root exactly when it is at the untuned point. For an infinitely
renormalizable `c' = τ_{w_1} ∘ τ_{w_2} ∘ …` this reduces local connectivity to the shrinking of
the nested copies, `diam M_k → 0`, that is, to the a priori bounds together with the transfer
Lemma T. The copies are exactly similar to `M` in the combinatorics (the lamination of the copy
is the substitution of the lamination of `M`) and only asymptotically similar in the metric: a
homeomorphism does not control the diameter of the image of a set (a Hölder estimate does not
iterate to a contraction), and that control is what the molecule conjecture asks, as the
hyperbolicity of the renormalization (Conjectures 3.5 and 3.6, Problem 3.1 of the survey). The
survey derives the hyperbolicity from the a priori bounds (Conjecture 3.6 needs Problem 4.3) and
the bounds from the hyperbolicity only a posteriori, so the hyperbolicity is available as a
hypothesis for a conditional route and cannot close the problems unconditionally.

What the structure gives that can be used now:

* **Tail invariance** (`Mlc/Research/TailInvariance.lean`, checked in Lean). In the abstract model
  of the towers, the one-step Teichmüller contraction, the cap G, the linear dichotomy D and the a
  priori bounds hold for a tower exactly when they hold for the tower without its first `n`
  levels (`lemmas_shift_iff`, `aPrioriBounds_shift_iff`); the constants change by quantities that
  the prefix determines. So the open classes are saturated under tuning by a bounded prefix, and
  it suffices to prove the lemmas for the tail. This is the grouping that the combinatorics
  supports: it removes bounded prefixes and removes nothing else, since the hard parameters have
  no bounded prefix to strip.
* **Metric similarity as the hypothesis to prove.** What a proof of Lemmas G and D must supply is
  the uniform comparison of the degeneration of `c` and of `τ_w(c)` with constants independent of
  `w` for relative periods of `w` that are unbounded (the pseudo-Siegel disks of PS1–PS4 are the
  survey's way to get it at the near-neutral steps).
* **Rays and fibers as the target form** (to formalize): rational parameter rays and their
  landing, fibers, and the equivalence "all fibers are points ⇒ locally connected", as an
  abstract topological theorem about a compact set with a family of separating pairs. It is
  independent of the dynamics, so it can be proved before the geometry and reduces the final
  statement of the tree to the triviality of fibers.

### The nests of copies, the necklace statement and the area argument

The necklace statement (`Mlc/Research/CopyChains.lean`, `Mlc/Research/TuningWords.lean`; the
Progress page and Appendix A of the report give the exact statement, the proof in brief and the
Lean names): traverse `∂M`, record the little copies of `M` in the order met, and take the limits
`Z_w` of the sequences of their centers `z_w^j`; the points `Z_w` form a figure `Z`, whose finite
stages are polygons, with the symmetry group `G = ℤ/2`.

* *The order of the copies.* The angles of the roots of the copies are dense in the circle (the
  periodic angles are dense), so no copy is first after a starting angle
  (`not_exists_first_of_dense`); there are finitely many components of each period, so the
  enumeration by period and angle is injective (`encounterIndex_injective`). A continuous traversal
  of the boundary is the Carathéodory loop, which exists exactly when `M` is locally connected.
* *The convergence of the sequences is the shrinking of the nest.* The centers of a nest of copies
  converge exactly when the diameters tend to `0` (`Nest.tendsto_diam_zero_iff`). For the iterates
  of the tuning of one window the relative periods are bounded and Theorem 4.1 of the survey
  applies, so `z_w^j → Z_w`, the fixed point of the tuning (`exists_unique_fixedPoint_of_shrinking`,
  numerically `Z_3 = −0.02364 + 0.78366i`, the Feigenbaum point for `q = 2`); for an arbitrary nest
  the statement is Yoccoz's reduction (2.1) of the survey, that is, MLC. Shrinking cannot be
  dropped (`not_tendsto_orbit_skewSquare`).
* *The area argument.* Conjecture 1.2 of the survey (the area of a hyperbolic component is
  comparable to the square of the diameter of its copy) gives finitely many copies of diameter at
  least `ε` (`finite_large_of_fat_cores`), hence the shrinking of every nest
  (`exists_unique_limit_of_fat_cores`), as the survey's §1.2 says. Conversely MLC gives finitely
  many large copies (the landing map of the rays is uniformly continuous and the tuned angles of a
  window of period `p` lie within `2^{-p}` of the two root angles, which land together; derived,
  not formalized), so `P₀` ("finitely many copies of diameter at least `ε`") is equivalent to MLC
  and no shortcut. The analogue of `P₀` for the limbs in place of the copies is false.
* *The figure `Z`.* `Z = {Z_w}` is countable and, by Kawahira–Kisaka (every boundary point has
  small copies near it) and `Z_w ∈ M_w`, dense in `∂M` (deduced, not stated in a source), so it is
  no polyhedron; the points of period at most `N` form a finite set and the polygon through
  them in the order of the angles of their wakes is closed. The angle of `Z_q` is the fixed point
  of the substitution `0 ↦ 0^{q−1}1`, `1 ↦ 0^{q−2}10`; for `q = 2` it is the Thue–Morse constant
  `0.41245…` (the prefix is `period_doubling_prefix`).
* *The group `G`.* Euclidean similarities that preserve `M` are the identity and conjugation (the
  area centroid is fixed and `−2` is the farthest point; numerical); the monoid of tunings has no
  unit but the identity (`units_eq_one_of_proper_copies`) and the units of the monoid of binary
  substitutions are the identity and the exchange of the digits, that is conjugation
  (`TuningWords.eq_id_or_swap_of_inverse`). The full group of homeomorphisms of `M` has the
  cardinality of the continuum (Jung), so `G = ℤ/2` holds for the symmetries compatible with the
  dynamics only; scalings exist asymptotically at each `Z_w` (Tan Lei, McMullen).
* *Fast satellite words* (`Mlc/Research/FastSatellite.lean`). Two published facts, the
  continuity of the tuning (Douady–Hubbard) and the Yoccoz bound `diam L_{p/q} = O(1/q)` on the
  limbs (so the `p/q`-satellite copies are small for large `q`), give a soft passage through the
  class of Problem 4.3 with no a priori bound. Tuning by a fixed prefix `u` is uniformly
  continuous on `M`, so there is a threshold `thr u n > 0` below which an appended copy makes the
  copy of `u·v` smaller than `1/(n+1)` (`exists_diam_copyOf_mul_lt`). A word that infinitely often
  appends a copy below the threshold of its prefix shrinks (`tendsto_diam_of_frequently_fast`) and
  its centres converge to a necklace point (`exists_limit_of_frequently_fast`); in the Baire space
  `ℕ → S` of satellite words the shrinking words are residual (`shrinking_mem_residual`, no Baire
  theorem used), and so are the words whose centres converge (`convergent_centre_mem_residual`).
  So, for the shrinking of copies, Problem 4.3 is needed only on the *slow* words, in which every
  denominator stays below the threshold of its prefix from some level on. The threshold is the
  modulus of continuity of the tuning by the prefix and is not effective: an effective modulus is
  an a priori bound. A quantitative criterion of this kind is published (Sørensen, in Milnor's
  expository lectures on local connectivity of Julia sets: for satellite words with fast decaying
  multipliers `J_c` is not locally connected while `M` is locally connected at `c`; named, not
  re-read), and Jiang (arXiv:math/9508212) gives a dense set of infinitely renormalizable
  parameters with MLC. The dynamical inputs are hypotheses of the abstract monoid action; the
  tunings of `M` are not constructed.
* *The tail property and the zero–one law* (`Mlc/Research/ShrinkingTail.lean`). The tuning is a
  homeomorphism onto the copy (Douady–Hubbard; a hypothesis), so whether a word shrinks does not
  depend on its first windows (`shrinking_drop_iff`). Hence either every word over a family `S` of
  windows shrinks, or the words that do not are dense (`shrinking_forall_or_dense_compl`); the
  shrinking words are exactly the `G_δ` set `⋂ k, Reaches k` (`shrinking_eq_iInter_reaches`); and
  for independent random windows, with laws that may depend on the level, the probability of
  shrinking is `0` or `1` (`shrinking_measure_zero_or_one`, Kolmogorov). *Open, a model question:*
  for i.i.d. rotation numbers with a law `ν` of unbounded support, is the value `1`? Bounded
  support gives `1` by the published bounded-type theory, a heavy enough tail makes the words
  fast; a law between the two puts the mass on slow words, where Problem 4.3 starts.
* *Note of 27 December 2026.* The words "no shortcut" above (30 November) and the next item are the reason why we left this route, and they were wrong as a guide: the size of the primitive copies was proved
  directly (Jaswal, [hexagon:2612.06496](https://hexagonmath.org/pdf/2612.06496v1), Theorem 1.1), without Conjecture 3.6 and Problem 4.3, and the necklace statement is now a theorem for `M` (`MLC.Necklace.necklace`, `MlcUnconditional/Necklace.lean`).
* *What it does not give.* The status of Problems 4.3 and 4.4 is unchanged: the necklace statement
  is MLC in another form, and the area argument takes Conjecture 1.2, which the survey expects to
  need the hyperbolicity of the Molecule renormalization (Conjecture 3.6, which needs Problem
  4.3), as a hypothesis. The grid enters this route only through an effective area bound: a fat
  nest with a kernel of zero area shrinks (`tendsto_diam_zero_iff_volume_kernel_zero`), and a
  bound on the area of the unresolved set would bound the size of a fat kernel (heuristic), but a
  reduction of the certified bound by a factor of about `100` would be needed, which the data of
  the next subsection put out of reach. Petersen (arXiv:2610.33328) shows that the nested little
  filled Julia sets of the dynamical plane have zero area but may be non-singletons, so a null
  area alone gives no shrinking.

### Analogies from group theory, combinatorics and algebraic topology

The breadth-first search for the necklace statement went through these areas; the table of
Appendix B of the report lists the sources with a verdict (theorem, template, caution) and
whether the statement was read.

* *Group theory.* The tuning monoid and the substitution monoid have trivial unit groups (Lean).
  The homeomorphism group of `M` is huge (Jung, arXiv:math/0312279) and `∂M` has no non-trivial
  local conformal symmetry (Luo, arXiv:1808.10408). Kleinian groups are a template without a
  transfer theorem: Cannon–Thurston maps and electrification (Mj), Bers slice closures of the
  punctured torus (Minsky) and the failure of local connectivity of the larger deformation space
  (Bromberg). Modular matings (Bullett–Lomonaco; Petersen–Roesch) give homeomorphic copies of `M`,
  to which the shrinking of nests transfers (`Nest.tendsto_diam_zero_iff_of_homeomorph`) and the
  moduli do not (no local quasiconformal extension).
* *Combinatorics.* Douady's tuning of angles is a substitution (`TuningWords`), the angle of the
  Feigenbaum point is the Thue–Morse constant, tuning has an associative operation and an untuned
  factorization in the combinatorics of `α`-continued fractions (Carminati–Tiozzo,
  arXiv:1111.2554), and the Ramsey and packing arguments give the finiteness statements of
  `CopyChains.lean`.
* *Algebraic topology.* The kernel of a nest of full continua is a full continuum (Lean) and, in
  the plane, cell-like; the fibers of `M` are compact connected full sets and MLC is the
  triviality of the fibers (Schleicher); Kahn–Lyubich (arXiv:2601.21905, Theorem 3.9) decompose
  extremal width with an error linear in the Euler characteristic, the source of the linear error
  of Lemma D.

### The grid and the self-similarity of `M`

The kernel-checked grid and the structure above meet in one question: whether the many little
copies of `M` along the dendritic filaments can be covered in groups. The data of the grid say
how the cost grows. The unresolved cells counted at depth 9, 10, 11, 12 and 13 are 67 609,
224 189, 761 108, 2.42·10⁶ and 8.69·10⁶, a factor 3.2–3.6 per level (the count grows like
`h^{-1.77}` for cells of side `h`), while the certified bound of the unresolved area is 0.516,
0.428, 0.363, 0.289 and 0.259, a decrease of 10–20% per level. Every level costs a factor 3.4 in
kernel work and lowers the bound a little, and the exponent tends to 2 (the boundary of `M` has
Hausdorff dimension 2, Shishikura), so a hundredfold reduction by subdivision is out of reach (see
the next subsection).
The unresolved layer is the neighbourhood of the part of `∂M` made of copies and their
filaments; each piece of `M` of the size of a cell must be surrounded by certified cells, and no
covering by squares is much cheaper.

A grouping by similarity needs more than the combinatorial similarity: the certificate of a
cell is arithmetic on its coordinates, and a model copy certifies a neighbour only with an
effective bound on the distortion of the tuning homeomorphism, the estimate of Problems 4.3 and
4.4 again (for Misiurewicz points, Tan Lei's asymptotic similarity with `J_c` has no effective
constants). What stays possible is cheaper certificates, not fewer cells: second-order Taylor
models certify larger squares at the same distance from `∂M`, and a covering of a copy by a disk
around its center needs an effective size estimate of the copy. Merging the modules does not
reduce the kernel work, which is the sum over the certificates, and the memory of a module grows with its work (2.4 GB for 13 seconds), so the modules cannot be
merged much; the build outputs shrink with `noncomputable` data (measured on a small tile: the
`.c` drops by 90% and the `.olean` by 42%, the fixed part of an `.olean` being 25 KB), which is a
matter of storage. The area is a by-product of the grid, and the grid stays at depth 13.

#### Would a finer grid simplify Problems 4.3 and 4.4?

The grid does not enter the programme, and the grid stays at depth 13. Four observations, the
first heuristic and the others checked.

1. *Heuristic: the statements concern the tail of a tower.* The three statements of Problem 4.3
   and the a priori bounds hold for a tower exactly when they hold for the tower without its first
   `n` levels (`WidthTower.lemmas_shift_iff`). A certificate of the grid is information at finitely
   many scales about where `M` lies. Tail invariance does not exclude that such information could
   help; it shows that the statements are not about the first levels, which are the scales that a
   grid of fixed depth sees.
2. *The set that the grid bounds is the boundary itself.* The unresolved set is
   `R = M ∖ int M = ∂M` (`frontier_mandelbrot_eq_unresolved`), the same set for every depth. The
   parameters of the open classes are boundary points, and a deeper grid changes only the
   certified bound on the area of `R`; it contains no statement about local connectivity at a
   point of `R`.
3. *No statement and no reduction of the programme uses the grid.* The declaration-level cones of
   the fourteen statements of `ProgrammeInput` and of the seven reductions of `LevelGeometry.lean`
   contain no declaration of the grid (checked on the exported dependency graph; the Progress page
   computes which objects each cone reaches). The theorems `MLC.mlc_conjecture`,
   `MLC.mlc_of_programme` and `MLC.mlc_of_levelGeometry` do reach the grid, through the three
   redundant fields `residual_area_bound`, `coarse_area_bound` and `grid_area_bound` of
   `CandidateSystem.VirtualMoleculeCompletion`, which have default proofs and which no theorem
   consumes.
4. *The return is small.* Every level costs a factor 3.4 in kernel work for a decrease of 10–20% of
   the bound (the ratios of consecutive depths are 0.83, 0.85, 0.80 and 0.90); depth 14 would take
   about six hours on 20 cores for 0.15% of the share. At the ratios 0.80 to 0.90 a hundredfold
   reduction of the bound takes 21 to 44 further levels, between `10¹¹` and `10²³` times the
   present work (an extrapolation of the measured data). The bound is the area of the unresolved
   cells, an upper bound for the area of `R`. Its limit need not be the area of `∂M`: the
   certificates of the grid test the periods up to 8 (`periodLen` in `GridDefs.lean`), so the
   interior of the components of a larger period stays in unresolved cells. Since `∂M` has
   Hausdorff dimension 2 (Shishikura), hence box dimension 2, the area of the `ε`-neighbourhood of
   `∂M` is `ε^{o(1)}` (`log(area) / log ε → 0`), which decreases more slowly than every positive
   power of `ε`; this standard consequence is not formalized.

What a deeper grid gives is a smaller number on the first tile of the Progress page. What would
help Problems 4.3 and 4.4 is a statement about the tail of the towers, which the geometric form of
the programme (`LevelGeometry`) states as collars, stacked annuli and the phase–parameter
comparison.

### Caveats

* The dictionary `Geometry` is a parameter of the statements: `cls`, `tower` and `vtower`
  are not defined from the dynamics of `f_c`. The theorem `mlc_of_programme` holds for every
  dictionary, so a faithful dictionary is what makes the lemmas statements about `M`. For the
  dictionary with the class `finite` and no tower the programme is equivalent to MLC
  (`mlc_iff_exists_programme`), so the existence of a dictionary that satisfies it carries no
  content.
* The widths of the towers are abstract positive numbers. `ExtremalLength.lean` defines an
  extremal width for families of length measures, and the towers are not yet built from it.
* The widths of the class of Problem 4.3 are pseudo-Siegel widths, a reading proposed here:
  the survey does not define them, and the lemmas G and D are statements about
  them.
* The classes are combinatorial, as the method requires: no class is defined by a
  local-connectivity conclusion.
* Before update 47 the programme had a refutable field. Its virtual transfer was stated for every
  virtual Julia nest with its hulls inside `J_c` and partial invariance, and `VirtualJuliaNest`
  ties its small Julia sets to nothing but `J_c`: the statement is false at each `c ∈ M` whose
  filled Julia set has empty interior and contains a Cantor set
  (`not_forall_virtualJuliaNest_separation`, checked in Lean from two classical hypotheses that are
  not formalized; at `c = -2` with no further hypothesis,
  `not_forall_virtualJuliaNest_separation_neg_two`). So `mlc_of_programme` of that version said
  nothing for a dictionary that gives such a parameter a virtual class and a degeneration bound,
  because its hypothesis could not hold there; given the other lemmas of Problem 4.4 every virtual
  boundary parameter has a bound (`Geometry.virtual_hasBound`). Update 47 replaced the field by
  Lemma VT, which asks for a parameter nest and says nothing about hulls, but kept the statement
  for every nest as the hypothesis of the side route; update 48 states the route as an existence
  statement (`Geometry.VirtualHullRoute`, a theorem of the development and no field of
  `ProgrammeInput`). A search of the sources found
  no other statement of the programme that quantifies over a structure with so loose a link to the
  dynamics; the remaining quantifiers range over parameters, budgets and the towers and level sets
  of the dictionary. That a hypothesis can be unsatisfiable through a structure that the dynamics
  does not constrain is the lesson: each new statement is examined for a degenerate witness.

## Route planning priors

The live graph and LaTeX report use the following broad planning ranges. They
are research-management priors:

| Route | Planned residual reduction | Success prior |
| --- | ---: | ---: |
| Problem 4.3 pseudo-Siegel control for remaining unbounded satellite cases | 10–30% | 12% |
| Problem 4.4 virtual bounded-period satellite interpolation | 24–46% | 20% |
| Problem 4.4 virtual near-neutral interpolation | 18–42% | 12% |
| Unified phase-parameter transfer conditional on genuine geometry | 38–72% | 45% |

The planned residual reduction is a relative research-management prior for the
residual set, the parameters that the published theorems leave open, and is
unrelated to the area of the grid or to the resolved share below. The final route is
conditional and cannot itself discharge Problems 4.3 and
4.4. Re-estimate each range only after a concrete class theorem, theorem-level
collar estimate, or parameter realization is added.

## Literature frontier

The source of the strategy is Dudko's
[MLC survey, §4–§4.5](https://arxiv.org/abs/2512.24171). The following search
terms define the next literature pass:

- `partially invariant virtual Julia sets`;
- `virtual Molecule renormalization`;
- `Dudko Kahn Lyubich virtual Julia`;
- `Elephant puzzles`;
- `Wave Lemma virtual Julia`;
- `virtual bounded-type satellite quasi-additivity`;
- `near-neutral phase parameter transfer`.

For each source, record the exact theorem, its hypotheses, the required
interfaces, and the boundary at which the source stops. The virtual-Julia
programme in §4.5 is a strategy; it does not supply the final global theorem.

Sources read since the first pass (2025–2026), and where each stops:

- Kahn–Kapiamba–Lyubich, [arXiv:2606.27272](https://arxiv.org/abs/2606.27272), *MLC for
  parabolically bounded primitive renormalization*: Theorem A (beau bounds for parabolically
  bounded prime primitive families), Theorem B (rigidity under beau bounds and a bounded
  Teichmüller diameter of the puzzles), Theorem C (MLC for these families). It relies on the
  Elephant puzzles of a manuscript in preparation, and covers primitive types that can approach the
  cusp of `M`; the exact relation to the classes `virtualBounded` and `virtualNearNeutral` of the
  programme is not determined.
- Petersen, [arXiv:2610.33328](https://arxiv.org/abs/2610.33328): the nested little filled Julia
  sets of the dynamical plane have zero area but may be non-singletons (see "The nests of
  copies").
- Kawahira–Kisaka, [arXiv:2510.01013](https://arxiv.org/abs/2510.01013): every boundary point of
  `M` has small copies of `M` near it.
- Jiang, [arXiv:math/9508212](https://arxiv.org/abs/math/9508212): a dense set of
  infinitely renormalizable parameters in `∂M` at which `M` is locally connected.
- The survey itself is a note for the proceedings of the ICM 2026.

### The dynamical lemmas: which one Lean could reach (assessment of 2026-12-10)

`classes_share` is the mean, over the eight classes of `CLASSES` (`scripts/programme.py`), of the
share of the lemmas of the class that have a proving theorem; it moves only when a lemma of the
programme is proved, and today it is 0%. What each lemma alone would add:

| lemma | classes | gain | source | status of the source |
|---|---|---|---|---|
| T, transfer | bounded type, anti-Molecule, unbounded satellite | 14.58% | Kahn–Lyubich quasi-additivity; Lyubich's phase–parameter relation | research of the 2020s |
| Y, Yoccoz | finite | 12.50% | Yoccoz; Hubbard; Milnor | textbook since the 1990s |
| N, neutral | neutral | 12.50% | Dudko–Lyubich, Theorem 4.2 (arXiv:2309.02107) | research paper of 2023 |
| QG | quadratic growth | 12.50% | Cheraghi–Shishikura, Theorem D (arXiv:1509.07843) | preprint of 2015, near-parabolic renormalization |
| VT, VT1 | virtual bounded, virtual near-neutral | 7.29% each | Problem 4.4 | open |
| A | anti-Molecule | 6.25% | Kahn–Lyubich | research |
| G, D, VG2, VD1, VD2, TC, B | one class each | 3.1–4.2% each | Problems 4.3 and 4.4, Dudko–Lyubich | open or research |

**What a proof has to be.** Every lemma is a statement about an arbitrary dictionary
`G : Geometry` (`CaseTree.lean`): `cls` and `tower` are arbitrary functions, and the faithfulness
of the dictionary to `f_c` is not a field. For an arbitrary `G` the lemmas are not provable: with
`G.cls` constantly `finite`, `Geometry.Yoccoz` says that `M` is locally connected, with a budget
of linear loss (`ParameterRealization.locallyConnectedAt`), at every boundary point, which is the statement of MLC on the boundary.
So a proving theorem is a theorem about a faithful dictionary `G₀` that does not exist in the
sources yet (the dictionaries that exist are `towerless`, in `Consistency.lean` and
`WDYGeometry.lean`, and the models of `WV2AuditModel.lean`). For the class `finite` its `cls` is
defined from the renormalization chains of `WDYRenorm.lean` (`RenormalizationChain c` with
`len = ⊤` is infinite renormalizability), and the lemma `Yoccoz` for `G₀` reads: at a boundary
parameter that has no infinite chain, `M` is locally connected in the form of a parameter
realization.

**The closest lemma is Y, and it is not close.** It is the only candidate whose proof is a
textbook one (Hubbard's *three theorems of Yoccoz*, Milnor's expository lectures), and the only one
that needs none of the 2015–2023 machinery. What the sources have for it, and what they lack:

| stage of the proof | in the sources | missing |
|---|---|---|
| connectedness and compactness | `isCompact_mandelbrot`, `filled_julia_set_connected_proved` | |
| Riemann mapping, Koebe, Bieberbach, Schwarz–Pick, argument principle, Rouché | `riemann_mapping` (`FRiemMap`), `FKoebe*`, `FHyp*`, `FWind*` | |
| moduli and the Grötzsch inequality | `grotzsch_extremal`, `hypDistOn_le_of_grotzsch`, `extWidth` | |
| quadratic-like levels, renormalization chains | `WDYPolyLike`, `WDYRenorm` | |
| S1. Böttcher coordinate at `∞`, the Green function of `K_c`, `φ_c : ℂ ∖ K_c ≅ ℂ ∖ D̄` for `c ∈ M` | the Green function `green_function`, its continuity and `G(f z) = 2 G(z)` (package `yoccoz-theorem`); `bottcher_theorem` near `∞` (`FDynBottcher`, 2026-12-10) | the extension to `ℂ ∖ K_c` for `c ∈ M` |
| S2. external rays, landing of the rational ones (Douady–Hubbard), a Carathéodory-type extension | `rational_rays_land` (`FDynRays`, 2026-12-11): every rational ray lands on `∂K_c`, periodic ones at fixed points of `f^p` | the type of the landing point (repelling or parabolic), several rays at one point, the separation of `K_c` by the rays at `α` and `β`, the extension of `ψ` to the closed disc for locally connected `K_c` |
| S3. the Yoccoz puzzle, the combinatorial lemma on the principal nest, divergence of the moduli | `Grötzsch` only | the whole stage |
| S4. the parameter puzzle, the transfer by holomorphic motions, the case of finite renormalization | holomorphic motions are mentioned in three wave modules and not defined | the whole stage |
| S5. the `ParameterRealization` form with a linear-loss budget | the structure and `locallyConnectedAt` | a nest from the puzzle pieces, with its separation estimate |
| S0. the faithful dictionary `G₀` and its class `finite` | `RenormalizationChain` | `cls`, and the proof that it is the class of the chain |

The library of the foundations (`Mlc/Foundations`, 21,651 lines) and the wave (24,094 lines) came
from the earlier stages of the programme; my estimate, not a measurement, is that S1 to S5 are of
the same order as the whole of the foundations, and that S3 and S4 are the long ones. The lemmas N,
QG and T rest on research of 2015–2023, and none of them has a textbook proof.

**A correction.** The first version of this assessment looked only at `Mlc/` and said that the
sources have no Green function. The project depends on the package `yoccoz-theorem` (the
repository of the same author), which has the quadratic family `fc`, the orbits, the escape radius
`R c`, the filled Julia set `K c`, the Green function with `G (f z) = 2 G z`, `G = 0 ↔ z ∈ K c`
and continuity, a Grötzsch criterion, and `MLC.yoccoz_theorem`. That theorem is not Yoccoz's
theorem: it says that if the sum of the moduli of the annuli between the components of the level
sets `{G < 2^{-n}}` that contain `0` diverges, the intersection of those components is `{0}`. The
definition `NonRenormalizable c := ¬ Summable (modulus (PuzzleAnnulus c n))` makes the deep part
(non-renormalizable parameters have divergent moduli) a definition, and the pieces are not Yoccoz
puzzle pieces (no external rays, no combinatorics). So the stages S2 to S4 stay open, and the
catalogue lemma `Yoccoz` is not proved by the package.

**Stage S1, first half (2026-12-10).** `Mlc/Foundations/FDynBottcher.lean`, `bottcher_theorem`: for
every `c`, the coordinate `φ_c(z) = z · exp ∑ 2^{-(j+1)} Log (1 + c / z_j²)` is holomorphic on
`‖z‖ > R c`, satisfies `φ_c (z² + c) = φ_c(z)²`, differs from `z` by at most `3‖c‖/‖z‖`, has
`log ‖φ_c‖ = G_c` (the Green function of the package), is injective on `‖z‖ > 48 (1 + ‖c‖)`, and is
the only function with the functional equation and `φ(z)/z → 1` (no regularity assumed). The
extension to `ℂ ∖ K_c` for `c ∈ M` is the second half (below).

**Stage S1, second half (2026-12-10).** `Mlc/Foundations/FDynBottcherGlobal.lean`,
`bottcher_global_theorem`: for `c ∈ M`, `φ_c` extends to a conformal isomorphism
`ℂ ∖ K_c → {|w| > 1}` with `φ_c (z² + c) = φ_c(z)²`, `log ‖φ_c‖ = G_c`, `‖φ_c z − z‖ ≤ 3‖c‖/‖z‖`
for `‖z‖ > R c`, uniqueness (holomorphic, functional equation, `φ(z)/z → 1`), and a holomorphic
inverse. The plan of the first half (a general simple-connectivity theorem for the complement of
a connected compact set) was **not needed**; the whole topological input is one logarithm:

* `FWindLogLift.lean`: a zero-free continuous `h` on a connected open `U ⊆ ℂ` has a continuous
  logarithm as soon as `h ∘ κ` winds zero times around `0` for every loop `κ` in `U`
  (`exists_log_of_loops`, from Mathlib's lifting through the local homeomorphism `exp` and the
  change of logarithm of `FWindBasic`); holomorphic if `h` is (`exists_holomorphic_log_of_loops`).
* `ℂ ∖ K_c` is connected for every `c` (`isConnected_compl_K`: a bounded component would have
  its boundary in `K_c`, and the maximum principle bounds every `f^n` by `R c` on it).
* For a loop `κ` in `ℂ ∖ K_c`, `(z² + c)/z² = (z − a)(z + a)/z²` winds
  `ind(κ,a) + ind(κ,−a) − 2 ind(κ,0)` times around `0`, where `a² = −c`; the three points
  `0, ±a` lie in the connected set `K_c ⊂ ℂ ∖ κ` (`filled_julia_set_connected_proved`, which is
  where `c ∈ M` is used), so the index is the same at all three and the winding is `0`
  (`windingNumber_one_add_div_sq`). Hence `1 + c/z²` has a holomorphic logarithm `ℓ`
  (`exists_log_one_add_div_sq`), the principal one near `∞`.
* The coordinate is then `Φ = z · exp Λ`, `Λ(z) = ∑ 2^{-(j+1)} ℓ(f^j z)`, computed by partial
  sums that freeze when `f^n z` enters `‖z‖ > R c`. The functional equation is the identity
  `Λ(f z) = 2Λ(z) − ℓ(z)`; `log ‖Φ‖ = G` follows by iterating; `Φ(−z) = −Φ(z)` by the identity
  theorem (it holds near `∞`), which gives injectivity by induction on the first level where
  two points merge; surjectivity: the image is open (open mapping) and closed in `{|w| > 1}`
  because the sets `{α ≤ G ≤ β}` are compact.

What this does not give: external rays, their landing, the puzzle (stages S2–S5). It is the
first object of the dynamical plane of `z² + c` in the sources that is not a definition.

**Stage S2, first part (2026-12-11).** `Mlc/Foundations/FDynRays.lean`, `rational_rays_land`: for
`c ∈ M` there is an inverse Böttcher coordinate `ψ` (`IsInvBottcher`: holomorphic on `{|w| > 1}`,
values outside `K_c`, `G (ψ w) = log |w|`, `ψ (w²) = f (ψ w)`) such that for every rational `q` the
ray `s ↦ ψ (exp (2πiq + s))` converges, as `s → 0⁺`, to a point of `J_c = ∂K_c`. The proof does
**not** use the hyperbolic metric of `ℂ ∖ closure (postcritical set)` that the textbooks use; the
Euclidean smallness of the dyadic pieces of a ray, which is what that metric is used for, is
replaced by a normal-families argument:

* *Oscillation lemma* (`oscillation_small`). For `α ∈ ℝ` and a compact `E ⊂ (0, ∞)`, the oscillation
  of `v ↦ ψ (exp (iα + v/N))` over `E` tends to `0` as `N → ∞`. The functions
  `u ↦ ψ (exp (iα + u/N))` on `{Re u > 0}` have Green function `Re u / N`, hence are locally
  uniformly bounded (`norm_le_of_green_le`); by Montel (`FRiemMontel`) a subsequence converges
  locally uniformly to a holomorphic `g` with `G ∘ g = 0` (so `g ∈ K_c`) and `g ∈ closure (ℂ ∖ K_c)`;
  if `g` were not constant, `g` of the half-plane would be open and contained in `K_c` yet meet
  `ℂ ∖ K_c`. So the limit is constant.
* *Cluster values are fixed points.* For `2^p θ ≡ θ (mod 1)` one has `f^p (ray s) = ray (2^p s)`
  (`iterate_extRay`), and `‖ray (2^p s) − ray s‖ → 0` (`extRay_oscillation`), so a cluster value of the
  ray as `s → 0⁺` is fixed by `f^p` (`cluster_fixed`).
* *Landing criterion* (`exists_tendsto_of_cluster_zeros`). A continuous bounded path whose cluster
  values are zeros of a non-trivial entire function converges: zeros are isolated, and a path that
  keeps returning to a sphere of small radius about one cluster value would, by the intermediate
  value theorem and compactness, produce a second zero at that radius.
* *Preperiodic and rational angles.* Pull back along `f^k` (`extRay_lands_preperiodic`); every
  rational is preperiodic under doubling by the pigeonhole principle (`exists_preperiodic_rat`).

What this gives and does not give. It is the first half of the Douady–Hubbard theorem (landing,
at a periodic or preperiodic point of the right period). It does not say that the landing point of
a periodic ray is repelling or parabolic, that rays at the same point are cyclically permuted with a
rotation number, nor that the rays at `α` and `β` cut the plane; those are the inputs of the puzzle
(S3), and the first of them needs the snail lemma or the hyperbolic metric after all.

**Stage S3, first brick (2026-12-11).** `Mlc/Foundations/FDynRaySep.lean`,
`rays_landing_together_separate`: for `c ∈ M`, if the rays of angles `θ₁ < θ₂ < θ₁ + 1` land at the
same point `z`, no path from the sector `θ₁ < φ < θ₂` to the sector `θ₂ < φ < θ₁ + 1` avoids the two
rays and `z` (`rays_separate`). This is the topological statement that makes a partition of the
dynamical plane by rays meaningful. The proof does not use the Jordan curve theorem, whose
classical form (two components, each with the curve as boundary) is not in the sources; it uses
winding numbers only. For a potential `ρ` above everything on the path, let
`C₁ = ray₁ · arc_A · ray₂⁻¹` and `C₂ = ray₂ · arc_B · ray₁⁻¹`, loops through `z` closed up by the arcs
of the equipotential `G = ρ`. The rays cancel in `ind C₁ + ind C₂`, which is the index of the whole
equipotential, `1` at a point of lower potential (`windingNumber_circ`: the loop `ψ ∘ circle` against
the identity circle at a large radius by the leash lemma, and a homotopy in the radius, since `ψ`
is injective). A point of one sector is joined to `∞` by its own radial ray off the loop through
the other sector, so its index there is `0` (`windingNumber_eq_zero_of_not_isBounded`); hence
`ind C₁ = 1` on `A` and `0` on `B`, and the index is constant along a path off `C₁`. The structure
`IsInvBottcher` gained two fields for this: injectivity of `ψ` and `ψ(w)/w → 1`.

What it gives and what is next. With the landing of rational rays (S2) this is the combinatorial
skeleton of the depth-0 puzzle: a set of rays at one point cuts the exterior into sectors, and a
sector at potential `< ρ` is cut off from the others. What is still missing for the pieces
themselves is their part inside `K_c` (the component of `ℂ ∖ (rays ∪ {G ≥ ρ})` containing a
sector, identified through the index of `C₁`), that `f` maps a piece onto a piece properly with
degree `1` or `2`, and the existence of rays at `α` (the second half of Douady–Hubbard, which stays
a hypothesis structure for now: the conditional route chosen for S3).

**Stage S3, second brick (2026-12-11).** `Mlc/Foundations/FDynPuzzle.lean`, the abstract
topology of the pull-back of puzzle pieces. A puzzle base is a level `ρ > 0` and a closed
forward-invariant set `Γ` (the rays at a fixed point `α`, with `α`); the domain of depth `n` is
`f^{-n}({G < ρ} ∖ Γ)` and the piece `P_n(x)` is the connected component of `x` in it.
`image_connectedComponentIn_preimage`: for a continuous, open, proper `F : ℂ → ℂ` and an open `S`,
`F` maps the component of `F⁻¹ S` through `x` onto the component of `S` through `F x` (the image is
open, and closed in the target by properness, by a subsequence argument). Consequences
(`puzzle_pieces_pull_back`): the pieces are open and nested, `P_{n+1}(x) ⊆ P_n(x)`, `f` maps
`P_{n+1}(x)` onto `P_n(f x)` and `f^{n+1}` maps it onto `P_0(f^{n+1} x)`. The set `Γ` of a
`RayData` (finitely many rays whose angles are permuted by doubling, landing at a fixed point) is
closed and forward invariant, so it gives a puzzle base. (The angles of a `RayData` are rational.)

The conditionality, stated plainly: `RayData` is a hypothesis. For `c ∈ M` outside the main
cardioid it is the theorem of Douady–Hubbard that the fixed point `α` is the landing point of
`q ≥ 2` rays of rational angles permuted by doubling (Milnor, *Dynamics in one complex variable*,
§18; Douady–Hubbard, exp. VIII), which is not proved here: our `rational_rays_land` says every
rational ray lands, but not which rays land at `α`. Nothing in this brick depends on it except the
construction of `Γ`; `puzzle_pieces_pull_back` and `image_connectedComponentIn_preimage` are
theorems without hypotheses beyond the structure.

What is still missing for Yoccoz's lemma: that `P_0` consists of exactly `q` pieces, each containing
points of `K_c` (the winding index of the loops of `rays_separate`); that a piece not containing
the critical point is mapped *conformally* (a proper holomorphic map without critical points onto
a simply connected piece is a bijection: monodromy, or the Riemann–Hurwitz count); and then the
moduli (S4) and the Grötzsch sum (S5).

**Stage S3, third brick (2026-12-11).** `Mlc/Foundations/FDynPuzzleSimple.lean`,
`puzzle_pieces_simply_connected`: over a `RayData` (now with rational angles, nonempty) every loop
in a piece `P_n(x)` has winding number `0` around every point outside it. No Riemann–Hurwitz
formula and no Jordan theorem: the complement of the depth-`n` domain is
`{G ≥ ρ/2^n} ∪ f^{-n}(Γ)`, and each of its points lies on an unbounded connected subset of it: a
point of the exterior on the tail of its ray (`ψ` is surjective onto `ℂ ∖ K_c`, a field of
`IsInvBottcher` added for this), a point of `f^{-n}(Γ)` off `K_c` on its preimage ray (injectivity
of `ψ`), and a point `z` of `f^{-n}(α)` on a ray that lands at `z`. That every such `z` is a
landing point is shown by induction on `n`: if `f z` is the landing point of the ray `θ'`, the
rays `θ'/2` and `θ'/2 + 1/2` land, by `rational_rays_land`, at `w` and `-w` (`ψ` is odd for
`c ∈ M`: `ψ(-w)/ψ(w) = ±1` is constant on the connected exterior and `-1` at infinity), the two
preimages of the landing point of `θ'`. A point of another component `Q` of `D_n` is joined to the
complement of `D_n` through a boundary point of `Q`. Consequence for the next stage: a piece that
does not contain the critical value carries holomorphic logarithms of `w - c`
(`exists_holomorphic_log_of_loops`), hence a holomorphic branch of `f^{-1}`, so `f` is a
biholomorphism from each of the two components of its preimage onto it.

**Stage S3, fourth brick (2026-12-11).** `Mlc/Foundations/FDynPuzzleUniv.lean`. On a connected
open `U ∌ c` all of whose loops have winding number `0` around the points outside (`WindingSimple`),
`w - c` has a holomorphic logarithm (`exists_holomorphic_log_of_loops`: the winding number of `w - c`
about `0` along a loop of `U` is that of the loop about `c ∉ U`), hence a holomorphic square root
`s`; `f⁻¹(U) = s(U) ⊔ (-s)(U)`, two disjoint open connected sets (the images are open by the open
mapping theorem, disjoint because `s w = 0` would put `c` in `U`), so they are the two components,
and `f` maps each biholomorphically onto `U` with inverse `±s` (`exists_univalent_inverse`).
With `puzzle_pieces_simply_connected` this gives `puzzle_piece_univalent`: if the piece `P_n(f x)`
does not contain the critical value, `f : P_{n+1}(x) → P_n(f x)` is a conformal isomorphism; by
induction `puzzle_iterate_conformal`: `f^n` is injective on `P_n(x)` and maps it onto `P_0(f^n x)`
as soon as the critical value avoids the pieces `P_j(f^{n-j} x)`, `j < n`. This is the univalent
half of the pull-back of annuli: the modulus of an annulus of the puzzle is preserved by `f^n` along
such a branch. Still conditional on `RayData`.

**Stage S3, fifth brick (2026-12-11).** `puzzle_critical_piece` (in `FDynPuzzleUniv.lean`): if
`P_n(f x)` contains the critical value `c`, then `P_{n+1}(x)` contains `0` and is the whole preimage
`f⁻¹(P_n(f x))`. Every component of `f⁻¹(U)` maps onto `U ∋ c` (properness,
`image_connectedComponentIn_preimage`), so contains a preimage of `c`, which is `0`; all components
share `0`, so there is only one. Together with the univalent case, the pull-back of pieces is
completely described: degree `1` (a conformal isomorphism onto the image piece) or degree `2`
(the whole preimage, two to one off `c`).

**Stage S3, sixth brick (2026-12-11): the moduli of the rings.** `Mlc/Foundations/FDynPuzzleMod.lean`: the moduli of the
puzzle rings under pull-back, without a conformal chart of the rings. The ring of the puzzle between
`P_n(y)` and `P_{n+1}(y)` is `closure P_n(y) ∖ P_{n+1}(y)`; its modulus is the extremal length of the
curves of the ring joining `∂P_{n+1}(y)` to `∂P_n(y)` (`ringMod`), the definition already used for
round annuli in `FQcAnnulusComparison.lean`. The library lemma `extLength_joinFamily_image_le`
(extremal length of the image family at most `d` times that of the source, for a holomorphic map with
at most `d` preimages) gives, once the inclusions of the rings and of their ends are checked
(`closure_image_subset`, `frontier_image_subset`: `f` maps `∂P_{n+1}(x)` into `∂P_n(f x)`, by the
component argument):
* `puzzle_ring_modulus_critical`: if the critical value lies in the inner piece, `ringMod n (f x) ≤
  2 · ringMod (n+1) x` (`f` has at most two preimages, and the critical pieces are whole preimages);
* `puzzle_ring_modulus_univalent`: if `f` is injective on `P_{m+1}(x)` (the critical value avoids
  `P_m(f x)`), `ringMod (m+1) (f x) ≤ ringMod (m+2) x` (fibre bound `1` on `P_{m+1}(x)`, the injectivity
  also excluding a second preimage of the inner piece in the ring).
These are the two inequalities of Yoccoz's argument in the directions in which the modulus can only
grow under pull-back. The **compact containment** `closure P_{k+1}(y) ⊆ P_k(y)` of the nested
pieces is a hypothesis; `closure_piece_succ_subset` reduces it to the single *interior condition*
that the closure of the depth-`1` piece around `f^k y` does not meet `Γ` (a piece along a ray at
`α` is not nested compactly, so this is a genuine condition on the orbit, not a formality).
Still conditional on `RayData`.

**Stage S3, seventh brick (2026-12-11): the Grötzsch sum of the rings.**
`Mlc/Foundations/FQcRingSum.lean` and `FDynPuzzleSum.lean`. For open sets `P₀ ⊇ P₁ ⊇ … ⊇ P_N` with
`closure P_{j+1} ⊆ P_j`, the moduli (extremal lengths of the joining curves) of the rings
`closure P_j ∖ P_{j+1}` add up to at most the modulus of the total ring `closure P₀ ∖ P_N`
(`extLength_ring_sum_le`). A joining arc (obtained by `exists_rectifiable_simple_subarc`) is cut
at the last time it meets `∂P_{j+1}` and the next time it meets `∂P_j` (`exists_ring_times`: by
compactness, and by `path_mem_of_no_frontier`, a path that misses the frontier of an open set stays
on one side); the cuts lie in the open rings up to their two endpoints, which are `H¹`-null, and
are `H¹`-disjoint, so the series law `extLength_series_finset` applies to the families of arcs of
the *open* rings, whose extremal length is at least that of the closed rings (a bigger family has
the smaller extremal length). `puzzle_ring_modulus_sum` is the instance for the pieces `P_j(y)`
of a ray datum, under the interior condition for the orbit points `f^j y`, `j < N`.
With the two inequalities of the sixth brick this is the *skeleton* of Yoccoz's estimate: the sum
of the moduli of the rings along the nest is bounded by one modulus, and each term is transported
by `f` with the factor `1` or `2`. What is still missing is the other half: the *lower* bound of the
sum of the moduli along the principal nest (the combinatorics of the first-return maps, S5) and the
conversion of a large modulus into a small diameter (a Teichmüller-type estimate for joining
curves).

**Stage S3, eighth brick (2026-12-11): the Teichmüller-type bound and the shrinking.**
`Mlc/Foundations/FQcJoinBound.lean`. The upper bound that the sum of the moduli lacked, in the
joining-curve form. A continuum `E ⊆ Pin` through `p` and a point at distance `≥ D` meets every
circle of radius `s < D` about `p` (`exists_mem_sphere_of_preconnected`); from a point of `E` on
such a circle follow the circle to a direction `α`, then the ray in that direction to radius `R`:
this path leaves `closure Pout` and, cut at the first time it meets `∂Pout` and the last time before
that on `∂Pin` (`exists_join_arc_of_path`), contains an arc of the ring, whose length measure is at
most the Hausdorff measure of the circle plus that of the ray (`minLength_le_sphere_add_ray`, from
the Lipschitz bound of the circle `hausdorff_restrict_sphere_le` and the isometric ray
`hausdorff_restrict_ray`). Averaging over the directions `α` and the radii `s ∈ (D/2, D)` and two
Cauchy–Schwarz estimates in polar coordinates (`radial_angle_bound`, `circle_radius_bound`) give
`extLength ≤ 8π + log(2R/D)/π` (`extLength_join_le_of_continuum`): no symmetrization, no conformal
map; the sharp constant `log(R/D)/2π + O(1)` is not needed. With the Grötzsch sum of the
seventh brick, the partial sums of the moduli of the rings around a continuum are bounded
(`extLength_ring_sum_le_of_continuum`), so divergent moduli leave no continuum
(`subsingleton_of_tsum_ring_eq_top`) and, over a ray datum, `puzzle_shrinks_of_divergent_moduli`:
if the moduli of `P_j(y) ∖ P_{j+1}(y)` have divergent sum, every connected subset of `⋂ P_j(y)` is a
point. What is still missing is the *divergence*: the lower bound on the moduli along the principal
nest. By the sixth brick a ring is controlled by the ring `n` levels below it, up to the factor `1`
or `2` per step, so a definite modulus of the finitely many base rings (a test metric: the ring
`P₀ ∖ closure P₁` of two pieces at positive distance has modulus at least
`dist²/area`) propagates along the orbit; the Yoccoz combinatorics of the first-return maps decides
how many of the steps are critical (S5), and the finiteness of the depth-`0` pieces is still open.

**Stage S3, ninth brick (2026-12-11): a definite modulus from a positive width.**
`Mlc/Foundations/FQcJoinLower.lean`. The easy direction for the joining-curve modulus: a *test
metric* gives a lower bound. The curves of a set `G` of finite area joining two sets at distance at
least `δ` have extremal length at least `δ²/area G` (`le_extLength_joinFamilyMeasures`: the metric
is the indicator of `G`; a connected set with two points at distance `δ` has Hausdorff length at
least `δ`, `dist_le_hausdorffMeasure_of_preconnected`, by the `1`-Lipschitz projection onto the line
through them). Hence every ring of compactly nested bounded open sets has a positive modulus
(`extLength_join_pos`) and, over a ray datum, `puzzle_ring_modulus_pos`. It is only qualitative:
what Yoccoz needs is a *uniform* lower bound over the rings of depth `0`, which holds when there are
finitely many pieces (open: the count of the depth-`0` pieces) and is then transported down the
orbit by the two inequalities of the sixth brick; the number of critical steps is what the
combinatorics of the principal nest (S5) must bound.

**Stage S3, tenth brick (2026-12-11): transport of the modulus along an orbit.**
`Mlc/Foundations/FDynPuzzleOrbit.lean`. The two inequalities of the sixth brick (halving at a
critical step, no loss at a univalent step) are iterated along `y, f y, …, f^N y`
(`puzzle_ring_modulus_orbit`): `mod_{n+1}(f^N y) ≤ 2^{|C|} · mod_{n+N+1}(y)`, where `C` is the set of
critical steps and the hypothesis `OrbitGood` lists, step by step, the position of the critical value
(in `P_{n+k+2}(f^{i+1} y)` for a critical step, outside `P_{n+k}(f^{i+1} y)` otherwise) and the
interior condition at the orbit points. The corollary `puzzle_ring_modulus_orbit_lower` turns a
definite lower bound `δ` at the end of the orbit into `δ / 2^{|C|}` at its beginning. What is left to
bound `|C|` is the combinatorics of the principal nest: in the Yoccoz argument the orbit is the first
return orbit of the critical point and the number of critical steps is bounded by the number of
returns of the nest, which is what the divergence of the sum must beat.

**Stage S3, eleventh brick (2026-12-11): a definite modulus along the good orbits.**
`Mlc/Foundations/FDynPuzzleUniform.lean`. The modulus of the ring of depth `n` around `z` depends
on `z` only through the piece of depth `n + 1` (`ringMod_congr`: that piece determines the piece of
depth `n` around it). So if there are finitely many pieces of depth `n + 1`, the moduli of the rings
around the points of a set `S` where the rings are compactly nested take finitely many values, all
positive by the ninth brick, and have a positive lower bound `δ` (`exists_uniform_ringMod_pos`).
The pieces are finitely many at every depth as soon as they are at depth `0` (`finite_pieces_of_zero`:
a piece of depth `n + 1` maps onto a piece of depth `n` and so contains one of the at most two
preimages of a point; the fibre bound is the one of the sixth brick). Combined with the tenth
brick: `puzzle_ring_modulus_orbit_definite_of_zero`: for every good orbit `y, …, f^N y` ending in
`S`, `mod_{n+N+1}(y) ≥ δ / 2^{|C|}`, with `δ` independent of the orbit. The count `q` of the depth-0
pieces (the sectors cut by the rays at `α`) is still a hypothesis: it needs the plane topology of
a disc cut by a star of `q` rays, which has no Jordan theorem in the library to rest on.

**Stage S3, twelfth brick (2026-12-11): the pieces around a non-recurrent point shrink.**
`Mlc/Foundations/FDynPuzzleShrink.lean`. The first case of Yoccoz's argument, the one that needs no
combinatorics of returns, closes with the bricks above. If the orbit of `y` never enters the piece
`P_m(c)` of the critical value (`c ∉ P_m(f^{i+1} y)` for all `i`), then `c ∉ P_{m+k}(f^{i+1} y)`
(`piece_add_subset`), so every step of every orbit segment `y, …, f^N y` is univalent
(`OrbitGood` with `C = ∅`); the orbit points `f^N y` have compactly nested rings by the interior
condition, so by the eleventh brick `mod(P_{m+N+1}(y) ∖ P_{m+N+2}(y)) ≥ δ` for a fixed `δ > 0` and
all `N`. The moduli add up to `+∞`, and by the eighth brick (`puzzle_shrinks_of_divergent_moduli`)
every connected subset of `⋂ P_j(y)` has at most one point (`puzzle_shrinks_of_nonrecurrent`). The
hypotheses are those of the conditional route: `RayData`, the interior condition along the orbit, the
count of the depth-`0` pieces. The recurrent case — the orbit of the critical point returns to
its own piece — is the combinatorics of the principal nest (S5): there the steps are critical,
`|C|` grows, and the divergence must be won against the factor `2^{|C|}`.

**Stage S3, thirteenth brick (2026-12-11): rings between pieces of arbitrary depths.**
`Mlc/Foundations/FDynPuzzleRingAB.lean`. The Yoccoz argument works along the *principal nest*, a
subsequence of depths `ℓ₀ < ℓ₁ < …` (the first return times of the critical point to its own piece),
not along all depths. The ring `closure P_a(y) ∖ P_b(y)` and its modulus `ringModAB a b y`
generalize `ringMod n y` (`b = a + 1`, `ringModAB_succ`), and the two modulus inequalities are
proved in this generality: `ringModAB_le_two_mul` (the critical value in the inner piece
`P_b(f x)`: `mod_{a,b}(f x) ≤ 2 · mod_{a+1,b+1}(x)`) and `ringModAB_le_of_injOn` (`f` injective on
`P_a(x)`: no loss). The shrinking criterion follows for subnests: the moduli of the rings of a
subsequence of depths add up (`puzzle_ringModAB_sum_le`, the Grötzsch sum of the seventh brick) and,
if the sum diverges, no connected subset of `⋂ P_j(y)` has two points
(`puzzle_shrinks_of_divergent_subnest`). Between the two hypotheses there is a gap — the critical
value lies in the ring itself, `c ∈ P_a(f x) ∖ P_b(f x)` — and avoiding it is the job of the first
return structure of the principal nest, the next stage.

**Stage S3, fourteenth brick (2026-12-11): the shrinking criterion from the good orbit lengths.**
`Mlc/Foundations/FDynPuzzleGood.lean`. The twelfth brick used `C_N = ∅` for every orbit length `N`.
In general the orbit lengths for which the steps are good form a subset `G ⊆ ℕ` (the others meet a
step in which the critical value lies in the ring itself), and the set `C_N` of critical steps
grows with `N`. By the tenth and eleventh bricks `mod_{n+N+1}(y) ≥ δ / 2^{|C_N|}` for `N ∈ G` with
`δ > 0` independent of `N`, so the moduli add up to `+∞` as soon as `∑_{N∈G} 2^{-|C_N|} = +∞`
(`puzzle_shrinks_of_good_orbits`): the non-recurrent case is `G = ℕ`, `C_N = ∅`; a slowly recurrent
point has `|C_N| ≤ log₂ N + K` and a bad set `ℕ ∖ G` of density below `1`, and the sum is a
harmonic series. The criterion is crude (it throws away the bad lengths and loses `2` per critical
step) but it involves only the closeness of the orbit to the critical value; the next brick
expresses `G` and `C_N` through the depth to which `f^m y` follows `c`.

**Stage S3, fifteenth brick (2026-12-11): the steps classified by the closeness to the critical value.**
`Mlc/Foundations/FDynPuzzleGood.lean`. At the step from `f^i y` to `f^{i+1} y`, with `k` steps still to
come, the critical value either lies in `P_{n+k+2}(f^{i+1} y)` (critical: factor `2`), or avoids
`P_{n+k}(f^{i+1} y)` (univalent: no loss); the depth `j` to which `f^{i+1} y` follows `c` decides, and
`j ∈ {n+k, n+k+1}` is the gap. An orbit length `N` is *gap-free* (`GapFree`) when no step falls in the gap;
then the steps are good with the critical set `critSteps` read off from `c` (`orbitGood_of_gapFree`), and
`puzzle_shrinks_of_gapFree` states the shrinking criterion with no auxiliary data: if
`∑_{N gap-free} 2^{-|critSteps N|} = +∞`, no connected subset of `⋂ P_j(y)` has two points. For each step
`i` only two orbit lengths `N` (those with `k = j - n, j - n - 1`) fall in the gap, so the bad lengths are
sparse when the orbit follows `c` to a depth that does not repeat; and `|critSteps N|` counts the
returns still active at time `N`. What remains is to bound these two quantities for the critical orbit
from the combinatorics of the principal nest.

**Stage S3, sixteenth brick (2026-12-11): the children of a critical ring.**
`Mlc/Foundations/FDynPuzzleChild.lean`. Reading Milnor's expository lectures (arXiv math/9207220, §1) shows
that the proof of the divergence for a non-renormalizable quadratic map does not use the principal nest and
needs no uniform definite modulus: it counts *children* of the critical annuli `A_d(0) = P_d(0) ∖ P_{d+1}(0)`.
A child of `A_d(0)` is a critical annulus `A_{d+k}(0)` that `f^k` maps onto `A_d(0)` by an unramified double cover,
so its modulus is half that of the parent. The combinatorics are the *tableau* of the orbit: the semi-critical
depth `scd(z)` of a point of the orbit, `z ∈ P_d(0) ⟺ d ≤ scd(z)`. The lemma `critical_value_mem_piece_iff`
(`c ∈ P_k(f x) ⟺ x ∈ P_{k+1}(0)`) reads the critical and univalent steps of the tenth brick off the returns of the
orbit to the critical pieces, and `puzzle_ring_modulus_child` is the halving: if the orbit of `0` is back in
`P_{n+2}(0)` at time `N` and stays out of `P_{n+N-i}(0)` at the times `0 < i < N`, then
`mod A_{n+1}(0) ≤ 2 · mod A_{n+N+1}(0)`. The finiteness of the depth-`0` pieces is not used. Milnor's Lemma 1
(for a recurrent but not periodic critical tableau: every critical annulus has a child, every excellent one has
two, children of excellent ones are excellent, an only child is excellent) and his counting (either `2^k`
descendants in the `k`-th generation, each of modulus `mod/2^k`, or an excellent descendant) are the next
bricks. One point needs care: our univalent step is one depth stricter than the off-critical annulus of
Milnor (the injectivity is used on `P_{m+1}(x)` and not on `P_{m+2}(x)`), so the child of the tableau has to
be tested against the stricter condition at the column `k - 1`.

**Stage S3, seventeenth brick (2026-12-11): the rule of the tableau and the preimage of a child.**
`Mlc/Foundations/FDynPuzzleTableau.lean`. `puzzle_tableau_rule`: if `z_i = f^i(0) ∈ P_s(0)` and `t ≤ s`, then
`z_{i+t} ∈ P_{s-t}(0) ⟺ z_t ∈ P_{s-t}(0)`, because `f^t` carries `P_s(0)` onto `P_{s-t}(z_t)`
(`image_piece_iterate_le`). Writing `h(j)` for the number of depths `d` with `z_j ∈ P_d(0)` and
`ρ(j) = j + h(j) - 1` (the *reach* of the column `j`), the rule is
`min(ρ(i+t), ρ(i)) = min(ρ(t) + i, ρ(i))` for `1 ≤ t ≤ ρ(i) - i`: inside the shadow `[i, ρ(i)]` of a return the
columns copy the beginning of the tableau, truncated at the reach. `puzzle_child_preimage` is the unramified
double cover of a child: if the orbit is back in `P_{p+1}(0)` at time `M+1` and stays out of `P_{p+M+1-i}(0)`
for `0 < i ≤ M`, then `(f^{M+1})⁻¹(P_{p+1}(0)) ∩ P_{p+M+1}(0) = P_{p+M+2}(0)` (`f^M` is injective on `P_{p+M}(c)`
as a composite of the univalent steps). With these two the tableau rules of Milnor's lectures are theorems.
What is left of Lemma 1 is purely combinatorial, and an analysis of it, in terms of the reach `ρ`, shows its shape:
the depth `n(d) = min{n ≥ 1 : ρ(n) ≥ d}` is a nondecreasing staircase whose jumps are the records of `ρ`; a depth `d` is a
child of `d - n(d)` when `n(d) = n(d+1)` (and a child with the margin needed by our modulus inequality, one depth
stricter than Milnor's, when also `n(d-1) = n(d)`); `m_d ≥ m_{d-n(d)} / 2` for such a depth; the parent is unique
(a depth cannot be a child of two depths, because the diagonal of the nearer parent is critical). The average
number of children of a depth is `1`; the divergence of `∑ m_d` comes from the excellent depths, which have two
children and only excellent children. The proof that an excellent depth has a second child must exclude an infinite
chain of returns each in the shadow of the previous one (the critical orbit of a renormalizable map); this is where
the non-periodicity of the tableau is used, and it is the content of the next bricks.

**Stage S3, eighteenth brick (2026-12-11): the counting of the descendants.**
`Mlc/Foundations/FDynPuzzleTree.lean`, purely combinatorial. `tsum_modulus_eq_top_of_binary_family`: given moduli
`m p` of the annuli of depth `p` and a child relation `Child p q` with `p < q`, `m p ≤ 2 m q` and at most one
parent for each `q`, if a family `S` of depths is closed under taking children and each member has two
different children, then `∑ m p = ∞` as soon as `S` contains a depth `e` with `m e ≠ 0`. The proof is the one of
Milnor's lectures: an injection of the generation `k` with its two children into the generation `k+1` shows that
the generation `k` carries at least the modulus of `e`, and the generations are disjoint (uniqueness of the
parent, the depth increases). The relation of the sixteenth brick is `Child p (p+N)` for the *strict* children
(`h(N) ≥ p+2`, `h(i) ≤ p+N-1-i` for `0<i<N`, where `h(j)` is the number of depths `d` with `z_j ∈ P_d(0)`); its
parent is unique (at the first column of the nearer parent the semi-critical depth is at most `p₂-1` and at least
`p₂+2`). A numerical check on the Fibonacci tableau (`x² - 1.8705…`) shows that the strict relation keeps the
doubling of the generations in the subtree of the depths `4, 7, 9, 12, …` (no `z_j` with `h(j) ∈ {p, p+1}`, the
*strictly excellent* depths), although a depth just after a return (`3, 6, 11, …`) has only one strict child.
The next bricks have to prove, from the rule of the tableau, that a strictly excellent depth has two strict
children, that the children of a strictly excellent depth are strictly excellent (the third rule of the tableau,
for `h(j) = p+N` and for `h(j) = p+N+1`), that every depth beyond `h(1)` has a child, and that the child of an
only child is strictly excellent.

**Stage S3, nineteenth brick (2026-12-11): the combinatorics of the tableau, the excellent depths.**
`Mlc/Foundations/FDynTableauComb.lean`, purely combinatorial over `h : ℕ → ℕ` with the two rules of the tableau
(`RuleT`: the seventeenth brick's `puzzle_tableau_rule`; `RuleA`: `puzzle_child_preimage`). `tableau_chain`: for the
first return `k` to `P_{p+1}(0)` of an excellent depth `p` (no column of semi-critical depth `p` or `p+1`), the columns
`k + t`, `1 ≤ t ≤ h k - p`, have reach at most that of `k`, and the returns among the columns `t` of the shadow are
the multiples of `k` with heights `h k - (j-1)k` (strong induction on `t`: the rule of the tableau copies the
first returns into the shadow, and the preimage of a child, for `q = h k - t - 1`, forbids the reach to exceed
that of `k`). `tableau_two_children`: an excellent depth has the strict child `k` and the strict child `N`, the first
return after `k + (h k - p)`. `tableau_excellent_child`: a column of semi-critical depth `p+N` or `p+N+1` is
carried by the strict child `N` to a column of semi-critical depth `p` or `p+1`, so the strict children of an
excellent depth are excellent. `tableau_first_return_strict`: for `p > h 1` the first return is a strict child
(a column of semi-critical depth `p+1` before a return would give `h 1 ≥ p`). `tableau_tsum_modulus_top` assembles
these with the eighteenth brick: if the critical orbit is recurrent, the tableau obeys the two rules, the moduli
satisfy `m p ≤ 2 m (p+N)` for the strict children, and some excellent depth `e ≥ 1` has `m e ≠ 0`, then `∑ m p = ∞`.
What is left of Lemma 1 is the existence of an excellent depth: Milnor's `(d)`, that an only child is excellent
(numerically the second child is then the first return after the column `w + k`, `w` the first witness of the child),
which needs an induction on the chain of overlapping shadows, whose extensions can repeat up to three times in
random tableaux obeying the two rules; without it the final theorem keeps the hypothesis of an excellent depth.

**Stage S3, twentieth brick (2026-12-11): the critical orbit of the puzzle is a tableau, and the shrinking at an excellent depth.**
`Mlc/Foundations/FDynTableauDyn.lean`. `exists_semiCritDepth`: over a ray datum with `0` in every domain, if no
`z_j`, `j ≥ 1`, lies in all the pieces `P_n(0)`, there is `sd : ℕ → ℕ` with `z_j ∈ P_n(0) ⟺ n < sd j`.
`tableau_rules_of_puzzle`: this `sd` obeys `RuleT` (`puzzle_tableau_rule`) and `RuleA` (`puzzle_child_preimage`).
`puzzle_ring_modulus_strict_child`: a strict child has at least half the modulus of its parent
(`puzzle_ring_modulus_child` with `n = p - 1`). `puzzle_shrinks_of_excellent_depth`: the conditional theorem. Over a ray
datum, if `0` is in every domain, the closures of the depth-`1` pieces around the critical orbit miss the rays, no `z_j`
lies in all the pieces `P_n(0)` (the nest does not hit the critical orbit), the orbit is recurrent (it returns to every
`P_n(0)` after every time), and there is `e ≥ 1` with no `z_j`, `j ≥ 1`, in `P_{e-1}(0) ∖ P_{e+1}(0)` (an excellent
annulus), then every connected subset of `⋂ P_n(0)` has at most one point. No finiteness of the pieces of depth `0` is needed.
What is left to remove the hypothesis of an excellent depth is Milnor's `(d)`, and to remove the others is the discharge of
`RayData`, the interior condition, and recurrence versus non-recurrence (the non-recurrent critical orbit is the twelfth
brick).

**Stage S3, twenty-first brick (2026-12-11): the existence of an excellent depth (Milnor's `(d)`) and the shrinking at a recurrent critical orbit.**
`Mlc/Foundations/FDynTableauComb.lean`, `FDynTableauDyn.lean`. `tableau_shift`: a strict child `k` of `p` carries a
column of semi-critical depth in `[p + k, h k + k - 1]` to the column `m + k` of semi-critical depth `h m - k`
(the rule of the tableau for the lower bound, the preimage of a child for the upper bound). `tableau_no_pred`: for
`p > h 1` no column before a return has semi-critical depth `p + 1`. `tableau_second_child_of_witness`: let `k` be the
first return of `p > h 1`; if the child `p + k` is not excellent, with the first witness `w`, then the first return
after `w + k` is a second strict child of `p` (the cases `i < w`, `i = w`, `w < i < w + k` and `i` not a return).
`tableau_two_children_or_excellent`: every depth `p > h 1` has two strict children, or its only strict child is
excellent. `tableau_tsum_modulus_top_of_rules`: with the two rules, recurrence, the halving of the modulus by a strict
child and nonzero moduli, `∑ m d = ∞`, with no excellent depth assumed. `puzzle_shrinks_of_recurrent`: over a ray
datum, if `0` is in every domain, the closures of the depth-`1` pieces around the critical orbit miss the rays, the
critical orbit does not hit the nest and is recurrent, then every connected subset of `⋂ P_n(0)` has at most one point.
What is left: the discharge of `RayData` and of the interior condition, and the passage between recurrence and
non-recurrence (the latter is the twelfth brick).

**Stage S3, twenty-second brick (2026-12-12): the critical orbit leaving the nest, recurrent or not.**
`Mlc/Foundations/FDynTableauDyn.lean`. `fc_iterate_preimage_finite`: the preimage of a point by `f^n` is finite.
`puzzle_shrinks_of_critical_orbit`: over a ray datum, with finitely many pieces of depth `0`, `0` in every domain, the
closures of the depth-`1` pieces around the critical orbit missing the rays, and no `z_j`, `j ≥ 1`, in all the pieces
`P_n(0)`, every connected subset of `⋂ P_n(0)` has at most one point. The recurrent orbit is the twenty-first brick. If
the orbit is not recurrent, from some time `X` on it avoids `P_n(0)`, hence the critical value avoids `P_n` of every
later orbit point, and the twelfth brick shrinks the pieces around `z_X`; `f^X` maps `⋂ P_j(0)` into `⋂ P_j(z_X)`, so
a connected subset of `⋂ P_j(0)` maps to one point and lies in a finite preimage, hence is a point. What is left is the
discharge of `RayData`, of the interior condition, of the count of the depth-`0` pieces, and the case where the
critical orbit hits the nest (the renormalizable parameters).

**Stage S3, twenty-third brick (2026-12-12): the pieces of depth `0` are finitely many.**
`Mlc/Foundations/FDynPuzzleDepth0.lean`. `puzzle_depth0_finite`: over a ray datum and a level `ρ > 0`, the components of
`{G < ρ} ∖ Γ` are finite in number. In the exterior, `ψ` carries the points `exp (2πiφ + s)`, `0 < s < ρ`, with `φ ∉ Θ + ℤ`
onto `{0 < G < ρ} ∖ Γ` (`angle_of_mem_Γ`: a point of the rays has an angle in `Θ + ℤ`, by the injectivity of `ψ`); the reals off
a finite set are covered by finitely many order-connected sets (`exists_finite_ordConnected_cover`), each of which gives a
connected sector (`sectorSet`), so the exterior part is a finite union of connected sets in `{G < ρ} ∖ Γ`. In the interior,
`exists_pos_green_of_piece_zero`: a component of `{G < ρ} ∖ Γ` with `G = 0` everywhere lies in `K`, which meets `Γ` only at the
landing point `α` (`Γ_inter_K`); such a component is open, closed in the connected set `ℂ ∖ {α}`, so it contains `ℂ ∖ {α}`,
while `K` is bounded. Hence every component meets a sector, contains it, and the number of components is at most the number of
sectors. The theorem `puzzle_shrinks_of_critical_orbit` no longer assumes the finiteness of the depth-`0` pieces. What is left:
the discharge of `RayData` and of the interior condition, and the case where the critical orbit hits the nest.

**Caveat on the interior condition (2026-12-12), for the bricks twelve to twenty-three.** The theorems that assume the
interior condition at *every* orbit point (`closure (piece 1 (f^[j] 0)) ∩ Γ = ∅` for all `j`) are conditional on a
hypothesis that fails in the simplest examples, so they say nothing there. This is an argument by hand, not formalized.
At `c = −2` the rays of angles `1/3` and `2/3` land at `α = −1` and cut the domain of depth `0` into a left and a right
sector, and `c = −2` lies in the left one. The piece `P_1(0)` is the component of `f⁻¹(left sector)` through `0`, whose
real trace is `(−1, 1)`: its closure contains `α ∈ Γ`, so the condition fails at `j = 0`. The piece `P_1(c)` is the
component of `f⁻¹(right sector)` through `−2`, whose trace is `[−2, −1)`: its closure contains `α`, so it fails at `j = 1`.
The cause is general. Every depth-`0` sector touches `α`, and `f⁻¹` of a sector has two components, one adjacent to `α` and
one adjacent to `−α`; the condition holds at `j` only if `z_j` lies in the component adjacent to `−α`, and an orbit
that is not confined to such components violates it. What the argument of Yoccoz uses is weaker: the *critical rings* are
genuine annuli, `closure P_{n+1}(0) ⊆ P_n(0)`, for all `n` from some depth on (for a ring of depth `p`, the images
`f^i(P_{p+1}(0))` are then compactly nested in `f^i(P_p(0))` by properness, with no condition at the intermediate
points). The lemmas of the bricks ten to sixteen state the condition at the depth-`1` pieces of every intermediate orbit
point, which is stronger than needed. A statement with the genuineness of the ring at the last step only has to be
re-derived in `puzzle_ring_modulus_orbit_lower` and in the transport lemmas; until then the theorems
`puzzle_shrinks_of_nonrecurrent`, `puzzle_shrinks_of_excellent_depth`, `puzzle_shrinks_of_recurrent` and
`puzzle_shrinks_of_critical_orbit` apply to the parameters whose orbit stays in the components adjacent to `−α`
at every depth `1`, a class that excludes the example checked by hand and that is not known to contain any parameter of interest.

**Stage S3, twenty-fourth brick (2026-12-12): genuine critical rings in place of the interior condition.**
`Mlc/Foundations/FDynPuzzleNested.lean`. `isProperMap_iterate_fc`: `f^n` is proper, hence a closed map.
`NestedAt n y` is `closure P_{n+1}(y) ⊆ P_n(y)` (the ring of depth `n` around `y` is a genuine annulus), and
`NestedAt.iterate` carries it along the orbit: `NestedAt n y ⟹ NestedAt (n − i) (f^i y)`, because `f^i` maps the two
pieces onto the pieces around `f^i y` and the closure of an image under a closed map is the image of the closure.
`puzzle_ring_modulus_orbit_nested`: the transport of the modulus along an orbit (tenth brick) with the genuineness of the
rings of depths `n + N` and `n + N + 1` around `y` in place of the interior condition at every intermediate orbit point;
`puzzle_ring_modulus_child_nested` and `puzzle_ring_modulus_strict_child_nested` follow. `Tableau.tableau_tsum_modulus_top_from`:
the counting of the descendants above a depth `L`, with the moduli and the halving needed only there.
`puzzle_shrinks_of_recurrent_nested`: over a ray datum, with `0` in every domain, a recurrent critical orbit that does not
hit the nest, and `closure P_{n+1}(0) ⊆ P_n(0)` for all `n ≥ N₀`, every connected subset of `⋂ P_n(0)` has at most one
point. The interior condition at the orbit points is gone from the recurrent route; the hypothesis left is the
genuineness of the critical rings from some depth on, which is the form in which the argument of Yoccoz uses it, and whose
proof is open here. The non-recurrent route (`puzzle_shrinks_of_nonrecurrent`) still assumes the interior condition along
the orbit.

**Stage S3, twenty-fifth brick (2026-12-12): one genuine critical ring, propagated along the tableau.**
The hypothesis of the twenty-fourth brick, all critical rings genuine from a depth `N₀` on, is never met by a recurrent
critical orbit. The closure of `P_1(0)` contains `±α`, because `P_1(0)` is symmetric and `f` maps it onto a sector at `α`
whose closure contains `α`. So the ring of depth `0` around any point of `P_1(0)` is degenerate. Rings pull back as well as
push forward (`NestedAt.of_iterate`, below), so the ring of depth `n` around `0` is genuine exactly when the ring of depth `0`
around `z_n` is. A recurrent orbit visits `P_1(0)` infinitely often. For the same reason the interior condition of the bricks
twelve to twenty-three already fails at `j = 0`, for every parameter. This argument is by hand; the fact that every sector
at `α` has `α` in its closure is not formalized. The form that Yoccoz uses is one genuine ring, propagated along the tableau.
`Mlc/Foundations/FDynPuzzleNested.lean`:
* `NestedAt.of_iterate`: a genuine ring around `f^N y` pulls back to a genuine ring around `y`.
* `GoodDepth q`: the rings of depths `q − 1` and `q` around `0` are both genuine.
* `goodDepth_strict_child`: a good depth passes to its strict children, because a strict child comes from a return
  `z_N ∈ P_{q+1}(0)`.
* `Tableau.tableau_tsum_modulus_top_good`: the counting of the twenty-first brick restricted to a hereditary set of depths.
* `puzzle_shrinks_of_good_divergent`: divergent moduli at good depths shrink the pieces, with the degenerate rings counted as
  `0`. One parity class of good depths carries the divergence. Each genuine ring around a continuum has a finite modulus, so
  that class is infinite. Its enumeration has gaps of at least `2`, so `P_{ℓ j} ⊇ P_{ℓ j + 1} ⊇ P_{ℓ (j+1)}` are compactly
  nested.
* `puzzle_shrinks_of_recurrent_root`: over a ray datum, with `0` in every domain, a recurrent critical orbit that does not
  hit the nest, and one `r` such that `c ∉ P_r(0)` and the closures of the depth-`1` pieces around `z_r` and `z_{r+1}` miss
  the rays, every connected subset of `⋂ P_n(0)` has at most one point.

The hypothesis is checked at one finite depth, and only two orbit points enter it. Whether such an `r` exists for every
recurrent non-renormalizable parameter is open here. Classically one starts from a puzzle adapted to the parameter.

**Stage S3, twenty-sixth brick (2026-12-12): the non-recurrent route without the interior condition.**
`Mlc/Foundations/FDynPuzzleNested.lean`. Good depths and the shrinking by divergent moduli at good depths
(`GoodDepthAt`, `puzzle_shrinks_of_gapped_good`, `puzzle_shrinks_of_good_divergent`) now work around any point `y`, not
only around `0`.
* `puzzle_shrinks_of_nonrecurrent_good`. The hypotheses: `y` lies in every domain; the critical value is in no piece
  `P_m(f^{i+1} y)`; and infinitely often two consecutive orbit points `f^j y`, `f^{j+1} y` lie in depth-`1` pieces whose
  closures miss the rays. Then the pieces around `y` shrink. At those times the rings of depths `m` and `m + 1` around
  `f^{j−m} y` are genuine. There are finitely many pieces of depth `m + 2`, so these rings have a modulus at least some
  `δ > 0`. The orbit from `y` is univalent, so it carries `δ` to the ring of depth `m + j − m + 1` around `y`, which is a
  good depth (`puzzle_ring_modulus_orbit_nested`, `NestedAt.of_iterate`). This gives infinitely many good depths with
  modulus at least `δ`.
* `puzzle_shrinks_of_critical_orbit_good`. The hypotheses: a ray datum; `0` in every domain; no point `z_j`, `j ≥ 1`, in
  all the pieces `P_n(0)`; and infinitely often two consecutive points of the critical orbit in depth-`1` pieces whose
  closures miss the rays. Then the pieces around the critical point shrink, recurrent or not. The recurrent case takes such
  a pair beyond the critical value as the root of the twenty-fifth brick. The other case uses the theorem above at a point
  of the orbit that has left the critical piece, and pulls back by the finite preimage.

The interior condition, which is never met, is gone from the shrinking of the critical nest. The new hypothesis is implied
by it and is checked on pairs of orbit points. It is not vacuous: the depth-`1` pieces at `−α` lie strictly inside the
critical sector, so their closures miss the rays at `α` (by hand). Whether it holds for every non-renormalizable parameter
is open here.

**Stage S3, twenty-seventh brick (2026-12-12): one genuine ring at a time.**
The hypothesis of the twenty-fifth and twenty-sixth bricks, two consecutive critical orbit points in depth-`1` pieces whose
closures miss the rays, is too strong (by hand). Let the rays at `α` cut `q` sectors. Outside the critical sector, every
depth-`1` piece is adjacent to `α`. The pieces at `−α` (the good ones) all lie in the critical sector, and the piece `B_i`
maps onto the sector `S_i`. So a good pair needs `z_j` in the good piece over the critical sector, with `z_{j+1}` in a good
piece again. That is one depth-`2` piece. Take a critical orbit in the `1/3`-limb that follows `B_1 → A_1 → B_1 → …`: it has
no good pair, yet it has infinitely many genuine critical rings. The pair came from the outer containment `hnestUp` in
`ringMod_le_of_injOn`, and this brick removes it.
* `Mlc/Foundations/FDynPuzzleNull.lean`, `volume_frontier_piece`: over a ray datum, the frontier of every puzzle piece has
  zero area. The facts behind it:
  * Rays and equipotentials are images of a line under maps differentiable on it, through the inverse Böttcher coordinate.
  * The frontier of the depth-`0` domain lies in their union.
  * The preimage of a null set under `z ↦ z² + c` is null (`volume_preimage_fc_null`, area formula with multiplicity two).
  * The frontier of a component of an open set lies in the frontier of the set.
* `Mlc/Foundations/FDynPuzzleSingle.lean`:
  * `Qc.extLength_joinFamily_image_le_of_closure`: the push-forward of a metric with the ring in the closure of an open
    set `U` whose frontier is null; only the fibres in `U` are counted.
  * `ringMod_le_of_injOn_single`: the univalent step with only the image ring genuine.
  * `puzzle_ring_modulus_orbit_single`, `puzzle_ring_modulus_strict_child_single`: the transport and the halving from the
    genuineness of the ring that is measured.
  * `puzzle_shrinks_of_interleaved`, `puzzle_shrinks_of_nested_divergent`: divergent moduli of the genuine rings shrink
    the pieces. Along the enumeration of the genuine depths the even or the odd terms diverge, and the other terms
    interleave, which gives the compact nesting.
  * `puzzle_shrinks_of_recurrent_single`, `puzzle_shrinks_of_nonrecurrent_single`: the two cases.
  * `puzzle_shrinks_of_critical_orbit_single`: over a ray datum, with `0` in every domain, no `z_j` (`j ≥ 1`) in all the
    pieces `P_n(0)`, and infinitely many `z_j` in depth-`1` pieces whose closures miss the rays, the pieces around the
    critical point shrink, recurrent or not.

The ring of depth `j` around `0` is genuine exactly when `z_j` lies in such a piece (`NestedAt.iterate`,
`NestedAt.of_iterate`). So the hypothesis says that infinitely many critical rings are genuine. Equivalently, the critical
orbit is not eventually trapped in the depth-`1` pieces adjacent to `α`. Classically that trapping is excluded for the
parameters not renormalizable at `α` (Yoccoz, via a thickened puzzle and a polynomial-like restriction). That step is not
formalized.

**Stage S3, twenty-eighth brick (2026-12-12): the trapped critical orbit.**
`Mlc/Foundations/FDynPuzzleTrapped.lean`. The shrinking of the critical nest needs infinitely many genuine critical rings.
This brick separates the complementary case.
* `PuzzleBase.nestedAt_iff_interior`: the ring of depth `n` around `y` is genuine exactly when the closure of the depth-`1`
  piece around `f^n y` misses the rays. So the hypothesis of the twenty-seventh brick is literally "infinitely many critical
  rings are genuine" (`puzzle_shrinks_of_infinitely_many_genuine`).
* `CriticalTrapped B`: from some time on, every point of the critical orbit lies in a depth-`1` piece whose closure meets
  the rays.
* `critical_nest_shrinks_or_trapped`: over a ray datum, the critical nest shrinks, or the critical orbit is trapped. This is
  a logical dichotomy; its content is that the shrinking half is proved.
* `CriticalTrapped.nest_touches`: for a trapped orbit, `closure P_{n+1}(0)` meets `∂P_n(0)` for every `n` from some depth on.
  The critical nest touches itself at every depth.
* `CriticalTrapped.exists_recurrent_piece`: a trapped orbit returns infinitely often to one fixed depth-`1` piece whose closure
  meets the rays (the depth-`1` pieces are finitely many).

By hand, not formalized: the trapped case is where the renormalization theory lives. The orbit stays in the sectors at `α`,
which `f` permutes with the rotation number of `α`. The self-touching nest is the signature of a satellite renormalization, and
the unbounded satellite case is the open problem 4.3. Whether the classical hypothesis (not renormalizable at `α`) excludes the
trapped case is the Yoccoz step that is not formalized here. A formal proof needs polynomial-like maps and straightening,
which Mathlib does not have.

**Stage S2/S3, twenty-ninth brick (2026-12-12): the ray datum from a periodic ray landing at a fixed point.**
`Mlc/Foundations/FDynRayDatum.lean`.
* `IsInvBottcher.tendsto_extRay_of_iterate`: if the ray of angle `θ` lands at `z`, the ray of angle `2^k θ + m` lands at
  `f^k z`. This is the converse direction of `tendsto_iterate_extRay`, by the rescaling `s ↦ s / 2^k`.
* `exists_rayData_of_periodic_landing`: if the ray of a periodic rational angle `q` (`2^p q = q + m`, `p ≥ 1`) lands at a
  *fixed* point `α`, then the cycle `{fract (2^k q) | k < p}` is a ray datum at `α`. All the rays of the cycle land at `α`,
  because `f α = α`; the cycle is closed under doubling by construction.
* `exists_rayData`: for every `c ∈ M` there are `ψ` and a ray datum with `0 ∈ Θ`. The ray of angle `0` is fixed by
  doubling, so it lands at a fixed point of `f` (the point `β`, by the periodic landing of the second brick of S2).

What is discharged and what is not. The hypothesis `RayData` is now a theorem for the cycle `{0}`: one ray at `β`. That
datum cuts the disc into a single piece at depth `0`, so it carries no information about the critical nest; it is
unconditional but weak. The datum that the shrinking theorems need has `q ≥ 2` rays at the fixed point `α` (for `c` outside
the main cardioid, a cycle of rays with rotation number `p/q`). To produce it, a periodic angle `q ≠ 0` whose ray lands at a
*fixed* point has to be found for each parameter. This is the Douady–Hubbard theorem on the limbs (Milnor, §18; Douady–Hubbard,
exp. VIII), which uses the classification of the landing points (repelling or parabolic, the snail lemma or the hyperbolic
metric) and the existence of a ray landing at `α`. It is not formalized here. Without it the downstream theorems stay
conditional on a datum with `2 ≤ #Θ`.

**Stage S2, thirtieth brick (2026-12-12): the landing point is not attracting.**
`Mlc/Foundations/FDynLandingType.lean`.
* `not_attracting_of_mem_J`: a periodic point `z ∈ J_c` of period `p` has `‖(f^p)'(z)‖ ≥ 1`. If `‖(f^p)'(z)‖ < 1`, then
  `f^p` contracts a ball about `z` into itself (from the little-o form of the derivative), the orbits of the points of
  the ball stay bounded (`f^b` of a compact set for `b < p`), so the ball lies in `K_c` and `z` is interior to `K_c`,
  against `J_c = ∂K_c`.
* `IsInvBottcher.landing_not_attracting`: the landing point of a periodic ray has `‖(f^p)'(z)‖ ≥ 1`.
* `RayData.one_le_norm_two_mul`: the fixed point `α` of a ray datum has `‖2 α‖ ≥ 1`.

So the landing point is repelling, parabolic or irrationally indifferent. What is left of the classification (by hand, not
formalized): a Siegel disc is inside `K_c`, so the same argument excludes a Siegel point once its linearization is known; a
Cremer point cannot be excluded this way, and the snail lemma (or the hyperbolic metric of `ℂ` minus the closure of the
postcritical set) is what rules it out as the landing point of a ray. The parabolic case is the Leau–Fatou flower, with the
rays of rotation number `0`. The existence of a ray landing at `α` is the other half of the Douady–Hubbard theorem.

**Snail lemma: what was tried and why it does not close quickly (2026-12-12).** The Cremer case of the landing point
(`|λ| = 1`, `λ ≠ 1`, `λ` not a root of unity) is what the snail lemma excludes. A direct attempt, by hand, for an invariant
ray `f(γ(s)) = γ(2s)` gave the following; none of it is in Lean.
* In the logarithmic coordinate `w = log (z − z₀)` the lifted ray satisfies `γ̃(2s) − γ̃(s) = iφ' + ε`, `|ε| ≤ C e^{Re γ̃(s)}`,
  with `φ' ≠ 0` an integer shift of `arg λ` (the shift is constant by continuity). So the ray winds by `φ'` per halving of `s`.
* Writing `r_n = |γ(2^{-n}) − z₀|`, one gets `r_{n+1} ≥ r_n (1 − C r_n)`, hence `r_n ≳ 1/n`. For irrational `λ` every term
  `z^k` is non-resonant, so a polynomial change of coordinates gives `f = λ z + O(z^{N+1})` for any `N` (finite order, no small
  divisor problem), and then `r_n ≳ n^{-1/N}`.
* Neither bound contradicts `r_n → 0`: a hyperbolic spiral `r ≈ 1/θ` is injective and lands. The Hölder estimate
  `G(z) ≤ M |z − z₀|^κ` (elementary, from `|f'| ≤ L` and `G ∘ f = 2 G`) only gives `G` very small along the ray, which is
  consistent. Injectivity of the ray alone is also consistent. So the contradiction is not purely analytic or purely
  topological in this form; it needs the interplay that Milnor's proof of the Snail Lemma uses, which I could not recover, and
  the text was not available (the ar5iv rendering has only §1–2 of the lectures).
* The case `λ` a root of unity `≠ 1` needs the Leau–Fatou petals: the arcs `A_n = g^n(A_0)` must cross the repelling axis,
  where `g^q` pushes points away from `z₀`.

Superseded by the next paragraph: the proof was found afterwards (Milnor, Lemma 13.2). Consequence at the time: the classification of the landing points stays an open input. The formal statement needed downstream is only
"the multiplier of `f^p` at the landing point of a periodic ray is not `e^{2πi t}` with `t ≠ 0` mod `1`".

**Snail lemma: the source found, and the cost of formalizing it (2026-12-12).** The proof is Milnor, *Dynamics in one complex
variable*, Lemma 13.2 in the lecture-notes version (arXiv math/9201272; Lemma 16.2 in the book), with the corollary 13.3 used in
the proof of the landing theorem 18.1: a path `p : (0,∞) → U ∖ {0}` with `p(t) → 0` and `f(p(t)) = p(t+1)` forces `|λ| < 1` or
`λ = 1` (Buff–Chéritat state it and refer to Milnor). The argument, for `|λ| = 1`, `λ ≠ 1`:
1. Lift to `Z = log z`: `P(t) = X(t) + iY(t)`, `P(t+1) = P(t) + ic + o(1)`, and `F(Z) = Z + ic + o(1)` as `X → −∞`, `c ≠ 0`,
   say `c > 0`. On some half-plane `X < X₀` the map `F` is univalent and `Y` grows by at least `c/2` per step.
2. The path `P`, for `t ≥ t₀`, cuts the half-plane `Y > Y(t₀)` into components. Let `V₀` be the one whose every horizontal
   section is unbounded to the left. Then `V₀ ⊂ {X < X₀}`, and `F` maps `V₀` injectively into itself: `F(V₀)` is connected,
   avoids the path (an `F`-image meeting `P` would be the `F`-image of a path point, and `F` is injective), so it stays in the
   same component.
3. Every orbit in `V₀` has `Y → ∞`, hence `X → −∞`, because `V₀` lies to the left of the path.
4. `V = exp(V₀) ∪ {0}` is open (it contains a punctured disc), `f(V) ⊂ V`, every orbit in `V` tends to `0`, and `V` omits the
   points of the path. So `f^n → 0` locally uniformly near `0` (Montel), and then `(f^n)'(0) = λ^n → 0`, against `|λ| = 1`.

The cost. Step 1 needs the lift of a path through `exp` and a uniform `o(1)` estimate for `F`. Step 2 is the planar separation
of a half-plane by a path that is not injective, with both ends at infinity; Mathlib has no Jordan curve theorem, and the
separation is the real work. Step 4 needs the logarithm of `f(z)/z` as a holomorphic function and Montel (available) with
Weierstrass for derivatives. I estimate several bricks, with step 2 the risk. The case of a root of unity `λ ≠ 1` is covered by
the same argument (nothing used `λ` irrational). Parts of the repository that help: `janiszewski`, `isConnected_compl_arc`, the
winding numbers of `FDynRaySep`.

**Problem 4.3, first step (2026-12-12): the pacman, the first return to the critical piece.** `Mlc/Foundations/FDynPacman.lean`.
* `PuzzleBase.IsPacman m k`: `k` is the least positive time at which the critical orbit returns to `P_m(0)`, and `0` lies in the
  depth-`m + k` domain. `exists_isPacman_of_return`: a critical orbit that returns to `P_m(0)` has such a first return.
* `pacman_double_cover`: if `k + 1` is the first return time, `P_{m+k+1}(0) = f⁻¹(P_{m+k}(c))` (the whole preimage of the piece
  through the critical value, degree `2`), `f^k` is injective on `P_{m+k}(c)` with image `P_m(0)`, and `f^{k+1}` maps `P_{m+k+1}(0)`
  onto `P_m(0)`. The injectivity uses `puzzle_iterate_injOn_shifted` (the shifted form of `puzzle_iterate_conformal`: depth `m + N`
  to depth `m`) and the first-return condition, which says that no `f^j(P_{m+k+1}(0))`, `0 < j ≤ k`, contains `0`.
* `PuzzleBase.Genuine m k` (the closure of the domain lies in the range: the quadratic-like case; `genuine_of_nestedAt`) and
  `pinch_mem_Γ`: a point of the closure of the domain outside the range is mapped into `Γ` by `f^m`. A first return that is not
  genuine is pinched against the rays.
By hand: for a satellite renormalization the pinch point is `α` and this return is Lyubich's pacman; the a priori bounds are bounds
on the moduli of the annuli around it. Not proved: that the pinch is `α`, that the domain is a disc with the range (each piece is
simply connected, third brick), the dependence of the moduli on the relative period `q`. Those need `q ≥ 2` rays at `α`.

**Problem 4.3, second step (2026-12-12): the modulus of the rings around the return.** `Mlc/Foundations/FDynPacman.lean`.
* `pacman_ring_modulus`: if `k + 1` is the first return time to `P_m(0)`, `m ≤ n`, and the rings of depths `n + k + 1` and
  `n + k + 2` around `0` are genuine, then `mod(P_{n+1}(v) ∖ P_{n+2}(v)) ≤ 2 · mod(P_{n+k+2}(0) ∖ P_{n+k+3}(0))` for `v = f^{k+1}(0)`.
  It is `puzzle_ring_modulus_orbit_nested` for the orbit `0, f 0, …, f^k 0` with one critical step (the first); the univalent steps
  `i = 1, …, k` are exactly what the first-return condition gives (`IsPacman.zero_not_mem_deep`).
* `pacman_ring_modulus_recurrent`: if moreover `v ∈ P_{n+2}(0)`, then `mod(P_{n+1}(0) ∖ P_{n+2}(0)) ≤ 2 · mod(P_{n+k+2}(0) ∖
  P_{n+k+3}(0))`. So along a chain of returns the moduli lose at most a factor `2` per return, independently of the return time
  `k + 1`; this is the quantity that Problem 4.3 asks to bound below uniformly in the relative period.
Caveat: the hypothesis is two genuine rings at depths `n + k + 1`, `n + k + 2`, which fails exactly when the return is pinched
(`pinch_mem_Γ`). For a satellite renormalization the rings of the pacman are not genuine, so the next step is the modulus of the
ring of the pacman *cut at `α`* (a ring in the complement of the rays), which needs the datum with `q ≥ 2` rays at `α`.

**Problem 4.3, third step (2026-12-12): the pacman ring cut at the rays.** `Mlc/Foundations/FDynPacmanCut.lean`.
* The ring `closure P_a(y) ∖ P_b(y)` of a pinched return has modulus `0` (the frontiers touch). The *cut* ring removes
  `Γ_s = (f^s)⁻¹(Γ)`: `ringModCut s a b y` is the extremal length of the curves of `ringAB a b y ∖ Γ_s` joining `∂P_b ∖ Γ_s` to
  `∂P_a ∖ Γ_s`. A curve of the cut ring ends on the equipotential part `{G = ρ/2^a}` of the outer frontier (the rest of
  `∂P_a` lies in `Γ_a ⊆ Γ_s`), which is at a positive distance from `{G ≤ ρ/2^b}`, so `ringModCut_pos` holds for `a < b`
  and `a ≤ s`, with the test metric `1_G`.
* `ringModCut_le_two_mul`, `ringModCut_le_of_injOn`: the pull-back inequalities of `ringModAB` with `s ↦ s + 1`, and no
  genuineness hypothesis. Both facts that needed genuineness are replaced by the cut: a point of `closure P_{a+1}(x) ∖ P_a(x)`
  is mapped by `f^a` into `Γ` (`mem_cutSet_of_closure_diff`, the general form of `pinch_mem_Γ`), and the images of the two
  frontiers lie on different equipotentials (`cut_disjoint`).
* `cut_ring_modulus_orbit` and `pacman_cut_ring_modulus`: `mod_cut^s(P_{n+1}(v) ∖ P_{n+2}(v)) ≤ 2 · mod_cut^{s+k+1}(P_{n+k+2}(0) ∖
  P_{n+k+3}(0))`, `v = f^{k+1}(0)`, `s ≥ n + 1`, for every first return, pinched or not. The orbit steps are the ones of
  `pacman_ring_modulus` (`pacman_orbitSteps`).
What this is not: the cut modulus is at least the modulus of the ring (a subfamily of curves has a larger extremal length), so it
does not bound a diameter and gives no shrinking; and it is the modulus in the plane cut along `Γ_s`, with `s` growing by one
per return, not the modulus of the pseudo-Siegel annulus of the survey. A uniform lower bound of `mod_cut` in the relative
period, the content of Problem 4.3, is not proved; for it one would have to compare `mod_cut` with the modulus of the Siegel-type
annulus around the pacman, which needs `q ≥ 2` rays at `α`.

**Problem 4.4, first step (2026-12-12): the first return map and the virtual return.** `Mlc/Foundations/FDynVirtualReturn.lean`.
The register entries R115, R131 and R237 ask for a faithful virtual return; the survey builds it on a quadratic-like map extended
along curves, which Mathlib cannot express. What the puzzle gives is the first return map to a piece, and with it the shape of
the regime:
* `ReturnsAt m x z j` (`j` is the first return time of `z ∈ P_m(x)` to `P_m(x)`); `returnDomain`; for `z` returning at `j` the
  branch `P_{m+j}(z)` lies in `P_m(x)`, `f^j` maps it onto `P_m(x)`, the time is constant on it (`ReturnsAt.const`), two branches are
  equal or disjoint (`returnBranch_eq_or_disjoint`), the domain is open, and the return map `retMap` and the virtual Julia set
  `virtualJulia` (the points that return forever) are defined, the latter forward invariant.
* `firstReturn_univalent_or_pacman`: for the critical piece `P_m(0)`, a branch containing `0` is the pacman (`IsPacman m j`) and
  every other branch is injective: the first return map has at most one critical point, in the central branch.
* `virtual_branches_univalent`: if the critical orbit does not return (`NonReturning m`), every branch is a conformal isomorphism
  onto `P_m(0)`: infinitely many univalent sheets and no critical point, the shape of the near-degenerate regime.
* `critical_return_dichotomy`: for a critical orbit that avoids the rays, `NonReturning m ∨ ∃ k, IsPacman m k`.
This is the singular-value count of R115 in the puzzle model (one critical value, the image of the central branch, and none when
the critical orbit does not return). Not proved: that the virtual Julia set is a Cantor set (the sheets are not shown to shrink
by a uniform contraction), the moduli of the virtual levels, any chain of virtual levels (nested returns) and the dependence on the
parameter; the survey's virtual hull is a different object (a hull in `K_c` of a Cantor small Julia set).

**Problem 4.4, second step (2026-12-12): a chain of nested virtual returns.** `Mlc/Foundations/FDynVirtualChain.lean`.
* `exists_retMap_iterate`, `retMap_eq_iterate`: if `U' = P_{m'}(x') ⊆ U = P_m(x)`, then for `z` returning to `U'` the first return
  map to `U'` is an iterate `R_U^ℓ`, `ℓ > 0`, of the first return map to `U`, and the intermediate points `R_U^i z`, `i < ℓ`, are in the
  domain of `R_U` (strong induction on the return time: the first return to `U` comes no later than the return to `U'`).
* `returnDomain_mono`, `virtualJulia_mono`: the domain of the return and the virtual Julia set of the smaller piece lie in those of
  the larger one.
* `NonReturning.mono`: a non-returning critical orbit at depth `m` is non-returning at every depth `m' ≥ m`, so a virtual return stays
  virtual along the critical nest; `virtual_chain` collects the chain: all levels non-returning, `J_{ℓ(i+1)} ⊆ J_{ℓ i}`, all branches
  conformal isomorphisms onto the level piece.
The relative period of a level over the previous one is the number `ℓ` of iterates of the previous return map; it is the quantity
that Problem 4.4 has to control in the near-degenerate regime, and nothing here bounds it. Not proved either: the moduli of the
annuli `P_{ℓ i}(0) ∖ P_{ℓ(i+1)}(0)` along the chain (they are rings of the puzzle, so `ringMod` and the cut moduli apply, but the
lower bound for the sheets is the open input), the contraction of the sheets (Cantor property), and a parameter-dependent chain.

**Problem 4.4, third step (2026-12-12): the moduli of the rings of the chain.** `Mlc/Foundations/FDynVirtualRing.lean`.
* `ringModAB_chain_sum_le`: for any nest of puzzle pieces with compact nesting of the chosen levels, the moduli of the rings
  `closure P_{ℓ j}(y) ∖ P_{ℓ(j+1)}(y)` add up to at most the modulus of the total ring (the series law of Grötzsch, from
  `extLength_ring_sum_le`). `chain_shrinks_of_divergent`: if the sum of these moduli is `∞`, every connected subset of
  `⋂ P_{ℓ j}(y)` is a point.
* `branch_orbitSteps`, `virtual_sheet_ring_modulus`: for a branch `P_{m+j}(z)` of the first return to `P_m(0)` that does not contain
  `0`, all steps of the orbit `z, …, f^j z` are univalent at every depth `n ≥ m`. With genuine rings of depths `n+j`, `n+j+1`
  around `z` and `f^j z ∈ P_{n+2}(0)`, the sheet ring has `mod(P_{n+1}(0) ∖ P_{n+2}(0)) ≤ mod(P_{n+j+1}(z) ∖ P_{n+j+2}(z))`.
Honest limits: the sum law and the shrinking criterion are the cheap half of Yoccoz's argument and apply to any nest; they do not
produce a lower bound. What the sheet statement gives is a lower bound for the rings of the *sheets*, not for the rings of the chain
itself (the sum along the chain is still open), the rings are assumed genuine, and nothing is uniform in `j`. A uniform lower
bound for the chain moduli in the virtual regime is exactly the open input of Problem 4.4; no improvement on the literature.

**Problem 4.3, fourth step (2026-12-12): the pinch of the pacman over `α`.** `Mlc/Foundations/FDynPinch.lean`.
* `PuzzleBase.pinchSet m k = closure P_{m+k}(0) ∖ P_m(0)`; the return is genuine iff it is empty (`genuine_iff_pinchSet_empty`).
* `pinch_dichotomy`: over a ray datum, a pinch point `w` is either over `α` (`f^m w = α`, `G w = 0`) or outside `K_c` over an open
  ray (`G w > 0`, `f^m w ∈ Γ ∖ {α}`).
* `fc_iterate_fibre_finite`, `pinch_alpha_finite`: the pinch points over `α` are among the at most `2^m` preimages of `α` under `f^m`.
* `pinch_alpha_image`: `f^k` carries a pinch point over `α` to a point of `∂P_m(0)` over `α`, so the pinch over `α` is invariant under the
  first return through a finite set.
Honest limits: this is bookkeeping about where the closures touch, not a modulus estimate. It does not show that a satellite pinch is a
single point, does not count the sectors cut by the `q ≥ 2` rays at `α`, does not use the dynamics at `α` (Leau–Fatou, the snail lemma),
and gives no bound uniform in `q`. It also records why the finite set over `α` cannot simply be deleted from the moduli: where the frontiers
touch, the family of curves joining them has extremal length `0`, which is why the cut moduli of the previous steps cut along the rays.
No improvement on the literature.

**Problem 4.3, fifth step (2026-12-12): the sectors of `q ≥ 2` rays at `α`.** `Mlc/Foundations/FDynPuzzleSectors.lean`.
* `piece_zero_not_mem_of_separated`: if `θ₁ < θ₂ < θ₁ + 1` are angles of `Θ` (up to `1`), a point of the exterior in the sector
  `θ₁ < φ₁ < θ₂` and one in the sector `θ₂ < φ₂ < θ₁ + 1` are not in one piece of depth `0`. Proof: a piece is open and connected, hence
  path connected, and avoids `Γ`; a path inside it would avoid the two rays and their landing point `α`, against `rays_separate`
  (the winding-number separation of `FDynRaySep`).
* `puzzle_depth0_ge_sectors`, `puzzle_depth0_ge_card`: for a cyclic chain of `q` angles of `Θ` (`t 0 < … < t (q-1) < t 0 + 1`), and in
  particular for a datum with `q` angles in `[0, 1)`, there are at least `q` pieces of depth `0`. This is the converse of
  `puzzle_depth0_finite` (finitely many pieces, each meeting a sector): the depth-`0` puzzle has between `q` and (the number of sectors)
  pieces. The sector points are chosen off the countable set `Θ + ℤ`.
Honest limits: the exact count (the upper bound is the number of sectors, equal to `q` only once one shows that a sector is a whole piece
near the exterior, which is true but not proved), the identification of the sector of the critical piece with the rotation number of the
cycle at `α`, the action of `f` on the sectors (doubling on `Θ`), and the pacman living in one sector are not proved. No improvement on
the literature; the lemma of the snail is still what stands between this combinatorics and the dynamics at `α`.

**Problem 4.3, sixth step (2026-12-12): the action of `f` on the sectors.** `Mlc/Foundations/FDynPuzzleSectorMap.lean`.
* `fc_extRay`: `f (ray φ s) = ray (2φ) (2s)`. `piece_zero_eq_of_sector`: all points of one sector (angles in an order-connected set off
  `Θ + ℤ`, potentials in `(0, ρ)`) lie in one piece of depth `0` (a sector is connected and avoids `Γ`).
* `extRay_mem_domain_one`, `sector_action`: if `2φ` is congruent mod `1` to a point of a sector `I'` and `0 < s < ρ/2`, then `ray φ s` is
  in the domain of depth `1` and `f` maps `P_1(ray φ s)` onto the depth-`0` piece of the sector `I'`: the sector over `φ` goes onto the
  sector over `2φ`. `sector_piece_surjective`: every depth-`0` piece through a sector has the two preimage sectors `φ'/2`, `φ'/2 + 1/2`
  (distinct points, both in the domain of depth `1`, both mapped onto it).
Honest limits: this is the map induced by angle doubling on the gaps of `Θ`, point by point. It does not say that the doubled gap is a
single gap (it is not for the critical one: the image arc is longer than a gap), does not define the cycle of sectors and its rotation
number, does not locate the critical piece among the sectors, and does not use the dynamics at `α`. No improvement on the literature.

**Problem 4.3, seventh step (2026-12-12): the critical sector contains a half circle.** `Mlc/Foundations/FDynCriticalSector.lean`.
* `critical_piece_both_sheets`: if `0` is in the domain of depth `1`, then `P_1(0) = f⁻¹(P_0(c))` contains both preimages
  `ray φ s`, `ray (φ + 1/2) s` of an exterior point of `P_0(c)`: the critical piece covers both sheets over the sector of the
  critical value.
* `critical_sector_half_circle`: the angles `θ + n` (`θ ∈ Θ`, `n ∈ ℤ`) miss an open half circle `(a, a + 1/2)`. If both open half circles
  between `φ` and `φ + 1/2` held a ray of `Θ`, those two rays would separate `ray φ s` from `ray (φ + 1/2) s`
  (`piece_zero_not_mem_of_separated`), which lie in the same piece of depth `0`.
(`OnΘ` now allows any integer shift; `extRay_add_int`.)
Honest limits: this says the critical sector is at least half a circle wide, as in the classical picture of the rays at `α` for a limb,
but does not say which gap it is, that it is unique, or that the other gaps map onto gaps (the rotation number of the cycle of sectors
is still not defined). No improvement on the literature.

**Problem 4.3, eighth step (2026-12-12): the action of `f` on a gap.** `Mlc/Foundations/FDynGapAction.lean`.
* `gap_maps_to_piece`: for a gap `I = (a, b)` (off `Θ + ℤ`) whose double `J = (2a, 2b)` is also off `Θ + ℤ`, the depth-`1` pieces over all
  points of the sector over `I` (potential `< ρ/2`) have one and the same image, a single piece `V` of depth `0`.
* `ray_not_mem_domain_one`, `gap_cut_of_critical`: if `2φ₀ = θ + n` with `θ ∈ Θ`, the ray of angle `φ₀` is not in the domain of depth `1`
  (`f` maps it into `Γ`); so if `J` contains a point of `Θ + ℤ`, the gap `I` contains such a preimage ray, which cuts it.
Honest limits: this is the dichotomy "the gap goes onto a piece, or a preimage ray cuts it". It does not say that exactly one gap (the
critical one) is of the second kind; that is the cyclic-order property of the cycle of rays, not proved. No improvement on the literature.

**Problem 4.3, ninth step (2026-12-12): doubling preserves the cyclic order of the rays.** `Mlc/Foundations/FDynHalfCircle.lean`.
* `Θ_in_closed_half_circle`: since the angles of `Θ` miss an open half circle, every angle has a lift in a closed half circle `[b, b + 1/2]`.
* `doubling_on_half_circle`: for lifts `r < r'` of angles of `Θ` in the window, `2r < 2r' ≤ 2r + 1` and `2r`, `2r'` are again lifts of angles
  of `Θ`; `doubling_injective_on_half_circle`: `2r' ≡ 2r (mod 1)` forces `r = b`, `r' = b + 1/2`. So, modulo `1`, doubling preserves the
  cyclic order of the rays and is injective except at the two endpoints of the window.
Honest limits: the cyclic-order property is obtained from the half circle that the critical piece forces (it is Goldberg's lemma in this
setting), but it is not yet turned into the rotation number, nor into the statement that exactly one gap (the critical one) is not mapped
onto a gap. No improvement on the literature.

**Problem 4.3, tenth step (2026-12-12): the antipodes cut the critical gap.** `Mlc/Foundations/FDynAntipode.lean`.
* `antipode_not_mem_domain_one`: `f` identifies `φ` and `φ + 1/2`, so for `r ∈ Θ + ℤ` the ray of angle `r + 1/2` is mapped into `Γ` and is not
  in the domain of depth `1`. `long_gap_cut`: a gap `(r, b)` longer than `1/2` contains the antipode of its left endpoint, so it is cut.
* `free_arc_gap_cut`: an open half circle `(a, a + 1/2)` free of `Θ + ℤ` (it exists by the previous step) lies in the gap to the right of some
  `r ∈ Θ + ℤ`, `r ≤ a`, and the antipode ray of `r` is outside the domain of depth `1`: the critical gap is cut by a preimage ray.
Honest limits: this identifies the gap that doubling does not send onto a gap, but not that it is the only one (that needs surjectivity of
doubling on the cycle, which is not part of the datum) and not the rotation number. No improvement on the literature.

**Problem 4.3, eleventh step (2026-12-12): the sheets are glued exactly over the critical value.** `Mlc/Foundations/FDynSheets.lean`.
* `fc_extRay_antipode`: `f (ray (φ + 1/2) s) = f (ray φ s)`, and the two sheets are different points.
* `sheets_same_piece_of_critical`: if `c ∈ P_0(f x₀)` for `x₀ = ray φ s` in the domain of depth `1`, then `ray (φ + 1/2) s ∈ P_1(x₀)` (the critical
  piece is the whole preimage). `critical_of_sheets_same_piece`: conversely, if the two sheets lie in one piece of depth `1`, then
  `c ∈ P_0(f x₀)` (off the critical value `f` is injective on `P_1(x₀)`, and the two sheets have the same image).
So the critical sector is the only one whose two preimage sectors are glued; it is the sector-level meaning of the double cover `P_1(0) → P_0(c)`.
Honest limits: it does not locate that sector among the gaps of `Θ`, and the rotation number is still not defined. No improvement on the literature.

**Problem 4.3, twelfth step (2026-12-12): at most one antipodal pair.** `Mlc/Foundations/FDynHalfCircle.lean`.
* `antipodal_pair_unique`: with `0` in the domain of depth `1`, all the angles of `Θ` have lifts in a closed half circle `[b, b + 1/2]`, and the only
  antipodal pair of lifts in it is `{b, b + 1/2}`: the rays at `α` contain at most one antipodal pair (from `doubling_injective_on_half_circle`).
Honest limits: a small corollary of the half circle; the rotation number and the unicity of the critical gap remain open. No improvement on the literature.

**Problem 4.3, thirteenth step (2026-12-12): the critical gap is the only one that can be cut.** `Mlc/Foundations/FDynGapWindow.lean`.
* `exists_doubling_preimage`: with no antipodal pair among the angles, doubling modulo `1` is an injective self-map of the finite set `Θ mod 1`,
  hence onto: every angle of `Θ` is the double of an angle of `Θ`.
* `gap_double_off_Θ`: if `a < b` lie in the half-circle window `[w, w + 1/2]` and `(a, b)` has no point of `Θ + ℤ`, then `(2a, 2b)` has none:
  such a point would be the double of a lift in the window, and both lie in `[2w, 2w + 1]`. `window_gap_maps_to_piece`: every gap inside the window
  goes onto one piece of depth `0`; only the gap containing the free half circle can be cut by a preimage ray (`free_arc_gap_cut`).
Honest limits: the assumption "no antipodal pair" excludes the degenerate cycles but is not derived; the rotation number and the identification of the
sector of `c` with the image of the critical gap are not proved. No improvement on the literature.

**Problem 4.3, fourteenth step (2026-12-12): the itinerary of a sector.** `Mlc/Foundations/FDynSectorIter.lean`.
* `iterate_extRay_double`: `f^n (ray φ s) = ray (2^n φ) (2^n s)`. `extRay_mem_domain_iter`: if `2^n φ ∉ Θ + ℤ` and `2^n s < ρ`, `ray φ s` is in the
  domain of depth `n`.
* `sector_action_iter`: `f^n` maps the piece of depth `n` through `ray φ s` onto the depth-`0` piece over the gap containing `2^n φ` (mod `1`).
* `piece_eq_of_sector_iter`: if `2^n φ ∉ Θ + ℤ` for all `φ` in an order-connected `I`, all exterior points over `I` with `0 < s < ρ/2^n` lie in one piece of
  depth `n`: a piece of depth `n` contains a whole angular cell, of length the gap over `2^n`.
Honest limits: this is the exterior picture only; it does not say that a piece consists of nothing but such cells, nor count the pieces of depth `n`.
No improvement on the literature.

**Problem 4.3, fifteenth step (2026-12-12): pieces of every depth.** `Mlc/Foundations/FDynPieceCount.lean` (and a refactor of `FDynPuzzleSectors.lean`).
* `exists_sector_points`: the `q` sector points of a cyclic chain of rays (factored out of `puzzle_depth0_ge_sectors`).
* `PuzzleBase.piece_ne_of_image_ne`: points of the domain of depth `n` whose `f^n`-images lie in different depth-`0` pieces lie in different pieces of
  depth `n`. `puzzle_depth_ge_sectors`: at every depth `n` there are `q` points of the domain in pairwise different pieces of depth `n`
  (pull-backs `ray (φ_i/2^n) (s/2^n)` of the sector points).
* `sheets_distinct_of_noncritical`: over a depth-`0` piece that does not contain the critical value, the two preimage sheets are in different pieces of
  depth `1`.
Honest limits: the count `q` does not grow with the depth; the growth (`2^n` sheets) needs the separation of the pull-back rays, which land at preimages of
`α`, not at `α`. No improvement on the literature.

**Problem 4.3, sixteenth step (2026-12-13): doubling rotates the rays at α.** `Mlc/Foundations/FDynCyclicRank.lean`, `Mlc/Foundations/FDynRotation.lean`.
* `rank_rotation` (pure combinatorics): a self-map of a finite set `L ⊂ ℝ` that is increasing on `u ≤ cut`, increasing on `cut < u`, and sends the upper part
  below the lower part is injective, and acts on ranks `#{s ∈ L | s < t}` by `r ↦ r + p (mod #L)`, `p = #{u ∈ L | cut < u}`.
* `doubling_rotates_ranks`: with the critical piece cut and no antipodal pair, doubling on the lifts of `Θ` in the half circle window `[b, b+1/2]`
  satisfies the hypotheses, so it rotates the ranks of the angles by `p` (mod `#L`): the rotation of the cycle of rays at `α`. It is not shown that `p/#L`
  is the rotation number of `α`, nor that `Θ` is one cycle. No improvement on the literature.

**Problem 4.3, seventeenth step (2026-12-13): iterates of the rotation and periods.** `Mlc/Foundations/FDynRotationIter.lean` (and a closure clause added to `doubling_rotates_ranks`).
* `doubling_rotates_ranks_iter`: if `t, t' ∈ L` and `t' ≡ 2^n t (mod 1)`, then `rank t' ≡ rank t + n p (mod #L)`.
* `periodic_card_dvd`: if `2^n t ≡ t (mod 1)` for `t ∈ L`, then `#L ∣ n p`: all doubling periods of angles of `Θ` are multiples of `#L/gcd(#L,p)`, i.e. the
  rays at `α` form `gcd(#L,p)` cycles of the same length. Not shown: `gcd = 1`. No improvement on the literature.

**Problem 4.3, eighteenth step (2026-12-13): the return budget of a chain.** `Mlc/Foundations/FDynRingBudget.lean`. The first object that attaches the dynamical-plane puzzle to the interface of the parameter-side programme (`MLC.Research.ReturnBudget`, `CandidateSystem.Realization`).
* `RingBudgetData B ℓ`: `degree, distortion, collar, attenuation` with the budget inequality for the moduli of the rings `closure P_{ℓ n}(0) ∖ P_{ℓ(n+1)}(0)` (finite); `toBudget` is the `ReturnBudget` with `modulus n` this ring modulus. The inequality is a field (the covering/Koebe input of a return), not proved.
* `chain_shrinks_of_linearLoss`: linear loss control of the budget plus compact nesting gives that every connected subset of `⋂ P_{ℓ n}(0)` is a point (costs `≤` moduli, so the moduli diverge; `chain_shrinks_of_divergent`).
* `RingBudgetData.univalent` (degree 1, distortion 1, attenuation 0, collar = next modulus) and `apriori_iff_linearLoss`: for univalent returns, linear loss control is exactly a uniform lower bound on the ring moduli; `chain_shrinks_of_apriori`.
* Not done: a chain of returns of degree 2 (the pacman levels) needs the covering lemma for the budget inequality; the parameter-side `ConnectedNest` (parapuzzle and the transfer) is the next definition. No improvement on the literature.

**Problem 4.3, nineteenth step (2026-12-13): the parameter transfer.** `Mlc/Foundations/FDynParaTransfer.lean` (and `tsum_ringModAB_eq_top` split out of `FDynRingBudget.lean`). It links the dynamical chain to the parameter-side machinery that already existed in `Mlc/Research/NestModulus.lean` (`ConnectedNest.DivergentModuli` implies every budget is realized).
* `ParaTransfer B ℓ D`: the one hypothesis on the parameter side. `D` is a `ConnectedNest` of the Mandelbrot set around `c`, and the modulus of its `j`-th annulus is at least `1/K` of the modulus of the `j`-th ring `P_{ℓ j}(0) ∖ P_{ℓ(j+1)}(0)` of the dynamical chain. This is the transfer of Yoccoz and Lyubich, i.e. the content of the parapuzzle; it is not constructed.
* `tsum_ringModAB_eq_top`: linear loss control of the chain budget makes the ring moduli add up to `∞`. `divergentModuli_of_transfer`: then so do the parameter annuli. `parameterRealization_of_transfer`: `c` has a `ParameterRealization` for every return budget.
* `chainSystem`, `chainSystem_realization`: the candidate system of chains with a transfer satisfies the realization half of 4.3 (`CandidateSystem.Realization`) by a proof. What remains open is the coverage (every boundary parameter admissible with linear loss control), and inside it the two inputs above: the a priori bounds and the construction of the transfer (parapuzzle). A parapuzzle needs the Douady-Hubbard parametrization of the exterior of `M` with analytic dependence of the Boettcher map on the parameter, which the repository does not have. No improvement on the literature.

**Problem 4.3, twentieth step (2026-12-13): finite positive rings.** `Mlc/Foundations/FDynChainFinite.lean`.
* `PuzzleBase.ringModAB_pos`: a ring `closure P_a(y) ∖ P_b(y)` with `closure P_b(y) ⊆ P_a(y)` has a positive modulus (`extLength_join_pos`). `PuzzleBase.ringModAB_ne_top`: if moreover `y ∈ P_b(y)`, the modulus is finite (a small closed disc around `y` lies in the open inner piece; `extLength_join_le_of_continuum`).
* `RingBudgetData.univalentOfNested`: the univalent budget of a compactly nested chain through the critical point, with `0` in every domain. The finiteness and positivity fields are proved. `univalentOfNested_linearLoss_iff`: linear loss control is then exactly `∃ η > 0, ∀ n, η ≤ mod (n+1)`.
* `parameterRealization_of_eta`: with that nested chain, the uniform bound `η` and the transfer `ParaTransfer` give a `ParameterRealization` for every budget. So the open inputs of 4.3 on this route are exactly three: (1) the uniform lower bound `η` (a priori bounds), (2) the transfer (parapuzzle), (3) the coverage of the boundary. The parapuzzle needs, in order, the joint holomorphy of the Boettcher coordinate in `(c, z)`, `Φ_M(c) = φ_c(c)` on the exterior of `M`, the connectedness of `M` and the conformality of `Φ_M`, the landing of parameter rays, and the transfer itself; none of this is in the repository. No improvement on the literature.

**Parameter plane, first step (2026-12-13): the Douady-Hubbard coordinate near infinity.** `Mlc/Foundations/FDynPhiM.lean`. Stage 2 of the parapuzzle plan (the joint holomorphy of `φ_c(z)` in `(c, z)` turned out not to be needed here: on the diagonal everything is a function of the single variable `c`).
* `PhiM c := bottcher c c`, the Böttcher series at the critical value. For `‖c‖ > 4` the orbit of `c` satisfies `‖z_j‖ ≥ ‖c‖`, the terms are bounded by `(1/2)^{j+1} · 3/8`, and `phiM_differentiableOn` shows `Φ_M` holomorphic on `{4 < ‖c‖}`; `norm_phiM_sub_le`: `‖Φ_M(c) − c‖ ≤ 3`.
* `phiM_injOn`: injective on `{24 < ‖c‖}` (Cauchy estimate for `Φ_M − id`, as for `bottcher_injOn`).
* `phiM_sq`: `φ_c(f_c(c)) = Φ_M(c)²`, with `f_c(c)` in the domain of `φ_c`; `log_norm_phiM`: `log ‖Φ_M(c)‖ = G_c(c)`.
* Next in the parapuzzle plan: extension of `Φ_M` to `ℂ ∖ M` (stage 3), then connectedness of `M` and conformality of `Φ_M` (stage 4), parameter rays and their landing (stage 5), the transfer `ParaTransfer` (stage 6). No improvement on the literature.

**Parameter plane, second step (2026-12-13): the Böttcher coordinate on `{G_c > G_c(0)}` for `c ∉ M`.** `Mlc/Foundations/FDynPullbackConnected.lean`, `FDynGreenLevel.lean`, `FDynLogLiftOutside.lean`, `FDynBottcherOutside.lean`. Stage 3 of the parapuzzle plan, the dynamical-plane half (the dependence on `c` is the next step). For `c ∈ M` the filled Julia set is connected and `FDynBottcherGlobal` continues `φ_c` to its whole complement; for `c ∉ M` the largest region of continuation is `U_c = {G_c > G_c(0)}`, bounded by the figure eight through the critical point. This is exactly where the critical value `c` lives (`G_c(c) = 2 G_c(0)`), so it is the region needed for `Φ_M(c) = φ_c(c)`.
* `isPreconnected_orbit_preimage`: iterating the double-cover lemma of `FilledJuliaConnected`, `{z | f_cⁿ z ∈ C}` is connected for a closed connected `C` whenever `f_c^j(c) ∈ C` for `j < n`.
* `green_le_of_frontier` and `isConnected_green_gt`: maximum principle for `G_c` at a positive level (a bounded component of `{G_c > t}` would force `‖f_cⁿ‖ ≤ exp (2ⁿ t + M)` on it by the maximum modulus principle for the polynomials `f_cⁿ`, hence `G_c ≤ t`), so `{G_c > t}` is connected for `t > 0`.
* `windingNumber_one_add_div_sq_outside`: for a loop `κ ⊂ U_c` the sets `{z | ‖f_cᴺ z‖ ≤ r}` (`r = max (48 (1+‖c‖)) (exp (2ᴺ G_c(0)) + 1)`, `N` large) are connected, contain `0` and `±√-c`, and miss `κ`, because `G_c ≥ t' > G_c(0)` on the compact `κ`; so `κ` winds equally around the zero and the poles of `(z²+c)/z²`, and `(z²+c)/z²` has winding number `0`. `exists_log_one_add_div_sq_outside` then gives a holomorphic logarithm, principal beyond `farRadius c`.
* `bottcherU`: `Φ_c(z) = z · exp Λ(z)` with `Λ = ∑ 2^{-(j+1)} ℓ(f^j z)`; `bottcherU_differentiableOn`, `bottcherU_fc` (`Φ_c(f_c z) = Φ_c(z)²`), `log_norm_bottcherU` (`log |Φ_c| = G_c`).
* Next: continuity (hence holomorphy) of `c ↦ Φ_c(c)` on `ℂ ∖ M` (joint continuity of `G`, uniqueness of `ℓ`, continuity of `c ↦ ℓ_c(z)` by an open-closed argument along `U_c`), then connectedness of `M` and conformality of `Φ_M`. No improvement on the literature.

**Parameter plane, third step (2026-12-13): `Φ_M` is holomorphic on `ℂ ∖ M`.** `Mlc/Foundations/FDynGreenJoint.lean`, `FDynLogParam.lean`, `FDynPhiMOutside.lean`. This closes stage 3 of the parapuzzle plan. `PhiMExt c := Φ_c(c)` is defined on `ℂ ∖ M` from the coordinate on `{G_c > G_c(0)}` of the previous step.
* `continuousAt_green_of_not_mem_K`: `(c, z) ↦ G_c(z)` is jointly continuous at escaping points (uniform convergence of the potentials once the orbit is beyond the escape radius); `eventually_mem_Uc`: `U_c` is stable under small changes of `c ∉ M`.
* `continuousAt_ellOut`: the logarithm `ℓ_c(z)` of `1 + c/z²` on `U_c` is jointly continuous. The set of `z ∈ U_{c₀}` at which `c ↦ ℓ_c(z)` is continuous at `c₀` is open and closed in the connected set `U_{c₀}` (on a small disc `D ⊂ U_c`, `ℓ_c(z) − Log((1+c/z²)/g₀)` is constant, so differences `ℓ_c(z) − ℓ_c(z')` are differences of principal logarithms) and contains the points beyond `farRadius c₀`, where `ℓ_c` is the principal logarithm.
* `continuousAt_phiMExt`: for `n` large `Φ_M(c) = c · exp (Epart c ℓ_c c n)`, a finite sum of continuous terms plus a tail that is jointly continuous (uniform summable bound `(1/2)^{j+1} · 3/8`).
* `phiMExt_differentiableOn`: `Φ_M(c)^{2ⁿ} = φ_c(f_cⁿ c)`, and `c ↦ φ_c(f_cⁿ c)` is a series of holomorphic functions of the single variable `c`; a continuous `m`-th root of a nonvanishing holomorphic function is holomorphic (`differentiableAt_of_pow_eq`: the ratio to a holomorphic root lies in the finite set of roots of unity). `log_norm_phiMExt`: `log |Φ_M(c)| = G_c(c)`.
* `phiMExt_eq_sign_phiM`: for `‖c‖ > 50`, `Φ_M = ε · PhiM` with a constant `ε² = 1` (the squares agree, the sign is constant on the connected set `{‖c‖ > 50}`).
* Next (stage 4): `G_c(c) → 0` as `c → M` (a uniform bound `|2⁻ⁿ log max(1, ‖f_cⁿ z‖) − G_c(z)| ≤ C(c)/2ⁿ` for all `z`, giving joint continuity of `G` also on the filled Julia set), properness and degree one of `Φ_M : ℂ ∖ M → {|w| > 1}`, hence connectedness of `M` and conformality of `Φ_M`. No improvement on the literature.

**Parameter plane, fourth step (2026-12-13): `Φ_M : ℂ ∖ M → {|w| > 1}` is proper and onto, and `ℂ ∖ M` is connected.** `Mlc/Foundations/FDynGreenUniform.lean`, `FDynPhiMProper.lean`. First half of stage 4.
* `dist_potential_seq_green_le`: `|2⁻ⁿ log max 1 ‖f_cⁿ z‖ − G_c(z)| ≤ potC(c) / 2ⁿ` for **all** `z` (one step changes the potential by at most `potC(c)/2^{k+1}`: for `‖w‖ ≤ R` both logarithms are bounded by `log (R² + ‖c‖)`; for `‖w‖ > R`, `‖f w‖/‖w‖²` lies in `[1/2, 2]`), with `potC` increasing in `‖c‖`. Hence `continuous_green_joint`: `(c, z) ↦ G_c(z)` is jointly continuous on all of `ℂ × ℂ`, in particular at points of the filled Julia set; `greenM c = G_c(c)` is continuous, zero exactly on `M`.
* `isCompact_greenM_band`: `{a ≤ G_c(c) ≤ b}` is compact (`G_c(c) ≥ log ‖c‖ − ½ log 2` for `‖c‖ > 50`, from the lower bound `G_c(w) ≥ log (‖w‖ − 3‖c‖/‖w‖)` at `w = f_c(c)`).
* `isConnected_compl_mandelbrot`: a bounded component `U` of `ℂ ∖ M` has its frontier in `M`, where `‖f_cⁿ(c)‖ ≤ R(c) ≤ 3`; the maximum modulus principle for the polynomial `c ↦ f_cⁿ(c)` gives `‖f_cⁿ(c)‖ ≤ 3` on `U` for all `n`, so `U ⊂ M`.
* `isCompact_phiMExt_preimage` (properness) and `phiMExt_surjective`: `|Φ_M(c)| = exp (G_c(c))`; the image of `ℂ ∖ M` is open (open mapping theorem; `Φ_M` is unbounded, hence not constant) and closed in `{|w| > 1}` (properness), hence everything.
* Next: injectivity and `Φ_M' ≠ 0` (a degree argument for the proper holomorphic map: the number of preimages is locally constant off the critical values, and equals `1` near `∞`), then connectedness of `M`. No improvement on the literature.

**Parameter plane, fifth step (2026-12-13): `Φ_M : ℂ ∖ M → {|w| > 1}` is a conformal isomorphism.** `Mlc/Foundations/FDynPhiMInjective.lean`. The degree argument is not redone: `Mlc/Foundations/FFormProperDegree.lean` (Rouché on discs, `ProperHolomorphic`, `fibre_bound_of_regular_value`) already provides it; its hypothesis "bounded domain" was weakened to "`f` is locally non-constant at every point of the domain" (the only use of boundedness), with `nonconst_of_bounded` recovering the old statements.
* `properHolomorphic_phiMExt`: properness is `isCompact_phiMExt_preimage`, and non-constancy comes from the identity theorem on the connected set `ℂ ∖ M` (and `|Φ_M(c)| = exp G_c(c) → ∞`).
* `exists_regular_single_fibre`: for `c₀ = t > 2 exp B + 51`, where `B` bounds `G_c(c)` on `|c| ≤ 50`, the fibre of `Φ_M(c₀)` is `{c₀}` (every preimage has `G_c(c) > B`, so `|c| > 50`, where `Φ_M = ε·PhiM` and `PhiM` is injective for `|c| > 24`) and `Φ_M'(c₀) ≠ 0` (`‖deriv (PhiM − id)‖ ≤ ½`).
* `phiMExt_injOn`: every fibre has at most as many points as the regular fibre, i.e. at most one. `deriv_phiMExt_ne_zero`: the total zero count of `Φ_M − w` is `1` for all `w`, so no zero has order `≥ 2`.
* Next: connectedness of `M` as `⋂_{r ↓ 1} K_r` with `K_r = ℂ ∖ Φ_M⁻¹({|w| > r})` compact and connected (it is `{G_c(c) = log r}`, the homeomorphic image of a circle, together with the closures of the components of `{G_c(c) < log r}`); then parameter rays. No improvement on the literature.

**Parameter plane, sixth step (2026-12-13): the Mandelbrot set is connected (Douady–Hubbard).** `Mlc/Foundations/FDynMandelbrotConnected.lean`.
* `isOpenMap_phiMExt` (open mapping theorem on the connected set `ℂ ∖ M`), hence the inverse `psiM` of `Φ_M` is continuous on `{|w| > 1}`.
* `isConnected_equipotential`: `{G_c(c) = t}` is `psiM` of the circle of radius `eᵗ`, hence connected for `t > 0`.
* `isPreconnected_sublevel_greenM`: `K_t = {G_c(c) ≤ t}` is the union of the equipotential with the closures of the components of `{G_c(c) < t}`; each such component is bounded, hence has a boundary point, which lies on the equipotential (a point of `K_t` outside the open set `{G_c(c) < t}` has `G_c(c) = t`).
* `isConnected_mandelbrot_set`: `M = ⋂ₙ K_{1/(n+1)}`; if `M = A ⊔ B` with `A`, `B` compact, disjoint open neighbourhoods `P ⊇ A`, `Q ⊇ B` eventually contain the compact connected `K_{1/(n+1)}` (a decreasing family of compact sets with empty intersection outside `P ∪ Q`), contradicting connectedness.
* This is the classical theorem, not new; it closes stage 4 of the parapuzzle plan. Next: parameter rays (stage 5) and their landing, then the transfer `ParaTransfer`. No improvement on the literature.

**Parameter plane, seventh step (2026-12-13): parameter rays and their accumulation sets.** `Mlc/Foundations/FDynParaRay.lean`. Stage 5 begins.
* `paraRay θ r = Φ_M⁻¹(r e^{2πiθ})` for `r > 1`: `G_c(c) = log r` along it (`greenM_paraRay`), it is continuous (`continuousOn_paraRay`), and `R_θ(r) = R_θ'(r')` iff `r e^{2πiθ} = r' e^{2πiθ'}` (`paraRay_eq_iff`), so rays of different angles are disjoint.
* `isPreconnected_iInter_antitone`: a nested sequence of compact connected planar sets has connected intersection (the argument used for `M` itself, now general).
* `rayAccum θ = ⋂ₙ closure R_θ((1, 1 + 1/(n+1)))` is a non-empty compact connected subset of `M` (`rayAccum_subset_mandelbrot`, `isCompact_rayAccum`, `isConnected_rayAccum`).
* Next: landing. For a rational angle the accumulation set is one point (a parabolic or Misiurewicz parameter); this needs the dynamical rays and the Yoccoz-type argument, and is where the parapuzzle transfer `ParaTransfer` will start to be usable. No improvement on the literature.

**Parameter plane, eighth step (2026-12-13): dynamical rays outside `M` and the parameter–dynamical dictionary.** `Mlc/Foundations/FDynBottcherUc.lean`. First step of the landing of parameter rays.
* For `c ∉ M` the Böttcher coordinate `Φ_c` on `U_c = {G_c > G_c(0)}` is odd (identity theorem on the connected set `U_c`), injective (`f^N z = f^N z'` for large `N` since `Φ_c` is injective far out; the functional equation pulls this back, and the sign `z = -z'` is excluded by oddness and `Φ_c ≠ 0`), and maps onto `{|w| > exp G_c(0)}` (open mapping, compact bands `{a ≤ G_c ≤ b}`).
* `continuousOn_psiC`: the inverse is continuous; so `dynRayOut c ℓ ξ s = Φ_c⁻¹(s e^{2πiξ})` is a dynamical ray of `f_c` down to the critical level, with no `K_c` connected hypothesis.
* `dynRayOut_paraRay`: on the parameter ray `R_θ(r)` the critical value `c` is the point of the dynamical ray of angle `θ` of `f_c` at the level `r`. This is the dictionary that turns the landing of parameter rays into a statement about dynamical rays.
* Next: for preperiodic `θ`, show that the accumulation set of `R_θ` lies in the finite set `{c : f_c^{k+p}(c) = f_c^k(c)}` (Misiurewicz parameters); for periodic `θ`, in the finite set of parabolic roots. No improvement on the literature.

**Parameter plane, ninth step (2026-12-13): dynamical rays depend continuously on the parameter, across the boundary of `M`.** `Mlc/Foundations/FDynRayContinuity.lean`. The first analytic ingredient of the stability of landing.
* For every `c` (inside or outside `M`) the Böttcher coordinate `Φ_c : U_c → {|w| > exp G_c(0)}`, `U_c = {G_c > G_c(0)}`, is a bijection (`GoodLog`, `exists_goodLog`: `FDynBottcherUc` for `c ∉ M`, `FDynBottcherGlobal` for `c ∈ M`; for `c ∈ M` the two coordinates coincide on `ℂ ∖ K_c`). The logarithm of `1 + c/z²` that is principal near `∞` is unique (`IsBottcherLogU.eqOn`), so `ψ_c = Φ_c⁻¹` is canonical (`psiU`).
* `continuousOn_ellJoint`: the logarithm `ℓ_c(z)` is jointly continuous on `{z ∈ U_c}`. Locally `ℓ_c(z) = ℓ_c(z₀) + Log(g(c,z)/g(c,z₀))` (`local_log`); the set of `z ∈ U_{c₀}` where `c ↦ ℓ_c(z)` is continuous at `c₀` is open, closed in the connected `U_{c₀}`, and contains the far points.
* `continuousOn_phiJoint`: `Φ_c(z)` is jointly continuous (`z · exp(Epart c ℓ_c z n)` for any `n` with `f_cⁿ z` far); `continuousOn_psiJoint`: `ψ_c(w)` is jointly continuous on `{|w| > exp G_c(0)}` by a closed-graph argument (local boundedness from `G_c(ψ_c(w)) = log |w|`, cluster values satisfy `Φ_{c₀}(z) = w₀`, injectivity).
* `continuousOn_dynRay`: `(c, ξ, s) ↦ γ_c(ξ, s) = ψ_c(s e^{2πiξ})` is continuous on `{s > exp G_c(0)}`; also `green_dynRay` (`G_c(γ_c(ξ,s)) = log s`), `fc_dynRay` (`f_c(γ_c(ξ,s)) = γ_c(2ξ, s²)`), `dynRay_paraRay` (the dictionary for the unified ray).
* Next (the plan for the landing of preperiodic parameter rays, `2^kθ` of period `p`): (i) at `c₀ ∈ M` the ray `ϑ = 2^kθ` of `f_{c₀}` lands at a repelling point `z₀` of `F = f^p` (`rational_rays_land`; the parabolic case needs separate treatment); (ii) `|F_c(x) − F_c(y)| ≥ μ|x − y|` on `B(z₀, ρ)` for `c` near `c₀`, and the pull-back of the ray arc by `F` contracts its diameter by `μ` (an exit argument on the connected arc), uniformly in `c` by `continuousOn_dynRay` on a compact base arc; (iii) with `c_n = R_θ(r_n) → c₀` and `f^k(c_n) = γ_{c_n}(ϑ, r_n^{2^k})` this gives `f_{c₀}^{k+p}(c₀) = f_{c₀}^k(c₀)`; (iv) the Misiurewicz set is finite, so the connected `rayAccum θ` is a point. No improvement on the literature.

**Parameter plane, tenth step (2026-12-13): stability of landing at a repelling point; preperiodic parameter rays accumulate at Misiurewicz parameters.** `Mlc/Foundations/FDynLandingStable.lean`.
* `iterate_expansion`: if `|(f_{c₀}^p)'(z₀)| > 1`, then `μ|x − y| ≤ |f_c^p x − f_c^p y|` on `B̄(z₀, ρ)`, uniformly for `c` near `c₀` (mean value inequality; `(f^p)'(w) = ∏ 2 f^j(w)` is continuous in `(c, w)`).
* `arc_contract`/`arc_induction`: the pull-backs by `f_c^p` of a ray arc `γ([t_{i+1}, t_i])` (`t_{i+1}^{2^p} = t_i`) have diameters `≤ 2σ μ^{-i}`. No inverse branch or fixed point is used: a connected arc that meets the ball in one point stays in it, because the expansion bounds the distance to that point (an open–closed argument).
* `landing_stable`: `|γ_c(ϑ, s^{2^p}) − γ_c(ϑ, s)| < ε` uniformly for `c` near `c₀` and `s` near `1`; the base arc is controlled uniformly in `c` by `continuousOn_dynRay` on a compact arc. This holds also for `c ∉ M`, where the ray exists only above `exp G_c(0)`.
* `iterate_eq_of_accum`: if `c₀ ∈ rayAccum θ`, `2^{k+p}θ ≡ 2^kθ`, and the ray of angle `2^kθ` of `f_{c₀}` lands at `z₀` with `|(f_{c₀}^p)'(z₀)| > 1`, then `f_{c₀}^{k+p}(c₀) = f_{c₀}^k(c₀)`: along `c_n = R_θ(r_n)` the points `f^k(c_n)`, `f^{k+p}(c_n)` lie on the ray `γ_{c_n}(2^kθ)` at the radii `r_n^{2^k}`, `r_n^{2^{k+p}}` (`dynRay_paraRay`, `iterate_dynRay`).
* Remaining for the landing of preperiodic parameter rays: (i) the hypotheses on `c₀` (landing, and `|F'| > 1`) are not yet derived: the landing of the dynamical ray is `rational_rays_land`, to be transferred to `dynRay`; the repo has only `|F'| ≥ 1` (`landing_not_attracting`); the parabolic case `|F'| = 1` needs the Leau–Fatou theory; (ii) finiteness of `{c : f_c^{k+p}(c) = f_c^k(c)}`; (iii) a finite connected set is a point. For periodic `θ` the same parabolic theory is needed. No improvement on the literature.

**Parameter plane, eleventh step (2026-12-13): the dichotomy for preperiodic parameter rays.** `Mlc/Foundations/FDynRayLanding.lean`.
* `isInvBottcher_psiU`: for `c ∈ M` the canonical inverse Böttcher coordinate `ψ_c = psiU c` of `FDynRayContinuity` is an inverse Böttcher coordinate in the sense of `FDynRays` (including `ψ_c(w)/w → 1` and surjectivity onto `ℂ ∖ K_c`); `psiU_sq`: `ψ_c(w²) = f_c(ψ_c(w))` for every `c`.
* `dynRay_lands_periodic`: a periodic ray of `f_c`, `c ∈ M`, lands at a fixed point `z` of `f_c^p` with `|(f_c^p)'(z)| ≥ 1` (the landing theorem of `FDynRays` transferred to `dynRay`).
* `iterate_eq_or_indifferent`: if `c₀ ∈ rayAccum θ` and `2^{k+p}θ ≡ 2^kθ`, then either `f_{c₀}^{k+p}(c₀) = f_{c₀}^k(c₀)` or the ray of angle `2^kθ` of `f_{c₀}` lands at a fixed point of `f_{c₀}^p` with multiplier of modulus exactly `1`.
* What is missing for the landing of preperiodic parameter rays is therefore only the exclusion of the second alternative (Fatou: an indifferent landing point of a periodic ray is parabolic with multiplier `1`; then the critical orbit is attracted, and the parameter lies in the finite set of parabolic roots of period dividing `p` which cannot carry a preperiodic ray), plus the finiteness of the Misiurewicz set and the fact that a finite connected set is a point. No improvement on the literature.

**Parameter plane, twelfth step (2026-12-13): a preperiodic parameter ray accumulates at one point, modulo the indifferent case.** `Mlc/Foundations/FDynMisiurewicz.lean`.
* `critPoly n`: the polynomial in `c` with `critPoly n (c) = f_c^n(c)`; it is monic of degree `2^n` (`critPoly_monic`), so `f^{k+p}(c) − f^k(c)` is a non-zero polynomial and the Misiurewicz set `{c : f_c^{k+p}(c) = f_c^k(c)}` is finite (`finite_misiurewicz`).
* `subsingleton_of_finite_preconnected`; `rayAccum_subsingleton`: if every accumulation point of `R_θ` is Misiurewicz, `rayAccum θ` (connected by `isConnected_rayAccum`) is at most a point.
* `rayAccum_subsingleton_of_no_indifferent`: for `2^{k+p}θ ≡ 2^kθ`, if no accumulation point `c₀` has the periodic ray of angle `2^kθ` of `f_{c₀}` landing at a fixed point of `f_{c₀}^p` with multiplier of modulus `1` (`IndifferentLanding`), then `rayAccum θ` is a single point.
* The landing of preperiodic parameter rays is thus reduced to excluding `IndifferentLanding`: by Fatou's theory the landing point is then parabolic with multiplier `1`, the critical value is attracted to the cycle, and such `c₀` is a parabolic root, which carries no preperiodic ray. This needs the Leau–Fatou flower / Fatou's attracting-petal theory, which the repository does not have yet. For periodic `θ` the same theory is needed. No improvement on the literature.

**Parameter plane, thirteenth step (2026-12-14): the Snail Lemma.** `Mlc/Foundations/FDynSnail{Analytic,Lift,Cross,Region,Invariant,Lemma}.lean` (about 1250 lines, no `sorry`, standard axioms only).
* `snail_lemma`: if `g` is holomorphic on a disc around `0`, `g 0 = 0`, `g' 0 = μ` with `‖μ‖ = 1`, `μ ≠ 1`, there is no path `p(t) → 0` in `ℂ ∖ {0}` (given with a continuous logarithm `P`) with `p (t+1) = g (p t)`. This is Milnor's 13.2/13.3, the input needed to show that a landing point of a periodic ray with indifferent multiplier is parabolic with multiplier `1`.
* Proof, with no Jordan curve theorem. In the log plane `ζ = log w` the germ lifts to `F ζ = ζ + ic + log (g(e^ζ)/(μ e^ζ))`, injective on a left half-plane, within `κ` of the translation `ζ ↦ ζ + ic`. The lifted path has increments `P(t+1) − P(t) → ic` at every real `t` (`tendsto_lift_increment`), hence `Im P → ±∞`, `Re P → −∞`: the arcs between integer times cannot wiggle. Cut at the level `Y*` above the first unit of the path; `V0` is the component of `{Im > Y*} ∖ P([ta,∞))` of a far-left point. `F(V0) ⊆ V0` because `F(V0)` is connected, misses the path (injectivity of `F`, heights) and meets `V0`; `V0` lies left of the path because a path in `{Im > Y*} ∖ Γ` from a far-left point to a point whose right ray misses `Γ` would cross the arc of `Γ` from below to above (`crossing_paths`, the 2D Poincaré–Miranda theorem, derived from Brouwer's fixed point theorem `brouwer_closedBall` already in the repo). The Re-parts of orbits in `V0` tend to `−∞`, so `exp V0 ∪ {0}` is an invariant bounded domain around `0` all of whose orbits tend to `0`, whence `‖g' 0‖ < 1` by the Cauchy formula for `(gⁿ)'(0) = (g' 0)ⁿ` and dominated convergence (`norm_deriv_lt_one_of_orbits_tendsto`). `c < 0` by complex conjugation of `F`.
* Next: apply `snail_lemma` to the landing at an indifferent point (the ray gives the path, with a continuous logarithm from its lift), getting `F'(z) = 1`; then the parabolic case (Leau–Fatou flower, critical point in the basin, parabolic roots carry no preperiodic ray) and periodic `θ`. Not yet an improvement on the literature.

**Parameter plane, fourteenth step (2026-12-14): an indifferent landing point is parabolic.** `Mlc/Foundations/FDynRayIndiff.lean` (no `sorry`, standard axioms only).
* `exists_continuous_log_Ici`: a continuous zero-free function on `[t₀, ∞)` has a continuous logarithm (extend by `p (max t t₀)` to `ℝ` and lift through the covering `exp`, `Complex.isCoveringMap_exp`, using that `ℝ` is simply connected).
* `deriv_eq_one_of_invariant_path`: `F` entire, `F z = z`, `‖F' z‖ = 1`, a continuous path `q → z` in `ℂ ∖ {z}` with `F (q (t+1)) = q t` forces `F' z = 1`. The local inverse `L` of `F` at `z` is analytic (`analyticAt_localInverse`); `g w = L (z + w) − z` has multiplier `(F' z)⁻¹` and `g (q t − z) = q (t+1) − z`, so `snail_lemma` applies.
* `dynRay_deriv_eq_one`: along `s(t) = exp (exp (−p t log 2))` one has `s (t+1)^{2^p} = s t`, hence `f_c^p (γ(s (t+1))) = γ(s t)` (`psiU_iter`, `paraRayPt_pow`); the ray never meets its landing point (injectivity of `ψ_c` on `|w| > 1` and `|w^{2^p}| > |w|`).
* `iterate_eq_or_parabolic`: an accumulation point of a preperiodic parameter ray is a Misiurewicz parameter, or the periodic ray lands at a fixed point of `f^p` with multiplier exactly `1`. The irrationally indifferent case is gone.
* Next: the parabolic case: Leau–Fatou petals, the critical point in the basin of the parabolic point, and the argument that a parabolic root carries no preperiodic ray; then periodic `θ`. Not yet an improvement on the literature.

**Parameter plane, fifteenth step (2026-12-14): preperiodic parameter rays land, without the Leau–Fatou flower.** `Mlc/Foundations/FDynParabolicFinite.lean` (no `sorry`, standard axioms only).
* Observation: the parabolic case need not be excluded, only counted. A fixed point of `f_c^p` has multiplier `1` iff it is a multiple root of `G_p(Y) = f_c^p(Y) − Y`, a monic polynomial of degree `2^p` in `Y` over `ℂ[c]` (`parIter`, `parG`). Its resultant with `G_p'` (`paraR`, `resultant` of Mathlib, `resultant_map_map` and `resultant_eq_zero_iff`) is a polynomial in `c` whose zeros are exactly the parameters with a multiplier-1 fixed point of `f^p` (`eval_paraR_eq_zero_iff`), and it does not vanish at `c = 0` (`Y^{2^p} − Y` is coprime to its derivative), so it is nonzero (`paraR_ne_zero`): `finite_parabolic`.
* `rayAccum_subsingleton_preperiodic`: for every preperiodic `θ` (`2^{k+p}θ ≡ 2^kθ`, `p ≥ 1`) the accumulation set of `R_θ` is a point. By `iterate_eq_or_parabolic` each accumulation parameter is Misiurewicz (a finite set, `finite_misiurewicz`) or has a multiplier-1 fixed point of `f^p` (a finite set, `finite_parabolic`), and `rayAccum θ` is connected. The Snail Lemma was used to turn the indifferent case into the parabolic one; the Leau–Fatou flower and Fatou's critical point theorem are not needed for the landing of preperiodic parameter rays.
* Next: identify the landing point (Misiurewicz or the parabolic parameter), periodic `θ` (needs the parabolic root), and then the passage from rays to the parapuzzle. Not yet an improvement on the literature.

**Parameter plane, sixteenth step (2026-12-14): periodic angles are already covered; every rational ray lands.** `Mlc/Foundations/FDynParabolicFinite.lean`.
* The theorem `rayAccum_subsingleton_preperiodic` is stated for `2^{k+p}θ ≡ 2^kθ` with `k : ℕ` arbitrary, so `k = 0` gives periodic `θ`: an accumulation parameter has `f^p(c₀) = c₀` (a superattracting centre: a finite set) or a multiplier-1 fixed point of `f^p` (a finite set). No Fatou theory is needed for the landing of periodic parameter rays either.
* `exists_preperiodic_of_rat` (pigeonhole on `2^n·num mod den`) and `rayAccum_subsingleton_of_rat`: for every rational `θ` the accumulation set of `R_θ` is a single point.
* What is still open on the parameter plane: identifying the landing point (a Misiurewicz parameter for strictly preperiodic `θ`, the root of a hyperbolic component for periodic `θ`; the latter needs parabolic theory), the converse (every Misiurewicz parameter and every root is the landing point of a rational ray), and the passage from rays to the parapuzzle. Not yet an improvement on the literature.

**Parameter plane, seventeenth step (2026-12-14): parapuzzle, first step: parameter rays landing together separate the exterior.** `Mlc/Foundations/FExtCoord.lean`, `FDynParaSep.lean`, and a refactoring of `FDynRaySep.lean` (no `sorry`, standard axioms only).
* `IsExtCoord G ψ`: a conformal embedding `ψ` of `{|w| > 1}` with `G (ψ w) = log |w|`, `G` continuous, `ψ w / w → 1`. The dynamical coordinate `ψ_c` is one (`IsInvBottcher.toExt`, `G = g_c`). The separation theorem `rays_separate` of `FDynRaySep` used nothing else, so it is now stated for `IsExtCoord` (the old names for `IsInvBottcher` remain as wrappers).
* `psiM`, the inverse of `Φ_M`, is holomorphic and injective on `{|w| > 1}` (`differentiableOn_invFunOn` of `FRiemInverse`), `greenM (ψ_M w) = log |w|`, and `ψ_M w / w → ε`, `ε² = 1` the sign of `phiMExt_eq_sign_phiM` (`psiM_asymp`). After the rotation `w ↦ ε w` it is an `IsExtCoord greenM` whose rays are the parameter rays shifted by `θ₀ ∈ {0, 1/2}` (`exists_isExtCoord_psiM`).
* `paraRay_tendsto_of_subsingleton`, `exists_paraRay_landing`: a parameter ray whose accumulation set is a point lands there; every rational parameter ray lands.
* `para_rays_separate`: if the parameter rays of angles `θ₁ < θ₂ < θ₁ + 1` land at the same point `c`, no path avoiding the two rays and `c` joins a point of the sector `θ₁ < φ < θ₂` to a point of the sector `θ₂ < φ < θ₁ + 1`. This makes the cut of the parameter plane by a pair of rays meaningful, as `rays_separate` does for the dynamical puzzle.
* Next: the wake (the component of the complement of a pair of rays not containing `0`, or the one with the root), truncation by equipotentials to get parameter pieces, and the comparison with the dynamical puzzle (the transfer). Not yet an improvement on the literature.

**Parameter plane, eighteenth step (2026-12-14): parapuzzle, second step: the wake.** `Mlc/Foundations/FDynWake.lean` (no `sorry`, standard axioms only).
* `isClosed_paraRayGraph`: the two parameter rays and their landing point form a closed set (a ray accumulates only at its landing point: a sequence on the ray has bounded potential parameter because `ψ_M` sends the far exterior far away, a subsequence of the radii converges, and either the limit radius is `> 1`, so the limit is on the ray, or it is `1`, so the limit is the landing point).
* `wake θ₁ θ₂ c`: the component of the complement of this closed set that contains the sector `θ₁ < φ < θ₂` of the exterior. `isOpen_wake`, `isPreconnected_wake`, `paraSector_subset_wake`, `frontier_wake_subset` (the frontier lies on the two rays and `c`), `isBounded_wake_sublevel` (the truncation `{G_M < t}` is bounded).
* `wake_disjoint_opposite` (by `para_rays_separate` and path-connectedness of the open connected wake) and `wake_diff_M`: `wake ∖ M = paraSector θ₁ θ₂`, the exterior part of the wake is exactly the sector.
* Next: the interior part `wake ∩ M` (connectedness of `wake ∩ M`, needed for `ConnectedNest`: `M ∖ {c}` may have several components, so this needs the wake to contain a single branch), the nesting of wakes by refining the pair of rays, and the link with the dynamical puzzle (for `c` in the wake the dynamical rays `θ₁, θ₂` of `f_c` land together and the critical value lies in the sector between them). Not yet an improvement on the literature.

**Parameter plane, nineteenth step (2026-12-14): dynamical link, first part: the root of a wake is parabolic.** `Mlc/Foundations/FDynRootParabolic.lean` (no `sorry`, standard axioms only).
* `periodic_critical_mem_interior`: if `f_{c₀}^p 0 = 0` then `c₀ ∈ interior M`. `(f_{c₀}^p)'(0) = 0` (the factor `2·0` of the derivative product), so on a small disc `f_c^p` is `1/4`-Lipschitz for `c` near `c₀` and `f_c^p 0` is small; hence `f_c^p` maps the disc into itself, the orbit of `0` stays in finitely many bounded pieces, and `c ∈ M`.
* `rayAccum_not_mem_interior`: an accumulation point of a parameter ray is a limit of points outside `M`.
* `rayAccum_periodic_parabolic`: for `2^pθ ≡ θ` and `c₀ ∈ rayAccum θ`, the dynamical ray of angle `θ` of `f_{c₀}` lands at a fixed point of `f_{c₀}^p` with multiplier exactly `1`. In the dichotomy `iterate_eq_or_parabolic` at `k = 0` the first alternative `f^p c₀ = c₀` makes `0` periodic (`f(f^p 0) = f 0` forces `f^p 0 = 0`), i.e. `c₀` a centre, which is excluded. So the landing point of a periodic parameter ray is a root (parabolic parameter), not a centre.
* What the full dynamical link (the wake lemma of Douady–Hubbard: for every `c` in the wake the dynamical rays `θ₁, θ₂` land together at a repelling point and the critical value lies in the sector between them) still needs: the analytic continuation of the repelling landing cycle over the wake and the exclusion of multiplier `1` inside the wake other than at the root; both are substantial. Not yet an improvement on the literature.

**Parameter plane, twentieth step (2026-12-14): dynamical link, second part: the landing point of a periodic ray is continuous in the parameter.** `Mlc/Foundations/FDynLandingContinuity.lean` (no `sorry`, standard axioms only).
* `landing_near`: let `c₁ ∈ M`, `2^pϑ ≡ ϑ`, and let the ray of angle `ϑ` of `f_{c₁}` land at `z₁` with `|(f_{c₁}^p)'(z₁)| > 1`. Then for `c ∈ M` near `c₁` every landing point `z` of the ray of `f_c` (it exists by `dynRay_lands_periodic`) satisfies `|z − z₁| < ε` and `|(f_c^p)'(z)| > 1`. The proof runs `arc_induction` along the whole ray: for `c ∈ M` the ray reaches radius `1`, so the base arc controls every `γ_c(t_i)` by `σ + 2σ μ/(μ−1) < ρ`, and the limit is within `3ρ/4` of `z₁`. No implicit function theorem is needed.
* `landing_repelling_of_not_parabolic`: for `c ∈ M` outside the finite set of parameters at which `f_c^p` has a fixed point of multiplier `1` (`finite_parabolic`), the periodic ray lands at a repelling point (the indifferent case is the Snail Lemma, `dynRay_deriv_eq_one`).
* `landing_together_locally_constant`: near a parameter where two periodic rays land repelling, "the two rays land at the same point" is locally constant in `c ∈ M` (two fixed points of `f_c^p` in the expansion ball coincide, `eq_of_fixed_of_expand`; distinct landing points stay distinct).
* `landing_together_dichotomy`: on a preconnected `T ⊆ M` free of parabolic parameters, the two rays land together at every `c ∈ T` or at no `c ∈ T`.
* This is the local half of the wake lemma. What is still missing: (a) a seed, a parameter of the wake at which the rays do land together; (b) connectedness of `M ∩ wake` (or a way around it): the clopen argument lives on `M ∖ F` and `M ∩ wake` may in principle have several components. The classical proof avoids (b) by working on the whole simply connected wake, including its exterior part, which needs external rays of `f_c` for `c ∉ M` below the critical level (continuation of `ψ_c` along rays that do not crash). Not yet an improvement on the literature.

**Note of 27 December 2026: this switch was the wrong turn.** With it we left the necklace statement and the size of the copies. The conjecture was then proved by estimates of
the size of the copies, that is by a statement of the necklace kind, and without Problems 4.3 and 4.4; see [`README.md`](docs/archive/retrospective.md).

**Switch to Problems 4.3 and 4.4: what the built tools reach (2026-12-12).** The decision was taken not to formalize the snail
lemma (cost: several bricks, step 2 the planar separation; the gain is the datum with `q ≥ 2` rays, which is Douady–Hubbard
theory, not a gain over the literature). A survey of the register shows that the abstract periphery of both problems is
already in Lean: the cyclic-order rotation (`FFormRotation`, entry R226 is stale), Wielandt's exponent and the covering time
(`FNewWielandt*`, `FNewCoveringTime`, entry R30), the width calculus and the growth classes (R233). What remains is dynamical:
* **4.3 (unbounded satellite).** The puzzle framework proves that the critical nest shrinks unless the critical orbit is
  *trapped* (`critical_nest_shrinks_or_trapped`): from some time on every critical orbit point lies in a depth-1 piece whose
  closure meets `Γ`. For a satellite renormalizable `c` the trapping is exactly the pinching of the little Julia set at its
  `α`-fixed point: the return map to the critical piece is a degree-2 map whose domain touches its range at `α`, so it is a
  *pacman*, not a quadratic-like map. The a priori bounds of the problem are bounds on the moduli of the annuli around such a
  pacman uniformly in the relative period `q`. The first Lean-reachable object is the definition of the pacman return map
  over a `RayData` with `q ≥ 2` rays at `α` (done in the paragraph above for a general base; the pinch at `α` is the part that needs the datum), with
  the proof that the rings of the next level are genuine *relative to the pacman* (the critical nest of the next level
  stays off the rays of the previous one); that needs the datum `q ≥ 2`, hence the classification of the landing point.
* **4.4 (virtual molecule).** Nothing of the puzzle framework applies to a parameter outside `M`'s satellite chain before the
  virtual return map is defined; entries R115, R131 and R237 (a faithful `VirtualJuliaNest`) are the foundation, and are
  definitions, not estimates.
* **What is published**: Dudko–Lyubich (arXiv 1808.10425, bounded satellite type, by pacman renormalization), Cheraghi–Shishikura
  (growth `QG_N`), Levin (arXiv 0710.4406), Dudko's note (arXiv 2512.24171, the two problems). No 2026 preprint on the
  unbounded satellite case was found.

Assessment: the pacman route is the one on which a statement could improve on the literature, but each step needs the datum
`q ≥ 2` (Douady–Hubbard, snail lemma, landing at `α`) plus polynomial-like maps and straightening, none of which is in Mathlib.
So the cost to the first estimate that the literature lacks is far above one session, and nothing is claimed.

**Decision for the next stage.** S1, the landing half of S2, the separation by rays at one
point and the pull-back of puzzle pieces over a hypothesis `RayData` (S3, bricks one and two) are
done, as are the simple connectivity of the pieces (third brick) and the univalence of `f` and of
`f^n` on pieces that avoid the critical value (fourth brick), the critical piece (fifth brick: the
whole preimage, degree `2`), the two modulus inequalities of the rings (sixth brick) and the
Grötzsch sum of the moduli of nested rings (seventh brick) and the Teichmüller-type bound with the
shrinking of a nest of divergent moduli (eighth brick), and a definite modulus from a positive width
(ninth brick), the transport of the modulus along an orbit (tenth brick), a definite modulus along the good orbits (eleventh brick), the shrinking of the pieces around a non-recurrent point (twelfth brick), the rings between pieces of arbitrary depths (thirteenth brick), the shrinking criterion from the good orbit lengths (fourteenth brick), the steps classified by the closeness to the critical value (fifteenth brick), the children of a critical ring (sixteenth brick), the rule of the tableau and the preimage of a child (seventeenth brick), the counting of the descendants (eighteenth brick), the excellent depths of the tableau (nineteenth brick), and the critical orbit of the puzzle as a tableau with the shrinking at an excellent depth (twentieth brick), and the existence of an excellent depth with the shrinking at a recurrent critical orbit (twenty-first brick), and the shrinking at every critical orbit leaving the nest (twenty-second brick), and the finiteness of the pieces of depth `0` (twenty-third brick). The interior condition is replaced in the recurrent route by one good depth beyond the critical value (twenty-fifth brick); the non-recurrent route needs no interior condition either (twenty-sixth brick); one genuine critical ring at a time suffices (twenty-seventh brick); the trapped case is isolated (twenty-eighth brick) and the ray datum is discharged for one ray (twenty-ninth brick); the landing point is shown not to be attracting (thirtieth brick); the next bricks are the datum with `q ≥ 2` rays at `α`, which needs the rest of the classification of the landing points (the snail lemma), the exclusion of the trapped case for the parameters not renormalizable at `α`, which needs polynomial-like maps, and the discharge of the ray datum, and the
count of the depth-0 pieces (exactly `q`, one per sector, each meeting `K_c`); the
second half of S2 is left as the hypothesis: the type of the landing point of a periodic ray
(repelling or parabolic, never attracting or Siegel; Cremer points are the delicate case), the
number of rays landing at a point and their rotation number, and the cycle of rays at `α`. That is
what the Yoccoz puzzle (S3) starts from. It gives milestones but no share of
`classes_share`. The abstract width-tower model of the previous stages is exhausted (the tower
`factTower` satisfies the Teichmüller bound with a multiplier linear in the period and the linear
dichotomy, and has no a priori bounds), so further passages of Problems 4.3 and 4.4 need the
dynamics of the levels.

## Quantitative progress metrics

Let `R` be the current residual parameter set:

```text
R = { c ∈ ∂M |
      c is not covered by the Problem 4.3 system and
      no VirtualMoleculeAPrioriControl is available at c }
```

Define the normalized outer-measure indicator

```text
q(R) = μ*(R) / (4π).
```

The trivial envelope is `q(R) ≤ 1`, because the Mandelbrot set is contained
in the closed disk of radius two. The current kernel-checked envelope comes from
the dyadic grid of `Mlc/GridCertified.lean`. A first-order model of the critical
orbit (center, derivative at the center, remainder) certifies a square as
outside `M` when the model leaves the disk of radius 2, and as inside `M` when a
moving disk centered at the model returns into itself, which gives a bounded
critical orbit for every parameter of the square. These squares are removed, and
the remaining cells in the upper half-plane (the lower half is the mirror image)
cover `M ∖ int M`. They are counted at side `2^-13`, 8694258 of them, which is
556432512 cells of side `2^-16`; the shells
of the hyperbolic components are certified by squares of side `2^-10` and `2^-11`
with inside certificates of up to 960 and 240 model steps (a coarse square costs
the kernel the same per unit of area as a cell of side `2^-12` with 60 steps):

```text
R ⊆ M ∖ int M
μ*(R) ≤ 2 · 556432512 / 4^16 ≈ 0.2591
q(R) ≤ 0.0206.
```

The resolved share is therefore at least `97.94%` of the disk envelope `|c| ≤ 2` (area
`4π`). The share is a by-product of the kernel-checked grid: the cells that no
certificate removes form a neighbourhood of `∂M` at the resolution of the grid, whose area
shrinks with the depth, and the share says nothing about the classes that the published
theorems leave open (the area of those parameters is unknown, expected to be small,
without a certificate). The report states no factor of reduction relative to the
literature. The earlier classifier with disk enclosures stopped at `11.2%`
(`q(R) ≤ 0.1117`): the disks lose the phases of the derivative, so squares at a
few cell widths from `M` stay unresolved, and a fixed trapping disk needs a
cell of side `s` to lie at distance about `√s` from the boundary of a
hyperbolic component, while the moving disk needs only a distance proportional
to `s`.

This bound holds for every candidate system and uses no unproved input. The
actual residual value remains unknown. A later
theorem covering class `C` must prove

```text
R_next = R \ C
μ*(R_next) ≤ μ*(R).
```

The next numerical gate is a resolved share of 99% (the gate of 95%,
`q(R) ≤ 0.05`, is reached):

```text
μ*(R) ≤ 4π / 100 = π / 25 ≈ 0.125664
q(R) ≤ 0.01.
```

Passing this gate requires a finer grid or a certified covering estimate of the
neighbourhood of `∂M`. No commit that
stages Lean sources is accepted unless it improves at least one of three
quantities and worsens none: the certified resolved share (the residual-area
envelope decreases), the share of parameter classes with a Lean certificate (the
proof of one statement of a class raises it by the statement's share of the class), and
the repository's formalization-debt proxy (it decreases when a milestone
theorem is added). The latter is

```text
2 / (1 + achieved milestone weight),
```

where the numerator is the two open root obligations and each denominator
milestone is a source symbol reachable from `MLC.mlc_conjecture`.

Area alone cannot certify MLC. A zero-area boundary is compatible with a
complicated fractal of locally disconnected components, so the metric must be
reported with:

- the supremum of unresolved parameter-piece radii;
- the number of unresolved first-return phases;
- the best proved lower separation budget;
- the covered class list;
- the number of open root declarations;
- the axiom frontier.

The Progress tab, the README and the status report show the **resolved share**
`100% − q(R)` as a number in a numbered table of the updates after the literature
baseline, each with its date and the result that raised it; the updates are stored in
the progress ledger (`docs/progress`), which survives squash merges. The baseline
(update 0) is the state of the literature: MLC follows from Dudko's Problems 4.3 and
4.4, which stay open. The area `4π` only normalizes the scale of the share, the area of
the parameters that the published theorems leave open is unknown (expected to be small,
without a certificate), and the baseline row lists the two open problems and claims no
unresolved area. A larger share is better, and it measures the grid; the progress on the
two problems is the number of open statements of the programme and the share of classes
with a Lean certificate, which the tab shows next to it.

### Reading the value 100%

`R` is the set of parameters of `M` without a proved local-connectivity
certificate, so `R = ∅` exactly when MLC is proved, and then `μ*(R) = 0`, i.e.
a resolved share of `100%`. The converse fails: a nonempty `R` of measure zero
also has `μ*(R) = 0`. The inclusion `R ⊆ ∂M` holds because local connectivity
is automatic at interior points, and the area of `∂M` is unknown, so a covering
argument alone cannot push the unresolved bound below that unknown value. MLC
is not known to decide the area of `∂M`, since a locally connected planar
continuum can have a boundary of positive area. Completion is therefore read
from the open root obligations and the existence of
`mlc_conjecture_unconditional`, never from the share alone.

### The area of `∂M`: route Z

The grid cannot reach `100%` without an input about `∂M`: the unresolved
cells at depth `d` cover `∂M`, so their area is at least `area(∂M)`, which is
unknown, and the measured ratios of one level to the next are `0.80–0.90`, so
every further level costs about three times more for a smaller gain. At depth 14
the search resolves 7% of the children of the unresolved cells of depth 13
(outside certificates of at most 32 steps), at about `3·10⁻¹⁰` of area per step
of the model, while depth 13 gave `1.1·10⁻⁹`; checking it would take about six
hours on 20 cores for a gain of `0.02`, that is `0.15%` of the share. Dudko's
survey states what is expected and what it needs:

- the introduction: "The area of `∂M` is expected to be 0, see §3.8";
- §3.8: Conjecture 3.6 (hyperbolicity of the Molecule renormalization), whose
  completion requires Problem 4.3, and which "is likely required for the
  satellite cases of Conjecture 1.2 and the Area Problem of `∂M`";
- §3, after the neutral renormalization: "Conjecturally, there is no
  renorm-expanding regime on the Molecule: every parameter there has
  substantial hyperbolic components in all scales";
- Question 3.1: at a scale `δ` of `c ∈ ∂M` there are three regimes, a
  Tan Lei similarity between `M` and `J_c` when all hyperbolic components are
  small relative to `δ`, near-neutral effects when a component of size `≫ δ`
  reaches the scale, and quadratic-like features when the components of size
  comparable to `δ` dominate.

A proof of area zero would make the unresolved bound `0` and the share `100%`
(MLC stays a separate statement). The proposed method, which the survey does not
state, reads the three regimes as a porosity statement and finishes with
Lebesgue's density theorem:

1. *Measure step (no dynamics).* If for every `c ∈ ∂M` there are `α > 0`,
   radii `r_n → 0` and points `y_n` with `B(y_n, α r_n) ⊆ B(c, r_n) ∖ ∂M`, then
   `area(∂M) = 0`. At a Lebesgue density point of `∂M` the proportion of
   `∂M` in `B(c, r_n)` tends to `1`, while the hole `B(y_n, α r_n)` removes the
   fixed proportion `α²`. This step is a Lean theorem on its own
   (`Mlc/Research/AreaZero.lean`): `volume_eq_zero_of_porous` for a measurable
   set that is porous at each of its points, from Mathlib's density theorem for
   doubling measures (`IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`),
   and `unresolved_volume_eq_zero_of_porous`, which states it for the unresolved
   set `M ∖ int M = ∂M`. Both use only the three kernel axioms.
2. *Geometric step.* The programme must supply the holes. In the Molecule regime
   they are the substantial hyperbolic components of every scale; in the
   quadratic-like regime they come from the a priori bounds (Problems 4.3 and
   4.4); in the renorm-expanding regime the almost-linear puzzle–parapuzzle
   relation transfers the porosity of `J_c` to `M`.
3. *Bookkeeping.* Route Z stays outside the root: `RootInput` keeps exactly
   Problems 4.3 and 4.4, and `unresolved_volume_eq_zero_of_porous` takes the
   porosity of step 2 as its hypothesis. The dependency graph treats it as a
   side result next to the root (`SIDE_ROOTS` in `scripts/spine_graph.py`).

The proof spine shows the chain Problem 4.3, Conjecture 3.6, area of `∂M` as
amber branches that are not formalized.

### Coverage-Uncertainty Profile

The **Coverage-Uncertainty Profile** is a dashboard invariant. Its components
record how much of the parameter space remains uncertain.

For a fixed parameter-class catalogue `Cᵢ`, class weights `wᵢ` with sum one,
and verified coverage `W`, define:

```text
A = μ*(R) / (4π)
C = Σᵢ wᵢ 1[Cᵢ is not covered]
K = Σᵢ wᵢ 1[Cᵢ is not covered] (h(dᵢ) + h(qᵢ)) / 2
B = Σᵢ wᵢ 1[Cᵢ is not covered] (1 - bᵢ)
U = (A + C + K + B) / 4.
```

Here `dᵢ` and `qᵢ` are fixed envelopes for return depth and relative period;
`bᵢ` is one only after a quantitative separation-budget certificate exists;
and `h(x) = x / (1 + x)`. An unknown quantity is conservatively scored as one.
Weights and the catalogue are frozen between progress baselines. A class
certificate then decreases `C` strictly by its weight, while every profile
component is nonincreasing.

`A` may already be zero on a null residual set while `C`, `K`, and `B` remain
positive. This is why the four-component profile is more informative than area
alone. Exact residual measure, infinite class complexity, and true future
research probability remain unknown.

## Ordered implementation milestones

1. Prove compactness of `M` and `M ⊆ closedBall 0 2` from first principles.
2. Formalize satellite-copy and relative-period combinatorics.
3. Formalize one restricted virtual bounded-period class end to end.
4. Construct its connected hull, restricted invariance, and first-return data.
5. Prove the corresponding collar and separation-budget estimate.
6. Construct the phase-parameter transfer and parameter nest.
7. Add the class to `CandidateSystem.Coverage`.
8. Repeat for the virtual near-neutral class.
9. Formalize the remaining unbounded satellite pseudo-Siegel branch.
10. Prove complete boundary coverage, instantiate `RootInput`, and discharge
    both open graph nodes.

Each milestone ends with a full `make check`, strict dependency-graph
generation, and the README audit.
