# Proof sketches of the eight open lemmas

Status of this file: **sketches of the route, one lemma at a time, from what the tree contains.** No lemma is closed
(`lemmas_closed = 0` in `docs/programme/questions.json`). Each sketch states the chain of implications, marks which links
are checked in Lean (with the declaration), and names the single analytic claim that is missing. The Lean translation of the
chains is `Mlc/Research/LevelGeometry.lean` (six geometric statements imply seven of the lemmas, `mlc_of_levelGeometry`),
`Mlc/Research/NecklaceNest.lean` (Lemma T for chains with a scale law) and `Mlc/Research/Redkin*.lean` (the scheme of issue 101).

Notation: `W_k` is the degeneration of the level `k`, `q_k` its relative period, `P` a bound for relative periods.

## Lemma T and Lemma VT (transfer)

**Statement.** A bound on the degeneration of the tower of `c` gives a connected parameter nest whose moduli add up to
infinity; the virtual form VT does this for the virtual tower.

**Sketch.**
1. A bound `W_k ≤ B` for all `k` gives annuli of modulus `≥ 1/B` between consecutive levels in the dynamical plane
   (definition of the degeneration; `LevelTower.aPrioriBounds_of_collars` is the converse direction for collars).
2. The phase–parameter relation carries these annuli to annuli of the parameter plane around `c`: the nest `D.piece j`
   with `D.annulus j = D.piece j \ cl D.piece (j+1)` (`ConnectedNest`).
3. Divergent moduli `Σ_j mod(annulus j) = ∞` force the pieces to shrink to `c`
   (`ConnectedNest.DivergentModuli.shrinking`; Grötzsch, `ExtremalLength.lean`), and shrinking connected pieces give local
   connectivity at `c` (`CollarCriterion.lean`).
4. Step 3 is checked; step 2 is the missing claim. It is `LevelGeometry.Comparison` (`Geometry.transfer_of_comparison`,
   `transfer_iff_phaseParameter`); for the virtual nest `LevelGeometry.VirtualComparison` (`virtualTransfer_iff_virtualNest`).

**Added now (Q27, Q28).** For chains with a scale law the comparison reduces to the roundness of the parameter pieces
(`ConnectedNest.divergentModuli_of_scale_law`: pieces containing the disk of radius `α s_j` and lying in the disk of radius
`β s_{j+1}`, with `s_{j+1} q_{j+1}² ≤ C s_j` and `4βC ≤ α q_{j+1}²`, have divergent moduli, so they shrink). The scale law is the
necklace law L1 (`|ρ| = κ q⁻²`, measured for `q ≤ 10`) and the estimate (2.1) of Redkin's Part I (claimed).
**Missing claim (RP, Q28):** the parameter pieces of the windows `1/q` are round with `α, β` independent of `q`.
The obstruction recorded in the report stays: the correspondence of the annuli is quasi-conformal and no `C¹` chart is
available (Astala, Shishikura).

## Lemma G (jump cap, Problem 4.3)

**Statement.** At a parameter of unbounded satellite type, a jump of the pseudo-Siegel degeneration by `C₀` at a level of
large relative period lands below a ceiling `B₀`.

**Sketch.**
1. With the linear dichotomy D, the cap is equivalent to the a priori bounds
   (`WidthTower.aPrioriBounds_iff_jumpCap`, `aPrioriBounds_of_unbounded_cap`); it is the weaker half and is needed only for
   the fast words (`Geometry.unboundedJumpCap_iff_fastNoRunaway`).
2. A jump needs a collar of definite modulus at the large-period level (`LevelTower.largePeriodJumpCap_of_collars`);
   in the necklace the scale ratio `q⁻²` per satellite level corresponds to a parameter annulus of modulus about
   `(log q)/π`, which supports a collar at large `q` in the parameter plane (calibration, not a proof).
3. **Missing claim:** a q-uniform collar for the pseudo-Siegel level, from near-parabolic renormalization at the root of the
   bulb (Inou–Shishikura; Cheraghi–Shishikura, arXiv:1509.07843; Dudko–Lyubich, arXiv:2210.09280). This is
   `LevelGeometry.UnboundedCollars` (question Q06).

**Alternative route (claimed, Q19–Q26).** For monotone denominators tending to infinity Redkin's scheme gives the shrinking
of the copies without a priori bounds (`RedkinScheme.redkin_shrinking_of_pointwise`), conditional on the pointwise readings;
it does not give G or D. If it holds, G and D would need to be proved only for the parameters whose denominators are not
eventually monotone.

## Lemma D (linear dichotomy, Problem 4.3)

**Statement.** The dichotomy (4.6) holds for the pseudo-Siegel degeneration with an additive error at most linear in the period.

**Sketch.**
1. In the round model D is equivalent to stacked annuli (`WidthTower.linearDichotomy_iff_stacked`,
   `LevelTower.linearDichotomy_of_stacked`) and to a threshold independent of the period
   (`linearDichotomy_iff_uniformThreshold`).
2. Stacked annuli come from the quasi-additivity law of Kahn–Lyubich (arXiv:2601.21905, Theorem 3.9: a decomposition with a
   linear topological error).
3. **Missing claim:** the dynamical dichotomy, not the topological decomposition, with the linear error:
   `LevelGeometry.UnboundedStacked`. The necklace data (the scale law, the product law along chains) calibrate the scales
   and do not address it.

## Lemma VT1 (virtual Teichmüller, bounded virtual periods, Problem 4.4)

**Statement.** The degeneration of the virtual levels of a tower of bounded relative periods grows at most exponentially.

**Sketch.**
1. The one-step contraction `W_{k+1} ≤ Δ_P W_k` implies the exponential bound (`WidthTower.expGrowth_of_teichmuller`), and
   the exponential bound with the dichotomy gives a priori bounds (`aPrioriBounds_of_expGrowth`).
2. In the round model the contraction is the Schwarz–Pick lemma (`ContractionModel.schwarz_pick`, `width_iterate_le`).
3. **Missing claim:** the virtual return is a holomorphic map between the right domains of the extended quadratic-like map, so
   that the Schwarz–Pick argument applies to the virtual levels. Not stated as a geometric statement of `LevelGeometry`
   (the field `virtualTeichmuller` stays a field).

## Lemma VD1 (virtual dichotomy, bounded type)

**Sketch.** Stacked annuli for the virtual levels of bounded relative periods (`LevelGeometry.VirtualStacked`,
`WidthTower.LinearDichotomy.toDichotomy`: the error `A' p` is a function of the period, so the dichotomy of the bounded
subcase follows from the linear form). **Missing claim:** the stacked annuli for the virtual levels, from the survey's §4.5
with §4.3.

## Lemma VG2 (virtual jump cap, near-neutral)

**Sketch.** The virtual version of G: collars at the jumps of the virtual levels (`LevelGeometry.VirtualCollars`,
`LevelTower.largePeriodJumpCap_of_collars`). **Missing claim:** the collars for the near-neutral virtual step, which is
one step (`n = 0`), not an infinite tower, in the reading of §4.5 of `Problem44.lean`.

## Lemma VD2 (virtual linear dichotomy, near-neutral)

**Sketch.** As for D with the virtual levels: stacked annuli (`LevelGeometry.VirtualStacked`) give the linear dichotomy
(`linearDichotomy_of_stacked`). **Missing claim:** the same stacked annuli as for VD1, with the linear error.

## What the sketches say together

* The six geometric statements (`UnboundedCollars`, `VirtualCollars`, `UnboundedStacked`, `VirtualStacked`, `Comparison`,
  `VirtualComparison`) and the exponential bound VT1 are the whole analytic content behind the eight lemmas; Lean proves that
  they imply MLC (`mlc_of_levelGeometry`). Each is a statement about the geometry of level sets of quadratic-like maps.
* The new material of the necklace and of Redkin's preprints touches two of them with proved links: the scale law reduces
  `Comparison` (Lemma T) for chains with growing denominators to the roundness of the parameter pieces (Q28), and the
  scheme gives shrinking of such chains from the pointwise readings (Q25), by a different route.
* No sketch closes a lemma; the state diagram of the programme keeps `0 of 8` closed.

## Attempts to close one lemma (19 December 2026)

The state diagram moves a lemma to *closed* only when a proof discharges its field of `ProgrammeInput`. Four routes that do
not need new analysis were checked. None closes a lemma; each failure is recorded here so that it is not tried again.

1. **Redundancy among the fields.** A field is closed if the other fields imply it, as happened to the one-step Teichmüller
   contraction of an earlier programme (`WidthTower.aPrioriBounds_of_unbounded_cap`). Here every pair is independent, and
   this is checked in Lean (`Mlc/Research/FieldIndependence.lean`): `boundedPair_independent` (rel = 2: the tower `(k+1)!` has the
   linear dichotomy and no exponential bound, the tower `2^k` the exponential bound and no dichotomy, so VT1 and VD1 do not imply
   each other) and `unboundedPair_independent` (rel `k + 2`: `factTower` has the linear dichotomy and no jump cap at any threshold,
   the tower `k + 2` a cap at every threshold and no linear dichotomy, so G and D, and VG2 and VD2, do not imply each other); in
   each case neither member gives a priori bounds. The two transfers act on different towers of the dictionary (`tower` and
   `vtower`).
2. **A vacuous dictionary.** MLC is equivalent to the existence of *some* dictionary that satisfies the programme
   (`mlc_iff_exists_programme`), and a lemma holds vacuously for a dictionary whose class is empty. The parameters of that class
   then fall into another class, and the published lemma of that class (for instance `yoccoz`) is published only for the
   faithful dictionary. Emptying a class moves its content into a field that is then neither published nor proved.
3. **The finite virtual chain.** For one renormalization level the survey's chain `M = M(0) ⊋ … ⊋ M(n)` is finite (§4.5;
   `n = 0` in the near-neutral subcase), and a bound for a finite tower at one parameter is trivial. The virtual tower of the
   programme concatenates these chains over all the renormalization levels of `c`, so it is infinite and the bound has
   content; Lemmas VT1, VD1, VG2 and VD2 stay.
4. **The literature.** Theorem 4.1 (bounded type) and the anti-Molecule case are already published fields; the survey says
   that the puzzle levels fail between `M` and `M(n)` (Problem 4.4 open); Kahn–Kapiamba–Lyubich (arXiv:2606.27272) treat
   primitive families that approach the cusp, whose parabolic point has rotation number `0`, and the near-neutral subcase has a
   satellite `M(1)` of large period; Redkin's preprints are claims and give shrinking, without Lemmas G and D; a priori bounds
   imply MLC at `c` in the survey class by class (Theorem 4.1, [27, 28]), with no general theorem that would publish Lemma T.

**What follows for the programme.** Two narrowings are available without new analysis, and neither closes a lemma:
Theorem 4.1 and the anti-Molecule theorem give MLC at their parameters directly, so Lemma T is needed only at the parameters of
Problems 4.3 and 4.4 (the classes `unboundedSatellite`, `virtualBounded`, `virtualNearNeutral`); and Lemma G is needed only for
the fast words (`Geometry.unboundedJumpCap_iff_fastNoRunaway`). The first analytic statement that would close a lemma is the
roundness of the parameter pieces with constants independent of `q` (Q28), which closes Lemma T for the chains whose
denominators grow with a scale law, and with it Lemma T at the parameters of those chains only.

## New analysis of Lemma T, and the extension of the state machine (20 December 2026)

**Lemma T is tight.** `Mlc/Research/TransferTight.lean` proves that a realization of a budget at `c` lies between the two
pointwise forms of the local connectivity of `M` at `c` (`realization_sandwich`): an open connected neighbourhood basis gives a
realization of every budget (`nonempty_parameterRealization_of_openBasis`), and a realization of a budget with linear loss gives
local connectivity at `c` in the weak sense (`ParameterRealization.locallyConnectedAt`). So Lemmas T and VT are MLC at the
parameters of their classes, with nothing to gain from the analysis of the degeneration alone. A closure of T on a subclass is
exactly MLC on that subclass.

**The closures that exist now.**

* *On a subclass (Q32):* Lemma T and VT hold at the interior parameters (`nonempty_parameterRealization_of_interior`). Elementary;
  it removes the interior from the fields.
* *Conditional (Q27, condition Q28):* Lemma T holds at the parameters of the chains whose scales obey
  `s_{j+1} q_{j+1}² ≤ C s_j` and whose denominators exceed `4βC/α`, if the parameter pieces are round with constants `α, β`
  (`ConnectedNest.divergentModuli_of_scale_law`).

No lemma is closed on its whole class. The first boundary subclass where a closure is plausible within the repository is a set of
parameters with a classical proof of local connectivity (Misiurewicz parameters such as `c = −2`, the real line, the veins;
question Q33).

**Extension of the state machine (Figure 1).** The machine had one terminal state per lemma, *closed*, and the eight lemmas sit
in it all or nothing. Since each lemma is tight (T, VT proved here) or carries the whole difficulty of its class (G, D, VT1,
VD1, VG2, VD2, which are pairwise independent, `FieldIndependence.lean`), progress is visible only below the level of a whole
class. The extended machine has two more states and three more transitions:

| state | meaning | entered by |
| --- | --- | --- |
| 3e. closed on a subclass | a Lean theorem discharges the lemma on a named subclass of its parameters (`subclass` field) | *split the class* from 3c |
| 3f. conditionally closed | a Lean theorem discharges the lemma, or a subclass of it, from a named open claim (`condition` field) | *from a named claim* from 3e |

Transitions: 3e → 3d when the subclasses cover the class; 3f → 3a, the claim becomes a posed question; 3e → 2, *tight*: a lemma
proved equivalent to MLC on its class is restated by splitting its class, not by new reasoning about the degeneration.
`scripts/programme_questions.py` enforces the fields (`condition` names a question, `subclass` is nonempty, a Lean file exists)
and counts the lemmas with a closure of each kind. The next measure to add is the *share* of a class that the closed subclasses
cover (weighted by the frozen class weights of the Coverage-Uncertainty Profile), so that the class component of the profile can
move before a lemma closes.

## The next target, Q33: a boundary subclass for Lemma T (20 December 2026)

Since Lemma T is tight, a closure on a boundary subclass is MLC on that subclass. Every classical proof for a boundary point uses
one of two tools that the repository lacks: the landing of parameter rays (Douady–Hubbard; for `c = −2` and the Misiurewicz
points, the real line, the veins) or the Yoccoz inequality for the sizes of the limbs (for the points of the main cardioid and the
cusp `1/4`). The `Yoccoz` package of the repository has Green sublevel components and no rays. The first step of the real-line
subclass is checked: `M ∩ ℝ = [−2, 1/4]` (`Mlc/Research/RealSlice.lean`, `mandelbrot_real_slice`, Q34). The infrastructure
questions are Q35 (the Douady–Hubbard uniformization of the complement of `M` and the landing of rational parameter rays) and
Q36 (the Yoccoz inequality). They are the critical path of every non-trivial closure of Lemma T.
