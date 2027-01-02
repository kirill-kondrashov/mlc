# The links to the external proof

**The owner's plan (2026-12-27): prove what is missing with facts from the existing proof, weaken every link, and break it where we can.** This file is the list. "External" is [KaarelKurik/mandelbrot-mlc](https://github.com/KaarelKurik/mandelbrot-mlc) (Kurik), after the preprints of Jaswal.
`scripts/proof_size.lean` checks by name what a theorem uses; it refuses names that do not exist.

## 1. The two links of the necklace statement

`MlcUnconditional/Links.lean`: `statement_of_links : PrimitiveLink → SatelliteLink → Statement`. This implication contains no size estimate.

| Link | What the external estimate gives | What we need now | State |
|---|---|---|---|
| `PrimitiveLink` | every primitive copy is in a disc of radius `C · r(H)`, one `C` for all copies (`primitive_sizes₁`) | only for nests of the *core* with infinitely many primitive levels: `κ_n diam(K_{n+1})² ≤` area between the copies, with constants that depend on the nest, `∑ κ_n = ∞` | holds by the external estimate; open without it |
| `SatelliteLink` | at every record of the periods the next copy is in a disc of radius `C · r(H_n)`, with decay in the period (`sizeW`) | the same as above, for the satellite nests of the core with unbounded periods | holds by the external estimate; open without it |

The *core* are the nests that our own theorems do not treat: from some level on the periods are less than `B(n)` (`shrinks_of_level_bound`), and there are no long bounded windows (`shrinks_of_windows`).
Outside the core nothing is needed.

What was weakened: (1) only the core; (2) constants of the nest, which may tend to 0; (3) the area of everything between two copies in place of the area of one component; (4) the two estimates are apart, so that one of them can be replaced alone. In the external project they are one
package; `SizesApart.lean` is the text of its theorem `sizes₁`, cut in two.

**The two links as one statement: `CoreLink`** (`statement_of_coreLink : CoreLink → Statement`, no size estimate in it). For every nest of the core, from some level on, there are `κ_n ≥ 0` with `∑ κ_n = ∞` and

    κ_n · diam(K_{n+1})² ≤ area(K_n ∖ K_{n+2}).

This is all that is left to prove without the size estimates. It holds by the two external estimates (`coreLink`). `statement_iff_core`: the necklace statement is the same as the necklace statement for the core. After that the classical facts of section 3 still come from the external project.

**The same without the external project: `DetachedLink`** (`MlcUnconditional/Detached.lean`, which imports only `Mlc`). Every `c ∈ M` with an infinite tower of renormalizations has a nest of open pieces `P_n`, connected in `M`, with `κ_n · diam(P_{n+1})² ≤ area(P_n ∖ P_{n+2})` and
`∑ κ_n = ∞`. `locallyConnectedSpace_iff_detachedLink`: this is equivalent to MLC. So it is a target and not a smaller problem. Its use is that a proof can choose the pieces, and that a special case proved for it needs no line of the external project. The natural pieces are those of the puzzle in the
parameter plane at the renormalization levels.

**Pictures:** [`../necklace/links.pdf`](../necklace/links.pdf) (in Russian, 13 pages, `scripts/ns_links_figure.py`): the statement, each object of the inequalities in dimensions 2 and 3, commutative diagrams, the category, the comparison with the Grassmannian, the plan.

**The deepest statement behind the first link** is linear amplification, `Height.Theorem31`: `c₀ p / h − p ≤ 1/μ` for a primitive cycle of period `p` of a planar pair, with one constant `c₀` for all pairs. `primitiveLink_of_amplification : Height.Theorem31 → PrimitiveLink`
does not contain its proof (`MLC.theorem31_min`, in `proof_size.lean` as a watched name). The Mandelbrot set does not occur in it. For the second link the two steps are `FirstStepW` and `SecondStepW` (`Bd.Apart.record_of_steps`).

## 2. Links that are broken

| Fact | Before | Now |
|---|---|---|
| inequality of the strip at a repelling point | Yoccoz's inequality for rays (ours); Proposition 3.7 of the external proof for loops | `strip_inequality`: any entire function, any strip; no external module |
| one-sided inequality for parameters off `M` | a theorem of Levin, only cited | `one_sided_inequality`, `BrokenRays.lean`; no external module |
| fast levels of every type | size estimates | `finite_large`, `shrinks_of_level_bound`; no size estimate |

**What the comparison of the two proofs shows.** Both use one inequality: a strip of width `h` that is invariant under a shift by `T` gives `h |w|² ≤ 2π T Re L` for the logarithm `L` of the multiplier. For the rays `T = n log 2`, where `n` is the period of all levels before. In the external proof the polynomial is replaced near a small Julia set
by a map of the circle, and `T` is bounded by the length of a loop around the small Julia set, which does not contain `n`. So the general part is the strip, and it is ours now. The part that carries the information is the bound of the loop, and it is not general: it needs the whole
theory of the external proof for chains of satellite components.

## 3. Links that stay, and are not estimates of size

* Tuning maps, straightening, the theorems of McMullen, fibers, one period for the rays at a point: classical facts, proved in the external project. They contain Jaswal's results on nearly neutral cycles (`prop_9_2`), also in the theorems without size estimates.
* Rigidity of the satellite nests with bounded periods (`dlfib_of_wave`): an argument of Kurik.

**The hidden dependence is removed (2026-12-27).** `prop_9_2` (Jaswal, nearly neutral cycles) entered through two lemmas of the external project, `MilS.exists_sheet` and `LitRen.Words.word_of_par`. Now:

* `Transversality.lean`, `Neutral.sum_ne_zero`: the multiplier of a neutral cycle moves with the parameter (Douady and Hubbard; the proof by a quadratic differential that is its own push-forward is known, after Levin and Epstein). Only Mathlib.
* `NeutralCharts.lean`, `Neutral.exists_chart`: the parameter as an injective holomorphic function of the multiplier near a neutral cycle with multiplier `≠ 1`. Of the external project only definitions.
* `NeutralLemmas.lean`: the two lemmas with the same statements. `Transplant.lean`: the command `transplant*` copies the 472 declarations of the external project that depend on them; the kernel checks every copy. The copies of `M` are defined from there.

`scripts/proof_size.lean` confirms: `necklace_iff_locallyConnected`, `finite_large`, `statement_of_coreLink`, `locallyConnectedAt_or_hard` do not contain `Quad.prop_9_2` or `Quad.exists_rad_nine`. The necklace statement without hypotheses still does, through the size estimates.

**What a stricter search still finds.** Under `necklace_iff_locallyConnected` 19 declarations of the external project name a preprint of Jaswal in their documentation. Most are definitions or short classical lemmas (the length and area principle, rays at a parabolic point). One is more: `AMap.SatCore`, charts of satellite components with a margin that does not depend on the
period (Theorem 2.1 of the preprint on satellite nests); it enters through `Orbit.Mil00bL.full`, a fact on the critical orbit. All of them enter through the definition of the copies and the facts on them in `Copies.lean`.

**Copies in our own words: `NS ⇒ MLC` without anything external** (`OwnCopies.lean`, `locallyConnectedSpace_of_rayNecklace`). A copy is defined by rays (`RayCopy`, for every puzzle period: `exists_rayCopy`). The theorem uses 0 lines of the external project, also not its definitions. Open here: the comparison
with the copies `T`, and of course the shrinking itself.

**The converse, also without anything external** (`OwnConverse.lean`, `rayNecklace_iff_locallyConnected`): `NS by rays ⇔ MLC` with 0 lines of the external project. The definition of `RayCopy` has one more field than before, `rays : RayClosed W` (the domain contains whole parameter rays); `exists_rayCopy` gives it.
The proof does not use the root of a copy. The angles of the pieces on the critical orbit are unlinked and move by doubling, so the angles of a copy of period `q` are within `2^{-(q-1)}` of one of two angles (`Doubling.lean`, `RayCopy.exists_two_centers`; no hypothesis on `M`). With the continuous landing map the frontier of the copy is,
up to a finite set, in two small discs, and the copy is connected. Searched for laminations and unlinked sets of angles in Mathlib and Tau Ceti: nothing.

**Large copies, without anything external** (`GapCopies.lean`, `small_of_gap`; plan and proof: [`gap_copies.md`](gap_copies.md)). For the copies by rays: a copy of period `q ≥ Q(D, δ)` at `c` has diameter `< δ`, if `c` has no puzzle period between `D` and `q`. This contains `finite_large` (`D = 1`) and the fast levels, with 0 lines of the external project,
no tuning maps, and no difference between primitive and satellite copies. New tool: a deep parameter piece of a copy of period `q` contains no parameter ray of a period `< q` (`RayCopy.no_ray`).

**The core and the link by rays** (`RayCore.lean`). `RayCore c`: the puzzle periods of `c` have no bound, and for some `k` the next period after `p` is always `< coreQ p k`. Off the core `M` is locally connected (`locallyConnectedAt_of_not_core`), with 0 external lines. `RayCoreLink`: at every `c` of the core there are nested copies `K_n`, pieces `P_n` of them and
`κ_n ≥ 0`, `∑ κ_n = ∞`, with `κ_n · diam(K_{n+1})² ≤ area(cl P_n ∖ cl P_{n+2})`. **`locallyConnectedSpace_iff_rayCoreLink`**: equivalent to MLC, 0 external lines. For the area between the copies themselves only one direction is proved (`locallyConnectedAt_of_room`).
The core by rays is larger than the core of `CoreLink`: the satellite nests with long bounded windows are in it, because the rigidity theorem is not used. So the open part is now one statement in our own words, and Kurik's rigidity is a special case that can be proved separately (it would make the core smaller).
As a test: the statement follows from the external proof (`rayCoreLink` in `Links.lean`).

**The rigidity theorem is not needed as such** (`RayRings.lean`, plan: [`bounded_satellites.md`](bounded_satellites.md)). Rings of bounded energy between parameter pieces of copies give local connectivity directly (`locallyConnectedAt_of_rings`). `locallyConnectedSpace_iff_links`: MLC is `BoundedLink` (rings at the bounded types) and `UnboundedLink` (the rest of the core), 0 external lines.
What is still missing for the bounded types: the a priori bounds, and their transfer to the parameter plane with a constant that does not depend on the level.

**A consequence that MLC does not give** (`Decay.lean`): room with one constant at all levels gives geometric decay, `diam(K_n)² ≤ (1 + C) θⁿ diam(M)²`, `C = 2π/κ`, `θ = C/(1 + C)`.

Pictures of all dependencies: [`../necklace/dependencies.pdf`](../necklace/dependencies.pdf) (in Russian).

## 4. What was tried

**The owner's working hypothesis:** the last links are simple, and only hard to find, because the general theories offer too many variants. It is neither proved nor refuted. For it: both statements are short, and for the 250 primitive copies that were measured the ratio of the diameter to the
conformal radius is between 4.81 and 6.12. Against it: the two links give MLC at the parameters of the core, and before Jaswal only special cases were known on paper (section 4b). The number of lines of the existing proof is not an argument: it measures work, not difficulty. Each excluded variant makes the search smaller:

| Way | Result |
|---|---|
| compactness and the soft properties of the tuning maps | not enough: `Model.exists_model` |
| topological invariants of the limit `⋂ K_n` | not enough: the limit is always connected and without holes, its Čech cohomology is that of a point |
| Yoneda's lemma: maps `X → ⋂ K_n` in place of diameters | the same problem as rigidity (`shrinks_of_unique`); convenient, no new information |
| fast levels | works, for all nests outside the core |
| strip inequality, rays | a condition on deep levels; its range is not proved |
| linear amplification at the levels of one nest, with a constant of the nest | open |
| the hyperplane tangent to a hybrid class | open, see below |

**The size of the constant.** For the link any finite `C` is enough, also `C_n` that depends on the nest and the level with `∑ C_n^{-2} = ∞`. The value 4, which is exact for `M` itself, is too small: among the 250 measured primitive copies 68 have their tip farther than `4r` from the center, the
largest ratio is 4.174 (period 9, center `0.4130 + 0.1528i`; `scripts/ns_tip_ratio.py`, double precision). Working conjecture: `C = 5` holds for all primitive copies. Not proved, and a proof for 5 is not easier than for any other number.

### 4b. What the literature has for each link (search of 2026-12-27)

| Link | Special cases on paper | More general |
|---|---|---|
| primitive | bounded periods: Kahn (math/0609045); decorations: Kahn, Lyubich (math/0609046); molecules: Kahn, Lyubich (0712.2444); elephant eyes, `p = q + O(1)`: Kahn, Lyubich (2601.21905); parabolic tails: Kahn, Kapiamba, Lyubich (2606.27272, Theorems A and B) | the Covering Lemma has a new proof of 8 pages by hyperbolic area and Dirichlet energy: Drach (2611.17326). He believes that the argument extends to the Quasi-Additivity Law (his Remark 5) |
| satellite | bounded `q`: Dudko, Lyubich (2309.02107); `q` exponential in the period, for infinitely many levels: Levin (0710.4406); for towers of a fixed height near the parabolic parameters the limb has diameter comparable to `∏ q_n^{-2}`: Kapiamba (2401.00795, Theorem 1.3), the constant depends on the height | none found: Dudko's survey (2512.24171) has the unbounded case as the open Problem 4.3 |

**Prior work on the area argument** (cited in the preprint, after the criterion). Dudko's survey states as Conjecture 1.2 that `diam H` is uniformly comparable to `diam M_H`, and derives MLC from it by the sum of the areas. This is the argument of `Criterion.lean` with a uniform constant. What is ours is the weaker
hypothesis (constants of divergent sum, only for the core, only from some level on) and the Lean proof.

**The linear object** (the owner's question of 2026-12-27: what plays the role of the Grassmannian in Hatcher, *Vector Bundles and K-Theory*, Theorem 1.16). The maps with the dynamics of one parameter form a surface of codimension 1 in a space of maps that is locally linear (Lyubich). Its tangent
hyperplane is a point of a Grassmannian, `P(𝓑*)`. At a center `a` of period `p` it is the kernel of `ℓ(v) = ∑_{k<p} v(f^k(0)) / (f^k)'(a)`, and Lemma 10.2 of the external project gives the conformal radius of the component:
`1/r = 2 |(f^{p-1})'(a)|² |ℓ(1)|` (checked on 250 centers, relative error `3·10⁻¹⁰`). The formula sees the center only. What is missing is a bound for the angle between this hyperplane and the line `z² + c` that is the same at all points of a copy and at all levels.

## 5. The plan of the long proof

If there is no short proof, we build the long one (the owner's decision of 2026-12-27). Three places are open, everything between them is in Lean:

* **A2. Linear amplification.** First for nests with bounded primitive periods, where Kahn has a proof on paper (math/0609045), then for a constant of the nest and infinitely many levels. The derivation from it to the size is written for one constant for all pairs; it has to be weakened too.
* **B2. The length of the loop at a record of the periods**, with a bound that does not depend on the level.
* **B3. The sibling ray** for small rotation numbers, the second step of Jaswal.

Success in all three is a new proof of MLC at the core. There is no guarantee.

## 6. Check by a comparator

`lake comparator` checks that `NsSolution.lean` proves exactly the statements of `NsChallenge.lean`, which imports only Mathlib, with the three standard axioms (`comparator.json`); accepted by the kernel of Lean on 2026-12-27 (11 minutes), the other two kernels were not run. It holds MLC, the strip inequality and the model. The necklace statement is not there yet: it needs a definition of
the little copies in the words of Mathlib.

## 7. Next

1. **Away from the external project:** take the first special case on paper (section 4b) as a nest for `DetachedLink`. The shortest entrance is the Covering Lemma in the form of Drach, with the plan [`covering_lemma.md`](covering_lemma.md); its first step, Hardy's inequality, is in Lean.
2. `SatelliteLink` in the range `q (p/q)² ≥ C N²`: [`explicit_growth.md`](explicit_growth.md). Step 2 there is now proved on the boundary rays; steps 3 and 4 are open.
3. State the bound of the loop as a hypothesis of its own, in place of `sizeW`: the smallest statement on loops that gives `SatelliteLink`. This is the next place where the link can become weaker.
4. Find where `prop_9_2` enters the classical facts, and whether the statements that we use need it.
