# The bounded types, without the rigidity theorem of the external project

**The task (the owner, 2026-12-27):** the satellite nests of bounded relative periods, with nothing of Kurik's code and Jaswal's results. On paper the theorem is due to Dudko and Lyubich ([2309.02107](https://arxiv.org/abs/2309.02107)); before that it was open for general bounded satellite types. **No promise is made.**

## What the external proof does (`dlfib_of_wave`, 119135 lines with everything it uses)

| Part | Statement | Lines that only this part uses (of the six) |
|---|---|---|
| growth | the widths at the level `l` are at most `2π Δ^l` | 891 |
| towers | the annular covers of depth `m` exist | 109 |
| count | few leaves escape, on average; after Jaswal (`countGoal_53`) | 6103 |
| alignment | a wide canonical rectangle between two neighbouring flowers lifts in a controlled way (`Nc.al`) | 13442 |
| waves | such a rectangle makes the width at the level before or after much larger (`waveBd`) | 14510 |
| two parameters | with bounded widths, two parameters in the same copies are equal (`partB'`) | 19746 |

The first five give **a priori bounds**: the widths of the complement of the small Julia sets are bounded at all levels, by a constant of the bound `b` for the relative periods. A constant that does not depend on the level is the whole difficulty.

## What we have, by rays (`RayRings.lean`, 0 external lines)

* `RayRings c`: rings between nested parameter pieces of copies at `c`, given by functions of energy `≤ E_n` with `∑ 1/E_n = ∞`. **`locallyConnectedAt_of_rings`**: then `M` is locally connected at `c`. This has the place of the last part of the table, and it is short, because it works in the parameter plane from the start.
* `BoundedLink`: rings at the parameters of bounded type (primitive and satellite levels). `UnboundedLink`: the same at the other parameters of the core. **`locallyConnectedSpace_iff_links`**: together they are equivalent to MLC.

So two things are left for the bounded types:

* **(A) The bounds in the dynamical plane**: functions `φ_n`, `1` on the small Julia set of the level `n + 1` and `0` off a neighbourhood of it that does not meet the others, of energy `≤ E(b)`. For bounded primitive types: Kahn (math/0609045), with the Covering Lemma (`covering_lemma.md`). For satellite types: Dudko and Lyubich. Nothing of (A) is in our library.
* **(B) The transfer to the parameter plane with a constant that does not depend on the level.** `ParaFamily.energy_bound` gives a constant for one compact region of the moving plane, so for one level. At the level `n` the region is as small as the small Julia set, and its motion with the parameter has to be compared with the motion of the critical value. The usual tool
  is a holomorphic motion over the parameter domain of the level (the λ-lemma). Not in our library.

(A) without (B), or (B) without (A), proves nothing about `M`.

## The programme: Dudko and Lyubich, stage by stage

**The owner's decision (2026-12-27): it need not be done in one go; if necessary we reproduce the whole paper.** The paper has 41 pages (read on 2026-12-27: the introduction, all statements, the proofs of 2.7 and 7.1, the beginning of 7.2; the other proofs are not read yet). It proves the bounds for *all* bounded types, primitive and satellite together, so it gives (A) for `BoundedLink` in full.

| Stage | In the paper | What it needs | State |
|---|---|---|---|
| 1 | Theorem 7.1, the record argument | sequences only | **Lean**. It was in `Mlc` before: `aPrioriBounds_of_expGrowth` (`Mlc/Research/RecordArgument.lean`), `aPrioriBounds_of_pullOff_expGrowth` (`Wave/WG1PullOff.lean`). `MlcUnconditional/RecordArgument.lean` adds the third alternative (level `n - 1`) and the bound that does not depend on the sequence |
| 2 | §3.2, 3.3.7: rectangles, series law, Grötzsch, widths under coverings | extremal length of families of curves | **Lean**: the laws were in `Mlc` (see the inventory); new: `ArcWidth.lean`, `width_eq_of_conformal`, `width_le_of_map` (degree `d`), `four_mul_width_le`, `width_le_of_crossing` |
| 3 | §5: Wave Lemma (Lemmas 5.1, 5.2) | stage 2, coverings of annuli | **the analytic and topological part in Lean**: `WaveLemma.lean`, `wave_lemma`; Lemma 5.2 in `ArcWidth.lean`, `width_wave_le`. The hypothesis `Lift` for a tree in the whole plane: `WavePlane.lean`, `exists_lift`, `width_above_le_of_plane` (bound `56 D + 3`). For a disc `V`: `WaveDisc.lean`, `width_above_le_of_disc` (bound `56 D / h + 3 h`), from the round coordinates of the two rings. The cover of a ring is a strip: `RingCover.lean`, `exists_strip`. **From the dynamics**: `WaveCovering.lean`, `exists_ringSystem`, `RingSystem.width_above_le`: an iterate that is a covering of degree at most `D` between the rings gives `56 D / h + 3 h`, with no coordinates given. The angles: `SideMap.lean`, `RingSystem.width_above_le_of_petals`. Open: that the petals of the invariant trees have the two free parts, by rays |
| 4 | §3.3.4, Theorem 3.1: the thin-thick decomposition | hyperbolic geometry of a sphere with holes; the notes in Kurik's project avoid part of it by universal covers of annuli. The largest analytic stage | the marked line is in **Lean** (`MarkedLine.lean`, `thin_thick`, after [2601.21905](https://arxiv.org/abs/2601.21905), Theorem 3.7); **for holes in the plane, by pairs of holes, in Lean** (`ThinThick.lean`: `card_wide_le`, `width_hole_le`, `exists_wide_pair`, with an absolute factor `10`), by disjoint representatives of wide families and a linear bound for disjoint bridges, without hyperbolic geometry; the arcs from a hole to itself, sorted by the set of the holes they enclose, are in **Lean** too (`LocalWidth.lean`, `exists_wide_class`, factor `12`); homotopy classes have embedded disjoint cores in every covering with marked intervals (`SurfaceCores.lean`); plane domains with at least three holes have this covering (`HoleMarks.lean`, `exists_markedCover`); simple paths between holes belong to classes of pairs of intervals (`PathLift.lean`, `mem_classArcs_of_path`); open: that a class by holes that is wide contains a wide homotopy class. Sources and the next steps: [`literature_gaps.md`](literature_gaps.md) |
| 5 | §2.2-2.4: bushes, arc diagrams, alignment with the Hubbard continuum, expansivity (Lemmas 2.1-2.6) | topology of arcs in a plane domain up to homotopy; our puzzle by rays may replace the Hubbard continuum. The largest combinatorial stage | open |
| 6 | §3.4, 3.5: ψ•-quadratic-like maps and their renormalization | Riemann surfaces over the plane, or universal covers | the annular covers of plane domains are in **Lean** (`AnnularCover.lean`); open: the lifts of the iterates to them |
| 7 | Theorem 4.1 (with the Covering Lemma of Kahn and Lyubich) | stages 2, 4, 5, 6; `covering_lemma.md`, step 5b | open; in **Lean**: the Covering Lemma for proper maps of discs and the Quasi-Additivity Law in discs (`CoveringDomains.lean`), the inverse branches in the covering half plane (`InverseBranches.lean`). The plan for the alignment is in [`literature_gaps.md`](literature_gaps.md), "Second review" |
| 8 | Theorem 6.1 | stages 2, 3, 5, 6 | open |
| 9 | Proposition 2.7, the growth `W = O(Δⁿ)` | quasiconformal conjugacies and the straightening theorem. The owner's port of the measurable Riemann mapping theorem has Lean and Mathlib `v4.36.0`, as here (checked on 2026-12-28); **the owner decided on 2026-12-28 to use it.** It cannot be a second package now: the external project carries its own copy of the same code of Li and Luo under the same module names. The definitions and the three theorems have the same text in both copies (compared on 2026-12-28), and a test file compiles with either. So: import `NoWanderingDomains.*` as it is found now, **only modules that the owner's port has too** (not `ForMLC`, not `QC/Calculus/WeylLocal`), and change the `require` in `lakefile.lean` to the port when the external project is removed. No source changes then. The bound on a level from a ring is in Lean: `mul_height_le` | **the straightening theorem in Lean** (`Straightening.lean`, `exists_straightening`, on the ported measurable Riemann mapping theorem): the bound of the dilatation depends only on the modulus. For quadratic-like maps: `exists_hybrid` (`QuadraticModel.lean`). **The growth** `Δⁿ E₀` under uniform hypotheses on the first level: `exists_growth` (`LevelGrowth.lean`). Open: see "Growth" below |
| 10 | Theorem 7.2: from bushes to the small Julia sets | stages 2 to 8 | open |
| 11 | In place of the Rigidity Theorem of Lyubich, which the paper cites: (B), the transfer to the parameter plane, then `locallyConnectedAt_of_rings` | see below | `locallyConnectedAt_of_rings` is in **Lean**; (B) is open |

Stage 1 is stated with the three alternatives of Theorems 4.1 and 6.1 as hypotheses, so it fixes what stages 7 and 8 have to give: a large width `w n` forces `w (n - N) ≥ 2 w n`, or `w (n - 1) ≥ C w n`, or `w (n + 1) ≥ C w n`, with `C > Δ`.

### The Wave Lemma: what is proved, and how it differs from the paper

The universal cover of `V ∖ T` is a strip `0 < im z < h`. An arc above a side `(a, b)` is a connected set, closed in the half plane, that separates the points near `(a, b)` from the upper part (`IsAbove`). An iterate gives a conformal map `F` of a domain `Ω` onto the strip (`Lift`). `wave_lemma`: the arcs above each side have width at most
`2 (A / κ² + 3 κ)`, with `A ≤ 7 D h` for an iterate of degree `D` and `κ < h`. With `κ = h / 2`: at most `56 D / h + 3 h`, and `1 / h` is the width of `V ∖ T`.

* No arcs are removed at the ends of a family, and there is no logarithm of the degree. Arcs above an interval longer than a period are few because the strip is low (`width_le_of_covers`).
* The largest width is estimated at once, in place of the factor `4/3` at every step. If an arc contains two disjoint arcs, `4 W ≤ W₁ + W₂` (`four_mul_width_le`), with no condition on the regions.
* The topology is one lemma: a closed separating set contains a connected one (`exists_connected_separator`). Prime ends are not used.
* **The lift in the plane** (`WavePlane.lean`). After `z ↦ 1/z` the complements of `T ∋ 0` and of `f⁻¹(T)` are conformal discs, `f` is `s ↦ s^D` between them, and the inclusion is an injective holomorphic `θ` of the disc into itself with `θ(0) = 0`. The lift is `G w = w/D + log(θ(s)/s)/2πi`, `s = exp(2πi w/D)`. No universal cover has to be constructed.
  `exists_discMap_of_subset`: `θ` exists for all compact connected full `T ⊆ T'` with `0 ∈ T`.
* **From the dynamics** (`RingCover.lean`, `CoverLift.lean`, `RingEnds.lean`, `RingSystem.lean`, `WaveCovering.lean`). `𝔻 ∖ H` and `𝔻 ∖ H'` are `V ∖ T` and `V' ∖ T'` in the coordinates of the complements.
  1. The cover of a ring is simply connected and is a strip with the deck transformation `w ↦ w + 1` (`exists_strip`).
  2. An iterate `q : 𝔻 ∖ H' → 𝔻 ∖ H`, a covering of finite degree, lifts to a conformal map of the covers with `Q (z + 1) = Q z + n`, and `|n|` is at most the degree (`exists_cover_lift`, `natAbs_le_encard`). No statement `s ↦ s^D` is needed.
  3. The height of the strip coordinate tends to `0` at the circle and to `h` at `H` (`exists_low`, by the slope of the mean height; `exists_high`, by the winding number of a level curve).
  4. So the height after the iterate is a continuous function on the plane (`continuous_level`), its upper part is connected, and `ψ ∘ J ∘ φ⁻¹` gives the `Lift` (`RingSystem.exists_lift`).
* **To do:** for each side the two parts that are mapped to sides whose hull is at least one period long (`land₁`, `land₂`, `hull` in `RingSystem.width_above_le`): a statement on angles.
  Also to do, and not deep: that `f⁻¹` of a disc and a tree gives the hypotheses of `exists_ringSystem` (proper, no critical values in `V ∖ T`).
  The shape of this statement is known (**[K]**, `DL-waves.md`, 2.8): on a petal `Q` with `f^N(Q) = Q` the map acts on the prime ends as `x ↦ 4x`, the attaching points are `{0}` or `{0, 1/2}`, and each side contains two intervals that are mapped onto the same side. In `width_above_le` this is `α = β = id` with integers `s ≠ t`, so the hull is at least one period.
  **In Lean** (`BoundaryReflection.lean`, `SideMap.lean`): on an interval of the line at which nothing of the larger tree is attached the iterate has boundary values, a strictly increasing continuous function (`exists_side_map`; the reflection needs only that the height tends to `0`); a part whose boundary values have the ends `a + k`, `b + k` satisfies `land` (`FreePart.land`); with two such parts for different integers the lemma holds (`width_above_le_of_petals`). **Left:** the free parts for the petals, from the rays at the attaching points: (i) nothing is attached between them, (ii) the ends.
* **Annular covers** (`DiscCovering.lean`, `AnnularCover.lean`). A bounded plane domain is covered by the disc (Koebe's square roots, with a minimum of `|P'(0)|`); its deck transformations; for a loop around a point outside the domain the covering by a strip or a half plane with `p (w + 1) = p w`. The width of a level is `1 / h`. A ring around the same loop has at most the modulus `h` (`mul_height_le`).
* **The levels** (`Levels.lean`). For a puzzle period `q` there is a quadratic-like restriction `g` of `f_c^q`; the cycle of its filled Julia set is compact, invariant and contains the critical orbit, so `f_c^N` is a covering over its complement for every `N` (`isCoveringMapOn_compl_cycle`), of degree at most `2^N`. This is the hypothesis on `q` in `exists_ringSystem`, before the choice of `V` and of the tree.
* **The series law has no loss** (`width_series_le`, `groetzsch_step` in `ArcWidth.lean`): the maximum of the two metrics makes disjoint supports unnecessary, so (6.3) of the paper holds with `C_δ = (1 - δ) / δ`. The external project proves it with a factor `1 / (100 δ)` (S1 in its list).

### Growth: `w_n ≤ C Δⁿ` (stage 9, started on 2026-12-28)

* **In Lean**, 0 lines of Kurik's own code: `BeltramiLocal.lean` (maps with the same coefficient on an open set; Weyl's lemma is from Tau Ceti), `InvariantCoefficient.lean` (`exists_invariant`, `exists_conjugacy`), `QcDiffeo.lean` (`exists_extension`: a univalent map of `|z| < R`, `R > 1`, agrees on the unit disc with a diffeomorphism of the plane, dilatation bounded by a function of `R`; explicit formula and Koebe's theorems, no holomorphic motions), `Straightening.lean` (**`exists_straightening`**).
* **[K]** From the notes of the external project: the model `Q = L²` with at most one visit, the affine involution (`Straightening-proof.md`, 3.2, 3.4), and the argument for the growth (`DL-frame.md`, 2).
* **Quadratic-like maps** (`QuadraticModel.lean`, `exists_hybrid`): `g` with a critical point is `t ↦ t²` in conformal coordinates, from the degree alone (no Riemann-Hurwitz). The conjugacy holds on a set `D` that is mapped onto a neighbourhood of `{G_c < t₀}`, `t₀ = t₀(ρ)` (`StraighteningLevel.lean`, by equicontinuity).
* **Energies in place of widths of rings** (`EnergyTransport.lean`): `CapLt K O E`, a smooth cut-off function for `K ⊆ O` of energy less than `E`. Quasiconformal maps multiply `E` by at most `(1 + k) / (1 - k)`, conformal maps do not change it.
* **The induction** (own; no stretch in the Böttcher coordinate is needed, so nothing is glued along a Julia set). Statement `P(c, m, E)`: `f_c^{Q_m}` has a quadratic-like restriction `g` with `cod ⊆ {G_c < 1}`, `0 ∈ filled`, and `CapLt filled cod E`. Let `g₁` be the restriction at the first level with `cod ⊆ {G_c < 1}` and `|u| < ρ` on its domain, and `c'` its straightening. From `P(c', m, E)`: pull back by `g^j` with `2^{-j} ≤ t₀(ρ)`, so
  the range is in `{G_{c'} < t₀}` and the energy is `2^j E`; then transport by the conjugacy. This gives `P(c, m + 1, Δ E)`, `Δ = 2^j (1 + k) / (1 - k)`, which depends on `ρ` only. So `E_n ≤ E_0 Δⁿ`.
* **The induction is in Lean** (`LevelGrowth.lean`): `exists_step`, **`exists_growth`**. Hypotheses: a set `S` of parameters; every `c ∈ S` has a first level `FirstLevel ρ c q V₁ u` with one `ρ`; and every straightening of it is in `S`. Conclusion: at the level `n` the energy is less than `Δⁿ E₀`, with `Δ, E₀` that depend only on `ρ`. The level is described by a thickening (`Thickening` in `Mlc`), so no degree has to be transported by the conjugacy.
* **The type is preserved** (`BoundedChains.lean`): `Chain b c p V` are nested thickenings for periods `p 0 ∣ p 1 ∣ ⋯` with quotients in `[2, b]`, whose images do not cut the small Julia sets (`simple`; corrected on 2026-12-28: the first version admitted the crossed renormalizations of McMullen, for which `UniformFirstLevels` is probably false, as they seem to accumulate at `1/4`); **`Chain.straighten`**: the straightening of the first level has a chain of the same type. So `exists_growth_of_chains`: the growth holds for all chains of the type `b`, if `UniformFirstLevels b`. No rays are used.
* **Tame parameters** (`TameTypes.lean`): `Tame b ρ c`, all successive straightenings have a first level of period at most `b` with one bound `ρ`. `exists_growth_of_tame`: the growth holds for them with no compactness. `locallyConnectedSpace_iff_tame_wild`: `TameLink ∧ WildLink ⇔ MLC`. This holds for every division of the parameters, so it only moves the difficulty: the next stages can now work with a fixed `ρ`, and the question which parameters are tame is separate. It is not proved that there are tame parameters.
* **Widths and energies** (`RingEnergy.lean`): `inv_height_le_energy`, the width `1 / h` of a ring is at most the energy of every cut-off function in it.
* **Left:**
  1. **The bounded types are tame**: `UniformFirstLevels b` and the passage from rays to chains. The plan, on paper only: let `c_k → c₀` have first levels of one period `q`, and let `α'_k` be the fixed point of `f^q` in the small Julia set. Its combinatorial rotation number has a denominator of at most `b`, since the next period is bounded. If `c₀` is the root of the copy, the multiplier of `α'_k` tends to `1`, and by the inequality of Pommerenke, Levin and Yoccoz
     the denominators tend to infinity. This excludes roots of primitive and satellite copies in the same way. Also to exclude: limits at which the critical orbit falls on a repelling cycle (the tips). Then the thickening of `c₀` works near `c₀`. Needed: rays at `α'_k`, that is the connection of thickenings with rays.
  2. A tame family needs in addition that the second levels are separated (`TameFamily.next`). For the bounded types this is the same compactness.
* **The annular covers** (`LevelCovers.lean`): `exists_annular_cover_of_ring`, and **`exists_level_covers`**: for a tame family with separated second levels the annular cover of `levelDomain c p m U V₂` around the small Julia set has width at most `Δⁿ E₀`. `levelDomain` is `{G_c < 1}` without the small Julia set of the level and without the images of the small Julia set of the next level that are not in it. This is Proposition 2.7 for such families; what is left of stage 9 is that the bounded types are in one.
* **The rings of the levels** (`LevelRings.lean`): `Thick.exists_ring` (the inner set is a sublevel set of the Green function of the straightening; its ring is connected by a collar) and `Thick.exists_ring_width`.
* **Part (II) of Proposition 2.7** (`SeparatedLevels.lean`): `exists_separated_growth`, **`exists_separated_rings`**. At satellite levels the small Julia sets of one level touch, so the range avoids the images of the small Julia set of the *next* level.

### Choices for the next stages (2026-12-27)

The notes of the external project on this paper were read (`DL-frame.md`, `DL-waves.md` in its `notes-review/`). Ideas taken from there are marked **[K]**; no code is used.

* **[K] One plane, all levels.** The width of the level `k` is the width of the annular cover of `V ∖ ⋃ B_i^{[k]}` at the bush of `0`, `V = {G_c < 1}`. The iterated ψ•-renormalizations are not needed for the bounds: go back a bounded number of levels in annular covers. So stage 6 can be replaced by covers of plane domains.
* **[K] The argument with neighbouring levels.** Theorem 7.1 needs the alternative at the level `n - 1`, which the paper does not discuss; our `eventually_le_of_records` has it.
* **[K] Stage 10 is not needed**, if the last step uses the widths only.
* **Our own: no annular covers either.** An arc `M` from a bush `B` in `V ∖ ⋃ B_i` is *trivial* if the full hull of `M ∪ B` meets no other bush and not the boundary of `V`. For embedded arcs this is triviality up to homotopy. If the hull of `f(M) ∪ f(B)` is of this kind, it lifts, so nontrivial arcs have nontrivial images. The width of the
  nontrivial arcs would then replace the width of the cover, and the language is again that of separating sets. To be checked before use: that this width is comparable to that of the cover, and that it can be compared at two levels.
* **Stage 11, a second way.** All parameters in the intersection of a nest of copies have the same periods, so the same bounds. If bounds make them quasiconformally conjugate, the intersection is one class, open or one point, and it is compact and not open. This needs the measurable Riemann mapping theorem (the owner's port), but no transfer of annuli and no theorem on line fields. To be compared
  in length with (B).

### Inventory: what `Mlc` already has for the stages (searched on 2026-12-27)

| Stage | Files |
|---|---|
| 2 | `Mlc/Research/ExtremalLength.lean` (monotone, series, parallel, degree), `RectangleModulus.lean`, `AnnulusModulus.lean`, `NestModulus.lean`, `QuasiInvariance.lean`; `Mlc/Foundations/FFormWidth.lean` (metrics, subadditivity), `FQcCurve.lean`, `FQcCrossing.lean`, `FQcRect.lean`, `FQcAnnulusComparison.lean` (curves, holomorphic maps with bounded multiplicity), `FFormArea.lean` |
| 3 | `Wave/WD2Series.lean`, `WD2Harmonic.lean` (arithmetic of a step), `FIllWave.lean` (two readings of the statement of the lemma) |
| 4, 7 | `Wave/WD1*` (harmonic sums, planar and parallel arcs, for the Quasi-Additivity Law) |
| 5 | `Wave/WG1Flower.lean`, `WG1Transform.lean` (degrees and critical visits) |
| 8 | `Wave/WG1Grotzsch.lean` (`width_purple_ge`, `cDelta`: the step (6.3)) |
| 9 | `Wave/WTCDilatation.lean`, `WTCGroupoid.lean` (dilatations multiply), `WVTBeau.lean` |
| prime ends, crosscuts | Tau Ceti, `Analysis/Complex/Conformal/PrimeEnd`, `Crosscut`; `Analysis/Complex/PlaneSeparation` |

### (B) without the dynamical plane: lemniscates

`Lemniscates.lean`: the rings can be taken between level sets of holomorphic functions of the parameter, and the constant is the degree (`locallyConnectedAt_of_lemniscates`, 0 external lines). The first candidate for the functions **does not work** (`scripts/lemniscates.py`, 2026-12-27): for `G_q(x) = f_x^q(0) (f_x^{q-1})'(x)` the component of the sublevel set at `c` has the full degree `2^q - 1` for `q ≤ 4`, because `|G_q|` is small in the hyperbolic components.
A function that works has to be large on a curve that crosses the main component of the copy before.

## Next

1. The rest of stage 3, the last item of the list above: the angles of the sides. Our puzzle by rays should give them.
2. The test of the trivial arcs by hulls ("Choices"): one comparison of widths at two levels, in Lean.
3. Stage 8 from stages 2 and 3, on paper first: which parts of §6 are again statements on arcs that separate.
4. For stages 4 to 6: what each use of them needs, in the language of separating sets, before any of it is written in Lean.

**Stop rule:** at the end of each session this table is brought up to date. If a stage is not closed in five sessions, write here why, and tell the owner.
