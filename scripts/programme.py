"""The programme of Dudko's Problems 4.3 and 4.4 as a tree of lemmas.

`Mlc/ProgrammeRoot.lean` states the lemmas as the fields of one structure,
`MLC.Research.ProgrammeInput`, and proves in Lean that they imply `RootInput`. This
module is the catalogue of the lemmas for the dependency graph and the progress report:
the parameter classes, the lemmas that each class needs, their sources and their status.
A lemma is proved when the theorem named in `proof` exists in the Lean sources; until then
it is open, a field of the structure. A lemma is reduced when the theorem named in `reduction`
derives it from a geometric statement about the level sets of the dictionary, which is
itself open; the lemma stays a field.

The classes and the weights are research-management priors, frozen between progress
baselines. The weights are equal: no class is claimed to be larger than another. A class
is certified by the proofs of all its lemmas; the proof of one lemma already reduces the
uncertainty of every class that needs it, by its share of the class.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

PROGRAMME_ROOT = "MLC.mlc_of_programme"
SHARPNESS_ROOT = "MLC.Research.WidthTower.uniformities_necessary"
GROTZSCH_ROOT = "MLC.Research.extWidth_ge_of_series"
PARALLEL_ROOT = "MLC.Research.extWidth_parallel_finset"
PULLBACK_ROOT = "MLC.Research.extWidth_pullback_le"
# The results of Mlc/Research/TailInvariance.lean that no other result uses.
TAIL_ROOTS = (
    "MLC.Research.WidthTower.lemmas_shift_iff",
    "MLC.Research.WidthTower.aPrioriBounds_of_shift_tails",
    "MLC.Research.WidthTower.shift_shift",
)
# The results of Mlc/Research/AnnulusModulus.lean that no other result uses.
ANNULUS_ROOTS = (
    "MLC.Research.extLength_radialFamily_mul_circleFamily",
    "MLC.Research.extLength_circleFamily_eq_extWidth_radialFamily",
    "MLC.Research.extLength_radialFamily_add_le",
)
# The results of Mlc/Research/RectangleModulus.lean that no other result uses.
RECTANGLE_ROOTS = (
    "MLC.Research.extWidth_horizFamily",
)
# The results of Mlc/Research/NestModulus.lean, PhaseParameter.lean, DivergentNest.lean and
# VirtualNest.lean that no other result uses.
NEST_ROOTS = (
    "MLC.Research.Geometry.transfer_iff_phaseParameter",
    "MLC.Research.Geometry.virtualTransfer_iff_virtualNest",
    "MLC.Research.nonempty_parameterRealization_concentric",
    "MLC.Research.ConnectedNest.sum_extWidth_loops_le_coarse",
    "MLC.Research.extWidth_loopFamily_round",
    "MLC.Research.ConnectedNest.shrinks_of_scale_law",
    "MLC.Research.realization_sandwich",
    "MLC.Research.nonempty_parameterRealization_of_interior",
    "MLC.Quadratic.mandelbrot_real_slice",
    "MLC.Research.RayBridge.mem_mandelbrot_iff_not_tendsto",
    "MLC.Research.RayBridge.isConnected_mandelbrot_via_ray",
    "MLC.Research.RayBridge.isConnected_compl_mandelbrot_via_ray",
    "MLC.Research.RayBridge.mlc_iff_multibrot",
    "MLC.Quadratic.isConnected_halfLimb",
    "MLC.Quadratic.locallyConnectedAt_of_shrinking_wakes",
    "MLC.Quadratic.third_rays_land_at_fixed_point_real",
    "MLC.Quadratic.rayAccum_sixth_cases",
    "MLC.Quadratic.rayAccum_quarter_cases",
    "MLC.Quadratic.rayAccum_one_twelfth_cases",
    "MLC.Quadratic.rayAccum_five_twelfths_cases",
    "MLC.Quadratic.real_five_twelfths_landing",
    "MLC.Quadratic.quarter_not_mem_rayAccum_sixth",
    "MLC.Quadratic.quarter_not_mem_rayAccum_one_twelfth",
    "MLC.Quadratic.quarter_not_mem_rayAccum_five_twelfths",
    "MLC.Quadratic.rayAccum_quarter_cases'",
    "MLC.Quadratic.rayAccum_sixth_cases'",
    "MLC.Quadratic.rayAccum_one_twelfth_cases'",
    "MLC.Quadratic.rayAccum_five_twelfths_cases'",
    "MLC.Quadratic.five_twelfths_lands_real",
    "MLC.Quadratic.exists_third_rays_data_second_wake",
    "MLC.Quadratic.sideData_of_sideIn",
    "MLC.Quadratic.finite_misiurewiczTail",
    "MLC.Quadratic.two_mul_thetaN_sub",
    "MLC.Quadratic.exists_tipWakes",
    "MLC.Quadratic.locallyConnectedAt_neg_two",
    "MLC.Quadratic.exists_tipApprox",
    "MLC.Quadratic.nonempty_parameterRealization_neg_two",
    "MLC.Quadratic.sevenths_land_at_fixed_point",
    "MLC.Quadratic.sixth_pairs_land_of_mem_wake",
    "MLC.Quadratic.locallyConnectedAt_I",
    "MLC.Quadratic.locallyConnectedAt_neg_I",
    "MLC.Quadratic.nonempty_parameterRealization_I",
    "MLC.Quadratic.nonempty_parameterRealization_neg_I",
    "MLC.Quadratic.locallyConnectedAt_dyadic",
    "MLC.Quadratic.infinite_setOf_parameterRealization",
    "MLC.Quadratic.nonempty_parameterRealization_tip",
    "MLC.Quadratic.nonempty_parameterRealization_sixth",
    "MLC.Quadratic.exists_branch_point",
    "MLC.Quadratic.nonempty_parameterRealization_x1",
    "MLC.Quadratic.nonempty_parameterRealization_misiurewicz",
    "MLC.Quadratic.nonempty_parameterRealization_of_paraRay",
    "MLC.Quadratic.nonempty_parameterRealization_of_falls_repelling",
    "MLC.Quadratic.nonempty_parameterRealization_cardioid_irrational",
    "MLC.Quadratic.yoccoz_inequality",
    "MLC.Quadratic.paramOfMultiplier_mem",
    "MLC.Quadratic.continuous_cardioidMap",
    "MLC.Quadratic.cardioidMap_eventually_eq",
    "MLC.Quadratic.norm_cardioidMap_le",
    "MLC.Quadratic.nonempty_parameterRealization_quarter",
    "MLC.Quadratic.nonempty_parameterRealization_cardioid_root",
    "MLC.Quadratic.nonempty_parameterRealization_of_multiplier_ne_one",
    "MLC.Quadratic.exists_landing_repelling_of_preperiodic",
    "MLC.Quadratic.nonempty_parameterRealization_neg_seven_quarters",
    "MLC.Quadratic.infinite_real_primitive",
    "MLC.Quadratic.infinite_complex_primitive",
    "MLC.Quadratic.exists_charPair",
    "MLC.Quadratic.sameHalf_of_side",
    "MLC.Quadratic.not_mem_wake_of_parabolic",
    "MLC.Quadratic.exists_wake_of_landing_pair",
    "MLC.Quadratic.OddPull.exists_roots",
    "MLC.Quadratic.nonempty_parameterRealization_thirteen",
    "MLC.Quadratic.nonempty_parameterRealization_of_separated",
    "MLC.Quadratic.nonempty_parameterRealization_of_indifferent_cycle",
    "MLC.Quadratic.yoccozParam_neg_two",
    "MLC.Quadratic.not_countable_real_parameterRealization",
    "MLC.Quadratic.RaySystem.unique",
    "MLC.Quadratic.RaySystem.green_alpha",
    "MLC.Quadratic.RaySystem.stable_pattern",
    "MLC.Quadratic.exists_raySystem",
    "MLC.Quadratic.RaySystem.exists_ray_point",
    "MLC.Quadratic.RaySystem.mem_piece_congr",
    "MLC.Quadratic.exists_domain_of_raySystem",
    "MLC.Quadratic.nonempty_parameterRealization_of_rays",
    "MLC.Quadratic.exists_domain_of_preperiodic",
    "MLC.Quadratic.RaySystem.repelling_tail",
    "MLC.Quadratic.nonempty_parameterRealization_of_preperiodic_rays",
    "MLC.Quadratic.nonempty_parameterRealization_of_not_recurrent_preperiodic_rays",
    "MLC.Quadratic.allCyclesRepelling_of_preperiodic_rays",
    "MLC.Quadratic.Star.eventually_not_mem_piece",
    "MLC.Quadratic.AlphaPair.encard_paraPiece_le_critCount",
    "MLC.Quadratic.AlphaPair.exists_energy_bound_compact",
    "MLC.Quadratic.AlphaPair.not_touch_of_inner",
    "MLC.Quadratic.exists_threeTip_parameterRealization",
    "MLC.Quadratic.not_countable_renormalizable_parameterRealization",
    "MLC.Quadratic.not_countable_two_parameterRealization",
    "MLC.Quadratic.nonempty_parameterRealization_of_not_realRenormalizable",
    "MLC.Quadratic.not_realRenormalizable_neg_two",
    "MLC.Quadratic.nonempty_parameterRealization_of_realFinitelyRenormalizable",
    "MLC.Quadratic.realFinitelyRenormalizable_of_falls",
    "MLC.Quadratic.nonempty_parameterRealization_of_periodic_rays_not_recurrent",
    "MLC.Quadratic.nonempty_parameterRealization_of_not_alphaRenormalizable",
    "MLC.Quadratic.nonempty_parameterRealization_of_yoccoz_puzzle",
    "MLC.Quadratic.not_alphaRenormalizable_neg_two",
    "MLC.Quadratic.nonempty_parameterRealization_of_raySeparable",
    "MLC.Quadratic.nonempty_parameterRealization_of_separating_preperiodic_rays",
    "MLC.Quadratic.raySeparable_neg_two",
    "MLC.Quadratic.nonempty_parameterRealization_of_puzzlePeriods_le",
    "MLC.Quadratic.puzzlePeriod_le_of_falls",
    "MLC.Quadratic.nonempty_parameterRealization_of_renormPeriods_le",
    "MLC.Quadratic.thickening_one",
    "MLC.Quadratic.PuzzlePeriod.renormPeriod",
    "MLC.Quadratic.nonempty_parameterRealization_of_isEmpty_tower",
    "MLC.Quadratic.isEmpty_tower_of_falls",
    "MLC.Quadratic.locallyConnectedSpace_iff_missingPart",
    "MLC.Quadratic.not_infinitelyRenormalizable_of_renormPeriods_le",
    "MLC.Quadratic.renormPeriod_neg_two_iff",
    "MLC.Quadratic.YoccozParam.allCyclesRepelling",
    "MLC.Quadratic.AllCyclesRepelling.not_hasIndifferentCycle",
)
# The results of Mlc/Research/AreaMultiplicity.lean that no other result uses.
MULTIPLICITY_ROOTS = (
    "MLC.Research.extWidth_le_pow_two_mul_fc_iterate_of_loops",
)
# The results of Mlc/Research/VirtualShrinking.lean and ChebyshevWitness.lean that no other result
# uses: the shrinking of the hulls of the survey's route, and the refutation of the same estimate
# for every virtual Julia nest, unconditional at c = -2.
VIRTUAL_SHRINKING_ROOTS = (
    "MLC.Research.Geometry.virtualTransfer_hulls_shrink",
    "MLC.Research.not_forall_virtualJuliaNest_separation_neg_two",
    "MLC.Research.neg_two_K_eq",
)
# The results of the survey's hull route (Mlc/Research/Problem44.lean) that no other result uses:
# Lemma VT from the existence of a virtual Julia nest, and the a priori-control package of the
# virtual Molecule.
VIRTUAL_HULL_ROUTE_ROOTS = (
    "MLC.Research.Geometry.virtualTransfer_of_hullRoute",
    "MLC.Research.Geometry.virtualControl",
)
# The results of Mlc/Research/QuasiInvariance.lean that no other result uses.
QUASI_INVARIANCE_ROOTS = (
    "MLC.Research.ConnectedNest.DivergentModuli.map",
    "MLC.Research.QcEmbedding.of_holomorphic",
)
# The results of Mlc/Research/Collar.lean that no other result uses.
COLLAR_ROOTS = (
    "MLC.Research.ConnectedNest.divergentModuli_of_collars",
    "MLC.Research.ConnectedNest.closure_piece_subset_closedBall_of_collars",
)
# The results of Mlc/Research/LevelTower.lean that no other result uses.
LEVEL_JUMP_ROOTS = (
    "MLC.Research.LevelTower.aPrioriBounds_of_collars",
    "MLC.Research.LevelTower.aPrioriBounds_of_tails_collars",
    "MLC.Research.LevelTower.width_eq_of_round",
    "MLC.Research.WidthTower.exists_levelTower",
)
LEVEL_TRANSFER_ROOTS = (
    "MLC.Research.Geometry.transfer_of_comparison",
)
# The results of Mlc/Research/CollarCriterion.lean that no other result uses.
CRITERION_ROOTS = (
    "MLC.Research.ConnectedNest.locallyConnectedAt_of_collars",
    "MLC.Research.ConnectedNest.exists_relativePiece_of_collars",
    "MLC.Research.Geometry.exists_relativePiece_of_comparison",
    "MLC.Research.Geometry.locallyConnectedAt_of_collars_and_comparison",
    "MLC.Research.Geometry.locallyConnectedAt_of_tails_collars_and_comparison",
    "MLC.Research.Geometry.locallyConnectedAt_of_collars_stacked_and_comparison",
    "MLC.Research.concentricNest_collars",
)
# The results of Mlc/Research/Stacking.lean that no other result uses.
STACKING_ROOTS = (
    "MLC.Research.LevelTower.linearDichotomy_of_stacked",
    "MLC.Research.WidthTower.linearDichotomy_iff_stacked",
)
# The results of Mlc/Research/LevelGeometry.lean that no other result uses.
LEVEL_GEOMETRY_ROOTS = (
    "MLC.mlc_of_levelGeometry",
)
# The results of Mlc/Research/Consistency.lean that no other result uses.
CONSISTENCY_ROOTS = (
    "MLC.Research.mlc_iff_exists_programme",
    "MLC.Research.mlc_iff_nonempty_rootInput",
)
# The results of Mlc/Research/BoundarySplit.lean that no other result uses.
BOUNDARY_SPLIT_ROOTS = (
    "MLC.Research.ShishikuraDimension.dimH_wildPart_eq_two",
    "MLC.Research.ShishikuraDimension.dimH_noIndifferentCycle_eq_two",
    "MLC.Research.ShishikuraDimension.wildPart_nonempty",
    "MLC.Research.ShishikuraDimension.not_countable_wildPart",
    "MLC.Research.ShishikuraDimension.exists_class_dimH_eq_two",
    "MLC.Research.wildPart_subset_unresolved",
)
COPY_CHAIN_ROOTS = (
    "MLC.Research.Nest.exists_unique_limit",
    "MLC.Research.Nest.isCompact_iInter",
    "MLC.Research.Nest.isConnected_iInter",
    "MLC.Research.Nest.isConnected_compl_iInter",
    "MLC.Research.Nest.tendsto_diam_zero_iff_of_homeomorph",
    "MLC.Research.copyChain_const_or_shrinks",
    "MLC.Research.uniform_shrink_of_finite_large",
    "MLC.Research.finite_large_iff_exists_period",
    "MLC.Research.finite_large_iff_chains_shrink",
    "MLC.Research.exists_unique_limit_of_fat_cores",
    "MLC.Research.tendsto_diam_zero_iff_volume_kernel_zero",
    "MLC.Research.ConnectedNest.locallyConnectedAt_of_fat_null_kernel",
    "MLC.Research.centre",
    "MLC.Research.centre_mem_copyOf",
    "MLC.Research.copyOf_one",
    "MLC.Research.tendsto_centre_of_shrinking",
    "MLC.Research.exists_unique_fixedPoint_of_shrinking",
    "MLC.Research.continuous_skewSquare",
    "MLC.Research.injective_skewSquare",
    "MLC.Research.not_tendsto_orbit_skewSquare",
    "MLC.Research.units_eq_one_of_proper_copies",
    "MLC.Research.smul_fixed_of_equivariant",
    "MLC.Research.not_exists_first_of_dense",
    "MLC.Research.encounterIndex_injective",
)
TUNING_WORDS_ROOTS = (
    "MLC.Research.TuningWords.subst_comp",
    "MLC.Research.TuningWords.eq_id_or_swap_of_inverse",
    "MLC.Research.TuningWords.card_units",
    "MLC.Research.TuningWords.toList_subst",
    "MLC.Research.TuningWords.length_substList",
    "MLC.Research.TuningWords.lex_substList",
    "MLC.Research.TuningWords.drop_substList",
    "MLC.Research.TuningWords.take_substList",
    "MLC.Research.TuningWords.period_doubling_lex",
    "MLC.Research.TuningWords.period_doubling_prefix",
)
# The results of Mlc/Research/RecordArgument.lean, and the one-step form of the recursion in
# Mlc/Research/Degeneration.lean, that no other result uses.
RECORD_ARGUMENT_ROOTS = (
    "MLC.Research.WidthTower.aPrioriBounds_of_bounded",
    "MLC.Research.WidthTower.aPrioriBounds_of_unbounded_cap",
    "MLC.Research.WidthTower.aPrioriBounds_of_expGrowth",
    "MLC.Research.WidthTower.expGrowth_of_teichmuller",
    "MLC.Research.WidthTower.linearDichotomy_iff_uniformThreshold",
    "MLC.Research.WidthTower.UniformThreshold.superOptimistic",
    "MLC.Research.WidthTower.aPrioriBounds_of_superOptimistic",
    "MLC.Research.WidthTower.APrioriBounds.linearDichotomy",
    "MLC.Research.WidthTower.exists_jumpCap_iff",
    "MLC.Research.bounded_of_exists_double_window",
    "MLC.Research.WidthTower.boundedPair_independent",
    "MLC.Research.WidthTower.unboundedPair_independent",
)
# The results of Mlc/Research/RunawayGap.lean, FastSatellite.lean, ShrinkingTail.lean,
# BoundedWindows.lean and PublishedCriteria.lean that no other result uses: the tower with windows
# of bounded relative period, the fast words, and the criteria of the literature.
BOUNDED_WINDOWS_ROOTS = (
    "MLC.Research.WidthTower.width_le_linear_of_sparse_thresholds",
    "MLC.Research.WidthTower.aPrioriBounds_of_period_bound",
    "MLC.Research.WidthTower.not_summable_one_div_width",
    "MLC.Research.ae_aPrioriBounds_of_integrable_log",
    "MLC.Research.FastChain.exists_limit_of_frequently_fast",
    "MLC.Research.FastChain.convergent_centre_mem_residual",
    "MLC.Research.FastChain.thr_pos",
    "MLC.Research.FastChain.shrinking_forall_or_dense_compl",
    "MLC.Research.FastChain.shrinking_measure_zero_or_one",
    "MLC.Research.WidthTower.eventually_large_window_of_not_aPrioriBounds",
    "MLC.Research.exists_uniform_lower_bound_of_identDistrib",
    "MLC.Research.ae_aPrioriBounds_of_independent_periods",
    "MLC.Research.FastChain.generic_shrinking_and_bounded_windows",
    "MLC.Research.Geometry.unboundedJumpCap_iff_fastNoRunaway",
    "MLC.Research.Geometry.virtual_lemmas_iff_fastNoRunaway",
    "MLC.Research.WidthTower.aPrioriBounds_of_geometric_mean",
    "MLC.Research.WidthTower.quadGrowthTail_not_hasBoundedWindows",
    "MLC.Research.exists_fast_tower_outside_published",
    "MLC.Research.RedkinScheme.polyTowerFrom_redkin_shrinks",
    "MLC.Research.RedkinScheme.redkin_exists_unique_limit",
    "MLC.Research.RedkinScheme.shrinking_after_tuning",
    "MLC.Research.RedkinScheme.gap_of_growth",
    "MLC.Research.RedkinScheme.exampleQ_growth",
    "MLC.Research.RedkinScheme.exampleQ_pos",
    "MLC.Research.RedkinLogs.K_add_inv",
    "MLC.Research.RedkinCounting.predecessor_of_threshold",
    "MLC.Research.RedkinCounting.row_shape_unique_partial",
)
# The results of Mlc/Research/ContractionModel.lean that no other result uses.
CONTRACTION_MODEL_ROOTS = (
    "MLC.Research.ContractionModel.schwarz_pick",
    "MLC.Research.ContractionModel.width_iterate_le",
)
# The result of Mlc/Research/HarmonicSums.lean.
HARMONIC_ROOTS = ("MLC.Research.harmonic_sums_sq_le",)
# The results of Mlc/Research/Dimension.lean that no other result uses.
DIMENSION_ROOTS = (
    "MLC.Research.ShishikuraDimension.holder_exponent_le_half",
    "MLC.Research.ShishikuraDimension.not_subset_iUnion_range",
    "MLC.Research.ShishikuraDimension.two_le_dimH_of_image",
    "MLC.Research.ConnectedNest.dimH_kernel_eq_zero_of_divergent",
    "MLC.Research.ConnectedNest.sum_extWidth_loops_bounded_of_dimH_kernel_pos",
)
# The results of Mlc/Research/PeanoObject.lean that no other result uses.
PEANO_ROOTS = (
    "MLC.Research.mlc_iff_regularEpi",
    "MLC.Research.mlc_iff_peano_boundary",
    "MLC.Research.ShishikuraDimension.holder_exponent_le_half_of_epi",
)
STRUCTURE = "structure Research.ProgrammeInput"
GEOMETRY = "MLC.Research.Geometry"


@dataclass(frozen=True)
class Lemma:
    key: str  # the field of ProgrammeInput
    lean: str  # the Lean definition that states the lemma
    title: str
    sub: str
    kind: str  # shared | published | problem43 | problem44
    source: str
    text: str
    proof: str = ""  # the theorem that proves the lemma, once there is one
    # The theorem that derives the lemma from a geometric statement about the level sets of
    # the dictionary (`LevelGeometry`): the lemma stays a field of `ProgrammeInput`, and the
    # geometric statement is open.
    reduction: str = ""


LEMMAS: tuple[Lemma, ...] = (
    Lemma(
        "transfer",
        f"{GEOMETRY}.Transfer",
        "Lemma T · transfer",
        "a priori bounds ⇒ parameter nest",
        "shared",
        "Kahn–Lyubich quasi-additivity law; Lyubich, phase–parameter relation (§3.9, §4.1–§4.3)",
        "A bound on the degeneration of the levels of the tower of c gives a connected "
        "parameter nest with the separation estimate of the canonical return budget, so "
        "that the pieces shrink to c. This is the step from a priori bounds to local "
        "connectivity; the classes with a tower share it.",
        reduction="MLC.Research.LevelGeometry.transfer",
    ),
    Lemma(
        "yoccoz",
        f"{GEOMETRY}.Yoccoz",
        "Lemma Y · finite renormalization",
        "Yoccoz, Hubbard",
        "published",
        "Yoccoz; Hubbard; Milnor (reduction (2.1) of §2)",
        "At the parameters that are not infinitely quadratic-like renormalizable, M is "
        "locally connected. From the literature; a hypothesis about the dictionary, not "
        "formalized.",
    ),
    Lemma(
        "teichmuller",
        f"{GEOMETRY}.TeichmullerContraction",
        "Lemma TC · Teichmüller contraction",
        "§4.3 · bounded type",
        "published",
        "§4.3, 'Alternative (ii) is prevented by the Teichmüller contraction'; "
        "Dudko–Lyubich, arXiv:2309.02107, Proposition 2.7 (W(Y_n ∖ X_n) = O(Δ_P^n))",
        "For the tower of a parameter of bounded type, the degeneration of the levels grows at "
        "most exponentially in the index of the level, W_k ≤ A Δ^k, with a base Δ that depends "
        "on the bound P of the relative periods. It excludes a jump by C_δ at every level. This "
        "is the form that the sources prove (W(Y_n ∖ X_n) = O(Δ_P^n)); an earlier version of "
        "the field asked for the stronger one-step bound W_{k+1} ≤ Δ_P W_k, which implies it "
        "(WidthTower.expGrowth_of_teichmuller). The recursion runs on the exponential form "
        "(WidthTower.aPrioriBounds_of_expGrowth). Motivated by the literature; not "
        "formalized.",
    ),
    Lemma(
        "boundedType",
        f"{GEOMETRY}.BoundedTypeInputs",
        "Lemma B · bounded type",
        "Theorem 4.1 · dichotomy (4.6)",
        "published",
        "Theorem 4.1 (Dudko–Lyubich, MLC at Feigenbaum points; Kahn for the primitive "
        "levels); (4.1), (4.6)",
        "At a parameter of bounded type the dichotomy (4.6) holds with an error that depends "
        "on the period; with the exponential bound of the Teichmüller contraction the a priori "
        "bounds follow (WidthTower.aPrioriBounds_of_expGrowth). From the literature; a "
        "hypothesis about the dictionary, not formalized.",
    ),
    Lemma(
        "antiMolecule",
        f"{GEOMETRY}.AntiMoleculeInputs",
        "Lemma A · anti-Molecule",
        "amplification (4.3), (4.5)",
        "published",
        "Kahn–Lyubich: Covering Lemma and Quasi-Additivity Law (§4.1–§4.2)",
        "The amplification W(f) ⪰ p W(f_n) − O(1) holds for the tower of a parameter whose "
        "primitive levels are far from the Molecule. From the literature; a hypothesis about "
        "the dictionary, not formalized.",
    ),
    Lemma(
        "neutral",
        f"{GEOMETRY}.Neutral",
        "Lemma N · neutral",
        "Theorem 4.2",
        "published",
        "Theorem 4.2 (Dudko–Lyubich, uniform a priori bounds for neutral renormalization) "
        "and the sectorial bounds of §3.4",
        "At the neutral parameters M is locally connected. From the literature as "
        "pseudo-Siegel a priori bounds; a hypothesis about the dictionary, not formalized.",
    ),
    Lemma(
        "quadraticGrowth",
        f"{GEOMETRY}.QuadraticGrowth",
        "Lemma QG · quadratic growth",
        "Cheraghi–Shishikura · Theorem D",
        "published",
        "Cheraghi–Shishikura, Satellite renormalization of quadratic polynomials, "
        "arXiv:1509.07843, Theorem D (a preprint of 2015); Levin proves rigidity under a "
        "faster growth of the denominators",
        "At the parameters of satellite type whose type sequence is in the class QG_N "
        "(b₁,₁ ≥ N, b_{i,j+1} ≥ b_{i,j}², b_{i+1,1} ≥ q_i²; for example p_i = ±1, q_1 ≥ N, "
        "q_{i+1} ≥ q_i²) the pieces M(⟨p_i/q_i⟩_{i ≤ n}) have diameter at most Cλⁿ and M is "
        "locally connected. The proof uses near-parabolic renormalization; these parameters "
        "lack quadratic-like a priori bounds. From the literature; a hypothesis about the "
        "dictionary, not formalized.",
    ),
    Lemma(
        "unboundedJumpCap",
        f"{GEOMETRY}.UnboundedJumpCap",
        "Lemma G · jump cap",
        "Problem 4.3",
        "problem43",
        "§4.3 (alternative (ii)) and §4.4 (pseudo-Siegel disks consume the invariant "
        "degeneration); proposed reading",
        "At a parameter of unbounded satellite type, a jump of the pseudo-Siegel "
        "degeneration by a fixed factor C₀ at a level of large relative period lands below "
        "a fixed ceiling B₀: the invariant degeneration that alternative (ii) amplifies is "
        "absorbed by the pseudo-Siegel disks. The quadratic-like degeneration itself is "
        "unbounded in some of these classes (Sørensen; Cheraghi–Shishikura). With a linear "
        "dichotomy the cap is equivalent to the a priori bounds "
        "(WidthTower.aPrioriBounds_iff_jumpCap), and since the relative periods of the class "
        "are unbounded it gives them with no Teichmüller contraction "
        "(WidthTower.aPrioriBounds_of_unbounded_cap); it is weaker than a uniform growth "
        "bound.",
        reduction="MLC.Research.LevelGeometry.unboundedJumpCap",
    ),
    Lemma(
        "unboundedDichotomy",
        f"{GEOMETRY}.UnboundedDichotomy",
        "Lemma D · linear dichotomy",
        "Problem 4.3",
        "problem43",
        "§4.2–§4.3, the additive error O_p(1); Kahn–Lyubich, arXiv:2601.21905, Theorem 3.9 "
        "(linear topological error); proposed reading",
        "At a parameter of unbounded satellite type the dichotomy (4.6) holds for the "
        "pseudo-Siegel degeneration with an additive error at most linear in the period: "
        "the amplification holds, or the degeneration jumps by C_δ. The published constants "
        "depend on the period implicitly, without a rate; a decomposition with a linear "
        "topological error is known, but it is not the dynamical dichotomy.",
        reduction="MLC.Research.LevelGeometry.unboundedDichotomy",
    ),
    Lemma(
        "virtualTeichmuller",
        f"{GEOMETRY}.VirtualTeichmuller",
        "Lemma VT1 · virtual Teichmüller",
        "bounded virtual periods",
        "problem44",
        "§4.5 with §4.3; proposed reading",
        "The degeneration of the virtual levels of a virtual tower of bounded relative periods, "
        "of either subcase, grows at most exponentially in the index of the level, "
        "W_k ≤ A Δ^k: the virtual analogue of the published form of the Teichmüller "
        "contraction (Lemma TC). With the dichotomy (VD1, and VD2 in the second subcase) it "
        "gives the a priori bounds (WidthTower.aPrioriBounds_of_expGrowth). A virtual tower of "
        "unbounded relative periods needs no contraction: the cap VG2 and the linear "
        "dichotomy VD2 give them (WidthTower.aPrioriBounds_of_unbounded_cap).",
    ),
    Lemma(
        "virtualDichotomy",
        f"{GEOMETRY}.VirtualDichotomy",
        "Lemma VD1 · virtual dichotomy",
        "virtual bounded type",
        "problem44",
        "§4.5 with §4.3; proposed reading",
        "The dichotomy (4.6) holds for the virtual levels of bounded relative periods.",
        reduction="MLC.Research.LevelGeometry.virtualDichotomy",
    ),
    Lemma(
        "virtualJumpCap",
        f"{GEOMETRY}.VirtualJumpCap",
        "Lemma VG2 · virtual jump cap",
        "virtual near-neutral",
        "problem44",
        "§4.5 with §4.4; proposed reading",
        "At the virtual levels of the near-neutral subcase, a jump of the degeneration by a "
        "fixed factor at a level of large relative period lands below a fixed ceiling: the "
        "virtual version of Lemma G.",
        reduction="MLC.Research.LevelGeometry.virtualJumpCap",
    ),
    Lemma(
        "virtualLinearDichotomy",
        f"{GEOMETRY}.VirtualLinearDichotomy",
        "Lemma VD2 · virtual linear dichotomy",
        "virtual near-neutral",
        "problem44",
        "§4.5 with §4.4; proposed reading",
        "The dichotomy (4.6) holds for the virtual levels of the near-neutral subcase with "
        "an additive error at most linear in the period.",
        reduction="MLC.Research.LevelGeometry.virtualLinearDichotomy",
    ),
    Lemma(
        "virtualTransfer",
        f"{GEOMETRY}.VirtualTransfer",
        "Lemma VT · virtual transfer",
        "Problem 4.4",
        "problem44",
        "§4.5, the parameter side of the strategy of partially invariant virtual Julia sets",
        "A bound on the degeneration of the virtual levels gives a connected parameter nest "
        "with the separation estimate of the canonical budget: the virtual analogue of "
        "Lemma T, and all that the root consumes of the virtual strategy. The survey's route "
        "builds the nest from partially invariant virtual Julia sets (a hull of the Cantor "
        "small Julia sets inside J_c with partial invariance, and a phase–parameter chart "
        "into the hulls) that exist at each parameter; it is checked as a theorem, and the "
        "programme asks only for the nest. The same statement for every virtual Julia nest "
        "is false where the filled Julia set has empty interior and contains a Cantor set, and "
        "at c = −2 (checked in Lean), so the nest of that route is chosen.",
        reduction="MLC.Research.LevelGeometry.virtualTransfer",
    ),
)

# The classes of boundary parameters and the lemmas that each needs; the weights are equal.
CLASSES: tuple[tuple[str, str, tuple[str, ...]], ...] = (
    ("finite", "Not infinitely renormalizable", ("yoccoz",)),
    ("neutral", "Neutral", ("neutral",)),
    ("boundedType", "Bounded type", ("teichmuller", "boundedType", "transfer")),
    ("antiMolecule", "Anti-Molecule", ("antiMolecule", "transfer")),
    ("quadraticGrowth", "Quadratic growth (Cheraghi–Shishikura)", ("quadraticGrowth",)),
    ("unboundedSatellite", "Unbounded satellite (Problem 4.3)",
     ("unboundedJumpCap", "unboundedDichotomy", "transfer")),
    ("virtualBounded", "Virtual bounded type (Problem 4.4)",
     ("virtualTeichmuller", "virtualDichotomy", "virtualTransfer")),
    ("virtualNearNeutral", "Virtual near-neutral (Problem 4.4)",
     ("virtualTeichmuller", "virtualJumpCap", "virtualLinearDichotomy", "virtualTransfer")),
)

LEMMA = {lemma.key: lemma for lemma in LEMMAS}

# The sub-steps through which Lemmas G and D are expected to be proved: not formalized.
PSEUDO_SIEGEL = (
    (
        "ps1",
        "PS1 · pseudo-Siegel disks",
        "satellite levels of large period",
        "Nested pseudo-Siegel disks Z^[m], almost invariant up to q^[m+1] iterations, with "
        "Z^(-1), Z^0 uniformly quasiconformal, exist at the satellite levels of large "
        "relative period (the satellite analogue of (4.7); Theorem 4.2 is the neutral case, "
        "the model situation). Proposed; not formalized.",
    ),
    (
        "ps2",
        "PS2 · non-invariance error",
        "geometric series",
        "The non-invariance error of Z^[m] is bounded by a geometric series, because the "
        "antirenormalization relative to β is contracting (Dudko §4.4, right loop of "
        "Figure 14). Proposed; not formalized.",
    ),
    (
        "ps3",
        "PS3 · fjord and dam",
        "regularization of Z^0",
        "Z^(-1) is obtained from Z^0 by adding a parabolic fjord bounded by a dam inside an "
        "invariant rectangle (Figure 14, left loop). Proposed; not formalized.",
    ),
    (
        "ps4",
        "PS4 · invariant degeneration",
        "W(G \\ G′) ≥ C_δ W(G)",
        "The degeneration along combinatorially invariant rectangles, which alternative (ii) "
        "amplifies at deeper levels (Figure 13 and (4.6)), is absorbed by the pseudo-Siegel "
        "disks: in a jump the deeper degeneration is bounded by their uniform "
        "quasiconformal geometry. This gives Lemma G, and with the Wave Lemma Lemma D. "
        "The arithmetic of the estimate W(G \\ G′) ≥ δ⁻¹ W(G) is proved in Lean as an "
        "implication (extWidth_ge_of_series): if the curves of a family cross two disjoint "
        "regions in succession and the second piece carries the fraction 1 − δ of the "
        "extremal length, the first piece has width at least δ⁻¹ times that of the whole; "
        "that the families of Figure 13 satisfy these hypotheses is the dynamical content "
        "and is not formalized. The passage from the quasiconformal geometry to "
        "the cap is proved too: collars of bounded dilatation and definite modulus at the "
        "levels that "
        "follow a jump cap the jumps (LevelTower.jumpCap_of_collars). That the pseudo-Siegel "
        "disks give such collars is the proposed content; not formalized.",
    ),
)

_FIELD = re.compile(r"^\s{2}(\w+)\s*:\s*G\.\w+\s*$", re.MULTILINE)


def open_lemmas(lean_text: str) -> list[str]:
    """The lemmas that are still fields of `ProgrammeInput`, in the order of the source."""
    start = lean_text.find(STRUCTURE)
    if start < 0:
        return []
    block = lean_text[start:]
    end = block.find("\nnamespace")
    block = block[: end if end > 0 else len(block)]
    return [name for name in _FIELD.findall(block) if name in LEMMA]


def proved_lemmas(lean_text: str) -> set[str]:
    """The lemmas whose proving theorem exists in the sources."""
    return {
        lemma.key
        for lemma in LEMMAS
        if lemma.proof
        and re.search(rf"^\s*theorem\s+{re.escape(lemma.proof)}\b", lean_text, re.MULTILINE)
    }


_OPEN_COMMENT = re.compile(r"/-|--")
_INSIDE_COMMENT = re.compile(r"/-|-/|\n")


def strip_lean_comments(text: str) -> str:
    """The source without its comments: the line comments and the block comments (which nest,
    docstrings included). The line breaks stay, so the lines of the code are those of the
    source."""
    pieces: list[str] = []
    depth = 0
    keep_from = 0  # the start of the code that is not copied yet
    position = 0
    while True:
        found = (_INSIDE_COMMENT if depth else _OPEN_COMMENT).search(text, position)
        if found is None:
            break
        token, position = found.group(), found.end()
        if depth == 0:
            pieces.append(text[keep_from : found.start()])
            if token == "/-":
                depth = 1
            else:
                end = text.find("\n", position)
                position = len(text) if end < 0 else end
                keep_from = position
        elif token == "/-":
            depth += 1
        elif token == "-/":
            depth -= 1
            keep_from = position if depth == 0 else keep_from
        else:
            pieces.append("\n")
    if depth == 0:
        pieces.append(text[keep_from:])
    return "".join(pieces)


def _split_signature(signature: str) -> tuple[str, str] | None:
    """The binders and the type that follow the name of a theorem, split at the first colon
    outside brackets."""
    depth = 0
    for index, char in enumerate(signature):
        if char in "([{⟨⦃":
            depth += 1
        elif char in ")]}⟩⦄":
            depth -= 1
        elif char == ":" and depth == 0:
            return signature[:index].strip(), signature[index + 1 :].strip()
    return None


def reduces(lemma: Lemma, lean_text: str) -> bool:
    """A Lean theorem `reduction` that derives the lemma from a hypothesis: its binders are not
    empty and its conclusion, the type after the first colon outside brackets of the signature
    (up to the first `:=`), is the definition of the lemma at the dictionary of a level
    geometry, `LG.toGeometry.Target`, and nothing else. A theorem of the same name that states
    something else, one that merely mentions the lemma among its hypotheses, one without a
    hypothesis (that would prove the lemma) and a line of a comment do not count."""
    if not lemma.reduction:
        return False
    name = lemma.reduction.rsplit(".", 1)[-1]
    target = lemma.lean.rsplit(".", 1)[-1]
    pattern = rf"^\s*theorem\s+{re.escape(name)}(?![\w'.])(.*?):="
    code = strip_lean_comments(lean_text)
    for found in re.finditer(pattern, code, re.MULTILINE | re.DOTALL):
        split = _split_signature(found.group(1))
        if split is None:
            continue
        binders, conclusion = split
        if binders and re.fullmatch(rf"[\w']+\.toGeometry\.{re.escape(target)}", conclusion):
            return True
    return False


def reduced_lemmas(lean_text: str) -> set[str]:
    """The lemmas that a Lean theorem derives from a geometric statement about the level
    sets (`Mlc/Research/LevelGeometry.lean`). They stay fields of `ProgrammeInput`; the
    geometric statement is open."""
    return {lemma.key for lemma in LEMMAS if reduces(lemma, lean_text)}


# The status of a lemma: proved (a Lean theorem proves it), reduced (a Lean theorem derives
# it from a geometric statement that is itself open), published (a theorem of the
# literature, taken here as a hypothesis) and open (a proposed reading).
STATUSES = ("proved", "reduced", "published", "open")


def lemma_statuses(lean_text: str) -> dict[str, str]:
    proved = proved_lemmas(lean_text)
    reduced = reduced_lemmas(lean_text)
    out = {}
    for lemma in LEMMAS:
        if lemma.key in proved:
            out[lemma.key] = "proved"
        elif lemma.kind == "published":
            out[lemma.key] = "published"
        elif lemma.key in reduced:
            out[lemma.key] = "reduced"
        else:
            out[lemma.key] = "open"
    return out


def class_shares(proved: set[str]) -> dict[str, float]:
    """For every class, the share of its lemmas that are proved."""
    return {
        key: sum(1 for lemma in lemmas if lemma in proved) / len(lemmas)
        for key, _, lemmas in CLASSES
    }


def classes_share(lean_text: str) -> float:
    """The weight of the classes with a Lean certificate, with partial credit for a class
    whose lemmas are partly proved. Zero until the programme exists in the sources."""
    if STRUCTURE not in lean_text:
        return 0.0
    shares = class_shares(proved_lemmas(lean_text))
    return sum(shares.values()) / len(CLASSES)


def check_catalogue(lean_text: str) -> list[str]:
    """Problems of the catalogue against the sources: a lemma is a field or is proved."""
    fields = open_lemmas(lean_text)
    proved = proved_lemmas(lean_text)
    issues = []
    for lemma in LEMMAS:
        if lemma.key in proved and lemma.key in fields:
            issues.append(f"{lemma.key} is proved but is still a field of ProgrammeInput")
        if lemma.key not in proved and lemma.key not in fields:
            issues.append(f"{lemma.key} is neither a field of ProgrammeInput nor proved")
    for name in fields:
        if name not in LEMMA:
            issues.append(f"field {name} of ProgrammeInput is not in the catalogue")
    return issues
