#!/usr/bin/env python3
"""Progress metrics and reports for the MLC dependency-graph site.

The unresolved set R is the set of parameters c in the Mandelbrot set M at
which no local-connectivity certificate has been proved. The dashboard reports
the resolved share 100% - mu*(R)/(4 pi) of the envelope; 100% means
mu*(R) = 0. MLC means R is empty, which gives 100%. The converse fails: a
measure-zero R may be nonempty, so the share is always read together with the
number of open root obligations. The commit gate works on the equivalent upper
bound mu*(R)/(4 pi).

The baseline is the state of the literature: MLC follows from Dudko's Problems 4.3
and 4.4, which stay open. The area 4 pi only normalizes the scale of the share; the
area of the parameters that the published theorems leave open is unknown (expected to
be small, without a certificate). The baseline row therefore claims no unresolved area,
and no factor of reduction relative to the literature is shown. The resolved share is a
by-product of the kernel-checked grid and measures no progress on Problems 4.3 and 4.4.

The updates (the table rows) are read from the progress ledger of the repository tree,
``docs/progress/ledger.json`` with the masks of ``docs/progress/layers`` (see
``progress_ledger.py``), so that the report needs no Git history. The module renders

* the table of the updates after the literature baseline,
* the route-planning table,
* a map of M showing the parameters certified by each update,
* LaTeX fragments used by the status report.
"""

from __future__ import annotations

from pathlib import Path
import argparse
import html
import math
import re
import subprocess
import sys

from programme import CLASSES, LEMMAS, classes_share, open_lemmas
from fold import FOLD_BAR, FOLD_CSS, FOLD_JS, fold_card

# The root theorem is declared as `theorem mlc_conjecture` inside `namespace MLC`,
# so its qualified name never occurs in the concatenated sources.
ROOT_THEOREM = re.compile(r"^theorem\s+mlc_conjecture\b", re.MULTILINE)
# The skeleton of the near-degenerate argument, the proof that its two uniformities are
# necessary, and the assembly of the programme are theorems of
# `Mlc/Research/Degeneration.lean` and `Mlc/ProgrammeRoot.lean`.
SKELETON_THEOREM = re.compile(r"^\s*theorem\s+aPrioriBounds_of_uniform\b", re.MULTILINE)
SHARPNESS_THEOREM = re.compile(r"^\s*theorem\s+uniformities_necessary\b", re.MULTILINE)
JUMPCAP_THEOREM = re.compile(r"^\s*theorem\s+aPrioriBounds_iff_jumpCap\b", re.MULTILINE)
GROTZSCH_THEOREM = re.compile(r"^\s*theorem\s+extWidth_ge_of_series\b", re.MULTILINE)
TAIL_THEOREM = re.compile(r"^\s*theorem\s+lemmas_shift_iff\b", re.MULTILINE)
ANNULUS_THEOREM = re.compile(r"^\s*theorem\s+extLength_radialFamily\b", re.MULTILINE)
RECTANGLE_THEOREM = re.compile(r"^\s*theorem\s+extLength_horizFamily\b", re.MULTILINE)
NEST_THEOREM = re.compile(r"^\s*theorem\s+sum_extWidth_loops_le\b", re.MULTILINE)
EQUIVALENCE_THEOREM = re.compile(r"^\s*theorem\s+transfer_iff_phaseParameter\b", re.MULTILINE)
COARSE_THEOREM = re.compile(r"^\s*theorem\s+sum_extWidth_loops_le_coarse\b", re.MULTILINE)
QUASI_INVARIANCE_THEOREM = re.compile(
    r"^\s*theorem\s+extWidth_le_of_qcEmbedding\b", re.MULTILINE
)
COLLAR_THEOREM = re.compile(r"^\s*theorem\s+IsCollar\.ofReal_le_extWidth\b", re.MULTILINE)
LEVEL_JUMP_THEOREM = re.compile(r"^\s*theorem\s+jumpCap_of_collars\b", re.MULTILINE)
LEVEL_TRANSFER_THEOREM = re.compile(r"^\s*theorem\s+transfer_of_comparison\b", re.MULTILINE)
DIMENSION_THEOREM = re.compile(r"^\s*theorem\s+holder_exponent_le_half\b", re.MULTILINE)
PEANO_THEOREM = re.compile(
    r"^\s*theorem\s+IsPeanoObject\.locallyConnectedSpace\b", re.MULTILINE
)
FIBER_THEOREM = re.compile(
    r"^\s*theorem\s+sum_extWidth_loops_bounded_of_dimH_kernel_pos\b", re.MULTILINE
)
BOUNDARY_SPLIT_THEOREM = re.compile(
    r"^\s*theorem\s+dimH_noIndifferentCycle_eq_two\b", re.MULTILINE
)
ROUND_THEOREM = re.compile(r"^\s*theorem\s+extWidth_loopFamily_round\b", re.MULTILINE)
RATE_THEOREM = re.compile(
    r"^\s*theorem\s+closure_piece_subset_closedBall_of_sum\b", re.MULTILINE
)
CRITERION_THEOREM = re.compile(
    r"^\s*theorem\s+locallyConnectedAt_of_collars_and_comparison\b", re.MULTILINE
)
STACKING_THEOREM = re.compile(r"^\s*theorem\s+linearDichotomy_of_stacked\b", re.MULTILINE)
STACKING_ROUND_THEOREM = re.compile(r"^\s*theorem\s+linearDichotomy_iff_stacked\b", re.MULTILINE)
LEVEL_GEOMETRY_THEOREM = re.compile(r"^\s*theorem\s+mlc_of_levelGeometry\b", re.MULTILINE)
MULTIPLICITY_THEOREM = re.compile(
    r"^\s*theorem\s+extWidth_le_pow_two_mul_fc_iterate\b", re.MULTILINE
)
VIRTUAL_SHRINKING_THEOREM = re.compile(
    r"^\s*theorem\s+virtualTransfer_hulls_shrink\b", re.MULTILINE
)
VIRTUAL_HULL_ROUTE_THEOREM = re.compile(
    r"^\s*theorem\s+virtualTransfer_of_hullRoute\b", re.MULTILINE
)
VIRTUAL_REFUTATION_THEOREM = re.compile(
    r"^\s*theorem\s+not_forall_virtualJuliaNest_separation\b", re.MULTILINE
)
VIRTUAL_WITNESS_THEOREM = re.compile(
    r"^\s*theorem\s+not_forall_virtualJuliaNest_separation_neg_two\b", re.MULTILINE
)
VIRTUAL_NEST_THEOREM = re.compile(
    r"^\s*theorem\s+virtualTransfer_iff_virtualNest\b", re.MULTILINE
)
LEVEL_VIRTUAL_TRANSFER_THEOREM = re.compile(
    r"^\s*theorem\s+virtualTransfer\s*\(h\s*:\s*LG\.VirtualComparison\)", re.MULTILINE
)
LEVEL_VIRTUAL_DICHOTOMY_THEOREM = re.compile(
    r"^\s*theorem\s+virtualDichotomy\s*\(h\s*:\s*LG\.VirtualStacked\)", re.MULTILINE
)
PROGRAMME_THEOREM = re.compile(r"^\s*theorem\s+mlc_of_programme\b", re.MULTILINE)
CONSISTENCY_THEOREM = re.compile(r"^\s*theorem\s+mlc_iff_exists_programme\b", re.MULTILINE)
COPY_CHAIN_THEOREM = re.compile(
    r"^\s*theorem\s+exists_unique_limit_of_fat_cores\b", re.MULTILINE
)
TUNING_WORDS_THEOREM = re.compile(r"^\s*theorem\s+eq_id_or_swap_of_inverse\b", re.MULTILINE)
BOUNDED_WINDOWS_THEOREM = re.compile(
    r"^\s*theorem\s+aPrioriBounds_of_frequently_bounded_window\b", re.MULTILINE
)
GEOMETRIC_MEAN_THEOREM = re.compile(
    r"^\s*theorem\s+lt_period_of_not_hasBoundedWindows\b", re.MULTILINE
)
OUTSIDE_PUBLISHED_THEOREM = re.compile(
    r"^\s*theorem\s+exists_fast_tower_outside_published\b", re.MULTILINE
)
REDKIN_SCHEME_THEOREM = re.compile(
    r"^\s*theorem\s+polyTowerFrom_redkin_shrinks\b", re.MULTILINE
)
REDKIN_TRANSFER_THEOREM = re.compile(
    r"^\s*theorem\s+one_level_transfer\b", re.MULTILINE
)
REDKIN_FIRST_STAGE_THEOREM = re.compile(
    r"^\s*theorem\s+norm_le_cs_core\b", re.MULTILINE
)
REDKIN_GROWTH_THEOREM = re.compile(
    r"^\s*theorem\s+exampleQ_growth\b", re.MULTILINE
)
REDKIN_COUNTING_THEOREM = re.compile(
    r"^\s*theorem\s+predecessor_of_threshold\b", re.MULTILINE
)
FIELD_INDEPENDENCE_THEOREM = re.compile(
    r"^\s*theorem\s+unboundedPair_independent\b", re.MULTILINE
)
TRANSFER_TIGHT_THEOREM = re.compile(
    r"^\s*theorem\s+realization_sandwich\b", re.MULTILINE
)
WAKE_LC_THEOREM = re.compile(r"^\s*theorem\s+locallyConnectedAt_of_shrinking_wakes\b", re.MULTILINE)
REAL_SEGMENT_RAYS_THEOREM = re.compile(
    r"^\s*theorem\s+third_rays_land_at_fixed_point_real\b", re.MULTILINE
)
REAL_FIVE_TWELFTHS_THEOREM = re.compile(
    r"^\s*theorem\s+real_five_twelfths_landing\b", re.MULTILINE
)
QUARTER_CUSP_THEOREM = re.compile(
    r"^\s*theorem\s+quarter_not_mem_rayAccum_five_twelfths\b", re.MULTILINE
)
QUARTER_RAY_CUSP_THEOREM = re.compile(
    r"^\s*theorem\s+quarter_not_mem_rayAccum_quarter\b", re.MULTILINE
)
HALF_ROOT_THEOREM = re.compile(
    r"^\s*theorem\s+neg_three_quarters_not_mem_rayAccum_five_twelfths\b", re.MULTILINE
)
SECOND_WAKE_ROOT_THEOREM = re.compile(
    r"^\s*theorem\s+five_twelfths_lands_real\b", re.MULTILINE
)
PEANO_BOUNDARY_THEOREM = re.compile(r"^\s*theorem\s+mlc_iff_peano_boundary\b", re.MULTILINE)
SIDE_DATA_THEOREM = re.compile(r"^\s*theorem\s+sideData_of_sideIn\b", re.MULTILINE)
TIP_WAKES_THEOREM = re.compile(r"^\s*theorem\s+exists_tipWakes\b", re.MULTILINE)
TIP_LC_THEOREM = re.compile(r"^\s*theorem\s+locallyConnectedAt_neg_two\b", re.MULTILINE)
TIP_APPROX_THEOREM = re.compile(r"^\s*theorem\s+exists_tipApprox\b", re.MULTILINE)
TIP_STRIP_THEOREM = re.compile(r"^\s*theorem\s+eq_of_strip\b", re.MULTILINE)
TIP_OPEN_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_neg_two\b", re.MULTILINE)
SEVENTHS_THEOREM = re.compile(r"^\s*theorem\s+sevenths_land_at_fixed_point\b", re.MULTILINE)
SIXTH_NEST_THEOREM = re.compile(r"^\s*theorem\s+exists_sixthNest\b", re.MULTILINE)
I_LC_THEOREM = re.compile(r"^\s*theorem\s+locallyConnectedAt_I\b", re.MULTILINE)
STAR_THEOREM = re.compile(r"^\s*theorem\s+eq_of_star\b", re.MULTILINE)
I_OPEN_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_I\b", re.MULTILINE)
CONVERSE_LANDING_THEOREM = re.compile(r"^\s*theorem\s+paraRay_lands_of_dynRay_lands\b", re.MULTILINE)
RAY_NEST_THEOREM = re.compile(r"^\s*theorem\s+NestBase\.exists_nest\b", re.MULTILINE)
GOOD_NHD_THEOREM = re.compile(r"^\s*theorem\s+GoodParam\.exists_nhd\b", re.MULTILINE)
ONE_CELL_THEOREM = re.compile(r"^\s*theorem\s+TrivialFibre\.of_cell\b", re.MULTILINE)
ONE_PARABOLIC_THEOREM = re.compile(r"^\s*theorem\s+eq_alpha_of_parabolic\b", re.MULTILINE)
X1_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_x1\b", re.MULTILINE)
NODE_PAIRS_THEOREM = re.compile(r"^\s*theorem\s+exists_node_pairs\b", re.MULTILINE)
SAME_LANDING_THEOREM = re.compile(r"^\s*theorem\s+landing_eq_periodic\b", re.MULTILINE)
MISIUREWICZ_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_misiurewicz\b", re.MULTILINE)
RECURRENCE_THEOREM = re.compile(r"^\s*theorem\s+exists_same_component\b", re.MULTILINE)
REPELLING_RAY_THEOREM = re.compile(r"^\s*theorem\s+exists_ray_lands_of_repelling\b", re.MULTILINE)
FALLS_REPELLING_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_falls_repelling\b", re.MULTILINE)
YOCCOZ_INEQUALITY_THEOREM = re.compile(r"^\s*theorem\s+yoccoz_inequality\b", re.MULTILINE)
CARDIOID_MEM_THEOREM = re.compile(r"^\s*theorem\s+paramOfMultiplier_mem\b", re.MULTILINE)
RAY_TURN_THEOREM = re.compile(r"^\s*theorem\s+RayTurn\.mul_eq_mul\b", re.MULTILINE)
ATTRACTING_MEM_THEOREM = re.compile(r"^\s*theorem\s+mem_mandelbrot_of_attracting\b", re.MULTILINE)
INDIFFERENT_T_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_indifferent\b", re.MULTILINE)
CARDIOID_T_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_cardioid_irrational\b", re.MULTILINE)
CUSP_T_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_quarter\b", re.MULTILINE)
PETAL_THEOREM = re.compile(r"^\s*theorem\s+exists_iterate_mem_petal\b", re.MULTILINE)
PARABOLIC_ORDER_THEOREM = re.compile(r"^\s*theorem\s+parabolic_order\b", re.MULTILINE)
ONE_ORBIT_THEOREM = re.compile(r"^\s*theorem\s+one_orbit\b", re.MULTILINE)
SATELLITE_CYCLE_THEOREM = re.compile(r"^\s*theorem\s+exists_satellite\b", re.MULTILINE)
SATELLITE_T_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_satellite\b", re.MULTILINE)
INVERSE_BRANCH_THEOREM = re.compile(r"^\s*theorem\s+exists_inverse_branch\b", re.MULTILINE)
PAIR_NEST_THEOREM = re.compile(r"^\s*theorem\s+limits_land_together\b", re.MULTILINE)
WAKE_NEST_THEOREM = re.compile(r"^\s*theorem\s+exists_wakeNest\b", re.MULTILINE)
AIRPLANE_NEST_THEOREM = re.compile(r"^\s*theorem\s+exists_airplane_nest\b", re.MULTILINE)
OFF_WAKE_THEOREM = re.compile(r"^\s*theorem\s+not_lands_together_off_wake\b", re.MULTILINE)
OUTER_FIBRE_THEOREM = re.compile(r"^\s*theorem\s+airplane_outer_fibre\b", re.MULTILINE)
PERIOD_THREE_THEOREM = re.compile(r"^\s*theorem\s+exists_of_cycSum\b", re.MULTILINE)
INNER_NHD_THEOREM = re.compile(r"^\s*theorem\s+airplane_inner_nhd\b", re.MULTILINE)
AIRPLANE_T_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_neg_seven_quarters\b", re.MULTILINE)
TWO_ORBITS_THEOREM = re.compile(r"^\s*theorem\s+two_orbits\b", re.MULTILINE)
NEAR_CYCLE_THEOREM = re.compile(r"^\s*theorem\s+eventually_near_cycle\b", re.MULTILINE)
NOT_ROOT_ONE_THEOREM = re.compile(r"^\s*theorem\s+eventually_not_cycleRoot_one\b", re.MULTILINE)
FIXED_RAY_THEOREM = re.compile(r"^\s*theorem\s+RayPortrait\.fixed_of_fixed\b", re.MULTILINE)
TWO_FIXED_THEOREM = re.compile(r"^\s*theorem\s+exists_two_fixed\b", re.MULTILINE)
PRIM_INNER_THEOREM = re.compile(r"^\s*theorem\s+PrimRoot\.inner_nhd\b", re.MULTILINE)
RAY_PAIR_THEOREM = re.compile(r"^\s*theorem\s+limitRays_land_together\b", re.MULTILINE)
REAL_PRIMITIVE_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_real_primitive\b", re.MULTILINE)
RAY_LIMIT_THEOREM = re.compile(r"^\s*theorem\s+tendsto_extRay_scaled\b", re.MULTILINE)
NEST_ROOT_THEOREM = re.compile(r"^\s*theorem\s+PullBase\.exists_primRoot\b", re.MULTILINE)
COMPLEX_PRIMITIVE_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_quarter_primitive\b", re.MULTILINE)
PARABOLIC_RAY_THEOREM = re.compile(r"^\s*theorem\s+exists_paraRay_lands_of_parabolic\b", re.MULTILINE)
CHAR_PAIR_THEOREM = re.compile(r"^\s*theorem\s+exists_charPair\b", re.MULTILINE)
SAME_HALF_THEOREM = re.compile(r"^\s*theorem\s+sameHalf_of_side\b", re.MULTILINE)
PAIR_WAKE_THEOREM = re.compile(r"^\s*theorem\s+data_of_mem_wake\b", re.MULTILINE)
LANDING_PAIR_THEOREM = re.compile(r"^\s*theorem\s+exists_wake_of_landing_pair\b", re.MULTILINE)
ODD_PULL_THEOREM = re.compile(r"^\s*theorem\s+pairAngles\b", re.MULTILINE)
ODD_ITERATE_THEOREM = re.compile(r"^\s*theorem\s+iterate_not_side\b", re.MULTILINE)
ODD_NEST_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_angles\b", re.MULTILINE)
THIRTEEN_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_thirteen\b", re.MULTILINE)
CONNECTED_VALUE_THEOREM = re.compile(r"^\s*theorem\s+exists_connected_value\b", re.MULTILINE)
OUTER_PAIR_THEOREM = re.compile(r"^\s*theorem\s+exists_outer_charPair\b", re.MULTILINE)
RETURN_THEOREM = re.compile(r"^\s*theorem\s+exists_return\b", re.MULTILINE)
SEPARATED_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_separated\b", re.MULTILINE)
ONE_CYCLE_THEOREM = re.compile(r"^\s*theorem\s+repelling_of_inBasin\b", re.MULTILINE)
ROOT_LIMIT_THEOREM = re.compile(r"^\s*theorem\s+mem_closure_compl_of_parabolic\b", re.MULTILINE)
CYCLE_RAY_THEOREM = re.compile(r"^\s*theorem\s+CycleClasses\.exists_ray_lands\b", re.MULTILINE)
FIXED_CODE_THEOREM = re.compile(r"^\s*theorem\s+exists_fixed_of_code\b", re.MULTILINE)
CLASSES_EQ_THEOREM = re.compile(r"^\s*theorem\s+exists_classes_eq\b", re.MULTILINE)
PRIMITIVE_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_primitive\b", re.MULTILINE)
INDIFFERENT_CYCLE_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_indifferent_cycle\b", re.MULTILINE)
STAR_STABLE_THEOREM = re.compile(r"^\s*theorem\s+Star\.stable\b", re.MULTILINE)
STAR_WAKE_THEOREM = re.compile(r"^\s*theorem\s+exists_star_of_mem_wake\b", re.MULTILINE)
PIECES_DIFFERENT_THEOREM = re.compile(r"^\s*theorem\s+eventually_not_mem_piece\b", re.MULTILINE)
PARA_COUNT_THEOREM = re.compile(r"^\s*theorem\s+AlphaPair\.encard_paraPiece_le_critCount\b", re.MULTILINE)
ORBIT_ENERGY_THEOREM = re.compile(r"^\s*theorem\s+exists_energy_bound_compact\b", re.MULTILINE)
INNER_STAYS_THEOREM = re.compile(r"^\s*theorem\s+AlphaPair\.not_touch_of_inner\b", re.MULTILINE)
DIVERGENT_COUNT_THEOREM = re.compile(r"^\s*theorem\s+exists_divergent_count\b", re.MULTILINE)
PARA_SHRINK_THEOREM = re.compile(r"^\s*theorem\s+iInter_closure_eq\b", re.MULTILINE)
YOCCOZ_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_yoccoz\b", re.MULTILINE)
YOCCOZ_TIP_THEOREM = re.compile(r"^\s*theorem\s+yoccozParam_neg_two\b", re.MULTILINE)
YOCCOZ_REAL_THEOREM = re.compile(r"^\s*theorem\s+not_countable_real_parameterRealization\b", re.MULTILINE)
RAY_SYSTEM_THEOREM = re.compile(r"^\s*theorem\s+RaySystem\.stable_pattern\b", re.MULTILINE)
RAY_SYSTEM_PIECE_THEOREM = re.compile(r"^\s*theorem\s+mem_piece_of_not_cut\b", re.MULTILINE)
RAY_SYSTEM_DOMAIN_THEOREM = re.compile(r"^\s*theorem\s+exists_domain_of_raySystem\b", re.MULTILINE)
GRAPH_FAMILY_THEOREM = re.compile(r"^\s*theorem\s+energy_bound_compact\b", re.MULTILINE)
RAY_SYSTEM_FAMILY_THEOREM = re.compile(r"^\s*theorem\s+raySystemFamily\b", re.MULTILINE)
RAY_SYSTEM_INNER_THEOREM = re.compile(r"^\s*theorem\s+raySystemInner\b", re.MULTILINE)
RAYS_REALIZATION_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_rays\b", re.MULTILINE)
THREE_CYCLE_RAYS_THEOREM = re.compile(r"^\s*theorem\s+realSystem\b", re.MULTILINE)
THREE_TIP_THEOREM = re.compile(r"^\s*theorem\s+exists_threeTip_parameterRealization\b", re.MULTILINE)
THREE_ORBIT_THEOREM = re.compile(r"^\s*theorem\s+not_countable_renormalizable_parameterRealization\b", re.MULTILINE)
TWO_ORBIT_THEOREM = re.compile(r"^\s*theorem\s+not_countable_two_parameterRealization\b", re.MULTILINE)
REAL_NOT_RENORMALIZABLE_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_not_realRenormalizable\b", re.MULTILINE)
REAL_FINITELY_RENORMALIZABLE_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_realFinitelyRenormalizable\b", re.MULTILINE)
NOT_RECURRENT_RAYS_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_rays_not_recurrent\b", re.MULTILINE)
ALPHA_PUZZLE_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_not_alphaRenormalizable\b", re.MULTILINE)
RAY_SEPARABLE_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_raySeparable\b", re.MULTILINE)
MISSING_PART_THEOREM = re.compile(r"^\s*theorem\s+locallyConnectedSpace_iff_missingPart\b", re.MULTILINE)
TOWER_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_isEmpty_tower\b", re.MULTILINE)
BOUNDED_PERIODS_THEOREM = re.compile(r"^\s*theorem\s+renormPeriod_le_of_falls\b", re.MULTILINE)
RENORM_PERIODS_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_renormPeriods_le\b", re.MULTILINE)
THICK_DOMAIN_THEOREM = re.compile(r"^\s*theorem\s+exists_thick_domain\b", re.MULTILINE)
QUADRATIC_LIKE_RESTRICTION_THEOREM = re.compile(r"^\s*theorem\s+exists_quadraticLike\b", re.MULTILINE)
PUZZLE_PERIODS_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_puzzlePeriods_le\b", re.MULTILINE)
CRITICAL_SEPARATION_THEOREM = re.compile(r"^\s*theorem\s+exists_pair_of_critical\b", re.MULTILINE)
TABLEAU_DEPTH_THEOREM = re.compile(r"^\s*theorem\s+tableau_depth_tsum_top\b", re.MULTILINE)
CYCLES_REPELLING_THEOREM = re.compile(r"^\s*theorem\s+allCyclesRepelling\b", re.MULTILINE)
SATURATED_THEOREM = re.compile(r"^\s*theorem\s+GraphFamily\.sat_of_odd\b", re.MULTILINE)
RAY_SYSTEM_SAT_THEOREM = re.compile(r"^\s*theorem\s+sat\b", re.MULTILINE)
PREPERIODIC_DOMAIN_THEOREM = re.compile(r"^\s*theorem\s+exists_domain_of_preperiodic\b", re.MULTILINE)
PREPERIODIC_REALIZATION_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_of_preperiodic_rays\b", re.MULTILINE)
NOT_RECURRENT_REALIZATION_THEOREM = re.compile(
    r"^\s*theorem\s+nonempty_parameterRealization_of_not_recurrent_preperiodic_rays\b", re.MULTILINE)
SELF_MAP_THEOREM = re.compile(r"^\s*theorem\s+exists_iterates_tendsto_id\b", re.MULTILINE)
ENERGY_BOX_THEOREM = re.compile(r"^\s*theorem\s+energy_box\b", re.MULTILINE)
SMALL_ENERGY_THEOREM = re.compile(r"^\s*theorem\s+subsingleton_of_small_energy\b", re.MULTILINE)
RAY_PERIOD_THEOREM = re.compile(r"^\s*theorem\s+CycleRoot\.exists_ray\b", re.MULTILINE)
BRANCH_THEOREM = re.compile(r"^\s*theorem\s+exists_branch_point\b", re.MULTILINE)
NO_PARABOLIC_THEOREM = re.compile(r"^\s*theorem\s+exists_landing_repelling_of_preperiodic\b", re.MULTILINE)
DYADIC_THEOREM = re.compile(r"^\s*theorem\s+nonempty_parameterRealization_dyadic\b", re.MULTILINE)
HALF_LIMB_THEOREM = re.compile(r"^\s*theorem\s+isConnected_halfLimb\b", re.MULTILINE)
RAY_BRIDGE_THEOREM = re.compile(
    r"^\s*theorem\s+multibrot_two_eq\b", re.MULTILINE
)
REAL_SLICE_THEOREM = re.compile(
    r"^\s*theorem\s+mandelbrot_real_slice\b", re.MULTILINE
)
ROUND_NEST_THEOREM = re.compile(
    r"^\s*theorem\s+divergentModuli_of_scale_law\b", re.MULTILINE
)
FAST_WORDS_THEOREM = re.compile(
    r"^\s*theorem\s+unboundedJumpCap_iff_fastNoRunaway\b", re.MULTILINE
)
FAST_VIRTUAL_THEOREM = re.compile(
    r"^\s*theorem\s+virtual_lemmas_iff_fastNoRunaway\b", re.MULTILINE
)
AE_PERIODS_THEOREM = re.compile(
    r"^\s*theorem\s+ae_aPrioriBounds_of_independent_periods\b", re.MULTILINE
)
SPARSE_THRESHOLDS_THEOREM = re.compile(
    r"^\s*theorem\s+width_le_linear_of_sparse_thresholds\b", re.MULTILINE
)
RUNAWAY_GAP_THEOREM = re.compile(
    r"^\s*theorem\s+linearDichotomy_iff_bounded_or_runaway\b", re.MULTILINE
)
SHRINKING_TAIL_THEOREM = re.compile(
    r"^\s*theorem\s+shrinking_measure_zero_or_one\b", re.MULTILINE
)
FAST_SATELLITE_THEOREM = re.compile(r"^\s*theorem\s+shrinking_mem_residual\b", re.MULTILINE)
UNBOUNDED_CAP_THEOREM = re.compile(
    r"^\s*theorem\s+aPrioriBounds_of_unbounded_cap\b", re.MULTILINE
)
EXP_GROWTH_THEOREM = re.compile(r"^\s*theorem\s+aPrioriBounds_of_expGrowth\b", re.MULTILINE)
UNIFORM_THRESHOLD_THEOREM = re.compile(
    r"^\s*theorem\s+linearDichotomy_iff_uniformThreshold\b", re.MULTILINE
)
CONTRACTION_MODEL_THEOREM = re.compile(r"^\s*theorem\s+width_iterate_le\b", re.MULTILINE)
FOUNDATION_THEOREMS = {
    name: re.compile(rf"^\s*theorem\s+{name}\b", re.MULTILINE)
    for name in (
        "hypDist_triangle", "isDiscAut_iff", "one_sub_sq_mul_norm_deriv_le", "core_geodesic",
        "montel", "hurwitz_zero_free", "riemann_mapping", "isSimplyConnected_iff_hasSqrtProperty",
        "modulus_rectFamily", "grotzsch_extremal", "qc_annulus", "brouwer_closedBall",
        "argument_principle_disc", "rouche_disc", "janiszewski", "isConnected_compl_arc",
        "jordan_curve_not_isPreconnected", "interleaved_paths_meet_closedBall", "area_theorem_tsum",
        "bieberbach", "koebe_quarter", "disc_distortion_ratio", "wielandt", "not_thickeningClaim",
        "collar_of_modulus_ge", "not_R36", "bottcher_theorem",
        "exists_holomorphic_log_of_loops", "bottcher_global_theorem", "rational_rays_land",
        "rays_landing_together_separate", "image_connectedComponentIn_preimage",
        "puzzle_pieces_pull_back", "puzzle_pieces_simply_connected",
        "exists_univalent_inverse", "puzzle_iterate_conformal", "puzzle_critical_piece",
        "puzzle_ring_modulus_critical", "puzzle_ring_modulus_univalent",
        "extLength_ring_sum_le", "puzzle_ring_modulus_sum",
        "extLength_join_le_of_continuum", "subsingleton_of_tsum_ring_eq_top",
        "puzzle_shrinks_of_divergent_moduli",
        "le_extLength_joinFamilyMeasures", "puzzle_ring_modulus_pos",
        "puzzle_ring_modulus_orbit", "puzzle_ring_modulus_orbit_lower",
        "finite_pieces_of_zero", "exists_uniform_ringMod_pos",
        "puzzle_ring_modulus_orbit_definite_of_zero",
        "puzzle_shrinks_of_nonrecurrent",
        "ringModAB_le_two_mul", "ringModAB_le_of_injOn", "puzzle_shrinks_of_divergent_subnest",
        "puzzle_shrinks_of_good_orbits",
        "orbitGood_of_gapFree", "puzzle_shrinks_of_gapFree",
        "puzzle_ring_modulus_child",
        "puzzle_tableau_rule", "puzzle_child_preimage",
        "tsum_modulus_eq_top_of_binary_family",
        "tableau_two_children", "tableau_excellent_child",
        "tableau_first_return_strict", "tableau_tsum_modulus_top",
        "tableau_rules_of_puzzle", "puzzle_ring_modulus_strict_child",
        "puzzle_shrinks_of_excellent_depth",
        "tableau_tsum_modulus_top_of_rules", "puzzle_shrinks_of_recurrent",
        "puzzle_shrinks_of_critical_orbit", "puzzle_depth0_finite",
        "puzzle_ring_modulus_orbit_nested", "puzzle_shrinks_of_recurrent_nested",
        "puzzle_shrinks_of_good_divergent", "puzzle_shrinks_of_recurrent_root",
        "puzzle_shrinks_of_nonrecurrent_good", "puzzle_shrinks_of_critical_orbit_good",
        "volume_frontier_piece", "ringMod_le_of_injOn_single", "puzzle_shrinks_of_nested_divergent",
        "puzzle_shrinks_of_critical_orbit_single",
        "nestedAt_iff_interior", "critical_nest_shrinks_or_trapped", "nest_touches", "exists_recurrent_piece",
        "exists_rayData_of_periodic_landing", "exists_rayData",
        "not_attracting_of_mem_J", "IsInvBottcher.landing_not_attracting", "RayData.one_le_norm_two_mul",
        "pacman_double_cover", "pinch_mem_Γ", "exists_isPacman_of_return",
        "pacman_ring_modulus", "pacman_ring_modulus_recurrent",
        "ringModCut_pos", "ringModCut_le_two_mul", "pacman_cut_ring_modulus",
        "returnBranch_eq_or_disjoint", "firstReturn_univalent_or_pacman", "virtual_branches_univalent",
        "critical_return_dichotomy",
        "exists_retMap_iterate", "virtualJulia_mono", "virtual_chain",
        "ringModAB_chain_sum_le", "chain_shrinks_of_divergent", "virtual_sheet_ring_modulus",
        "fc_iterate_fibre_finite", "pinch_dichotomy", "pinch_alpha_image",
        "piece_zero_not_mem_of_separated", "puzzle_depth0_ge_sectors", "puzzle_depth0_ge_card",
        "piece_zero_eq_of_sector", "sector_action", "sector_piece_surjective",
        "critical_piece_both_sheets", "critical_sector_half_circle",
        "gap_maps_to_piece", "ray_not_mem_domain_one", "gap_cut_of_critical",
        "Θ_in_closed_half_circle", "doubling_on_half_circle", "doubling_injective_on_half_circle",
        "antipode_not_mem_domain_one", "long_gap_cut", "free_arc_gap_cut",
        "sheets_same_piece_of_critical", "critical_of_sheets_same_piece",
        "antipodal_pair_unique",
        "exists_doubling_preimage", "gap_double_off_Θ", "window_gap_maps_to_piece",
        "sector_action_iter", "piece_eq_of_sector_iter",
        "exists_sector_points", "puzzle_depth_ge_sectors", "sheets_distinct_of_noncritical",
        "rank_rotation", "doubling_rotates_ranks",
        "doubling_rotates_ranks_iter", "periodic_card_dvd",
        "chain_shrinks_of_linearLoss", "apriori_iff_linearLoss",
        "tsum_ringModAB_eq_top", "parameterRealization_of_transfer", "chainSystem_realization",
        "ringModAB_pos", "ringModAB_ne_top", "parameterRealization_of_eta",
        "phiM_differentiableOn", "phiM_injOn", "phiM_sq", "log_norm_phiM",
        "isPreconnected_orbit_preimage", "green_le_of_frontier", "isConnected_green_gt",
        "windingNumber_one_add_div_sq_outside", "exists_log_one_add_div_sq_outside",
        "bottcherU_differentiableOn", "bottcherU_fc", "log_norm_bottcherU",
        "continuousAt_green_of_not_mem_K", "continuousAt_ellOut", "continuousAt_phiMExt",
        "differentiableAt_of_pow_eq", "phiMExt_differentiableOn", "log_norm_phiMExt",
        "phiMExt_eq_sign_phiM",
        "dist_potential_seq_green_le", "continuous_green_joint", "isCompact_greenM_band",
        "isConnected_compl_mandelbrot", "isCompact_phiMExt_preimage", "phiMExt_surjective",
        "properHolomorphic_phiMExt", "phiMExt_injOn", "deriv_phiMExt_ne_zero",
        "isOpenMap_phiMExt", "isConnected_equipotential", "isPreconnected_sublevel_greenM",
        "isConnected_mandelbrot_set",
        "isPreconnected_iInter_antitone", "greenM_paraRay", "continuousOn_paraRay",
        "paraRay_eq_iff", "rayAccum_subset_mandelbrot", "isCompact_rayAccum",
        "isConnected_rayAccum",
        "bottcherU_injOn", "bottcherU_surjOn", "continuousOn_psiC", "dynRayOut_paraRay",
        "continuousOn_dynRay", "iterate_eq_of_accum", "iterate_eq_or_indifferent", "rayAccum_subsingleton_of_no_indifferent",
        "snail_lemma", "iterate_eq_or_parabolic", "rayAccum_subsingleton_preperiodic", "rayAccum_subsingleton_of_rat", "para_rays_separate", "wake_diff_M", "rayAccum_periodic_parabolic", "landing_together_dichotomy",
        "phiMExt_conj", "paraRay_one_third_lands",
        "dynRay_lands_at_paraRay_landing", "landing_together_dichotomy_preperiodic",
        "exists_extended_pair", "side_stable", "exists_joinedOff_not_mem", "side_locally_constant", "side_clopen",
        "diff_finite_of_isOpen", "isPreconnected_diff_two_rays", "isPreconnected_diff_two_paraRays",
        "paraRays_land_together", "exists_land_together_of_sideIn", "exists_land_together_of_double",
        "fc_eq_self_of_exterior",
        "exists_continuousOn_closedBall_of_compl_joined", "mandelbrot_locallyConnected_tfae",
        "natCard_components_compl_jordan",
    )
}
WAVE_THEOREMS = {
    name: re.compile(rf"^\s*theorem\s+{name}\b", re.MULTILINE)
    for name in (
        "grotzsch46_iff", "rigidBounded_iff_shrinks", "published_threshold_not_bounded",
        "linearDichotomy_iff_recordTrichotomy", "transfer_iff_phaseParameter_iff_openLC",
        "aPrioriBounds_of_expGrowth_halving", "hulls_shrink_iff_generating_shrink", "chain_bound",
        "virtualTransfer_of_charts", "identification_of_parameter", "freeAPrioriBounds_iff",
        "agmLim_isEquivalent",
    )
}

PROGRESS_MILESTONES = (
    ("Conditional root", ROOT_THEOREM, 1),
    ("Harmonic budget", "UnboundedBudget", 1),
    ("Connected parameter nest", "ConnectedNest", 1),
    ("Virtual-Molecule bridge", "VirtualMoleculeAPrioriControl", 2),
    ("Filled-Julia topology", "filled_julia_set_connected_proved", 2),
    ("Minimal connected hull", "exists_minimal_connected_hull", 2),
    ("Mandelbrot compactness", "isCompact_mandelbrot", 1),
    ("Residual-area envelope", "residualOuterArea_le_four_pi", 1),
    ("Certified interior parameter ball", "ball_quarter_subset_interior_mandelbrot", 1),
    ("Kernel-checked grid bound", "unresolved_volume_le_grid", 2),
    ("A priori bounds from uniform control", SKELETON_THEOREM, 1),
    ("Both uniformities are necessary", SHARPNESS_THEOREM, 1),
    ("A priori bounds are equivalent to a jump cap", JUMPCAP_THEOREM, 1),
    ("Extremal length: series and parallel laws", GROTZSCH_THEOREM, 1),
    ("Tail invariance of the Problem 4.3 statements", TAIL_THEOREM, 1),
    ("Modulus of a round annulus as an extremal length", ANNULUS_THEOREM, 1),
    ("Modulus of a rectangle as an extremal length", RECTANGLE_THEOREM, 1),
    ("Moduli of nested annuli force shrinking (Lemma T from the phase–parameter relation)",
     NEST_THEOREM, 1),
    ("Lemma T is equivalent to its moduli form", EQUIVALENCE_THEOREM, 1),
    ("Grötzsch's inequality for a coarsening of a nest of moduli", COARSE_THEOREM, 1),
    ("Pullback law for the iterates of f_c with area multiplicity 2^p", MULTIPLICITY_THEOREM, 1),
    ("The virtual separation estimate is the shrinking of the virtual hulls",
     VIRTUAL_SHRINKING_THEOREM, 1),
    ("Quasi-invariance of extremal width and of nest moduli under C¹ embeddings of bounded "
     "dilatation", QUASI_INVARIANCE_THEOREM, 1),
    ("Collar estimate: an annulus with a quasi-round collar has a definite modulus",
     COLLAR_THEOREM, 1),
    ("Lemma G from collars: bounded dilatation and definite modulus at the jumps cap them",
     LEVEL_JUMP_THEOREM, 1),
    ("Lemma T from the phase–parameter comparison of the moduli of the levels",
     LEVEL_TRANSFER_THEOREM, 1),
    ("C¹ charts preserve the Hausdorff dimension; the boundary of M has no Hölder "
     "parametrization better than 1/2 (Shishikura)", DIMENSION_THEOREM, 1),
    ("A fiber of positive Hausdorff dimension has a finite total modulus", FIBER_THEOREM, 1),
    ("The boundary parameters with no indifferent cycle have Hausdorff dimension 2: the extra "
     "dimension of the boundary over the smooth curves lies off the skeleton",
     BOUNDARY_SPLIT_THEOREM, 1),
    ("Peano objects of CompHaus are locally connected: MLC as a parametrization by the "
     "interval", PEANO_THEOREM, 1),
    ("The modulus of the round annulus is exactly log(R/r)/2π as the extremal width of its "
     "separating loops", ROUND_THEOREM, 1),
    ("A Teichmüller-type estimate: the size of a nest piece is controlled by the total modulus, "
     "so uniform collars give exponential shrinking", RATE_THEOREM, 1),
    ("The Yoccoz criterion in modulus form: collars at the jumps, the linear dichotomy and the "
     "phase–parameter comparison give local connectivity of M at a parameter, with a "
     "logarithmic depth bound", CRITERION_THEOREM, 1),
    ("Lemma D from stacked annuli: p disjoint sub-annuli of definite modulus give the linear "
     "dichotomy (Grötzsch's inequality for sub-annuli)", STACKING_THEOREM, 1),
    ("In the round model Lemma D is equivalent to the stacked annuli: for round levels the "
     "linear dichotomy holds exactly when the deeper annulus contains p concentric sub-annuli "
     "of definite modulus", STACKING_ROUND_THEOREM, 1),
    ("MLC from the geometric form of the programme: collars, stacked annuli and the "
     "phase–parameter comparison for the level sets of the dictionary replace the abstract "
     "lemmas of the towers", LEVEL_GEOMETRY_THEOREM, 1),
    ("MLC from the lemmas of the programme", PROGRAMME_THEOREM, 1),
    ("Lemma VT from a chosen virtual Julia nest: partially invariant hulls with a "
     "phase–parameter chart give it, and the programme asks for the parameter nest alone",
     VIRTUAL_HULL_ROUTE_THEOREM, 1),
    ("A constant virtual Julia nest violates the separation estimate: the statement for every "
     "virtual Julia nest is false at each parameter whose filled Julia set has empty interior "
     "and contains a Cantor set", VIRTUAL_REFUTATION_THEOREM, 1),
    ("The refutation for every virtual Julia nest holds at c = −2: the filled Julia set of the "
     "Chebyshev map is the real interval [−2, 2], with no interior, and contains a Cantor set",
     VIRTUAL_WITNESS_THEOREM, 1),
    ("Lemma VT is equivalent to its moduli form: a bound on the virtual levels gives a "
     "connected nest with divergent moduli", VIRTUAL_NEST_THEOREM, 1),
    ("Lemma VT from the virtual phase–parameter comparison of the moduli of the virtual levels "
     "with those of a nest in M", LEVEL_VIRTUAL_TRANSFER_THEOREM, 1),
    ("Lemma VD1 from the stacked annuli of the virtual levels: the linear error is a function "
     "of the period", LEVEL_VIRTUAL_DICHOTOMY_THEOREM, 1),
    ("MLC is equivalent to the existence of a dictionary that satisfies the programme: a "
     "locally connected set realizes every budget, so the realization statements hold for every "
     "dictionary and the dictionary without towers satisfies the rest", CONSISTENCY_THEOREM, 1),
    ("Finitely many large copies of M force every nest of copies to shrink: the area argument "
     "of the survey (bounded geometry of the hyperbolic components), and the shrinking of the "
     "diameters of the copies with their period as a form of MLC", COPY_CHAIN_THEOREM, 1),
    ("The tuning monoid acts on binary words by substitution, and its only invertible elements "
     "are the identity and the exchange of the digits, which is complex conjugation",
     TUNING_WORDS_THEOREM, 1),
    ("Fast satellite words shrink with no a priori bound: the continuity of the tuning and small "
     "satellite copies (the Yoccoz bound on the limbs) make every word that infinitely often "
     "outruns the modulus of continuity of its prefix shrink to a necklace point, and the "
     "shrinking words are residual in the space of words", FAST_SATELLITE_THEOREM, 1),
    ("Shrinking of satellite chains is a tail property: all words over a family shrink or the "
     "words that do not are dense, and for independent random windows the probability of "
     "shrinking is 0 or 1 (Kolmogorov's law)", SHRINKING_TAIL_THEOREM, 1),
    ("The gap theorem: a tower has the linear dichotomy exactly when it has a priori bounds or "
     "its degeneration runs away; given the dichotomy the cap and the contraction of the "
     "programme say that it does not run away, and bounds on average type are enough",
     RUNAWAY_GAP_THEOREM, 1),
    ("Sparse thresholds: an arbitrary error of the dichotomy at the periods of the windows, at "
     "most linear in the level along the word, and an exponential bound at infinitely many levels "
     "give a degeneration at most linear in the level, so the moduli have a divergent sum",
     SPARSE_THRESHOLDS_THEOREM, 1),
    ("Bounded windows: the published compactness constant of a window of adjacent periods and the "
     "linear dichotomy give a priori bounds as soon as infinitely many windows are bounded, so a "
     "tower without bounds has a large period in every window from some level on",
     BOUNDED_WINDOWS_THEOREM, 1),
    ("Lemma G of Problem 4.3 needs to be proved only for the fast words: given the dichotomy and "
     "the window-local growth, the jump cap at the large periods is equivalent to the absence of "
     "runaway for the towers in which every window contains a large period, and the other towers "
     "have a priori bounds", FAST_WORDS_THEOREM, 1),
    ("The contraction and the cap of Problem 4.4 need to be proved only for the fast virtual "
     "words: given VD1, VD2 and the window-local growth, VT1 with VG2 is equivalent to the "
     "absence of runaway of the virtual towers in which every window contains a large period",
     FAST_VIRTUAL_THEOREM, 1),
    ("Fast towers have an infinite geometric mean: if no window of relative periods is bounded "
     "infinitely often, the period of the level n exceeds L^n for every L, so the criterion on "
     "geometric means is contained in the window criterion", GEOMETRIC_MEAN_THEOREM, 1),
    ("A fast tower outside the published criteria: the relative periods k + 2 have no bounded "
     "window, no quadratic growth (Cheraghi–Shishikura) and no growth of Levin, so Problem 4.3 "
     "contains the polynomial towers", OUTSIDE_PUBLISHED_THEOREM, 1),
    ("Redkin's backward scheme (a claim; its analytic estimates are hypotheses of the theorem and "
     "not of the root): the backward induction of Theorem 2.4, the gap condition for nondecreasing "
     "denominators, and the shrinking of the nested copies of the tower k + 2, which no published "
     "criterion reaches; Lemmas G and D do not follow", REDKIN_SCHEME_THEOREM, 1),
    ("Redkin's one-level transfer, proved: the algebra (2.6)-(2.7) of the comparison of logarithms "
     "and Lemma 2.3 with the order of the constants that prevents a loss at every step, over the "
     "complex numbers and with no hypothesis about the Mandelbrot set", REDKIN_TRANSFER_THEOREM, 1),
    ("Redkin's transfer in two stages, proved: the bound |Λ| ≤ c* (2.9) holds without the quadratic "
     "estimate (2.2), so the scheme reads (2.2) only once R ≤ c* on the whole copy, as Proposition 2.1 "
     "requires; the weight of one step is √q(i+1)·q(i+2) of Proposition 2.2 and the indices stay in "
     "d ≥ 3, i + d + 2 ≤ n (the review of D. Redkin on PR #102)", REDKIN_FIRST_STAGE_THEOREM, 1),
    ("Redkin's growth criterion, proved: the hypothesis (2.13) gives the gap condition (2.12), and "
     "the example q(2k-1) = k^5 + 2, q(2k) = k^3 + 2, whose ratios are unbounded, satisfies it",
     REDKIN_GROWTH_THEOREM, 1),
    ("Redkin's counting lemmas, proved (Part II, a claim): the shape of a row (Lemma 2.1) and the "
     "predecessors (Lemma 3.2: q(s) <= q(k)^(7/8) at an earlier index within C0 log q(k) positions), "
     "over real sequences, with the threshold chosen first; the analytic hypotheses (A) and (B) "
     "are not used", REDKIN_COUNTING_THEOREM, 1),
    ("The open lemmas are pairwise independent: for bounded relative periods the dichotomy and the "
     "exponential bound (VD1, VT1) do not imply each other, for unbounded ones the linear dichotomy and "
     "the jump cap (D, G; VD2, VG2) do not, and neither member of a pair gives a priori bounds, so no "
     "lemma closes by the logic of the programme alone", FIELD_INDEPENDENCE_THEOREM, 1),
    ("Lemma T is tight: a realization of a budget at c lies between the two pointwise forms of the "
     "local connectivity of M at c, so the transfer lemmas are pointwise MLC on their classes; at the "
     "interior parameters every budget is realized, so the field is needed only on the boundary",
     TRANSFER_TIGHT_THEOREM, 1),
    ("The real slice of the Mandelbrot set is [-2, 1/4]: the interval [-b, b] with b^2 = b - c is "
     "invariant for c in [-2, 1/4], and the real orbit grows by c - 1/4 at every step for c > 1/4; the "
     "base of the real-line subclass of Lemma T", REAL_SLICE_THEOREM, 1),
    ("Girving's ray library joined to the tree: the Multibrot set of degree 2 of girving/ray, defined by "
     "non-escape on the Riemann sphere, is MandelbrotSet, so its Böttcher isomorphism and the "
     "connectedness of M and of its complement apply; bounded and non-escaping critical orbits agree "
     "(the statement of Formal Conjectures is the statement of the tree)", RAY_BRIDGE_THEOREM, 1),
    ("The 1/2-limb located: the parameter ray of angle 1/2 lands at the tip −2 and the ray of angle 0 at "
     "the cusp 1/4, the tip lies in the wake of the rays 1/3 and 2/3 at the root −3/4, and the closed "
     "limb M ∩ closure(wake) is connected; the first wake around the tip, where Lemma T is to be closed",
     HALF_LIMB_THEOREM, 1),
    ("Shrinking wakes give local connectivity in the weak sense: if a parameter lies in wakes of ray "
     "pairs whose closed limbs shrink to it, M is connected im kleinen there; the open form that Lemma T "
     "asks for needs, in addition, M connected in the open wakes", WAKE_LC_THEOREM, 1),
    ("The rays 1/3 and 2/3 along the real segment: for every real c in [−2, −3/4) the dynamical rays of "
     "angles 1/3 and 2/3 land together at a fixed point of f_c (mirror rays, real fixed points of f² at "
     "the tip, and the landing dichotomy on the segment); a first step of the parameter–dynamical link "
     "inside the 1/2-limb", REAL_SEGMENT_RAYS_THEOREM, 1),
    ("The second wake around the tip, real case: the landing points of the parameter rays 1/6, 1/4, "
     "1/12 and 5/12 are reduced to explicit roots and the parabolic parameters 1/4, −3/4, and a real "
     "landing point of the ray 5/12 in [−2, −3/4) is the real root −1.5437 of c³ + 2c² + 2c + 2; at the "
     "tip the Böttcher coordinate is the Joukowski map and the ray θ of f_{−2} lands at 2 cos 2πθ",
     REAL_FIVE_TWELFTHS_THEOREM, 1),
    ("The cusp is not a landing point of the rays 1/6, 1/12 and 5/12: at c = 1/4 the ray 0 lands at the "
     "parabolic fixed point 1/2, and a periodic ray landing at the landing point of a fixed ray is fixed "
     "(doubling rotates the ranks of the rays at α, and the fixed ray makes the rotation trivial)",
     QUARTER_CUSP_THEOREM, 1),
    ("The ray 1/4 does not land at the cusp: periodic rays of period at most 3 do not land there (the only "
     "parabolic point of period dividing 3 at c = 1/4 is 1/2), so the rays 1/7 and 6/7 would land in the wakes "
     "of the rays 0, 1/4 and 3/4, 1 at the roots of 16c² + 4c + 7, and the ray 2/7 at −7/4, which the ray 1/3 "
     "and the real segment [−3/4, 1/4] exclude",
     QUARTER_RAY_CUSP_THEOREM, 1),
    ("The root −3/4 is not a landing point of the rays 1/6, 1/12 and 5/12: the wake of such a ray and the "
     "ray 1/3 would separate two rays that land together (1/7 and 2/7, 1/15 and 2/15, 2/5 and 3/5); the ray "
     "2/5 lands on the real axis because the non-real parabolic parameters of period 4 are landing points of "
     "the rays 1/15, 14/15, 1/5, 4/5 outside the 1/2-limb, and a ray of period 4 does not land at −3/4 (all "
     "periodic rays at a fixed point have one period)",
     HALF_ROOT_THEOREM, 1),
    ("The rays 5/12 and 7/12 land at the real root −1.5437 of c³ + 2c² + 2c + 2: the landing point lies in the "
     "1/2-limb, and its non-real candidates are the landing points of the rays 1/6 (±i), 1/4 and 1/12 or of their "
     "mirror images, all outside the 1/2-limb; on the real axis it lies left of −3/4",
     SECOND_WAKE_ROOT_THEOREM, 1),
    ("Round parameter pieces: pieces that contain a disk at the scale s(j) and lie in a disk at "
     "the scale s(j+1), with s(j+1) q(j+1)^2 <= C s(j), have divergent moduli; the roundness of "
     "the pieces is the only analytic input, so this is Lemma T for the chains of the necklace "
     "with growing denominators", ROUND_NEST_THEOREM, 1),
    ("Independent relative periods have a priori bounds almost surely, for any law of the periods "
     "and with no moment: two adjacent small periods occur infinitely often by the second "
     "Borel–Cantelli lemma on disjoint blocks; the words with infinitely many bounded windows are "
     "also residual, jointly with the shrinking words", AE_PERIODS_THEOREM, 1),
    ("No Teichmüller contraction is needed for a tower of unbounded relative periods: a cap on "
     "the jumps at the large periods and the linear dichotomy give a priori bounds by a record "
     "argument", UNBOUNDED_CAP_THEOREM, 1),
    ("The recursion runs on the published exponential form of the Teichmüller contraction: "
     "exponential growth and the dichotomy give a priori bounds for bounded relative periods",
     EXP_GROWTH_THEOREM, 1),
    ("Lemma D is equivalent to an abstract period-independent threshold, the analogue of the "
     "threshold in Kahn's theorem on the loss of weight", UNIFORM_THRESHOLD_THEOREM, 1),
    ("Linear escape of a renormalization orbit: a one-Lipschitz step and a quasi-invariant "
     "width give the exponential bound of the published contraction", CONTRACTION_MODEL_THEOREM,
     1),
    ("Wave 1 · Lemma G: Grötzsch's estimate (4.6) is an equivalence, "
     "(1 − δ) W ≤ W ⊕ y exactly when y ≥ C_δ W with C_δ = (1 − δ)/δ",
     WAVE_THEOREMS["grotzsch46_iff"], 1),
    ("Wave 1 · Lemma G: in a compact space the rigidity of the members with a priori bounds is "
     "the shrinking of the prefix classes at them (the closure step of the satellite route)",
     WAVE_THEOREMS["rigidBounded_iff_shrinks"], 1),
    ("Wave 1 · Lemma D: the threshold of Kahn's loss of weight is unbounded along the periods "
     "of a tower of unbounded relative periods, so the published form cannot be used as it is",
     WAVE_THEOREMS["published_threshold_not_bounded"], 1),
    ("Wave 1 · Lemma D: the linear dichotomy is equivalent to the trichotomy at the record "
     "levels", WAVE_THEOREMS["linearDichotomy_iff_recordTrichotomy"], 1),
    ("Wave 1 · Lemma T: Transfer, its moduli form and the open local connectivity of M at the "
     "parameters with a bound are equivalent",
     WAVE_THEOREMS["transfer_iff_phaseParameter_iff_openLC"], 1),
    ("Wave 1 · Teichmüller contraction: a uniform exponential base and the halving dichotomy "
     "give a priori bounds with no cap and no bound on the periods",
     WAVE_THEOREMS["aPrioriBounds_of_expGrowth_halving"], 1),
    ("Wave 1 · Virtual hulls: the shrinking of the hulls is the shrinking of their generating "
     "sets", WAVE_THEOREMS["hulls_shrink_iff_generating_shrink"], 1),
    ("Wave 1 · Problem 4.4: a bound on a finite chain of levels that does not depend on its "
     "length", WAVE_THEOREMS["chain_bound"], 1),
    ("Wave 1 · Lemma VT from charts: phase–parameter charts at the virtual levels give the "
     "virtual transfer", WAVE_THEOREMS["virtualTransfer_of_charts"], 1),
    ("Wave 1 · Alternative routes: a nest with expanding scaling data and a bounded chain "
     "shrinks to its parameter, and M is locally connected there (an abstract skeleton)",
     WAVE_THEOREMS["identification_of_parameter"], 1),
    ("Wave 1 · Foundations: given Riemann–Hurwitz for degree two, free a priori bounds of "
     "the dynamics are bounded towers", WAVE_THEOREMS["freeAPrioriBounds_iff"], 1),
    ("Foundations · the hyperbolic distance of the disc, 2 artanh of the pseudo-hyperbolic distance, satisfies the triangle inequality", FOUNDATION_THEOREMS["hypDist_triangle"], 1),
    ("Foundations · the holomorphic automorphisms of the disc are the rotations of the Möbius maps (z − a)/(1 − āz)", FOUNDATION_THEOREMS["isDiscAut_iff"], 1),
    ("Foundations · Schwarz–Pick: a holomorphic self-map of the disc contracts the hyperbolic metric, (1 − |z|²)|f′(z)| ≤ 1 − |f(z)|²", FOUNDATION_THEOREMS["one_sub_sq_mul_norm_deriv_le"], 1),
    ("Foundations · the core circle of the round annulus 1 < |z| < R is a closed geodesic of hyperbolic length 2π²/log R", FOUNDATION_THEOREMS["core_geodesic"], 1),
    ("Foundations · Montel: a locally bounded sequence of holomorphic functions has a locally uniformly convergent subsequence", FOUNDATION_THEOREMS["montel"], 1),
    ("Foundations · Hurwitz: a locally uniform limit of zero-free holomorphic functions on a domain is zero-free or zero", FOUNDATION_THEOREMS["hurwitz_zero_free"], 1),
    ("Foundations · the Riemann mapping theorem: a simply connected proper subdomain of the plane is conformally equivalent to the disc", FOUNDATION_THEOREMS["riemann_mapping"], 1),
    ("Foundations · a domain of the plane is simply connected exactly when every zero-free holomorphic function on it has a holomorphic square root", FOUNDATION_THEOREMS["isSimplyConnected_iff_hasSqrtProperty"], 1),
    ("Foundations · the modulus of the curves of a rectangle that join its vertical sides is the ratio of its sides", FOUNDATION_THEOREMS["modulus_rectFamily"], 1),
    ("Foundations · Grötzsch's extremal problem: a K-quasiconformal map between rectangles that respects the sides has K at least the ratio of their moduli", FOUNDATION_THEOREMS["grotzsch_extremal"], 1),
    ("Foundations · a K-quasiconformal map between round annuli distorts the modulus by at most K", FOUNDATION_THEOREMS["qc_annulus"], 1),
    ("Foundations · Brouwer: every continuous self-map of a closed disc of the plane has a fixed point", FOUNDATION_THEOREMS["brouwer_closedBall"], 1),
    ("Foundations · the argument principle: the winding number of f on a circle counts the zeros of f inside", FOUNDATION_THEOREMS["argument_principle_disc"], 1),
    ("Foundations · Rouché's theorem for analytic functions on a closed disc", FOUNDATION_THEOREMS["rouche_disc"], 1),
    ("Foundations · Janiszewski's theorem: two compact sets with connected intersection that separate neither of two points do not separate them together", FOUNDATION_THEOREMS["janiszewski"], 1),
    ("Foundations · an arc does not separate the plane", FOUNDATION_THEOREMS["isConnected_compl_arc"], 1),
    ("Foundations · the Jordan curve theorem, the separation half: the complement of every Jordan curve is disconnected", FOUNDATION_THEOREMS["jordan_curve_not_isPreconnected"], 1),
    ("Foundations · two paths of a disc between interleaved boundary points meet", FOUNDATION_THEOREMS["interleaved_paths_meet_closedBall"], 1),
    ("Foundations · Grönwall's area theorem for univalent functions on the outside of the disc", FOUNDATION_THEOREMS["area_theorem_tsum"], 1),
    ("Foundations · Bieberbach's theorem |a₂| ≤ 2 for the class S", FOUNDATION_THEOREMS["bieberbach"], 1),
    ("Foundations · the Koebe one-quarter theorem", FOUNDATION_THEOREMS["koebe_quarter"], 1),
    ("Foundations · Koebe distortion on a disc: the derivative of a univalent map varies by a bounded factor on a smaller disc", FOUNDATION_THEOREMS["disc_distortion_ratio"], 1),
    ("Foundations · Wielandt's theorem: a primitive nonnegative M×M matrix has a positive power of every order at least (M − 1)² + 1, and the bound is sharp", FOUNDATION_THEOREMS["wielandt"], 1),
    ("Foundations · the thickening estimate of the trees is false: a counterexample with explicit discs, and the reverse Grötzsch inequality", FOUNDATION_THEOREMS["not_thickeningClaim"], 1),
    ("Foundations · a full continuum of modulus at least m₀ in a simply connected domain has a "
     "round collar: a Riemann map sends it into the disc of radius 1 − e^{−2π/m₀} (entry R59, from "
     "the Riemann mapping theorem and Koebe)", FOUNDATION_THEOREMS["collar_of_modulus_ge"], 1),
    ("Foundations · Böttcher's theorem near infinity: for z² + c the coordinate φ_c(z) = z·exp ∑ 2^{−(j+1)} Log(1 + c/z_j²) "
     "is holomorphic and injective outside a disc, satisfies φ_c(z² + c) = φ_c(z)², has modulus exp of the Green function "
     "of K_c, and is the only solution with φ(z)/z → 1", FOUNDATION_THEOREMS["bottcher_theorem"], 1),
    ("Foundations · logarithms from winding numbers: a zero-free holomorphic function on a connected open set "
     "whose image under every loop winds zero times around 0 has a holomorphic logarithm (the lifting "
     "criterion for exp, from the change of logarithm of a path)", FOUNDATION_THEOREMS["exists_holomorphic_log_of_loops"], 1),
    ("Foundations · Böttcher's theorem on the whole basin of infinity: for c in the Mandelbrot set the coordinate "
     "extends to a conformal isomorphism of the complement of K_c onto the exterior of the unit disc, with "
     "φ(z² + c) = φ(z)², log|φ| the Green function, and a holomorphic inverse (the topological input is "
     "that K_c is connected, through the winding numbers of loops around 0 and the two roots of z² + c)",
     FOUNDATION_THEOREMS["bottcher_global_theorem"], 1),
    ("Foundations · every external ray of rational angle lands (c in the Mandelbrot set): the ray "
     "s ↦ ψ(exp(2πiq + s)) of the inverse Böttcher coordinate converges, as s → 0, to a point of the Julia set "
     "(the oscillation of the ray over a window [s, 2^p s] tends to 0 by Montel and the empty interior of ∂K_c; "
     "cluster values of a periodic ray are fixed points of f^p, whose zeros are isolated; preperiodic rays "
     "are pulled back along f^k)", FOUNDATION_THEOREMS["rational_rays_land"], 1),
    ("Foundations · two external rays that land at the same point separate the exterior sectors: for c in the "
     "Mandelbrot set, no path avoiding the two rays and their common landing point joins a point of the sector between "
     "the angles to a point of the complementary sector (winding numbers of the loops through the landing point "
     "closed up by the two arcs of an equipotential; no Jordan curve theorem)",
     FOUNDATION_THEOREMS["rays_landing_together_separate"], 1),
    ("Foundations · the component of the preimage of an open set under a continuous open proper map of the plane is "
     "mapped onto the component of the set (the image of the component is open, and closed in the target by "
     "properness); used for the pull-back of puzzle pieces under z² + c",
     FOUNDATION_THEOREMS["image_connectedComponentIn_preimage"], 1),
    ("Foundations · pull-back of Yoccoz puzzle pieces under z² + c, over the rays at a fixed point (conditional on the "
     "Douady-Hubbard landing hypothesis RayData): the pieces of depth n+1 are open and nested in those of depth n, "
     "f maps a piece of depth n+1 onto the piece of depth n, and f^(n+1) onto a piece of depth 0; the ray graph is "
     "closed and forward invariant",
     FOUNDATION_THEOREMS["puzzle_pieces_pull_back"], 1),
    ("Foundations · the Yoccoz puzzle pieces are simply connected, over the rays at a fixed point (conditional on the "
     "Douady-Hubbard landing hypothesis RayData, finitely many rational rays permuted by doubling): every loop in a "
     "piece has winding number 0 about every point outside it, because each such point lies on an unbounded connected "
     "set disjoint from the piece (rays, their landing points, tails of rays; psi is odd, so every preimage of the "
     "landing point is the landing point of a preimage ray); no Riemann-Hurwitz formula",
     FOUNDATION_THEOREMS["puzzle_pieces_simply_connected"], 1),
    ("Foundations · univalent inverse branch of z² + c: on a connected open set U not containing the critical value c "
     "and all of whose loops have winding number 0 about the points outside it, w - c has a holomorphic square root, the "
     "preimage of U splits into two disjoint open connected components, and z² + c maps each biholomorphically onto U "
     "(holomorphic logarithm from winding numbers, open mapping theorem)",
     FOUNDATION_THEOREMS["exists_univalent_inverse"], 1),
    ("Foundations · f^n is a conformal isomorphism of a Yoccoz puzzle piece of depth n onto a piece of depth 0 whenever "
     "the critical value avoids the intermediate pieces (conditional on the Douady-Hubbard landing hypothesis RayData): "
     "f^n is injective on the piece and maps it onto the depth-0 piece; the step is the univalent branch on the simply "
     "connected piece",
     FOUNDATION_THEOREMS["puzzle_iterate_conformal"], 1),
    ("Foundations · the critical Yoccoz puzzle piece is the whole preimage (conditional on the Douady-Hubbard landing "
     "hypothesis RayData): if the piece of depth n around f(x) contains the critical value, the piece of depth n+1 "
     "around x contains the critical point 0 and equals the full preimage under z² + c, because every component of the "
     "preimage maps onto the piece and so contains a preimage of the critical value; f has degree 2 on it",
     FOUNDATION_THEOREMS["puzzle_critical_piece"], 1),
    ("Foundations · halving of the modulus of a Yoccoz puzzle ring by the double cover (conditional on the "
     "Douady-Hubbard landing hypothesis RayData and on the interior condition that the closure of a depth-1 piece "
     "misses the rays): when the critical value lies in the inner piece, the modulus of the ring P_n(f x) minus P_{n+1}(f x) "
     "is at most twice that of P_{n+1}(x) minus P_{n+2}(x); moduli are extremal lengths of the joining curves, compared by the "
     "bounded-fibre transport lemma, with no conformal chart of the rings",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_critical"], 1),
    ("Foundations · the modulus of a Yoccoz puzzle ring does not decrease under a univalent pull-back (conditional on "
     "RayData and the interior conditions): when the critical value avoids P_m(f x), the modulus of P_{m+1}(f x) minus "
     "P_{m+2}(f x) is at most that of P_{m+2}(x) minus P_{m+3}(x); the nesting closure P_{k+1}(y) in P_k(y) follows from the "
     "closure of the depth-1 piece around f^k y missing the rays",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_univalent"], 1),
    ("Foundations · the Grötzsch sum for nested rings, in the joining-curve form: for open sets P_0, ..., P_N with "
     "closure P_{j+1} in P_j, the extremal lengths of the curves joining the frontier of P_{j+1} to that of P_j in the "
     "closed rings add up to at most the extremal length of the curves joining the frontier of P_N to that of P_0 "
     "(a joining arc is cut at the last time it meets the frontier of P_{j+1} and the next time it meets that of P_j; "
     "the cuts lie in the open rings up to H^1-null endpoints and are H^1-disjoint; no conformal chart of the rings)",
     FOUNDATION_THEOREMS["extLength_ring_sum_le"], 1),
    ("Foundations · the moduli of the Yoccoz puzzle rings add up (conditional on RayData and on the interior condition "
     "that the closures of the depth-1 pieces around the orbit points miss the rays): the sum over j < N of the moduli "
     "of P_j(y) minus P_{j+1}(y) is at most the modulus of P_0(y) minus P_N(y), the series law applied to the nest of "
     "pieces compactly nested by the interior condition",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_sum"], 1),
    ("Foundations · a Teichmüller-type bound for joining curves, by averaging a circle and a ray: if open sets "
     "Pin and Pout have closure Pin in Pout and closure Pout in the disc B(p, R), and Pin contains a connected set through "
     "p and a point at distance at least D, then the extremal length of the curves of the ring joining the frontier of Pin "
     "to that of Pout is at most 8 pi + log(2R/D)/pi (every circle of radius s < D meets the continuum; a curve is a circular "
     "arc to a direction followed by the ray; the average over the directions and the radii is bounded by two Cauchy-Schwarz "
     "estimates in polar coordinates; no symmetrization, no conformal map)",
     FOUNDATION_THEOREMS["extLength_join_le_of_continuum"], 1),
    ("Foundations · divergent moduli leave no continuum: for open sets P_0, P_1, ... with closure P_{j+1} in P_j and P_0 "
     "bounded, if the extremal lengths of the joining curves of the rings closure P_j minus P_{j+1} have divergent sum, "
     "every connected subset of the intersection of the P_j has at most one point (the Grotzsch sum bounds the partial "
     "sums by the Teichmuller-type bound whenever the intersection contains a connected set with two points)",
     FOUNDATION_THEOREMS["subsingleton_of_tsum_ring_eq_top"], 1),
    ("Foundations · divergent moduli shrink the Yoccoz nest (conditional on RayData and on the interior condition that the "
     "closures of the depth-1 pieces around the orbit points miss the rays): if a point lies in every puzzle domain and the "
     "moduli of the rings P_j(y) minus P_{j+1}(y) have divergent sum, every connected subset of the intersection of the "
     "pieces P_j(y) has at most one point",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_divergent_moduli"], 1),
    ("Foundations · a definite modulus from a positive width: the extremal length of the curves of a set G of finite "
     "area joining two sets at distance at least delta is at least delta squared over the area of G (the test metric is the "
     "indicator of G, and a connected set containing two points at distance delta has Hausdorff length at least delta, by "
     "the 1-Lipschitz projection onto the line through them)",
     FOUNDATION_THEOREMS["le_extLength_joinFamilyMeasures"], 1),
    ("Foundations · a ring of the Yoccoz puzzle has a positive modulus (conditional on RayData and on the interior "
     "condition that the closure of the depth-1 piece around the orbit point misses the rays): the pieces are bounded and "
     "compactly nested, so the frontiers of P_{n+1}(y) and P_n(y) are at positive distance, and the modulus of the ring is "
     "at least delta squared over its area",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_pos"], 1),
    ("Foundations · transport of the modulus along an orbit (conditional on RayData and on the interior condition): "
     "over the orbit y, f y, ..., f^N y, a step is critical when the critical value lies in the inner piece and univalent "
     "otherwise, and the modulus of the ring of depth n+1 at f^N y is at most 2 to the number of critical steps times the "
     "modulus of the ring of depth n+N+1 at y (iteration of the halving and of the univalent pull-back of the sixth brick)",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_orbit"], 1),
    ("Foundations · a definite modulus at the end of an orbit is a definite modulus at its beginning: any lower bound delta "
     "for the modulus of the ring of depth n+1 at f^N y gives the lower bound delta over 2 to the number of critical steps "
     "for the ring of depth n+N+1 at y",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_orbit_lower"], 1),
    ("Foundations · finitely many pieces at depth 0 give finitely many pieces at every depth (conditional on the count q "
     "of the sectors cut by the rays): every piece of depth n+1 maps onto a piece of depth n, so it contains one of the "
     "at most two preimages of a chosen point of that piece",
     FOUNDATION_THEOREMS["finite_pieces_of_zero"], 1),
    ("Foundations · a uniform lower bound for the moduli of the rings of one depth: if there are finitely many pieces of "
     "depth n+1 and the rings of depth n around the points of a set S are compactly nested, the moduli of those rings are "
     "bounded below by a positive constant (the modulus depends on the point only through the piece of depth n+1, so it "
     "takes finitely many values, each positive)",
     FOUNDATION_THEOREMS["exists_uniform_ringMod_pos"], 1),
    ("Foundations · a definite modulus along every good orbit (conditional on RayData, on the interior condition and on "
     "the count of the depth-0 pieces): there is delta > 0 such that for every orbit y, ..., f^N y of good steps ending in "
     "a set where the rings are compactly nested, the ring of depth n+N+1 at y has modulus at least delta over 2 to the "
     "number of critical steps",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_orbit_definite_of_zero"], 1),
    ("Foundations · the pieces around a non-recurrent point shrink (the first case of Yoccoz's argument; conditional on "
     "RayData, on the interior condition along the orbit and on the count of the depth-0 pieces): if the orbit of y never "
     "enters the piece of depth m of the critical value, every step of the orbit is univalent, every ring around y of "
     "depth above m has modulus at least a fixed positive constant, the moduli add up to infinity, and every connected "
     "subset of the intersection of the pieces around y has at most one point",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_nonrecurrent"], 1),
    ("Foundations · halving of the modulus of the ring between pieces of arbitrary depths a and b (the generalization of "
     "the critical case of the sixth brick, needed for the levels of the principal nest): if the critical value lies in "
     "the inner piece of depth b around f(x) and its closure lies in the piece of depth a, the modulus of the ring "
     "between depths a and b around f(x) is at most twice the modulus of the ring between depths a+1 and b+1 around x",
     FOUNDATION_THEOREMS["ringModAB_le_two_mul"], 1),
    ("Foundations · pull-back of the modulus of the ring between depths a and b along a univalent branch: if f is "
     "injective on the piece of depth a around x, the modulus of the ring between depths a and b around f(x) is at most "
     "the modulus of the ring between depths a+1 and b+1 around x",
     FOUNDATION_THEOREMS["ringModAB_le_of_injOn"], 1),
    ("Foundations · divergent moduli of a subnest shrink the pieces (the shrinking criterion for the principal nest of "
     "Yoccoz; conditional on RayData and on the interior condition): for a strictly increasing sequence of depths, if the "
     "moduli of the rings between consecutive depths around y have divergent sum, every connected subset of the "
     "intersection of the pieces around y has at most one point",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_divergent_subnest"], 1),
    ("Foundations · the pieces around y shrink when the good orbit lengths are numerous enough (conditional on RayData, "
     "the interior condition and the count of the depth-0 pieces): for a set G of orbit lengths N whose orbit has good "
     "steps with the set C(N) of critical steps, a definite lower bound delta over 2 to the size of C(N) holds for the "
     "modulus of the ring of depth n+N+1, so if the sum over G of 2 to the minus size of C(N) is infinite, every "
     "connected subset of the intersection of the pieces around y has at most one point (the non-recurrent case is "
     "G equal to the naturals and C(N) empty)",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_good_orbits"], 1),
    ("Foundations · the steps of an orbit are classified by the position of the critical value in the pieces around the "
     "orbit points: an orbit length is gap-free when at each step the critical value lies in the piece of depth n+k+2 "
     "around the orbit point (a critical step) or avoids the piece of depth n+k (a univalent step), the two excluded depths "
     "being the gap; a gap-free orbit length has good steps, with the critical steps read off from the position of c",
     FOUNDATION_THEOREMS["orbitGood_of_gapFree"], 1),
    ("Foundations · the pieces around y shrink when the gap-free orbit lengths are numerous enough (conditional on RayData, "
     "the interior condition and the count of the depth-0 pieces): if the sum over the gap-free orbit lengths N of 2 to the "
     "minus the number of critical steps diverges, every connected subset of the intersection of the pieces around y has at "
     "most one point; the hypothesis involves only the depth to which the orbit follows the critical value",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_gapFree"], 1),
    ("Foundations · a child of the critical ring has at least half the modulus of its parent (conditional on RayData and "
     "the interior condition): if the critical orbit is back in the piece of depth n+2 around 0 at time N and stays out of "
     "the pieces of depth n+N-i around 0 at the times 0 < i < N in between, the modulus of the ring of depth n+1 around 0 "
     "is at most twice the modulus of the ring of depth n+N+1 around 0; the critical value lies in the piece of depth k "
     "around f x exactly when x lies in the piece of depth k+1 around 0, so the steps are read off from the returns of the "
     "orbit to the critical pieces (the tableau of Branner, Hubbard and Yoccoz)",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_child"], 1),
    ("Foundations · the rule of the tableau of the critical orbit: if f^i(0) lies in the piece of depth s around 0 and t "
     "is at most s, then f^(i+t)(0) lies in the piece of depth s-t around 0 exactly when f^t(0) does, because f^t carries the "
     "piece of depth s around 0 onto the piece of depth s-t around f^t(0); this single statement contains the second and third "
     "tableau rules of Branner, Hubbard and Yoccoz",
     FOUNDATION_THEOREMS["puzzle_tableau_rule"], 1),
    ("Foundations · the preimage property of a child of a critical ring (conditional on RayData): if the critical orbit is back "
     "in the piece of depth p+1 around 0 at time M+1 and stays out of the pieces of depth p+M+1-i around 0 at the times "
     "0 < i <= M, then every point of the piece of depth p+M+1 around 0 that f^(M+1) carries into the piece of depth p+1 "
     "already lies in the critical piece of depth p+M+2, so a semi-critical column at the depth of the child is carried to a "
     "semi-critical column at the depth of the parent (the iterate of f is injective on the piece around c by the univalence "
     "of each step)",
     FOUNDATION_THEOREMS["puzzle_child_preimage"], 1),
    ("Foundations · the counting of the descendants of a critical annulus (Branner, Hubbard, Yoccoz): given moduli m p with "
     "a child relation (p < q, m p <= 2 m q, at most one parent for each q) and a family of depths closed under children each "
     "of whose members has two different children, the generation k of the descendants of a member of nonzero modulus has the "
     "total modulus at least that of the member (an injection of the generation k with its two children into the generation k+1), "
     "the generations are disjoint (one parent, the depth increases), so the sum of all the moduli is infinite",
     FOUNDATION_THEOREMS["tsum_modulus_eq_top_of_binary_family"], 1),
    ("Foundations · an excellent depth has two strict children (Branner, Hubbard, Yoccoz; abstract tableau of the critical orbit): "
     "if no column of the tableau has semi-critical depth p or p+1, the first return k to the piece of depth p+1 and the first "
     "return after the shadow of k are two different children; the proof is a chain lemma, by strong induction, for the columns "
     "k+t in the shadow of k (the returns among them are the multiples of k, their heights drop by k at each step, and their reach "
     "does not exceed that of k), which uses the rule of the tableau and the preimage of a child",
     FOUNDATION_THEOREMS["tableau_two_children"], 1),
    ("Foundations · the strict child of an excellent depth is excellent: a column of semi-critical depth p+N or p+N+1 is carried "
     "by the return N to a column of semi-critical depth p or p+1 (the third rule of the tableau), so an excellent depth has only "
     "excellent descendants",
     FOUNDATION_THEOREMS["tableau_excellent_child"], 1),
    ("Foundations · the first return to the critical piece is a strict child beyond the depth of the critical value: if p exceeds "
     "the semi-critical depth of the critical value, a return preceded by a column of semi-critical depth p+1 would give a "
     "critical value in the piece of depth p; with the uniqueness of the parent of a strict child, every depth beyond that has a child",
     FOUNDATION_THEOREMS["tableau_first_return_strict"], 1),
    ("Foundations · the sum of the moduli of the critical annuli diverges as soon as a recurrent critical orbit obeying the rules of the "
     "tableau has an excellent depth of nonzero modulus: the descendants of an excellent depth form a binary tree, counted by the "
     "generations of the eighteenth brick",
     FOUNDATION_THEOREMS["tableau_tsum_modulus_top"], 1),
    ("Foundations · the puzzle satisfies the two rules of the tableau: the semi-critical depth of the orbit of the critical point "
     "(the number of nested critical pieces containing z_j) obeys the rule of the tableau and the preimage of a child, so the "
     "abstract combinatorics of the tableau applies to the critical orbit of a ray datum",
     FOUNDATION_THEOREMS["tableau_rules_of_puzzle"], 1),
    ("Foundations · a strict child of a critical ring has at least half its modulus: the return time N with the orbit back in the "
     "piece of depth p+1 and out of the pieces of depth p+N-1-i at the times 0 < i < N gives mod(P_p(0) minus P_(p+1)(0)) at most "
     "2 mod(P_(p+N)(0) minus P_(p+N+1)(0)), read off from the semi-critical depths",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_strict_child"], 1),
    ("Foundations · the pieces around the critical point shrink when the critical orbit is recurrent, leaves every nested piece and "
     "has an excellent depth (conditional on a ray datum and on the closures of the depth-1 pieces missing the rays): the sum of "
     "the moduli of the critical rings diverges by the binary tree of the descendants, so every connected subset of the "
     "intersection of the critical pieces is a point or empty",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_excellent_depth"], 1),
    ("Foundations · the existence of an excellent depth is no longer a hypothesis (Milnor's lemma on an only child): every depth above "
     "the semi-critical depth of the critical value has two strict children, or its only child is excellent, and the shift of the "
     "tableau by a strict child produces a second child from a non-excellent one; so the pieces around the critical point shrink for "
     "every recurrent critical orbit leaving the nest (conditional on a ray datum and on the closures of the depth-1 pieces missing the rays)",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_recurrent"], 1),
    ("Foundations · the pieces around the critical point shrink at every critical orbit that leaves the nest, recurrent or not "
     "(conditional on a ray datum, on finitely many pieces of depth 0 and on the closures of the depth-1 pieces missing the rays): "
     "the recurrent case is the tableau, the other one is the shrinking around a point of the tail of the orbit pulled back by a "
     "power of f, whose preimage of a point is finite",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_critical_orbit"], 1),
    ("Foundations · the pieces of depth 0 are finitely many over a ray datum: the rays cut the exterior of the filled Julia set into "
     "finitely many connected sectors, and every component of the disc of potential below rho minus the rays meets the exterior "
     "(a component inside the filled Julia set would be closed in the plane minus the landing point and bounded); the count of the "
     "depth-0 pieces is no longer a hypothesis of the shrinking",
     FOUNDATION_THEOREMS["puzzle_depth0_finite"], 1),
    ("Foundations · the transport of the modulus along an orbit needs only genuine rings at its start: the closure of a piece "
     "inside its parent is carried by the dynamics (a power of f is a closed map), so no condition at the intermediate orbit points "
     "is needed (conditional on a ray datum)",
     FOUNDATION_THEOREMS["puzzle_ring_modulus_orbit_nested"], 1),
    ("Foundations · the pieces around the critical point shrink for a recurrent critical orbit leaving the nest when the critical "
     "rings are genuine annuli from some depth on, with no interior condition at the orbit points, which fails already at c = -2 "
     "(conditional on a ray datum); the tree of descendants lives above that depth",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_recurrent_nested"], 1),
    ("Foundations · divergent moduli at the depths whose rings are genuine shrink the pieces, the degenerate rings counted as 0: "
     "a parity class of genuine depths carries the divergence and its rings, interleaved with the next ones, are compactly nested "
     "(conditional on a ray datum)",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_good_divergent"], 1),
    ("Foundations · the pieces around the critical point shrink for a recurrent critical orbit leaving the nest with one good depth "
     "beyond the critical value, two consecutive orbit points in depth-1 pieces whose closures miss the rays; good depths pass to strict "
     "children and the halving counts their tree, as in the argument of Yoccoz (conditional on a ray datum)",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_recurrent_root"], 1),
    ("Foundations · the pieces around a point whose orbit avoids the critical piece shrink when infinitely often two consecutive orbit "
     "points lie in depth-1 pieces whose closures miss the rays: the rings at those times have a definite modulus, carried to good depths "
     "by the univalent orbit (conditional on a ray datum, no interior condition)",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_nonrecurrent_good"], 1),
    ("Foundations · the pieces around the critical point shrink, recurrent or not, when infinitely often two consecutive points of the "
     "critical orbit lie in depth-1 pieces whose closures miss the rays; the interior condition at every orbit point, never met, is gone "
     "(conditional on a ray datum)",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_critical_orbit_good"], 1),
    ("Foundations · the frontiers of the puzzle pieces have zero area: rays and equipotentials are images of a line under the inverse "
     "Böttcher coordinate, and the preimage of a null set under z^2 + c is null (conditional on a ray datum)",
     FOUNDATION_THEOREMS["volume_frontier_piece"], 1),
    ("Foundations · the pull-back of a ring along a univalent branch does not decrease its modulus when only the image ring is a "
     "genuine annulus, since the frontier of the outer piece is null (conditional on a ray datum)",
     FOUNDATION_THEOREMS["ringMod_le_of_injOn_single"], 1),
    ("Foundations · divergent moduli of the genuine rings shrink the pieces, the degenerate rings counted as 0: along the enumeration "
     "of the genuine depths the even or the odd terms diverge and the others interleave (conditional on a ray datum)",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_nested_divergent"], 1),
    ("Foundations · the pieces around the critical point shrink, recurrent or not, when infinitely many points of the critical orbit "
     "lie in depth-1 pieces whose closures miss the rays, that is when infinitely many critical rings are genuine annuli; this is the "
     "hypothesis of the argument of Yoccoz (conditional on a ray datum)",
     FOUNDATION_THEOREMS["puzzle_shrinks_of_critical_orbit_single"], 1),
    ("Foundations · the ring of depth n around a point is a genuine annulus exactly when the closure of the depth-1 piece around its "
     "n-th image misses the rays (conditional on a ray datum)",
     FOUNDATION_THEOREMS["nestedAt_iff_interior"], 1),
    ("Foundations · the critical nest shrinks or the critical orbit is trapped, that is from some time on every orbit point lies in a "
     "depth-1 piece whose closure meets the rays (conditional on a ray datum)",
     FOUNDATION_THEOREMS["critical_nest_shrinks_or_trapped"], 1),
    ("Foundations · a trapped critical orbit makes the critical nest touch itself at every depth from some depth on: the closure of "
     "P_{n+1}(0) meets the frontier of P_n(0)",
     FOUNDATION_THEOREMS["nest_touches"], 1),
    ("Foundations · a trapped critical orbit returns infinitely often to one depth-1 piece whose closure meets the rays, by the "
     "finiteness of the depth-1 pieces (conditional on a ray datum)",
     FOUNDATION_THEOREMS["exists_recurrent_piece"], 1),
    ("Foundations · a periodic rational ray landing at a fixed point gives a ray datum: all the rays of the cycle of doubling land at "
     "that fixed point, since the image of a landing ray lands at the image of the landing point",
     FOUNDATION_THEOREMS["exists_rayData_of_periodic_landing"], 1),
    ("Foundations · every parameter of the Mandelbrot set has a ray datum, with the ray of angle 0 at the fixed point beta; the "
     "hypothesis of ray data is discharged for one ray, and what remains is the cycle of q >= 2 rays at the fixed point alpha",
     FOUNDATION_THEOREMS["exists_rayData"], 1),
    ("Foundations · a periodic point of the Julia set is not attracting: an attracting periodic point has a neighbourhood of bounded "
     "orbits, so it is interior to the filled Julia set, while the Julia set is its boundary",
     FOUNDATION_THEOREMS["not_attracting_of_mem_J"], 1),
    ("Foundations · the landing point of a periodic external ray has multiplier of modulus at least 1: it is repelling, parabolic or "
     "irrationally indifferent",
     FOUNDATION_THEOREMS["IsInvBottcher.landing_not_attracting"], 1),
    ("Foundations · the fixed point of a ray datum has multiplier of modulus at least 1, that is the modulus of 2 alpha is at least 1",
     FOUNDATION_THEOREMS["RayData.one_le_norm_two_mul"], 1),
    ("Foundations · the first return of the critical orbit to the critical piece is a double cover followed by a conformal "
     "isomorphism: the domain is the whole preimage of the piece through the critical value, and the remaining iterate is injective "
     "onto the range",
     FOUNDATION_THEOREMS["pacman_double_cover"], 1),
    ("Foundations · a first return that is not genuine is pinched against the rays: a point of the closure of the domain outside "
     "the range is mapped into the rays by the depth iterate, which is the shape of the pacman at a satellite renormalization",
     FOUNDATION_THEOREMS["pinch_mem_Γ"], 1),
    ("Foundations · a critical orbit that returns to the critical piece has a first return, the least positive return time",
     FOUNDATION_THEOREMS["exists_isPacman_of_return"], 1),
    ("Foundations · the modulus of the rings around the first return: the ring around the return value has at most twice the modulus "
     "of the ring k + 1 levels deeper around the critical point, since only the double cover of the return costs a factor 2",
     FOUNDATION_THEOREMS["pacman_ring_modulus"], 1),
    ("Foundations · a recurrent first return halves the modulus at most: the ring k + 1 levels deeper around the critical point "
     "has at least half the modulus of the ring around the critical point",
     FOUNDATION_THEOREMS["pacman_ring_modulus_recurrent"], 1),
    ("Foundations · the ring cut at the backward orbit of the rays has a positive modulus: a curve of the cut ring joining the two "
     "frontiers ends on the equipotential part of the outer frontier, away from the pinch",
     FOUNDATION_THEOREMS["ringModCut_pos"], 1),
    ("Foundations · halving of the cut modulus by the double cover, with no genuineness hypothesis: the points of the closure of a "
     "deeper piece outside the shallower one are mapped into the rays, so the cut removes them",
     FOUNDATION_THEOREMS["ringModCut_le_two_mul"], 1),
    ("Foundations · the modulus of the cut rings around a first return loses at most a factor 2, for a pinched return as well",
     FOUNDATION_THEOREMS["pacman_cut_ring_modulus"], 1),
    ("Foundations · the first return map to a puzzle piece: its branches are mapped onto the piece, with constant return time, and two "
     "branches are equal or disjoint",
     FOUNDATION_THEOREMS["returnBranch_eq_or_disjoint"], 1),
    ("Foundations · the first return map to the critical piece has one double cover, the pacman, and every other branch is a "
     "conformal isomorphism onto the piece",
     FOUNDATION_THEOREMS["firstReturn_univalent_or_pacman"], 1),
    ("Foundations · the virtual return: when the critical orbit does not return to the critical piece, every branch of the first "
     "return map is a conformal isomorphism onto it, with no critical point",
     FOUNDATION_THEOREMS["virtual_branches_univalent"], 1),
    ("Foundations · pacman or virtual return: a critical orbit that avoids the rays either never returns to the critical piece or has "
     "a first return, whose central branch is the pacman",
     FOUNDATION_THEOREMS["critical_return_dichotomy"], 1),
    ("Foundations · the first return map to a smaller piece is an iterate of the first return map to a larger one, with the "
     "intermediate points in its domain",
     FOUNDATION_THEOREMS["exists_retMap_iterate"], 1),
    ("Foundations · the virtual Julia sets of nested pieces are nested: a point that returns forever to the smaller piece returns "
     "forever to the larger one",
     FOUNDATION_THEOREMS["virtualJulia_mono"], 1),
    ("Foundations · a chain of nested virtual returns: along the critical nest the critical orbit stays non-returning, the virtual "
     "Julia sets decrease, and every branch of every return map is a conformal isomorphism onto its piece",
     FOUNDATION_THEOREMS["virtual_chain"], 1),
    ("Foundations · the moduli of the rings between consecutive levels of a chain of critical pieces add up to at most the modulus "
     "of the total ring, and a divergent sum makes every connected subset of the intersection a point",
     FOUNDATION_THEOREMS["chain_shrinks_of_divergent"], 1),
    ("Foundations · the univalent pull-back of the critical ring by a branch of a virtual return does not lose modulus: the sheet ring "
     "has at least the modulus of the critical ring",
     FOUNDATION_THEOREMS["virtual_sheet_ring_modulus"], 1),
    ("Foundations · the preimages of a point under an iterate of the quadratic map form a finite set, so the pinch points of a "
     "first return that lie over the fixed point α are finitely many",
     FOUNDATION_THEOREMS["fc_iterate_fibre_finite"], 1),
    ("Foundations · a pinch point of the pacman lies over α in the Julia set or over an open ray outside K_c; the first return carries "
     "the pinch over α into the frontier of the critical piece over α",
     FOUNDATION_THEOREMS["pinch_alpha_image"], 1),
    ("Foundations · two rays of the datum at α separate the depth-0 pieces of the exterior sectors on their two sides",
     FOUNDATION_THEOREMS["piece_zero_not_mem_of_separated"], 1),
    ("Foundations · a datum with q rays at α has at least q pieces of depth 0: the sectors cut by the rays lie in pairwise "
     "different pieces",
     FOUNDATION_THEOREMS["puzzle_depth0_ge_card"], 1),
    ("Foundations · all points of one sector at α lie in one piece of depth 0",
     FOUNDATION_THEOREMS["piece_zero_eq_of_sector"], 1),
    ("Foundations · f carries the depth-1 piece over the sector of angle φ onto the depth-0 piece over the sector of angle 2φ; every "
     "depth-0 piece over a sector has two preimage sectors",
     FOUNDATION_THEOREMS["sector_piece_surjective"], 1),
    ("Foundations · the critical piece covers both sheets over the sector of the critical value: two antipodal exterior angles "
     "lie in P_1(0)",
     FOUNDATION_THEOREMS["critical_piece_both_sheets"], 1),
    ("Foundations · the angles of the rays at α miss an open half circle: the critical sector contains a half circle of angles",
     FOUNDATION_THEOREMS["critical_sector_half_circle"], 1),
    ("Foundations · a gap of the rays at α whose double is a gap goes onto a single piece of depth 0 under f",
     FOUNDATION_THEOREMS["gap_maps_to_piece"], 1),
    ("Foundations · a gap whose double contains a ray angle is cut by a preimage ray, which f sends into the rays at α and so is "
     "outside the domain of depth 1",
     FOUNDATION_THEOREMS["gap_cut_of_critical"], 1),
    ("Foundations · the rays at α have lifts in a closed half circle, because the critical sector contains an open half circle",
     FOUNDATION_THEOREMS["Θ_in_closed_half_circle"], 1),
    ("Foundations · doubling is order-preserving on the half-circle lifts of the rays at α and injective modulo 1 except at the two "
     "endpoints: the cyclic order of the rays is preserved",
     FOUNDATION_THEOREMS["doubling_injective_on_half_circle"], 1),
    ("Foundations · the antipode of a ray at α is a preimage ray: f identifies the rays of angles φ and φ + 1/2, so the antipodal "
     "ray is outside the domain of depth 1",
     FOUNDATION_THEOREMS["antipode_not_mem_domain_one"], 1),
    ("Foundations · the gap containing the free half circle of the rays at α is cut by the antipode of its left endpoint",
     FOUNDATION_THEOREMS["free_arc_gap_cut"], 1),
    ("Foundations · over a piece containing the critical value the two preimage sheets of an exterior point lie in one piece of "
     "depth 1",
     FOUNDATION_THEOREMS["sheets_same_piece_of_critical"], 1),
    ("Foundations · conversely, if the two preimage sheets of an exterior point lie in one piece of depth 1, the piece below contains "
     "the critical value: the critical sector is the only one whose two preimage sectors are glued",
     FOUNDATION_THEOREMS["critical_of_sheets_same_piece"], 1),
    ("Foundations · the rays at α contain at most one pair of antipodal angles, and such a pair is the two endpoints of the closed "
     "half circle that contains all the rays",
     FOUNDATION_THEOREMS["antipodal_pair_unique"], 1),
    ("Foundations · with no antipodal pair, doubling is onto the angles of the rays at α modulo 1 (an injective self-map of a finite set)",
     FOUNDATION_THEOREMS["exists_doubling_preimage"], 1),
    ("Foundations · the double of a gap inside the half circle of the rays at α contains no ray angle, so every such gap goes onto one "
     "piece: the critical gap is the only one that can be cut",
     FOUNDATION_THEOREMS["window_gap_maps_to_piece"], 1),
    ("Foundations · f^n carries the depth-n piece over an angle onto the depth-0 piece over its 2^n-multiple: the itinerary of a sector",
     FOUNDATION_THEOREMS["sector_action_iter"], 1),
    ("Foundations · a piece of depth n contains a whole angular cell: all exterior points over an interval whose 2^n-multiple stays "
     "off the ray angles lie in one piece of depth n",
     FOUNDATION_THEOREMS["piece_eq_of_sector_iter"], 1),
    ("Foundations · q rays at α give q sector points of the exterior lying in pairwise different depth-0 pieces",
     FOUNDATION_THEOREMS["exists_sector_points"], 1),
    ("Foundations · at every depth n there are at least q pieces of depth n, pulled back from the q sector pieces",
     FOUNDATION_THEOREMS["puzzle_depth_ge_sectors"], 1),
    ("Foundations · over a depth-0 piece that does not contain the critical value, the two preimage sheets lie in different "
     "pieces of depth 1",
     FOUNDATION_THEOREMS["sheets_distinct_of_noncritical"], 1),
    ("Foundations · a bijection of a finite set of reals that is increasing on two parts and sends the upper part below "
     "the lower one acts on the ranks as a rotation",
     FOUNDATION_THEOREMS["rank_rotation"], 1),
    ("Foundations · doubling rotates the ranks of the lifts of the angles of Θ in the half circle window "
     "(rotation of the cycle of rays at α, no antipodal pair)",
     FOUNDATION_THEOREMS["doubling_rotates_ranks"], 1),
    ("Foundations · the n-th doubling rotates the ranks of the angles of Θ in the half circle window by n·p (mod #L)",
     FOUNDATION_THEOREMS["doubling_rotates_ranks_iter"], 1),
    ("Foundations · every doubling period of an angle of Θ is a multiple of #L/gcd(#L,p): the rays at α fall into "
     "gcd(#L,p) cycles of equal length",
     FOUNDATION_THEOREMS["periodic_card_dvd"], 1),
    ("Foundations · a chain of virtual returns with a return budget of linear loss control shrinks to points "
     "(the dynamical side of Problem 4.3 stated in the budget interface of the parameter-side programme)",
     FOUNDATION_THEOREMS["chain_shrinks_of_linearLoss"], 1),
    ("Foundations · for univalent returns, linear loss control of the budget is exactly a uniform lower bound on the "
     "moduli of the rings of the chain (a priori bounds)",
     FOUNDATION_THEOREMS["apriori_iff_linearLoss"], 1),
    ("Foundations · linear loss control of the budget of a chain makes the moduli of its rings add up to infinity",
     FOUNDATION_THEOREMS["tsum_ringModAB_eq_top"], 1),
    ("Foundations · a priori bounds on the chain plus the transfer of moduli to a connected parameter nest give a "
     "parameter realization for every return budget",
     FOUNDATION_THEOREMS["parameterRealization_of_transfer"], 1),
    ("Foundations · the realization half of Problem 4.3 holds for the system of chains with a transfer; only the coverage "
     "of the boundary remains",
     FOUNDATION_THEOREMS["chainSystem_realization"], 1),
    ("Foundations · a ring of compactly nested puzzle pieces between depths a and b has a positive modulus",
     FOUNDATION_THEOREMS["ringModAB_pos"], 1),
    ("Foundations · a ring around a piece through its centre has a finite modulus (Teichmüller-type bound)",
     FOUNDATION_THEOREMS["ringModAB_ne_top"], 1),
    ("Foundations · a uniform lower bound on the ring moduli of a nested chain through the critical point, plus the "
     "transfer, gives a parameter realization (finiteness and positivity are proved, not assumed)",
     FOUNDATION_THEOREMS["parameterRealization_of_eta"], 1),
    ("Foundations · the Böttcher coordinate of the critical value, Φ_M(c) = φ_c(c), is holomorphic on {‖c‖ > 4} "
     "(Douady-Hubbard coordinate of the parameter plane near infinity)",
     FOUNDATION_THEOREMS["phiM_differentiableOn"], 1),
    ("Foundations · Φ_M is injective on {‖c‖ > 24} (Cauchy estimate for the derivative of Φ_M − id)",
     FOUNDATION_THEOREMS["phiM_injOn"], 1),
    ("Foundations · the functional equation at the critical value: φ_c(f_c(c)) = Φ_M(c)²",
     FOUNDATION_THEOREMS["phiM_sq"], 1),
    ("Foundations · log |Φ_M(c)| = G_c(c): the modulus of the Douady-Hubbard coordinate is the Green function of the "
     "critical value",
     FOUNDATION_THEOREMS["log_norm_phiM"], 1),
    ("Foundations · pull-backs of a closed connected set along the orbit of the critical value stay connected "
     "(iterating the double cover z² + c)",
     FOUNDATION_THEOREMS["isPreconnected_orbit_preimage"], 1),
    ("Foundations · maximum principle for the Green function at a positive level (via the polynomials f_cⁿ)",
     FOUNDATION_THEOREMS["green_le_of_frontier"], 1),
    ("Foundations · the level set {G_c > t} is connected for every t > 0",
     FOUNDATION_THEOREMS["isConnected_green_gt"], 1),
    ("Foundations · for c ∉ M a loop in {G_c > G_c(0)} winds zero times around 0 under z ↦ 1 + c/z² "
     "(the three critical points lie in a connected pull-back of a ball missing the loop)",
     FOUNDATION_THEOREMS["windingNumber_one_add_div_sq_outside"], 1),
    ("Foundations · a holomorphic logarithm of 1 + c/z² on {G_c > G_c(0)} for c ∉ M, principal near infinity",
     FOUNDATION_THEOREMS["exists_log_one_add_div_sq_outside"], 1),
    ("Foundations · the Böttcher coordinate Φ_c is holomorphic on {G_c > G_c(0)} for c ∉ M",
     FOUNDATION_THEOREMS["bottcherU_differentiableOn"], 1),
    ("Foundations · its functional equation Φ_c(f_c z) = Φ_c(z)² on {G_c > G_c(0)}",
     FOUNDATION_THEOREMS["bottcherU_fc"], 1),
    ("Foundations · log |Φ_c(z)| = G_c(z) on {G_c > G_c(0)}: the extended coordinate has the Green function as modulus",
     FOUNDATION_THEOREMS["log_norm_bottcherU"], 1),
    ("Foundations · the Green function is jointly continuous in (c, z) at escaping points",
     FOUNDATION_THEOREMS["continuousAt_green_of_not_mem_K"], 1),
    ("Foundations · the logarithm ℓ_c(z) of 1 + c/z² on {G_c > G_c(0)} is jointly continuous in (c, z) "
     "(open-closed argument along the connected set {G_c > G_c(0)})",
     FOUNDATION_THEOREMS["continuousAt_ellOut"], 1),
    ("Foundations · the Douady-Hubbard coordinate Φ_M(c) = Φ_c(c) is continuous on ℂ ∖ M",
     FOUNDATION_THEOREMS["continuousAt_phiMExt"], 1),
    ("Foundations · a continuous m-th root of a nonvanishing holomorphic function is holomorphic "
     "(roots of unity form a discrete set)",
     FOUNDATION_THEOREMS["differentiableAt_of_pow_eq"], 1),
    ("Foundations · Φ_M is holomorphic on ℂ ∖ M (extension of the Douady-Hubbard coordinate to the whole "
     "complement of the Mandelbrot set)",
     FOUNDATION_THEOREMS["phiMExt_differentiableOn"], 1),
    ("Foundations · log |Φ_M(c)| = G_c(c) on ℂ ∖ M",
     FOUNDATION_THEOREMS["log_norm_phiMExt"], 1),
    ("Foundations · Φ_M = ± Φ_M^{near ∞} for ‖c‖ > 50 (the extension agrees with the series near infinity)",
     FOUNDATION_THEOREMS["phiMExt_eq_sign_phiM"], 1),
    ("Foundations · uniform rate of convergence of the potentials: |2⁻ⁿ log max 1 ‖f_cⁿ z‖ − G_c(z)| ≤ C(c)/2ⁿ for all z",
     FOUNDATION_THEOREMS["dist_potential_seq_green_le"], 1),
    ("Foundations · (c, z) ↦ G_c(z) is jointly continuous on all of ℂ × ℂ (including the filled Julia sets)",
     FOUNDATION_THEOREMS["continuous_green_joint"], 1),
    ("Foundations · the bands {a ≤ G_c(c) ≤ b} of the parameter plane are compact (properness of Φ_M)",
     FOUNDATION_THEOREMS["isCompact_greenM_band"], 1),
    ("Foundations · the complement of the Mandelbrot set is connected (bounded components are excluded by the "
     "maximum principle for the polynomials c ↦ f_cⁿ(c))",
     FOUNDATION_THEOREMS["isConnected_compl_mandelbrot"], 1),
    ("Foundations · Φ_M : ℂ ∖ M → {|w| > 1} is proper: preimages of compact sets are compact",
     FOUNDATION_THEOREMS["isCompact_phiMExt_preimage"], 1),
    ("Foundations · Φ_M maps ℂ ∖ M onto {|w| > 1} (open mapping theorem plus properness)",
     FOUNDATION_THEOREMS["phiMExt_surjective"], 1),
    ("Foundations · Φ_M : ℂ ∖ M → {|w| > 1} is a proper holomorphic map (the hypotheses of the degree machinery)",
     FOUNDATION_THEOREMS["properHolomorphic_phiMExt"], 1),
    ("Foundations · Φ_M is injective on ℂ ∖ M (Rouché fibre bound against a regular fibre far from M)",
     FOUNDATION_THEOREMS["phiMExt_injOn"], 1),
    ("Foundations · Φ_M' ≠ 0 on ℂ ∖ M: the total zero count of Φ_M − w is 1 over every w",
     FOUNDATION_THEOREMS["deriv_phiMExt_ne_zero"], 1),
    ("Foundations · Φ_M is an open map on ℂ ∖ M, so its inverse is continuous: Φ_M is a homeomorphism onto {|w| > 1}",
     FOUNDATION_THEOREMS["isOpenMap_phiMExt"], 1),
    ("Foundations · the equipotentials {G_c(c) = t}, t > 0, of the parameter plane are connected (images of circles)",
     FOUNDATION_THEOREMS["isConnected_equipotential"], 1),
    ("Foundations · the filled parameter equipotentials {G_c(c) ≤ t} are connected",
     FOUNDATION_THEOREMS["isPreconnected_sublevel_greenM"], 1),
    ("Foundations · the Mandelbrot set is connected (Douady–Hubbard), as a nested intersection of compact connected sets",
     FOUNDATION_THEOREMS["isConnected_mandelbrot_set"], 1),
    ("Foundations · a nested sequence of compact connected planar sets has connected intersection",
     FOUNDATION_THEOREMS["isPreconnected_iInter_antitone"], 1),
    ("Foundations · parameter rays R_θ(r) = Φ_M⁻¹(r e^{2πiθ}): G_c(c) = log r along the ray",
     FOUNDATION_THEOREMS["greenM_paraRay"], 1),
    ("Foundations · parameter rays are continuous curves in ℂ ∖ M",
     FOUNDATION_THEOREMS["continuousOn_paraRay"], 1),
    ("Foundations · parameter rays are disjoint and injective: R_θ(r) = R_θ'(r') iff r e^{2πiθ} = r' e^{2πiθ'}",
     FOUNDATION_THEOREMS["paraRay_eq_iff"], 1),
    ("Foundations · the accumulation set of a parameter ray at r ↓ 1 lies in the Mandelbrot set",
     FOUNDATION_THEOREMS["rayAccum_subset_mandelbrot"], 1),
    ("Foundations · the accumulation set of a parameter ray is compact",
     FOUNDATION_THEOREMS["isCompact_rayAccum"], 1),
    ("Foundations · the accumulation set of a parameter ray is non-empty and connected",
     FOUNDATION_THEOREMS["isConnected_rayAccum"], 1),
    ("Foundations · for c ∉ M the Böttcher coordinate is injective on {G_c > G_c(0)} (oddness, then the functional equation)",
     FOUNDATION_THEOREMS["bottcherU_injOn"], 1),
    ("Foundations · for c ∉ M the Böttcher coordinate maps {G_c > G_c(0)} onto {|w| > exp G_c(0)}",
     FOUNDATION_THEOREMS["bottcherU_surjOn"], 1),
    ("Foundations · the inverse Böttcher coordinate is continuous: dynamical rays of f_c, c ∉ M, down to the critical level",
     FOUNDATION_THEOREMS["continuousOn_psiC"], 1),
    ("Foundations · parameter–dynamical dictionary: on the parameter ray R_θ(r) the critical value lies on the dynamical ray of angle θ at level r",
     FOUNDATION_THEOREMS["dynRayOut_paraRay"], 1),
    ("Foundations · dynamical rays depend continuously on the parameter, across the boundary of M: (c, ξ, s) ↦ γ_c(ξ, s) is continuous on {s > exp G_c(0)}",
     FOUNDATION_THEOREMS["continuousOn_dynRay"], 1),
    ("Foundations · stability of landing at a repelling point: a preperiodic parameter ray accumulates only at Misiurewicz parameters f^{k+p}(c) = f^k(c) whose periodic ray lands at a repelling point",
     FOUNDATION_THEOREMS["iterate_eq_of_accum"], 1),
    ("Foundations · the canonical inverse Böttcher coordinate is an inverse Böttcher coordinate and lands periodic rays; an accumulation point of a preperiodic parameter ray is Misiurewicz or has an indifferent landing point",
     FOUNDATION_THEOREMS["iterate_eq_or_indifferent"], 1),
    ("Foundations · a preperiodic parameter ray accumulates at a single point unless the periodic ray of the accumulation parameter lands at an indifferent point (the Misiurewicz set is finite)",
     FOUNDATION_THEOREMS["rayAccum_subsingleton_of_no_indifferent"], 1),
    ("Foundations · the Snail Lemma (Douady–Sullivan): a holomorphic germ with multiplier of modulus 1 other than 1 admits no path converging to its fixed point and mapped into itself by the germ (proved without the Jordan curve theorem: an invariant region in the logarithmic plane, cut out by a crossing lemma from Brouwer's theorem, plus a Schwarz–Cauchy argument)",
     FOUNDATION_THEOREMS["snail_lemma"], 1),
    ("Foundations · a periodic ray landing at an indifferent point lands at a point of multiplier exactly 1 (Snail Lemma applied along the ray, with a continuous logarithm of the ray by lifting through exp); an accumulation point of a preperiodic parameter ray is Misiurewicz or has a parabolic landing point",
     FOUNDATION_THEOREMS["iterate_eq_or_parabolic"], 1),
    ("Foundations · landing of preperiodic parameter rays: the accumulation set of R_θ is a single point for every preperiodic θ (the parameters with a fixed point of multiplier 1 of f^p are the zeros of a resultant, hence finite; Misiurewicz parameters are finite; the set is connected)",
     FOUNDATION_THEOREMS["rayAccum_subsingleton_preperiodic"], 1),
    ("Foundations · every rational parameter ray, periodic or preperiodic, accumulates at a single point (a rational angle is eventually periodic under doubling; the case k = 0 covers periodic angles)",
     FOUNDATION_THEOREMS["rayAccum_subsingleton_of_rat"], 1),
    ("Foundations · parapuzzle, first step: two parameter rays landing at one point separate the exterior sectors of the Mandelbrot set (the separation theorem of the dynamical plane generalised to an abstract exterior coordinate; the inverse Riemann map of the exterior of M is one)",
     FOUNDATION_THEOREMS["para_rays_separate"], 1),
    ("Foundations · parapuzzle, second step: the wake of a pair of parameter rays landing at one point is an open connected set whose boundary lies on the two rays and their landing point, and whose part in the exterior of the Mandelbrot set is exactly the sector between the rays",
     FOUNDATION_THEOREMS["wake_diff_M"], 1),
    ("Foundations · the root of a wake is parabolic: a centre lies in the interior of the Mandelbrot set, so an accumulation point of a periodic parameter ray is a parabolic parameter whose periodic dynamical ray lands at a fixed point of multiplier exactly 1",
     FOUNDATION_THEOREMS["rayAccum_periodic_parabolic"], 1),
    ("Foundations · landing of periodic rays is continuous at repelling points; on a preconnected set of non-parabolic parameters two rays land together everywhere or nowhere",
     FOUNDATION_THEOREMS["landing_together_dichotomy"], 1),
    ("Foundations · conjugation symmetry: Φ_M(c̄) is the conjugate of Φ_M(c), so the parameter rays of "
     "angles θ and 1 − θ are mirror images; an inverse Böttcher coordinate is unique, so for real c in M "
     "the dynamical rays of angles θ and −θ are mirror images",
     FOUNDATION_THEOREMS["phiMExt_conj"], 1),
    ("Foundations · the root of the 1/2-limb: the parameter rays of angles 1/3 and 2/3 land at −3/4 "
     "(the cusp 1/4 is excluded: near the parabolic point 1/2, f(1/2 + u) = 1/2 + u + u² keeps the side "
     "of the real axis, while f exchanges the mirror rays 1/3 and 2/3)",
     FOUNDATION_THEOREMS["paraRay_one_third_lands"], 1),
    ("Foundations · at a Misiurewicz landing point c₀ of the parameter ray θ (the periodic image ray "
     "lands at a repelling point) the dynamical ray θ of f_{c₀} lands at the critical value c₀; the tail "
     "of a periodic or preperiodic ray stays uniformly close to its repelling landing point for every c "
     "near c₀, inside M or not",
     FOUNDATION_THEOREMS["dynRay_lands_at_paraRay_landing"], 1),
    ("Foundations · whether two preperiodic rays land together is locally constant in c ∈ M; on a "
     "preconnected set of non-parabolic parameters where the common landing point is not precritical, "
     "two preperiodic rays land together everywhere or nowhere",
     FOUNDATION_THEOREMS["landing_together_dichotomy_preperiodic"], 1),
    ("Foundations · two preperiodic rays that land together at a non-precritical point of f_{c₀}, c₀ ∈ M, "
     "with periodic images landing at a repelling point, continue below the critical level for every c near "
     "c₀, inside M or not, by inverse branches of f_c^k and f_c^p that are continuous in c; the continued "
     "rays have Green function log s, are the rays of f_c where these are defined, and land together at a "
     "point near the landing point at c₀",
     FOUNDATION_THEOREMS["exists_extended_pair"], 1),
    ("Foundations · the side of a point with respect to two rays and their landing point is stable under "
     "perturbation of the parameter, inside M or not: a point x₀ joined to a sector point of f_{c₀} by a "
     "path off the rays and their landing point is, for c and x near c₀ and x₀, joined to the sector point "
     "of f_c by a path off the continued rays (the dynamical half of the Douady–Hubbard correspondence "
     "between the sectors of the dynamical plane and of the parameter plane)",
     FOUNDATION_THEOREMS["side_stable"], 1),
    ("Foundations · a component of the complement of a closed set whose intersection with a compact set K is "
     "at most one point is not contained in K (the frontier would lie in that point, so the component would be "
     "all of the connected plane minus the point); hence every point off two rays that land together and their "
     "landing point is joined, off them, to a point of one of the two sectors, and the points of one sector are "
     "joined to each other: the complement has exactly two sides",
     FOUNDATION_THEOREMS["exists_joinedOff_not_mem"], 1),
    ("Foundations · the exterior angle of the critical value matches its side: near a parameter c₀ ∈ M at which "
     "two preperiodic rays land together at a non-precritical point, the critical value of every c ∈ M stays on "
     "the same side of the rays, and for c outside M the angle of the parameter ray through c lies in the "
     "interval of the sector (the continued rays separate the sectors above the critical level, by the "
     "normalized exterior coordinate)",
     FOUNDATION_THEOREMS["side_locally_constant"], 1),
    ("Foundations · the two sides of a pair of landing rays are clopen in a preconnected set of parameters: "
     "on the side of an interval I a parameter of M has the rays landing together and the critical value joined "
     "to a sector point of I off the rays, a parameter outside M has the angle of its parameter ray in I; the "
     "sides cover the set (off the two parameter rays), are disjoint (the sectors are separated, the angle is "
     "unique mod 1) and open (side stability inside M, continuity of Φ_M outside), so the set lies on one side",
     FOUNDATION_THEOREMS["side_clopen"], 1),
    ("Foundations · a wake stays connected after the removal of two parameter rays: an open connected set Ω "
     "minus two rays to infinity that land at distinct points of Ω (parameter rays whose angles differ by a "
     "non-integer, which run off to infinity because Green's function of M is bounded on compact sets, and meet M "
     "only at their landing point) and a finite set is connected; after the inversion z ↦ 1/(z − a) the "
     "complement of Ω and the two rays become compact sets meeting in one point, none separating the plane "
     "(Janiszewski's theorem and arcs do not separate), and an open connected planar set minus a point is "
     "connected",
     FOUNDATION_THEOREMS["isPreconnected_diff_two_paraRays"], 1),
    ("Foundations · two parameter rays land together if the clopen argument applies: in a connected open Ω "
     "containing the two rays and their landing points, off a finite set, suppose that every parameter of M "
     "carries the data of the local side stability (the rays of f_c land together at a point other than c, "
     "and their images land at a repelling point) and that there are exterior parameters of Ω on both sides of "
     "the pair; if the landing points differed, Ω minus the rays and the finite set would be connected, hence on "
     "one side of the pair, which the two exterior parameters contradict, so the landing points coincide",
     FOUNDATION_THEOREMS["paraRays_land_together"], 1),
    ("Foundations · the pull-back of a pair of landing rays: if the critical value of f_c, c in M, is joined off "
     "the rays θ', 1 − θ' (θ' = 2θ − 1/2, 3/8 < θ < 1/2) that land together to a point of the sector between them, "
     "then the rays θ and 1 − θ land together, whenever they land. Otherwise their landing points are u and −u, the "
     "rays θ and 3/2 − θ land together at u, and the critical value would be joined to the sector of the image rays "
     "that it does not belong to; the path is lifted through z ↦ z² + c up to the critical point, from p and from "
     "−p, and joins two points that the pair of rays separates",
     FOUNDATION_THEOREMS["exists_land_together_of_sideIn"], 1),
    ("The data of the next wake from the side in the previous one: for c in M off the finite set of parameters "
     "with f^{k+2}(c) = f^k(c), k ≤ n, if the rays 1/3, 2/3 land at a repelling fixed point (this holds on M ∩ closure "
     "of the second wake: the landing dichotomy propagates the landing at the tip through the connected set "
     "M ∩ closure W, which misses the parabolic parameters 1/4 and −3/4 because they are landing points of rays in the "
     "opposite sector) and the critical value is on the side (θ_{n−1}, 1 − θ_{n−1}) of the pair of rays θ_{n−1}, "
     "1 − θ_{n−1}, then the rays θ_n, 1 − θ_n (θ_n = 1/2 − 1/(3·2^n)) land together at a point that is neither c nor "
     "precritical, with images of period 2 at the repelling point",
     SIDE_DATA_THEOREM, 1),
    ("The parameter rays 1/2 ± 1/(3·2^n) land together for every n ≥ 2, at a real parameter x_n: the wakes W_n of these "
     "rays decrease, and every c in M ∩ W_n off the finite set of parameters with f^{k+2}(c) = f^k(c), k ≤ n, has its "
     "critical value on the side of the angle 1/2 of the dynamical rays of the same angles; by induction on n, from the "
     "landing of 5/12 and 7/12, the pull-back of ray pairs and the clopen argument in W_n; consecutive rays do not land "
     "at one point, because n doublings send them to opposite points z and −z",
     TIP_WAKES_THEOREM, 1),
    ("The Mandelbrot set is locally connected at the tip −2, in the weak sense (every neighbourhood of −2 in M contains a "
     "connected one): the closed limbs M ∩ closure W_n shrink to −2. For c in all of them, off the countable union of the "
     "exceptional finite sets, the points −f^k(c), k ≥ 1, stay on the side of the angle 1/2 of the rays 1/3, 2/3; −f maps "
     "this side bijectively onto a larger domain, the iterates of the inverse branch are equicontinuous by the Schwarz "
     "lemma and converge to −β, so f(c) is the fixed point β and c = −2; the intersection of the limbs is then countable "
     "and connected, that is, a point",
     TIP_LC_THEOREM, 1),
    ("Rational pairs of parameter rays that approximate the pair θ_n, 1 − θ_n from inside: for n ≥ 2, k ≥ 1 and "
     "a = θ_n + 1/(6·2^n·4^k) the parameter rays a, 1 − a land together at a real point of the wake W_n, so W_n contains the "
     "nested wakes of these pairs. The dynamical rays a, 1 − a land together by a pull-back from the pair 5/12, 7/12 inside "
     "the sector of the critical value; the landing point is not x_n, because n + 2k doublings send the two rays to opposite "
     "points z and −z",
     TIP_APPROX_THEOREM, 1),
    ("The orbits that stay in the strip around a rotating fixed point: let the rays 1/3, 2/3 land at a repelling fixed point z "
     "and the rays t_j, 1 − t_j, t_j = 1/3 + (−1/2)^j/12, land in pairs. The only point of the filled Julia set between all "
     "these pairs is z: f maps the strip between the pairs t_1 and t_2 bijectively onto the larger strip between t_1 and t_0, "
     "which is connected, and the expansion is the Schwarz lemma for the inverse branch",
     TIP_STRIP_THEOREM, 1),
    ("Lemma T holds at the tip c = −2: −2 has arbitrarily small open neighbourhoods U with U ∩ M connected, so every return "
     "budget has a realization there. The sets M ∩ W_n are connected: they are covered, up to a countable set, by the closed "
     "limbs of the wakes of the rational pairs a ↓ θ_n, which are connected and contain −2; a parameter outside all of them "
     "would send the critical value into the strip around z for ever, so to z itself, which is on the wrong side; and a "
     "relatively open countable piece of a connected set is empty",
     TIP_OPEN_THEOREM, 1),
    ("Foundations · pairs of rays that are not symmetric: for a < b < a + 1/2 and rays a, b of f_c, c in M, that land "
     "together, f maps the side (a, b) of the two rays bijectively onto the side (2a, 2b) of the image rays, because the "
     "opposite rays a + 1/2, b + 1/2 are in the other sector; and preperiodic rays a, b land together if the rays 2a, 2b "
     "do and the critical value is on their side (2b, 2a + 1). At the tip −2 this was known only for the pairs θ, 1 − θ",
     FOUNDATION_THEOREMS["exists_land_together_of_double"], 1),
    ("Foundations · outside M, periodic rays on one side of the critical rays land at a fixed point: let c = R_ξ(r) be "
     "outside M, and let continued rays of f_c with angles in (ξ/2, ξ/2 + 1/2) land at the points of a cycle, repelling at "
     "z. Then f(z) = z. One branch of the square root of z − c off the ray ξ from c to infinity inverts f on all these "
     "rays, and it maps the connected domain {G < G(c)} into itself, so its iterate has only one fixed point there. For "
     "ξ in (1/7, 2/7) this applies to the rays 1/7, 2/7, 4/7",
     FOUNDATION_THEOREMS["fc_eq_self_of_exterior"], 1),
    ("The rays 1/7, 2/7, 4/7 of f_c land at one repelling fixed point for every c in M in the wake W of the parameter rays "
     "1/7, 2/7: the base of the pull-backs of rays for c = i. The parameters of M ∩ W for which the landing point is not "
     "fixed form a set that is closed in W, and open, because near such a parameter the rays continue to every c outside "
     "M, where the exterior theorem forbids it; W is connected and not inside M, so the set is empty",
     SEVENTHS_THEOREM, 1),
    ("The parameter rays around 1/6 land together in pairs: L_n = 1/6 − 1/(42·4^n) and R_n = 1/6 + 5/(42·4^n), for every n, "
     "and their wakes decrease and contain the landing point ±i of the ray 1/6. For c in M in the wake of the rays 1/7, 2/7 "
     "the dynamical rays L_n, R_n land together by pull-back, since the critical value is on the side (1/7, 2/7). If only "
     "one of the two parameter rays landed at the root of the 1/3-limb, a smaller wake would contain the other ray alone "
     "and the two sides of the pair would be joined in it",
     SIXTH_NEST_THEOREM, 1),
    ("The Mandelbrot set is locally connected at i and at −i, in the weak sense (every neighbourhood in M contains a connected "
     "one): the closed limbs M ∩ closure W_n of the parameter rays L_n, R_n shrink to the landing point of the ray 1/6. For c "
     "in all the wakes W_n, off the countable union of the exceptional finite sets, the orbit of f(c) under f² stays on one "
     "side of a pair of rays around 1/3, on which f² expands, so f(c) is the landing point of the ray 1/3 and f³(c) = f(c); "
     "the intersection of the limbs is then countable and connected, that is, a point",
     I_LC_THEOREM, 1),
    ("The orbits that stay near a fixed point with three rays: let the rays 1/7, 2/7, 4/7 land at a repelling fixed point α and "
     "let three families of rational pairs, converging to the sides of the three sectors at α, land together. The only point of "
     "the filled Julia set that is not inside any of these pairs is α: f maps a neighbourhood of α bijectively onto a larger "
     "connected one, bounded by three pairs of rays, and the expansion is the Schwarz lemma for the inverse branch",
     STAR_THEOREM, 1),
    ("Lemma T holds at c = i and at c = −i: these points have arbitrarily small open neighbourhoods U with U ∩ M connected, so "
     "every return budget has a realization there. For large n the root of the wake W_n of the rays L_n, R_n is not the root of "
     "the 1/3-limb, and M ∩ W_n is connected: it is covered, up to a countable set, by the closed limbs of the wakes of rational "
     "pairs inside (L_n, R_n), because a parameter outside all of them would send an iterate of the critical value to the fixed "
     "point α, which is on no side of its own rays",
     I_OPEN_THEOREM, 1),
    ("The converse landing theorem (Douady–Hubbard): if the dynamical ray θ of f_c lands at the critical value c, on a "
     "repelling cycle after finitely many steps and never at the critical point, the parameter ray θ lands at c. The proof "
     "uses a Rouché theorem for continuous perturbations and only the continuity in c of the continued rays",
     CONVERSE_LANDING_THEOREM, 1),
    ("A nest of wakes around a preperiodic parameter ray θ₀: if a pair of rays around 2^k θ₀ lands together for all "
     "parameters of a wake that contains θ₀, and its images are apart from θ₀ as angles, the pulled-back parameter rays land "
     "together and the closed limbs of their wakes shrink to the landing point of θ₀, so M is locally connected there in the weak sense",
     RAY_NEST_THEOREM, 1),
    ("Lemma T holds at infinitely many parameters of ∂M: at the landing points of all dyadic parameter rays in (9/56, 15/56) "
     "and in (5/12, 7/12), and of all rays in (9/56, 15/56) that fall on the angle 1/3. The points −2 and ±i are special cases",
     DYADIC_THEOREM, 1),
    ("Every periodic ray of a Misiurewicz polynomial lands at a repelling point: the parameter and all periodic points are "
     "algebraic integers, and a multiplier is an even one, so it is not 1 and there is no parabolic cycle",
     NO_PARABOLIC_THEOREM, 1),
    ("Lemma T from a condition on one map, for any number of rays: if finitely many repelling periodic points of f_c have "
     "arbitrarily small neighbourhoods bounded by pairs of rays that fall on these points, and the critical value falls on one "
     "of them, then c has arbitrarily small open neighbourhoods U with U ∩ M connected",
     GOOD_NHD_THEOREM, 1),
    ("Lemma T holds at branch points of M: near the landing point of every dyadic parameter ray in (9/56, 15/56) there are "
     "parameters where three parameter rays land and every return budget has a realization",
     BRANCH_THEOREM, 1),
    ("One cell at a repelling periodic point is enough: if an iterate of f_c has an inverse branch on a connected domain that "
     "contains the region of one cell, the pull-backs of the cell shrink to the point",
     ONE_CELL_THEOREM, 1),
    ("The root of the 1/3-limb has one parabolic cycle of period dividing 6, the fixed point α; the proof is a Bezout identity "
     "between polynomials of degree 60 modulo 31, checked by the kernel, and does not use Fatou's theorem",
     ONE_PARABOLIC_THEOREM, 1),
    ("Lemma T holds at the landing point of the parameter rays 9/56, 11/56, 15/56, the tip of the satellite copy of period 3 "
     "in the 1/3-limb: the point is not the root of the limb, and one cell at α and one at the cycle of the ray 10/63 are enough",
     X1_THEOREM, 1),
    ("Two points of the critical orbit of a Misiurewicz polynomial are separated by a pair of rays that falls on a cycle off this "
     "orbit; the proof uses only angles and monotone inverse branches of doubling, without the Hubbard tree",
     NODE_PAIRS_THEOREM, 1),
    ("At a Misiurewicz parameter with a rational ray two periodic rays with the same itinerary land together, by the exterior "
     "parameters of this ray",
     SAME_LANDING_THEOREM, 1),
    ("Lemma T holds at every Misiurewicz parameter at which a rational dynamical ray lands at the critical value: there is one cell "
     "at each marked point, given by itineraries",
     MISIUREWICZ_THEOREM, 1),
    ("Two components of a disc off the filled Julia set coincide along the orbit of a contracting inverse branch: the "
     "maximum principle bounds Green's function by the share of the area at each scale, and disjoint components have shares of sum at most 4",
     RECURRENCE_THEOREM, 1),
    ("Every repelling periodic point of f_c, c in M, is the landing point of a periodic ray (Douady, Yoccoz): a recurrent path off "
     "the filled Julia set is lifted to the logarithmic coordinate; no hyperbolic metric and no linearization",
     REPELLING_RAY_THEOREM, 1),
    ("Lemma T holds at every Misiurewicz parameter without a hypothesis on rays: it is enough that the critical value falls on a "
     "repelling cycle",
     FALLS_REPELLING_THEOREM, 1),
    ("The Pommerenke–Levin–Yoccoz inequality: if a ray of exact period qm lands at a repelling point of period q with the multiplier "
     "exp L, then |mL - 2 pi i p|^2 is at most 2 m q log 2 Re L for an integer p; by a linearization and the length–area method",
     YOCCOZ_INEQUALITY_THEOREM, 1),
    ("The closed main cardioid is in M: outside M a branch of the square root would map a bounded domain into itself with an "
     "expanding fixed point",
     CARDIOID_MEM_THEOREM, 1),
    ("Lemma T holds at the irrational points of the main cardioid (Yoccoz): M retracts continuously onto the closed main cardioid, "
     "with every limb going to its root; an uncountable class, with Siegel discs and Cremer points",
     CARDIOID_T_THEOREM, 1),
    ("All rays at a repelling periodic point turn about it at the same rate, and the turn is continuous in c in M: disjoint curves "
     "that are invariant under the linear map turn by the same amount",
     RAY_TURN_THEOREM, 1),
    ("A cycle with a multiplier of modulus less than 1 forces c to be in M: outside M the inverse branches along the cycle would map "
     "a bounded domain into itself with an expanding fixed point",
     ATTRACTING_MEM_THEOREM, 1),
    ("Lemma T holds at every parameter with an irrationally indifferent cycle (Yoccoz), of any period: near it the multiplier and the "
     "turns of the rays give a local retraction of M",
     INDIFFERENT_T_THEOREM, 1),
    ("Lemma T holds at the cusp 1/4 of the main cardioid, the first parabolic parameter: by the inequality of Yoccoz no limb is "
     "attached there, since the multiplier of the fixed point alpha has real part at most 1",
     CUSP_T_THEOREM, 1),
    ("Foundations · the orbit of c enters every attracting petal of a parabolic cycle (Leau and Fatou): otherwise bounded inverse "
     "branches on a half plane contradict Cauchy's inequality",
     PETAL_THEOREM, 1),
    ("Foundations · at a parabolic point of period n whose multiplier is a primitive q-th root of unity there are exactly q petals: "
     "the zero of the nq-th iterate minus the identity has the order q + 1",
     PARABOLIC_ORDER_THEOREM, 1),
    ("The period of the rays at a repelling cycle of period n is given by their root of unity: if its q-th power is 1, a ray at the "
     "cycle is fixed by nq doublings",
     RAY_PERIOD_THEOREM, 1),
    ("Foundations · the rays at a cycle that rotates are one orbit of the doubling (Milnor, Lemma 2.7): the shortest gaps between "
     "the angles come from gaps longer than 1/2",
     ONE_ORBIT_THEOREM, 1),
    ("One new cycle of period nq comes out of a parabolic cycle of period n whose multiplier is a primitive q-th root of unity, "
     "q at least 2, and its multiplier is holomorphic in c",
     SATELLITE_CYCLE_THEOREM, 1),
    ("Lemma T holds at every satellite root: at every c with a cycle whose multiplier over the exact period is a primitive q-th "
     "root of unity, q at least 2, for example at the roots of the limbs of the main cardioid",
     SATELLITE_T_THEOREM, 1),
    ("Foundations · an inverse branch of the n-th iterate of f_c exists on a connected open set if the first n critical values can be "
     "joined to infinity off every loop in the set",
     INVERSE_BRANCH_THEOREM, 1),
    ("Two periodic rays that are limits of nested pairs of rays land together: if both land at repelling points and the first n "
     "critical values are not between the pairs, the two landing points are equal",
     PAIR_NEST_THEOREM, 1),
    ("The pull-backs of a wake along a pair of periodic angles: the pairs of parameter rays land together at every level, the wakes "
     "decrease, and every c of M in a wake is inside its dynamical pair, without exceptional parameters",
     WAKE_NEST_THEOREM, 1),
    ("The parameter rays 3/7 and 4/7 land at -7/4, the root of the primitive component of period 3, inside a nest of wakes; for c of M in "
     "all these wakes the dynamical rays 3/7 and 4/7 land together if they land at repelling points",
     AIRPLANE_NEST_THEOREM, 1),
    ("Off the wake of a primitive pair of parameter rays the two periodic dynamical rays do not land together, for every c of M that is "
     "not parabolic of the period of the rays",
     OFF_WAKE_THEOREM, 1),
    ("The outer fibre at -7/4 is one point: the closed limbs of M in the nest of wakes, without the wake of 3/7 and 4/7, shrink to -7/4",
     OUTER_FIBRE_THEOREM, 1),
    ("The two cycles of period 3 of f_c correspond to the two roots of s^2 + s + c + 2 = 0, where s is the sum of the points of the cycle; the "
     "multiplier is 8(1 + c + cs)",
     PERIOD_THREE_THEOREM, 1),
    ("The inner part of M at -7/4: M in the closed wake of the parameter rays 3/7 and 4/7 has arbitrarily small connected neighbourhoods at "
     "-7/4, by the multiplier and the rays of the cycle of period 3 on which 3/7 and 4/7 do not land",
     INNER_NHD_THEOREM, 1),
    ("Lemma T holds at -7/4, the root of the primitive component of period 3: M has arbitrarily small open connected neighbourhoods there; "
     "it is the first primitive root after the cusp 1/4",
     AIRPLANE_T_THEOREM, 1),
    ("The rays at a cycle are at most two orbits of the doubling, and at most two rays land at a point if all rays are fixed by the first "
     "return (Milnor's Lemma 2.7, with another proof)",
     TWO_ORBITS_THEOREM, 1),
    ("The place of the common landing point at a primitive root of any period: if the two rays of the root land together for c in M near the "
     "root, they land near the parabolic cycle",
     NEAR_CYCLE_THEOREM, 1),
    ("The other cycle at a primitive root of any period: a repelling cycle near the parabolic one on which the two rays of the root do not land "
     "does not have the root of unity 1",
     NOT_ROOT_ONE_THEOREM, 1),
    ("If one ray at a cycle is fixed by the first return, all rays at the cycle are; so a point with two rays of period n in different orbits of "
     "the doubling has the exact period n",
     FIXED_RAY_THEOREM, 1),
    ("The two fixed points near a primitive root of period n: for every other parameter near the root, the n-th iterate has exactly two fixed "
     "points near the parabolic point",
     TWO_FIXED_THEOREM, 1),
    ("The inner part of M at a primitive root of any period: M in the closed wake of the two rays of the root has arbitrarily small connected "
     "neighbourhoods at the root, if the two rays land together in the wake near the root",
     PRIM_INNER_THEOREM, 1),
    ("The parameter rays in a nest of wakes land together: the two limit angles of the pull-backs of one pair of angles by n doublings",
     RAY_PAIR_THEOREM, 1),
    ("Lemma T holds at infinitely many primitive roots: for every n >= 3 at the real root of period n where the parameter ray "
     "(2^(n-1) - 1)/(2^n - 1) lands; n = 3 is -7/4",
     REAL_PRIMITIVE_THEOREM, 1),
    ("Points near a landing ray tend to its landing point, if the angle and the potential are scaled together; the landing point may be "
     "parabolic (Montel and the identity theorem, no petals)",
     RAY_LIMIT_THEOREM, 1),
    ("The limit parameter rays of a nest of wakes land at a primitive root, real or not: the two dynamical rays land at one point there, also "
     "when this point is parabolic",
     NEST_ROOT_THEOREM, 1),
    ("Lemma T at primitive roots that are not real: for every n >= 4 at the root of period n where the parameter rays "
     "(2^(n-2) - 1)/(2^n - 1) and 2^(n-2)/(2^n - 1) land; n = 4 has the angles 1/5 and 4/15",
     COMPLEX_PRIMITIVE_THEOREM, 1),
    ("A parabolic landing point gives a parameter ray: if a periodic ray of f_c lands at a point with the multiplier 1, a parameter ray of its "
     "orbit lands at c (a holomorphic family of rays over a disc, no count of components)",
     PARABOLIC_RAY_THEOREM, 1),
    ("Characteristic pairs of angles: two rational rays that land together have a pair of images with c on its short side and no image of its "
     "ends inside",
     CHAR_PAIR_THEOREM, 1),
    ("The ends of a characteristic pair have one itinerary for every angle inside the pair",
     SAME_HALF_THEOREM, 1),
    ("A characteristic pair gives a wake with its data: its two parameter rays land together, and for every c in M in the wake the two rays "
     "of f_c land together on a repelling cycle in the end, with c inside",
     PAIR_WAKE_THEOREM, 1),
    ("A pair of rational rays of one map gives a wake: if two rational rays of f_c0 land together and fall on a repelling cycle, a pair of "
     "their images bounds a wake that contains c0",
     LANDING_PAIR_THEOREM, 1),
    ("The pull-backs of a characteristic pair along a pair of periodic angles of any winding are characteristic pairs (a statement on angles)",
     ODD_PULL_THEOREM, 1),
    ("The images of c are not inside the outer pair: for c in M in the wake W_1 of the pull-backs and off the wake W of theta, theta', the "
     "points f_c^j(c), 1 <= j < n, are not inside the pair 0",
     ODD_ITERATE_THEOREM, 1),
    ("Lemma T at a primitive root from angles alone: the pull-backs of a characteristic pair along two periodic angles, with any winding, "
     "give a parameter with a cycle of the exact period n and the multiplier 1, and Lemma T holds there",
     ODD_NEST_THEOREM, 1),
    ("Lemma T at the primitive root with the parameter rays 13/31, 18/31, of period 5 and winding 5",
     THIRTEEN_THEOREM, 1),
    ("The critical value is joined to the parabolic cycle: c and a point of the cycle are in one connected set of points whose orbits "
     "converge to the cycle",
     CONNECTED_VALUE_THEOREM, 1),
    ("An outer characteristic pair of a parabolic cycle: if rational pairs separate the points of the cycle modulo d >= 2, a characteristic "
     "pair has the class of the point at c alone on its side",
     OUTER_PAIR_THEOREM, 1),
    ("The return of a characteristic pair along a parabolic cycle: its pull-back under d steps is inside it, and the images of the two arcs "
     "under 1, ..., d - 1 doublings do not meet it",
     RETURN_THEOREM, 1),
    ("Lemma T at a primitive root whose cycle is separated by rational pairs, if a ray fixed by n doublings lands at the cycle",
     SEPARATED_THEOREM, 1),
    ("At most one cycle is not repelling: if the critical orbit converges to a cycle, all periodic points off this cycle are repelling",
     ONE_CYCLE_THEOREM, 1),
    ("A primitive root is a limit of parameters off M, and of parameters of M where all fixed points of the n-th iterate are repelling",
     ROOT_LIMIT_THEOREM, 1),
    ("A ray lands at a separated parabolic cycle: a ray fixed by n doublings lands at a cycle of the exact period n >= 2 with the "
     "multiplier 1, if rational pairs separate its points",
     CYCLE_RAY_THEOREM, 1),
    ("Each word is the code of a fixed point: if all fixed points of the d-th iterate are repelling, their rays have all 2^d codes for the "
     "parameters off M near c",
     FIXED_CODE_THEOREM, 1),
    ("Rational rays separate the points of a parabolic cycle of the exact period n >= 2 with the multiplier 1",
     CLASSES_EQ_THEOREM, 1),
    ("Lemma T at every primitive root: every parameter with a cycle of the exact period n >= 2 and the multiplier 1",
     PRIMITIVE_THEOREM, 1),
    ("Lemma T at every parameter with an indifferent cycle",
     INDIFFERENT_CYCLE_THEOREM, 1),
    ("The rays at the fixed point alpha move continuously with the parameter, inside M and outside, uniformly up to alpha",
     STAR_STABLE_THEOREM, 1),
    ("The rays at the fixed point alpha land together over the whole wake of the pair next to the critical value, inside M and outside",
     STAR_WAKE_THEOREM, 1),
    ("Different puzzle pieces stay different: two points in different pieces of depth n are in different pieces for all nearby parameters",
     PIECES_DIFFERENT_THEOREM, 1),
    ("The count outside K for the parameter pieces: the exterior equation has in a parameter piece at most as many solutions as the degree on "
     "the piece of the critical value",
     PARA_COUNT_THEOREM, 1),
    ("The energy of the critical orbit over a parameter piece is at most a constant times the degree on the piece of the critical value, over a "
     "compact set of parameters and values",
     ORBIT_ENERGY_THEOREM, 1),
    ("Inner puzzle pieces stay inner: if the piece of depth 1 of a point of the critical orbit does not touch the rays at alpha, the same holds over "
     "the parameter piece",
     INNER_STAYS_THEOREM, 1),
    ("The sum of the inverse degrees over the genuine critical rings is infinite",
     DIVERGENT_COUNT_THEOREM, 1),
    ("The parameter pieces shrink to the parameter, if the sum of the inverse degrees is infinite",
     PARA_SHRINK_THEOREM, 1),
    ("Lemma T at the parameters that are not renormalizable (the theorem of Yoccoz in the parameter plane), in terms of the puzzle at the fixed "
     "point alpha: no point of the critical orbit in all the critical pieces, and infinitely many genuine critical rings",
     YOCCOZ_THEOREM, 1),
    ("The tip -2 satisfies the hypotheses of the theorem of Yoccoz, so the theorem is not vacuous",
     YOCCOZ_TIP_THEOREM, 1),
    ("Lemma T holds at uncountably many real parameters with an infinite critical orbit: they satisfy the hypotheses of the theorem of Yoccoz, and "
     "are found by nested intervals",
     YOCCOZ_REAL_THEOREM, 1),
    ("The rays at finitely many repelling cycles move continuously with the parameter, uniformly up to the landing points, and the same rays land "
     "together for nearby parameters",
     RAY_SYSTEM_THEOREM, 1),
    ("The pieces of depth 0 of the rays at finitely many repelling cycles: two rays are in one piece exactly when no two rays that land together "
     "separate them",
     RAY_SYSTEM_PIECE_THEOREM, 1),
    ("The rays at finitely many repelling cycles, at least two at every point, stay landed in one pattern over an open connected set of parameters, "
     "inside M and outside, that finitely many points bound in M",
     RAY_SYSTEM_DOMAIN_THEOREM, 1),
    ("The count outside K and the energy of the critical orbit over a parameter piece hold for every puzzle over a family of graphs: closed, invariant, "
     "made of rays, and with pieces of depth 0 that do not depend on the parameter",
     GRAPH_FAMILY_THEOREM, 1),
    ("The rays at finitely many repelling cycles are a family of graphs over a domain of parameters, so the pieces of all depths, the count and the "
     "energy are controlled for them",
     RAY_SYSTEM_FAMILY_THEOREM, 1),
    ("For the rays at finitely many repelling cycles at most one piece of depth 1 in a component touches a given star, so the inner pieces stay inner "
     "over a parameter piece",
     RAY_SYSTEM_INNER_THEOREM, 1),
    ("Lemma T for the puzzle of the rays at finitely many repelling cycles, without straightening: no point of the critical orbit in all the critical "
     "pieces, and infinitely many genuine critical rings",
     RAYS_REALIZATION_THEOREM, 1),
    ("At a real repelling cycle of period 3 with one negative point the rays k/9 land in pairs: the signs of the cycle determine the angles",
     THREE_CYCLE_RAYS_THEOREM, 1),
    ("A renormalizable real parameter satisfies the hypotheses of the theorem for the rays at repelling cycles, and not those of the theorem of Yoccoz "
     "for the rays at a fixed point: the tip of the copy of period 3, near -1.7903",
     THREE_TIP_THEOREM, 1),
    ("Uncountably many renormalizable real parameters with an infinite critical orbit satisfy the hypotheses of the theorem for the rays at repelling "
     "cycles, and not those of the theorem of Yoccoz for the rays at a fixed point: near the tip of the copy of period 3, by nested intervals",
     THREE_ORBIT_THEOREM, 1),
    ("The hypotheses of the theorem of Yoccoz imply that every cycle is repelling: the critical point in all the domains and no point of its orbit in "
     "all the critical pieces suffice, for every puzzle over a family of graphs",
     CYCLES_REPELLING_THEOREM, 1),
    ("Inner pieces stay inner over a parameter piece also if the graph meets its negative: only the preimage of the graph near the graph is used, and for "
     "periodic rays it is the graph",
     SATURATED_THEOREM, 1),
    ("The preimage of a saturated graph of periodic or preperiodic rays is near the graph only the graph, also for nearby parameters, so its inner pieces "
     "stay inner over a parameter piece",
     RAY_SYSTEM_SAT_THEOREM, 1),
    ("Finitely many preperiodic rays over a domain of parameters: they exist and land together in the same way in M and outside, and in M finitely many "
     "points bound the domain",
     PREPERIODIC_DOMAIN_THEOREM, 1),
    ("Lemma T for the puzzle of finitely many periodic and preperiodic rays, if the system of the rays is saturated, under the same three hypotheses as for "
     "periodic rays",
     PREPERIODIC_REALIZATION_THEOREM, 1),
    ("Lemma T for a saturated puzzle of periodic and preperiodic rays, if the critical point is not recurrent and infinitely many pieces of one depth m along "
     "its orbit miss the rays with their closures",
     NOT_RECURRENT_REALIZATION_THEOREM, 1),
    ("Uncountably many real parameters in the satellite copy of period 2, with an infinite critical orbit, satisfy the hypotheses of the theorem for "
     "preperiodic rays, with eight rays, and not those of the theorem of Yoccoz for the rays at a fixed point",
     TWO_ORBIT_THEOREM, 1),
    ("Lemma T at every real parameter of M that is not renormalizable on the intervals of the real line, by the rays at the fixed point α and at one or two more "
     "real cycles",
     REAL_NOT_RENORMALIZABLE_THEOREM, 1),
    ("Lemma T at every finitely renormalizable real parameter of M, on the intervals of the real line, by the rays at the cycle of the fixed point α of the last "
     "renormalization and at one or two more real cycles",
     REAL_FINITELY_RENORMALIZABLE_THEOREM, 1),
    ("Lemma T for the puzzle of finitely many periodic or preperiodic rays if the critical point is not recurrent, with no condition on inner pieces: the "
     "critical orbit leaves the pieces next to the rays infinitely often at some depth",
     NOT_RECURRENT_RAYS_THEOREM, 1),
    ("Lemma T at every parameter of M whose puzzle at the fixed point α is not renormalizable, with no other hypothesis: the theorem of Yoccoz in the "
     "parameter plane without the condition on the critical rings",
     ALPHA_PUZZLE_THEOREM, 1),
    ("Lemma T at every parameter of M for which some finite graph of periodic rays, at least two at every landing point, separates the critical orbit from "
     "the critical point, with no condition on the critical rings, on recurrence or on the number of the landing points",
     RAY_SEPARABLE_THEOREM, 1),
    ("Rational rays separate the critical point from every point of its orbit, if all cycles are repelling, the critical orbit does not fall on a cycle, and c "
     "is on the boundary of M",
     CRITICAL_SEPARATION_THEOREM, 1),
    ("Lemma T at every parameter of M whose puzzle periods are bounded, with no other hypothesis: the return times of the critical pieces of all depths, over "
     "all finite graphs of periodic rays; no quadratic-like map is used",
     PUZZLE_PERIODS_THEOREM, 1),
    ("A restriction of an iterate of f_c is quadratic-like as soon as the closure of the component of the preimage is in the domain V: the degree is 2 and "
     "the component is simply connected, by square roots, without coverings and without the formula of Riemann and Hurwitz",
     QUADRATIC_LIKE_RESTRICTION_THEOREM, 1),
    ("Lemma T at every parameter of M that is only finitely often renormalizable: the periods of the quadratic-like restrictions of the iterates of f_c with "
     "the critical point in the filled Julia set are bounded; there is no other hypothesis",
     RENORM_PERIODS_THEOREM, 1),
    ("The periods of the quadratic-like restrictions are bounded if the critical orbit is finite; at c = -2 the only one is 1",
     BOUNDED_PERIODS_THEOREM, 1),
    ("Lemma T at every parameter of M without an infinite tower of renormalizations, that is a sequence of quadratic-like maps, each one a restriction of an "
     "iterate of the one before, with the critical point in all the filled Julia sets",
     TOWER_THEOREM, 1),
    ("MLC is equivalent to the local connectivity of M at the parameters with an infinite tower of renormalizations: the part that this project did not prove",
     MISSING_PART_THEOREM, 1),
    ("Foundations · a compact set that a map expands at its boundary has simply connected neighbourhoods V such that a component of the preimage of V has its "
     "closure in V",
     THICK_DOMAIN_THEOREM, 1),
    ("Foundations · the sum over the tableau of the critical orbit diverges for the critical rings between the depths p and p + m, for every m",
     TABLEAU_DEPTH_THEOREM, 1),
    ("Foundations · a holomorphic self-map of a bounded domain with a fixed point that does not attract has iterates that converge to the identity "
     "(H. Cartan), by the theorem of Montel",
     SELF_MAP_THEOREM, 1),
    ("Foundations · the energy of a holomorphic map over a box is bounded by its energy over the part where the values are in one small disc, "
     "with a constant that does not depend on the map (in the manner of Chern, Levine and Nirenberg)",
     ENERGY_BOX_THEOREM, 1),
    ("Foundations · a connected plane set is a point if there are C¹ functions of arbitrarily small energy that are 1 on it and 0 off a fixed disc",
     SMALL_ENERGY_THEOREM, 1),
    ("Foundations · Carathéodory's continuity theorem from the complement: a conformal map of a disc onto a bounded "
     "domain extends continuously to the closed disc if near boundary points are joined by small connected subsets of "
     "the complement of the domain (the length–area method of Tau Ceti and Janiszewski's theorem)",
     FOUNDATION_THEOREMS["exists_continuousOn_closedBall_of_compl_joined"], 1),
    ("Foundations · M is locally connected exactly when its boundary is, exactly when the inverse of Φ_M extends "
     "continuously to the closed exterior of the unit disc; then every parameter ray lands, continuously in the angle, "
     "and the landing map is onto the boundary of M",
     FOUNDATION_THEOREMS["mandelbrot_locallyConnected_tfae"], 1),
    ("Foundations · the Jordan curve theorem in full (from Tau Ceti): the complement of a Jordan curve has exactly two "
     "components, each with the whole curve as its boundary",
     FOUNDATION_THEOREMS["natCard_components_compl_jordan"], 1),
    ("MLC as a Peano parametrization of the boundary, without the Hahn–Mazurkiewicz theorem: M is locally connected "
     "exactly when its boundary is a continuous image of the interval",
     PEANO_BOUNDARY_THEOREM, 1),
    ("Wave 1 · The arithmetic-geometric mean at a small modulus: AGM(1, k) ~ π/(2 log(4/k)) as k → 0, and "
     "(π/2) K(k')/K(k) = log(4/k) + o(1) (from Gauss's formula and the asymptotics of K in Tau Ceti)",
     WAVE_THEOREMS["agmLim_isEquivalent"], 1),
    ("Foundations · the entropy bound for Hubbard matrices is false: real centres with kneading "
     "L R^{p−2} C give primitive matrices of diameter p − 2 and Perron root above 3/2 (entry R36)",
     FOUNDATION_THEOREMS["not_R36"], 1),
    ("Unconditional MLC", "mlc_conjecture_unconditional", 8),
)

# Each step lowers the certified bound on mu*(R) / (4 pi). A step is achieved
# when its Lean symbol occurs in the Lean sources of an update. The regions describe
# the parameters that the step certifies and are drawn on the map of M:
#   interior: points of int M (local connectivity is automatic there),
#   exterior: points outside M (removed from the envelope),
#   envelope: the bounding region of the unresolved set.
AREA_STEPS = (
    {
        "symbol": "residualOuterArea_le_four_pi",
        "percent": 100.0,
        "exact": r"4\pi",
        "color": "#94a3b8",
        "title": "Disk envelope",
        "reason": (
            r"Proved $M\subseteq\{|c|\le 2\}$, so the unresolved set lies in "
            r"the disk of area $4\pi$ (the normalization of the area scale)."
        ),
        "regions": [
            {"kind": "disk", "cx": 0.0, "cy": 0.0, "r": 2.0, "role": "envelope"}
        ],
    },
    {
        "symbol": "ball_quarter_subset_interior_mandelbrot",
        "percent": 100.0 * 63.0 / 64.0,
        "exact": r"63\pi/16",
        "color": "#22c55e",
        "title": r"Interior disk $|c|<1/4$",
        "reason": (
            r"Proved $B(0,1/4)\subseteq\operatorname{int}M$. Local "
            r"connectivity is automatic at interior points, so this disk is "
            r"resolved: unresolved area $4\pi\to 63\pi/16$."
        ),
        "regions": [
            {"kind": "disk", "cx": 0.0, "cy": 0.0, "r": 0.25, "role": "interior"}
        ],
    },
    {
        "symbol": "unresolved_volume_le_grid",
        "percent": None,
        "exact": None,
        "color": "#38bdf8",
        "title": "Kernel-checked grid",
        "reason": (
            "A kernel-checked dyadic grid removes the squares proved outside $M$ "
            "(ball-arithmetic escape test) or inside $M$ (periodic trapping "
            r"disk). The remaining cells cover $M\setminus\operatorname{int}M$."
        ),
        "regions": [],
    },
    {
        "symbol": "mlc_conjecture_unconditional",
        "percent": 0.0,
        "exact": "0",
        "color": "#f43f5e",
        "title": "Unconditional MLC",
        "reason": "The unresolved set is empty.",
        "regions": [],
    },
)

PROGRESS_ROUTES = (
    {
        "id": "1",
        "name": "Problem 4.3: unbounded satellite pseudo-Siegel control",
        "range": (0.10, 0.30),
        "probability": 0.12,
        "color": "#38bdf8",
        "next": "Build the remaining pseudo-Siegel a priori realization.",
    },
    {
        "id": "2",
        "name": "Problem 4.4: virtual bounded-period satellite interpolation",
        "range": (0.24, 0.46),
        "probability": 0.20,
        "color": "#a78bfa",
        "next": r"Prove the virtual phase–parameter comparison, the stacked annuli of the virtual "
                r"levels and the exponential bound of the virtual levels.",
    },
    {
        "id": "3",
        "name": "Problem 4.4: virtual near-neutral interpolation",
        "range": (0.18, 0.42),
        "probability": 0.12,
        "color": "#f59e0b",
        "next": "Formalize finite-return regularization and near-neutral charts.",
    },
    {
        "id": "4",
        "name": "Unified phase-parameter transfer, conditional on genuine geometry",
        "range": (0.38, 0.72),
        "probability": 0.45,
        "color": "#22c55e",
        "next": "Build a global winding/holonomy theorem for all residual classes.",
    },
)

OPEN_ROOT_SYMBOLS = (
    "Problem43PseudoSiegelAPrioriBoundsData",
    "Problem44VirtualMoleculeData",
)
# Colours of the successive grid updates; the first is the colour of the
# "Kernel-checked grid" step. Orange is reserved for the unresolved cells.
GRID_PALETTE = (
    "#38bdf8",
    "#a78bfa",
    "#f472b6",
    "#2dd4bf",
    "#e879f9",
    "#a3e635",
    "#f87171",
    "#6366f1",
)
TARGET_PERCENT = 1.0  # second gate: a resolved share of 99%
MIN_TARGET_PERCENT = 5.0  # first gate: a resolved share of 95%
MAP_WINDOW = (-2.15, 0.45, -1.25, 1.25)
MAP_GRID = (520, 500)
MAP_SCALE = 4  # pixels of the raster of the certified regions per unit of MAP_GRID
MAP_ITERATIONS = 120
EPS = 1e-12
# The progress ledger (see progress_ledger.py), relative to the repository root.
LEDGER_FILE = Path("docs") / "progress" / "ledger.json"
LAYER_DIR = Path("docs") / "progress" / "layers"


GRID_SYMBOL = "unresolved_volume_le_grid"
ROOT_LEVEL = 3  # the root squares have side 2^-3


def _lean_nat(name: str, lean_text: str) -> int | None:
    found = re.search(rf"def {name}\s*:\s*(?:ℕ|Nat)\s*:=\s*(\d+)", lean_text)
    return int(found.group(1)) if found else None


def grid_bound(lean_text: str) -> dict[str, object] | None:
    """Area bound proved by the kernel-checked grid, read from the Lean source."""
    if GRID_SYMBOL not in lean_text:
        return None
    if "def gridModules" in lean_text:
        # Modules of tiles with their own depths; the cells are weighed to the
        # common side 2^-scale.
        weight, scale = (_lean_nat(name, lean_text) for name in ("gridCells", "gridDepth"))
        depths = [int(v) for v in re.findall(r"\((\d+), tiles_\d+_\d+\)", lean_text)]
        if weight is None or scale is None or not depths:
            return None
        n, d = weight, scale
        while n % 4 == 0 and d > max(depths):
            n, d = n // 4, d - 1
        area = 2.0 * weight / 4**scale
        return {
            "format": "blocks",
            "cells": n,
            "depth": d,
            "weight": weight,
            "scale": scale,
            "finest": max(depths),
            "coarsest": min(depths),
            "area": area,
            "percent": 100.0 * area / (4.0 * math.pi),
            "exact": rf"2\cdot {n}/4^{{{d}}}",
        }
    cells, fuel, pmax, steps = (
        _lean_nat(name, lean_text)
        for name in ("gridCells", "gridFuel", "gridPmax", "gridJ")
    )
    hints = "def gridTiles" in lean_text
    # Only the classifier of the first grids has search parameters in the source.
    if cells is None or fuel is None or (not hints and None in (pmax, steps)):
        return None
    depth = fuel + ROOT_LEVEL
    n, d = cells, depth
    area = 2.0 * n / 4**d
    return {
        "format": "hints" if hints else "classifier",
        "cells": n,
        "depth": d,
        "weight": n,
        "scale": d,
        "fuel": fuel,
        "pmax": pmax,
        "J": steps,
        "area": area,
        "percent": 100.0 * area / (4.0 * math.pi),
        "exact": rf"2\cdot {n}/4^{{{d}}}",
    }


def symbol_present(symbol: str | re.Pattern[str], lean_text: str) -> bool:
    if isinstance(symbol, re.Pattern):
        return symbol.search(lean_text) is not None
    return symbol in lean_text


def progress_metrics_from_text(lean_text: str) -> dict[str, object]:
    achieved = [
        {"label": label, "weight": weight}
        for label, symbol, weight in PROGRESS_MILESTONES
        if symbol_present(symbol, lean_text)
    ]
    achieved_weight = sum(item["weight"] for item in achieved)
    open_roots = (
        len(OPEN_ROOT_SYMBOLS)
        if all(symbol in lean_text for symbol in OPEN_ROOT_SYMBOLS)
        else 0
    )
    debt = 100.0 * open_roots / max(1.0, 1.0 + achieved_weight)
    area_symbols = [
        step["symbol"] for step in AREA_STEPS if step["symbol"] in lean_text
    ]
    area_percent = 100.0
    area_exact = r"4\pi"
    for step in AREA_STEPS:
        if step["symbol"] in area_symbols and step["percent"] is not None:
            if float(step["percent"]) < area_percent:
                area_percent = float(step["percent"])
                area_exact = str(step["exact"])
    grid = grid_bound(lean_text)
    if grid is not None and float(grid["percent"]) < area_percent:
        area_percent = float(grid["percent"])
        area_exact = str(grid["exact"])
    return {
        "grid": grid,
        "area_exact": area_exact,
        "debt_percent": debt,
        "area_upper_percent": area_percent,
        "area_symbols": area_symbols,
        "open_frontier": open_roots,
        "open_lemmas": len(open_lemmas(lean_text)),
        "classes_share": classes_share(lean_text),
        "milestone_weight": achieved_weight,
        "milestones": [item["label"] for item in achieved],
    }


def progress_metrics_from_ref(repo_root: Path, ref: str) -> dict[str, object]:
    proc = subprocess.run(
        ["git", "grep", "-h", "", ref, "--", "Mlc/**/*.lean", "Mlc/*.lean"],
        cwd=repo_root,
        check=False,
        text=True,
        capture_output=True,
    )
    if proc.returncode not in (0, 1):
        raise RuntimeError(f"Cannot read Lean progress from git ref {ref}")
    return progress_metrics_from_text(proc.stdout)


def progress_metrics_from_worktree(repo_root: Path) -> dict[str, object]:
    text = "\n".join(
        path.read_text(encoding="utf-8")
        for path in sorted((repo_root / "Mlc").rglob("*.lean"))
    )
    return progress_metrics_from_text(text)


def staged_progress_metrics(repo_root: Path) -> dict[str, object]:
    proc = subprocess.run(
        ["git", "write-tree"],
        cwd=repo_root,
        check=False,
        text=True,
        capture_output=True,
    )
    if proc.returncode != 0:
        raise RuntimeError("Cannot inspect the staged tree")
    return progress_metrics_from_ref(repo_root, proc.stdout.strip())


def _step_by_symbol(symbol: str) -> dict[str, object]:
    return next(step for step in AREA_STEPS if step["symbol"] == symbol)


def grid_depth(grid: dict[str, object]) -> int:
    """The depth that names a grid: the finest level of a grid of blocks."""
    return int(grid["finest"]) if grid.get("format") == "blocks" else int(grid["depth"])


BASELINE_NOTE = (
    "State of the literature: MLC follows from Dudko's Problems 4.3 and 4.4, which stay "
    r"open. The area $4\pi$ of the disk $|c|\le 2$ only normalizes the scale of the "
    "share; the area of the parameters that the published theorems leave open is unknown "
    "(expected to be small, without a certificate)."
)


def annotate_rows(rows: list[dict[str, object]]) -> None:
    """Number the rows (the baseline is 0), give them their date, and derive from every row
    and its predecessor the change of the share, the new area steps and the note."""
    previous: dict[str, object] | None = None
    for number, row in enumerate(rows):
        row["number"] = number
        row["date"] = str(row["timestamp"])[:10]
        if previous is None:
            row["delta"] = None
            row["steps"] = []
            row["note"] = BASELINE_NOTE
        else:
            new_symbols = [
                symbol
                for symbol in row["area_symbols"]
                if symbol not in previous["area_symbols"]
            ]
            steps = [_step_by_symbol(symbol) for symbol in new_symbols]
            row["steps"] = steps
            delta = float(row["area_upper_percent"]) - float(
                previous["area_upper_percent"]
            )
            row["delta"] = delta
            reasons = " ".join(str(step["reason"]) for step in steps)
            grid = row.get("grid")
            if grid is not None and delta < -EPS:
                before = previous.get("grid")
                modern = ("hints", "blocks")
                if grid.get("format") in modern and (
                    before is None or before.get("format") not in modern
                ):
                    lead = (
                        "First-order Taylor models of the critical orbit replace the "
                        "disk enclosures: a square is outside $M$ when the model "
                        "leaves the disk $|z|\\le 2$, and inside $M$ when a moving "
                        "disk around the model returns into itself. The unresolved "
                        "layer at a hyperbolic component is then as thin as the "
                        "cells, while the disk enclosures needed a layer of "
                        "thickness $\\sqrt{s}$ for cells of side $s$. A search "
                        "program writes the certificates as hints that the kernel "
                        "verifies. "
                    )
                else:
                    lead = (
                        f"{row['area_note']} " if row.get("area_note") else "Finer certified grid. "
                    )
                weights = (
                    f" Cells of the blocks of depth {grid['coarsest']} count with "
                    "their weights."
                    if grid.get("format") == "blocks"
                    and grid["coarsest"] != grid["finest"]
                    else ""
                )
                reasons = (
                    (reasons + " " if steps else lead)
                    + f"Depth {grid['depth']}: {grid['cells']} unresolved cells of "
                    f"side $2^{{-{grid['depth']}}}$ in the upper half-plane (the "
                    "lower half is the mirror image), unresolved area "
                    rf"$\le {grid['exact']}\approx {grid['area']:.3f}$." + weights
                )
            if delta < -EPS:
                row["note"] = reasons
            elif steps:
                row["note"] = f"No numeric change. {reasons}"
            else:
                row["note"] = row.get("area_note") or "No change in the resolved share."
        previous = row


def format_percent(value: float) -> str:
    if value == 0:
        return "0%"
    return f"{value:.3f}%" if value >= 10.0 else f"{value:.4f}%"


def resolved_percent(area_percent: float) -> float:
    return 100.0 - area_percent


def area_value(percent: float) -> float:
    return percent / 100.0 * 4.0 * math.pi


def exact_area_text(row: dict[str, object]) -> str:
    return str(row["area_exact"])


def format_delta(delta: float | None) -> str:
    if delta is None or abs(delta) < EPS:
        return ""
    sign = "+" if delta < 0 else "−"
    return f"{sign}{abs(delta):.4f} pp"


def esc(value: object) -> str:
    return html.escape(str(value), quote=True)


# Text with TeX math. Math is written between dollar signs in TeX syntax and
# rendered once as TeX (``tex_rich``) and once as MathML (``html_rich``), so both
# outputs typeset the same formulas.
MATH_TOKEN = re.compile(r"\\[A-Za-z]+|\\.|.", re.S)
MATH_OPERATORS = {
    "le": "≤",
    "leq": "≤",
    "ge": "≥",
    "geq": "≥",
    "approx": "≈",
    "subseteq": "⊆",
    "setminus": "∖",
    "to": "→",
    "cdot": "⋅",
    "times": "×",
    "in": "∈",
    "mapsto": "↦",
    "pm": "±",
    "supset": "⊃",
    "dots": "…",
    "ldots": "…",
    "cdots": "⋯",
    "Rightarrow": "⇒",
    "Leftarrow": "⇐",
    "iff": "⇔",
    "subset": "⊂",
    "subsetneq": "⊊",
    "supseteq": "⊇",
    "supsetneq": "⊋",
    "neq": "≠",
    "ne": "≠",
    "sim": "∼",
    "asymp": "≍",
    "cong": "≅",
    "equiv": "≡",
    "ll": "≪",
    "gg": "≫",
    "lesssim": "≲",
    "gtrsim": "≳",
    "cap": "∩",
    "cup": "∪",
    "bigcup": "⋃",
    "bigcap": "⋂",
    "circ": "∘",
    "colon": ":",
    "forall": "∀",
    "exists": "∃",
    "perp": "⊥",
    "oplus": "⊕",
    "otimes": "⊗",
    "wedge": "∧",
    "vee": "∨",
    "langle": "⟨",
    "rangle": "⟩",
}
MATH_IDENTIFIERS = {
    "pi": "π",
    "mu": "μ",
    "theta": "θ",
    "rho": "ρ",
    "tau": "τ",
    "kappa": "κ",
    "delta": "δ",
    "alpha": "α",
    "varphi": "φ",
    "varepsilon": "ε",
    "partial": "∂",
    "varnothing": "∅",
    "emptyset": "∅",
    "infty": "∞",
    "beta": "β",
    "gamma": "γ",
    "epsilon": "ε",
    "zeta": "ζ",
    "eta": "η",
    "lambda": "λ",
    "nu": "ν",
    "xi": "ξ",
    "sigma": "σ",
    "phi": "φ",
    "chi": "χ",
    "psi": "ψ",
    "omega": "ω",
    "Gamma": "Γ",
    "Delta": "Δ",
    "Theta": "Θ",
    "Lambda": "Λ",
    "Xi": "Ξ",
    "Pi": "Π",
    "Sigma": "Σ",
    "Phi": "Φ",
    "Psi": "Ψ",
    "Omega": "Ω",
    "nabla": "∇",
    "ell": "ℓ",
}
BLACKBOARD = {"R": "ℝ", "C": "ℂ", "N": "ℕ", "Z": "ℤ", "Q": "ℚ", "D": "𝔻", "H": "ℍ"}
MATH_FUNCTIONS = ("log", "min", "max", "arg")
MATH_SPACES = {",": "0.1667em", " ": "0.2778em"}
DIGITS = "0123456789"


def _ml_argument(tokens: list[str], pos: int) -> tuple[str, int]:
    """A script or radicand: a braced group or a single token."""
    while pos < len(tokens) and tokens[pos] == " ":
        pos += 1
    if pos >= len(tokens):
        raise ValueError("Missing argument in TeX math")
    if tokens[pos] == "{":
        items, pos = _ml_sequence(tokens, pos + 1, True)
        return "<mrow>" + "".join(items) + "</mrow>", pos
    items, _ = _ml_sequence([tokens[pos]], 0, False)
    return "".join(items), pos + 1


def _ml_sequence(
    tokens: list[str], pos: int = 0, nested: bool = False
) -> tuple[list[str], int]:
    """MathML elements of a TeX math token list (a subset of TeX)."""
    items: list[str] = []
    while pos < len(tokens):
        token = tokens[pos]
        pos += 1
        if token == "}":
            if not nested:
                raise ValueError("Unbalanced } in TeX math")
            return items, pos
        if token == "{":
            inner, pos = _ml_sequence(tokens, pos, True)
            items.append("<mrow>" + "".join(inner) + "</mrow>")
        elif token in ("^", "_"):
            base = items.pop() if items else "<mrow></mrow>"
            first, pos = _ml_argument(tokens, pos)
            other = "_" if token == "^" else "^"
            second = None
            if pos < len(tokens) and tokens[pos] == other:
                second, pos = _ml_argument(tokens, pos + 1)
            sup, sub = (first, second) if token == "^" else (second, first)
            if sup is not None and sub is not None:
                items.append(f"<msubsup>{base}{sub}{sup}</msubsup>")
            elif sup is not None:
                items.append(f"<msup>{base}{sup}</msup>")
            else:
                items.append(f"<msub>{base}{sub}</msub>")
        elif token == " ":
            continue
        elif token in (r"\operatorname", r"\mathrm", r"\text"):
            if pos >= len(tokens) or tokens[pos] != "{" or "}" not in tokens[pos:]:
                raise ValueError(f"{token} needs a braced argument")
            end = tokens.index("}", pos)
            text = html.escape("".join(tokens[pos + 1 : end]))
            pos = end + 1
            if token == r"\text":
                items.append(f"<mtext>{text}</mtext>")
            else:
                items.append(f'<mi mathvariant="normal">{text}</mi>')
                if token == r"\operatorname":
                    items.append('<mspace width="0.1667em"></mspace>')
        elif token == r"\sqrt":
            radicand, pos = _ml_argument(tokens, pos)
            items.append(f"<msqrt>{radicand}</msqrt>")
        elif token in (r"\bar", r"\overline"):
            base, pos = _ml_argument(tokens, pos)
            items.append(f'<mover accent="true">{base}<mo>‾</mo></mover>')
        elif token == r"\mathbb":
            blackboard, pos = _ml_argument(tokens, pos)
            letter = re.sub(r"<[^>]+>", "", blackboard)
            items.append(f"<mi>{BLACKBOARD.get(letter, letter)}</mi>")
        elif len(token) > 1 and token[0] == "\\" and token[1:] in MATH_FUNCTIONS:
            items.append(f'<mi mathvariant="normal">{token[1:]}</mi>')
            items.append('<mspace width="0.1667em"></mspace>')
        elif len(token) > 1 and token[0] == "\\" and token[1].isalpha():
            name = token[1:]
            if name in MATH_OPERATORS:
                items.append(f"<mo>{MATH_OPERATORS[name]}</mo>")
            elif name in MATH_IDENTIFIERS:
                items.append(f"<mi>{MATH_IDENTIFIERS[name]}</mi>")
            else:
                raise ValueError(f"Unsupported TeX command {token}")
        elif token[0] == "\\":
            name = token[1:]
            if name in MATH_SPACES:
                items.append(f'<mspace width="{MATH_SPACES[name]}"></mspace>')
            elif name in ("{", "}"):
                items.append(f'<mo stretchy="false">{name}</mo>')
            elif name == "%":
                items.append('<mi mathvariant="normal">%</mi>')
            else:
                raise ValueError(f"Unsupported TeX escape {token}")
        elif token in DIGITS:
            number = token
            while pos < len(tokens) and (
                tokens[pos] in DIGITS
                or (tokens[pos] == "." and pos + 1 < len(tokens) and tokens[pos + 1] in DIGITS)
            ):
                number += tokens[pos]
                pos += 1
            items.append(f"<mn>{number}</mn>")
        elif token in ("+", "-"):
            symbol = "−" if token == "-" else "+"
            form = "" if _binary_operator(tokens, pos - 1) else ' form="prefix"'
            items.append(f"<mo{form}>{symbol}</mo>")
        elif token in ("=", "<", ">", ",", ":", ";"):
            items.append(f"<mo>{html.escape(token)}</mo>")
        elif token in ("(", ")", "[", "]"):
            items.append(f'<mo stretchy="false">{token}</mo>')
        elif token == "|":
            items.append('<mo stretchy="false" lspace="0" rspace="0">|</mo>')
        elif token == "/":
            items.append('<mo lspace="0" rspace="0">/</mo>')
        elif token == "*":
            items.append("<mo>∗</mo>")
        elif token.isalpha():
            items.append(f"<mi>{token}</mi>")
        else:
            raise ValueError(f"Unsupported TeX token {token!r}")
    if nested:
        raise ValueError("Unbalanced { in TeX math")
    return items, pos


def _binary_operator(tokens: list[str], index: int) -> bool:
    """A + or - after an operand is binary; elsewhere it is a sign."""
    j = index - 1
    while j >= 0 and tokens[j] == " ":
        j -= 1
    if j < 0:
        return False
    before = tokens[j]
    if before in ("(", "[", "{", "^", "_", ",", "=", "<", ">", "+", "-"):
        return False
    return not (before.startswith("\\") and before[1:] in MATH_OPERATORS)


def _split_math(text: str) -> list[str]:
    parts = re.split(r"(?<!\\)\$", text)
    if len(parts) % 2 == 0:
        raise ValueError(f"Unbalanced $ in {text!r}")
    return parts


def html_rich(text: object) -> str:
    """HTML for a text whose ``$...$`` parts are TeX math, typeset as MathML."""
    out = []
    for index, part in enumerate(_split_math(str(text))):
        if index % 2:
            items, _ = _ml_sequence(MATH_TOKEN.findall(part))
            out.append(f'<math class="tex">{"".join(items)}</math>')
        else:
            out.append(esc(part))
    return "".join(out)


def tex_rich(text: object) -> str:
    """LaTeX for a text whose ``$...$`` parts are TeX math."""
    return "".join(
        f"${part}$" if index % 2 else tex_escape(part)
        for index, part in enumerate(_split_math(str(text)))
    )


def swatch_color(row: dict[str, object]) -> str | None:
    """The colour of the dot of an update: its grid layer or its first area step with a
    region on the map."""
    layer = row.get("layer")
    if layer is not None:
        return str(layer["color"])
    for step in row["steps"]:
        if step["regions"]:
            return str(step["color"])
    return None


def row_kind(row: dict[str, object]) -> str:
    if row["baseline"]:
        return "baseline"
    if row["delta"] is not None and row["delta"] < -EPS:
        return "drop"
    return "step" if row["steps"] else "idle"


def shown_note(row: dict[str, object]) -> str | None:
    """The text of the column "What it resolved"; None for an update that changes nothing
    and carries no note."""
    if row_kind(row) == "idle" and not row.get("area_note"):
        return None
    return str(row["note"])


def share_label(row: dict[str, object]) -> tuple[str, str]:
    """Headline and detail (rich text) of the resolved-share cell.

    The baseline is the literature state, where Dudko's two problems are open and the
    unresolved area is unknown; it shows no share. An update that resolves nothing beyond
    the baseline shows a dash instead of 0%.
    """
    if row["baseline"]:
        return "Open", "Dudko 4.3 and 4.4"
    area = float(row["area_upper_percent"])
    resolved = resolved_percent(area)
    if resolved <= EPS:
        return "—", ""
    detail = rf"unresolved $\le {exact_area_text(row)}\approx {area_value(area):.3f}$"
    return format_percent(resolved), detail


def dot_html(row: dict[str, object]) -> str:
    """The coloured dot of an update with a layer on the map; an invisible dot of the same
    width keeps the numbers of the other updates aligned."""
    color = swatch_color(row)
    if color is None:
        return '<span class="swatch off"></span>'
    return f'<span class="swatch" style="background:{esc(color)}"></span>'


def commit_table_html(rows: list[dict[str, object]]) -> str:
    out = [
        '<table class="ctable">',
        "<thead><tr>"
        '<th class="c-no">№</th><th class="c-date">Date</th>'
        "<th>Description</th>"
        '<th class="c-area">Resolved share</th>'
        "<th>What it resolved</th></tr></thead><tbody>",
    ]
    for row in rows:
        kind = row_kind(row)
        tag = ' <span class="chip">baseline</span>' if kind == "baseline" else ""
        headline, detail = share_label(row)
        delta = format_delta(row["delta"])
        chip = (
            f'<span class="chip down">{esc(delta)}</span>'
            if kind == "drop" and delta
            else ""
        )
        sub = f'<span class="sub">{html_rich(detail)}</span>' if detail else ""
        text = shown_note(row)
        note = "—" if text is None else html_rich(text)
        out.append(
            f'<tr class="{kind}">'
            f'<td class="c-no">{dot_html(row)}<b>{row["number"]}</b></td>'
            f'<td class="c-date"><time datetime="{esc(row["timestamp"])}">{esc(row["date"])}</time></td>'
            f'<td class="c-desc">{esc(row["subject"])}{tag}</td>'
            f'<td class="c-area"><b>{esc(headline)}</b>{sub}{chip}</td>'
            f'<td class="c-note">{note}</td></tr>'
        )
    out.append("</tbody></table>")
    return "\n".join(out)


def routes_html() -> str:
    cards = []
    for route in PROGRESS_ROUTES:
        low, high = route["range"]
        cards.append(
            f'<div class="route" style="--route:{esc(route["color"])}">'
            f'<div class="route-name"><span class="route-id">{esc(route["id"])}'
            f"</span>{html_rich(route['name'])}</div>"
            '<dl class="route-facts">'
            f"<div><dt>Planned residual reduction</dt><dd>{low * 100:.0f}–{high * 100:.0f}%</dd></div>"
            f"<div><dt>Planning prior</dt><dd>{route['probability'] * 100:.0f}%</dd></div>"
            "</dl>"
            f'<p class="route-next"><span>Next theorem</span>{html_rich(route["next"])}</p>'
            "</div>"
        )
    return f'<div class="routes">{"".join(cards)}</div>'


def _contour_path(mask: list[list[bool]]) -> str:
    """Border of a pixel mask by marching squares.

    The vertices are the midpoints between neighbouring pixel centres; the
    result is a set of closed polylines in pixel units.
    """
    ny, nx = len(mask), len(mask[0])

    def inside(i: int, t: int) -> bool:
        return 0 <= t < ny and 0 <= i < nx and mask[t][i]

    neighbours: dict[tuple[int, int], list[tuple[int, int]]] = {}

    def link(p: tuple[int, int], q: tuple[int, int]) -> None:
        neighbours.setdefault(p, []).append(q)
        neighbours.setdefault(q, []).append(p)

    for t in range(-1, ny):
        for i in range(-1, nx):
            case = (
                inside(i, t)
                + 2 * inside(i + 1, t)
                + 4 * inside(i + 1, t + 1)
                + 8 * inside(i, t + 1)
            )
            if case in (0, 15):
                continue
            top = (2 * i + 2, 2 * t + 1)
            right = (2 * i + 3, 2 * t + 2)
            bottom = (2 * i + 2, 2 * t + 3)
            left = (2 * i + 1, 2 * t + 2)
            if case in (1, 14):
                link(left, top)
            elif case in (2, 13):
                link(top, right)
            elif case in (4, 11):
                link(right, bottom)
            elif case in (8, 7):
                link(bottom, left)
            elif case in (3, 12):
                link(left, right)
            elif case in (6, 9):
                link(top, bottom)
            elif case == 5:
                link(left, top)
                link(right, bottom)
            else:
                link(top, right)
                link(bottom, left)

    visited: set[tuple[int, int]] = set()
    loops = []
    for start in neighbours:
        if start in visited:
            continue
        loop = []
        previous, current = None, start
        while True:
            visited.add(current)
            loop.append(current)
            first, second = neighbours[current]
            following = first if first != previous else second
            previous, current = current, following
            if current == start:
                break
        corners = [
            loop[k]
            for k in range(len(loop))
            if (loop[k][0] - loop[k - 1][0]) * (loop[(k + 1) % len(loop)][1] - loop[k][1])
            != (loop[k][1] - loop[k - 1][1]) * (loop[(k + 1) % len(loop)][0] - loop[k][0])
        ]
        if len(corners) >= 3:
            loops.append(corners)
    parts = []
    for corners in loops:
        points = " ".join(f"{x / 2:g} {y / 2:g}" for x, y in corners[1:])
        parts.append(f"M{corners[0][0] / 2:g} {corners[0][1] / 2:g}L{points}Z")
    return "".join(parts)


def mandelbrot_border(repo_root: Path) -> str:
    """Vector path of the border of a numerical rendering of M (illustration only)."""
    nx, ny = MAP_GRID
    cache_dir = repo_root / ".lake" / "progress-cache"
    cache = cache_dir / f"mandelbrot_border_{nx}x{ny}_{MAP_ITERATIONS}.txt"
    if cache.exists():
        return cache.read_text(encoding="utf-8")
    x0, x1, y0, y1 = MAP_WINDOW
    dx = (x1 - x0) / nx
    dy = (y1 - y0) / ny
    upper: list[list[bool]] = []
    for t in range(ny // 2):
        ci = y1 - (t + 0.5) * dy
        row: list[bool] = []
        for i in range(nx):
            cr = x0 + (i + 0.5) * dx
            q = (cr - 0.25) ** 2 + ci * ci
            inside = q * (q + (cr - 0.25)) <= 0.25 * ci * ci or (
                (cr + 1.0) ** 2 + ci * ci <= 0.0625
            )
            if not inside:
                zr = zi = 0.0
                inside = True
                for _ in range(MAP_ITERATIONS):
                    zr, zi = zr * zr - zi * zi + cr, 2.0 * zr * zi + ci
                    if zr * zr + zi * zi > 4.0:
                        inside = False
                        break
            row.append(inside)
        upper.append(row)
    data = _contour_path(upper + upper[::-1])
    cache_dir.mkdir(parents=True, exist_ok=True)
    cache.write_text(data, encoding="utf-8")
    return data


def grid_point(x: float, y: float) -> tuple[float, float]:
    x0, x1, y0, y1 = MAP_WINDOW
    nx, ny = MAP_GRID
    return (x - x0) / (x1 - x0) * nx, (y1 - y) / (y1 - y0) * ny


def region_paint(region: dict[str, object], color: str) -> tuple[str, float]:
    """The fill color and the opacity of a filled region."""
    role = region["role"]
    if role == "exterior":
        return color, 0.22
    if role == "unresolved":
        return "#f59e0b", 0.5
    return color, 0.9


def region_svg(region: dict[str, object], color: str) -> str:
    role = region["role"]
    if role == "envelope":
        style = f'fill="none" stroke="{color}" stroke-width="2.2" stroke-dasharray="9 6"'
    else:
        fill, opacity = region_paint(region, color)
        style = f'fill="{fill}" fill-opacity="{opacity}" stroke="none"'
    if region["kind"] == "disk":
        x0, x1, _, _ = MAP_WINDOW
        scale = MAP_GRID[0] / (x1 - x0)
        cx, cy = grid_point(float(region["cx"]), float(region["cy"]))
        return (
            f'<circle cx="{cx:.2f}" cy="{cy:.2f}" '
            f'r="{float(region["r"]) * scale:.2f}" {style}/>'
        )
    raise ValueError(f"Unknown region kind {region['kind']}")


MAP_MEANING = {
    "envelope": "bounding envelope (dashed)",
    "interior": "certified inside $M$",
    "exterior": "certified outside $M$",
}


def map_layers(rows: list[dict[str, object]]) -> list[dict[str, object]]:
    """One layer per update that certifies a region, oldest first.

    An update contributes the regions of its area step (vector disks) or, for a grid
    update, the mask of the cells certified inside M by its grid, each in the colour of
    its table row. The mask of the unresolved cells of the latest grid joins that layer.
    """
    layers: list[dict[str, object]] = []
    for row in rows:
        for step in row["steps"]:
            if step["regions"]:
                roles = sorted({str(region["role"]) for region in step["regions"]})
                meaning = ", ".join(MAP_MEANING[role] for role in roles)
                layers.append(
                    {
                        "number": row["number"],
                        "color": str(step["color"]),
                        "title": f"{step['title']} · {meaning}",
                        "regions": list(step["regions"]),
                    }
                )
        layer = row.get("layer")
        if layer is not None:
            grid = row["grid"]
            how = (
                "Taylor-model certificates"
                if grid.get("format") in ("hints", "blocks")
                else f"periods up to {grid['pmax']}, {grid['J']} orbit steps"
            )
            staged = re.match(r"Depth \d+ for (.+?)\.(?:\s|$)", str(row.get("area_note", "")))
            region_text = f" for {staged.group(1)}" if staged else ""
            masks = layer["masks"]
            regions = [{"kind": "mask", "role": "interior", "file": masks["interior"]}]
            if "unresolved" in masks:
                regions.insert(0, {"kind": "mask", "role": "unresolved", "file": masks["unresolved"]})
            layers.append(
                {
                    "number": row["number"],
                    "color": str(layer["color"]),
                    "title": (
                        f"Kernel-checked grid of depth {grid_depth(grid)}{region_text}: {how} · "
                        + MAP_MEANING["interior"]
                    ),
                    "regions": regions,
                    "has_unresolved": "unresolved" in masks,
                }
            )
    return layers


def map_painting(
    repo_root: Path,
    rows: list[dict[str, object]],
    crop: tuple[int, int, int, int] | None = None,
) -> list[str]:
    """SVG elements of the certified regions, in paint order.

    The coverage masks of consecutive regions are composited into one PNG: the 600 000
    rectangles of the grid layers would weigh 18 MB as vector paths. Disks and the dashed
    envelope stay vector shapes, between the images, so that the stacking is kept. With `crop`,
    a rectangle `(x0, y0, x1, y1)` of the grid of the map, only that part of the masks is
    composited (for a figure of a detail); the elements keep the coordinates of the map.
    """
    import map_raster  # numpy is needed to draw the map only, not by the commit hook

    nx, ny = MAP_GRID
    cx0, cy0, cx1, cy1 = crop if crop is not None else (0, 0, nx, ny)
    elements: list[str] = []
    canvas = None

    def flush() -> None:
        nonlocal canvas
        if canvas is None:
            return
        uri = map_raster.png_data_uri(map_raster.encode_png(canvas))
        elements.append(
            f'<image x="{cx0}" y="{cy0}" width="{cx1 - cx0}" height="{cy1 - cy0}" '
            f'preserveAspectRatio="none" xlink:href="{uri}"/>'
        )
        canvas = None

    # A newer update certifies a larger area, so its layer is painted first;
    # every older, smaller layer is painted over it and stays visible.
    for layer in reversed(map_layers(rows)):
        color = str(layer["color"])
        for region in layer["regions"]:
            if region["kind"] == "mask":
                fill, opacity = region_paint(region, color)
                mask = map_raster.decode_png_gray(
                    (repo_root / LAYER_DIR / str(region["file"])).read_bytes()
                )
                mask = mask[
                    cy0 * MAP_SCALE : cy1 * MAP_SCALE, cx0 * MAP_SCALE : cx1 * MAP_SCALE
                ]
                canvas = map_raster.composite_masks(
                    [(mask, map_raster.hex_rgb(fill), opacity)],
                    (cx1 - cx0) * MAP_SCALE,
                    (cy1 - cy0) * MAP_SCALE,
                    canvas,
                )
            else:
                flush()
                elements.append(region_svg(region, color))
    flush()
    return elements


def parameter_map_svg(repo_root: Path, rows: list[dict[str, object]]) -> str:
    """Map of M; every colour marks the parameters certified by one update."""
    nx, ny = MAP_GRID
    x0, x1, y0, y1 = MAP_WINDOW
    margin_left, margin_bottom, margin_top, margin_right = 46, 44, 10, 10
    total_w = nx + margin_left + margin_right
    total_h = ny + margin_top + margin_bottom
    layers = map_painting(repo_root, rows)
    grid = []
    labels = []
    for value in (-2, -1, 0):
        gx, _ = grid_point(float(value), 0.0)
        grid.append(
            f'<line x1="{gx:.1f}" y1="0" x2="{gx:.1f}" y2="{ny}" '
            f'stroke="#23324b" stroke-width="1"/>'
        )
        labels.append(
            f'<text x="{gx:.1f}" y="{ny + 28}" fill="#94a3b8" font-size="18" '
            f'text-anchor="middle">{value}</text>'
        )
    for value in (-1, 0, 1):
        _, gy = grid_point(0.0, float(value))
        grid.append(
            f'<line x1="0" y1="{gy:.1f}" x2="{nx}" y2="{gy:.1f}" '
            f'stroke="#23324b" stroke-width="1"/>'
        )
        labels.append(
            f'<text x="-10" y="{gy + 6:.1f}" fill="#94a3b8" font-size="18" '
            f'text-anchor="end">{value}</text>'
        )
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" '
        f'xmlns:xlink="http://www.w3.org/1999/xlink" '
        f'viewBox="{-margin_left} {-margin_top} {total_w} {total_h}" '
        f'role="img" aria-label="Parameter plane with the certified regions" '
        f'font-family="IBM Plex Sans, Segoe UI, sans-serif">'
        f'<rect x="{-margin_left}" y="{-margin_top}" width="{total_w}" '
        f'height="{total_h}" fill="#07111f"/>'
        f'<defs><clipPath id="mapFrame"><rect width="{nx}" height="{ny}"/>'
        f'</clipPath><path id="mapBorder" fill="none" stroke-linejoin="round" '
        f'd="{mandelbrot_border(repo_root)}"/></defs>'
        f'<g clip-path="url(#mapFrame)">{"".join(grid)}'
        f'{"".join(layers)}'
        f'<use href="#mapBorder" xlink:href="#mapBorder" stroke="#07111f" '
        f'stroke-opacity="0.6" stroke-width="3.8"/>'
        f'<use href="#mapBorder" xlink:href="#mapBorder" stroke="#f8fafc" '
        f'stroke-width="1.8"/></g>'
        f'<rect width="{nx}" height="{ny}" fill="none" stroke="#475569" '
        f'stroke-width="1.5"/>{"".join(labels)}</svg>'
    )


def map_legend_html(rows: list[dict[str, object]]) -> str:
    items = []
    layers = map_layers(rows)
    for layer in layers:
        items.append(
            f'<li><span class="swatch" style="background:{esc(layer["color"])}">'
            f'</span><b class="no">{layer["number"]}</b>'
            f'<span>{html_rich(layer["title"])}</span></li>'
        )
    if any(layer.get("has_unresolved") for layer in layers):
        items.append(
            '<li><span class="swatch" style="background:#f59e0b"></span><b class="no"></b>'
            "<span>unresolved cells of the current grid</span></li>"
        )
    items.append(
        '<li><span class="swatch outline"></span><b class="no"></b>'
        f'<span>{html_rich("numerical outline of the border of $M$ (illustration)")}'
        "</span></li>"
    )
    return f'<ul class="map-legend">{"".join(items)}</ul>'


def format_count(value: float) -> str:
    """``2``, ``1.5`` or ``0.25``: a count with at most two decimals."""
    return f"{value:.2f}".rstrip("0").rstrip(".")


def stats_html(rows: list[dict[str, object]]) -> str:
    current = rows[-1]
    area = float(current["area_upper_percent"])
    resolved = resolved_percent(area)
    open_roots = int(current["open_frontier"])
    gates = [100.0 - percent for percent in (MIN_TARGET_PERCENT, TARGET_PERCENT)]
    reached = [share for share in gates if resolved >= share]
    ahead = [share for share in gates if resolved < share]
    gate_text = ", ".join(
        [f"{share:.0f}% reached" for share in reached]
        + [f"{share:.0f}% next" for share in ahead[:1]]
    )
    certified = float(current.get("classes_share", 0.0)) * len(CLASSES)
    tiles = (
        (
            "primary",
            r"Certified resolved share of the $4\pi$ envelope",
            format_percent(resolved),
            r"a by-product of the kernel-checked grid: unresolved area $\le$ "
            rf"{format_percent(area)} of $4\pi$ "
            rf"(${exact_area_text(current)}\approx {area_value(area):.3f}$). "
            "It does not measure progress on Problems 4.3 and 4.4",
        ),
        (
            "",
            "Open root problems",
            str(open_roots),
            "Problems 4.3 and 4.4" if open_roots else "none",
        ),
        (
            "",
            "Open programme statements",
            f"{int(current.get('open_lemmas', 0))} of {len(LEMMAS)}",
            "hypotheses of ProgrammeInput; each proof turns one into a theorem",
        ),
        (
            "",
            "Classes with a Lean certificate",
            f"{format_count(certified)} of {len(CLASSES)}",
            "with partial credit for the proved statements of a class",
        ),
        (
            "",
            "Target",
            "100%",
            f"unresolved area $0$. Gates: {gate_text}",
        ),
    )
    cells = "".join(
        f'<div class="stat {kind}"><div class="stat-label">{html_rich(label)}</div>'
        f'<div class="stat-value">{esc(value)}</div>'
        f'<div class="stat-sub">{html_rich(sub)}</div></div>'
        for kind, label, value, sub in tiles
    )
    return f'<div class="stats">{cells}</div>'


def profile_html(rows: list[dict[str, object]]) -> str:
    """Coverage-Uncertainty Profile, shown as certified shares (1 - component)."""
    area = float(rows[-1]["area_upper_percent"]) / 100.0
    classes = float(rows[-1].get("classes_share", 0.0))
    components = (
        ("Area", 1.0 - area, "resolved share of the 4π envelope"),
        (
            "Classes",
            classes,
            "weight of parameter classes with a Lean certificate, with partial credit "
            "for the proved statements of a class",
        ),
        ("Complexity", 0.0, "return depth and relative period retired"),
        ("Budgets", 0.0, "quantitative separation budgets secured"),
    )
    overall = sum(value for _, value, _ in components) / len(components)
    cells = "".join(
        f'<div class="profile-cell" title="{esc(hint)}"><div class="v">'
        f"{esc(format_percent(100.0 * value))}</div>"
        f'<div class="k">{esc(name)}</div></div>'
        for name, value, hint in components
    )
    cells += (
        '<div class="profile-cell total"><div class="v">'
        f"{esc(format_percent(100.0 * overall))}</div>"
        '<div class="k">Overall</div></div>'
    )
    open_now = int(rows[-1].get("open_lemmas", 0))
    return (
        '<section class="p-card"><h2>Coverage-Uncertainty Profile · certified '
        f'shares</h2><div class="profile-grid">{cells}</div>'
        '<p class="p-foot">Each share is 100% minus the corresponding component. '
        f"The programme has {len(CLASSES)} classes of equal weight; each needs the "
        f"statements of its chain, and {open_now} of the {len(LEMMAS)} statements of "
        "the programme are still open. The proof of one statement lowers the uncertainty "
        "of every class that needs it by the statement's share of the class. The "
        "complexity and budget components stay at the conservative value 0% until a "
        "class certificate exists. Overall is the mean of the four shares.</p></section>"
    )


def callout_html() -> str:
    text = (
        r"The resolved share is $100\%-\mu^*(R)/4\pi$: the part of the envelope "
        r"certified to be outside $M$ or at interior points of $M$, where local "
        r"connectivity is automatic. $R$ is the unresolved set. MLC means "
        r"$R=\varnothing$, which gives $100\%$. The converse fails: a nonempty "
        r"$R$ of measure zero also gives $100\%$, and the area of $\partial M$ "
        r"is itself unknown. Read the share together with the open problems. "
        r"The share is a by-product of the kernel-checked grid and does not measure "
        r"progress on Problems 4.3 and 4.4: the area of the parameters that the "
        r"published theorems leave open is unknown (expected to be small, without a "
        r"certificate). The baseline is the state of the literature, where Dudko's "
        r"Problems 4.3 and 4.4 are open."
    )
    return f'<aside class="callout"><b>How to read the number.</b> {html_rich(text)}</aside>'


def lean_research_text(repo_root: Path) -> str:
    """The sources of the programme: the statuses of its statements are read from them."""
    files = sorted((repo_root / "Mlc" / "Research").glob("*.lean"))
    files.append(repo_root / "Mlc" / "ProgrammeRoot.lean")
    return "\n".join(path.read_text(encoding="utf-8") for path in files if path.exists())


def types_html(
    repo_root: Path, rows: list[dict[str, object]], usage: dict[str, set[str]] | None = None
) -> str:
    from typology import types_cards_html

    resolved = resolved_percent(float(rows[-1]["area_upper_percent"]))
    return types_cards_html(
        repo_root,
        rows,
        lean_research_text(repo_root),
        PROGRESS_MILESTONES,
        format_percent(resolved),
        usage,
    )


def progress_fragment_html(
    repo_root: Path,
    rows: list[dict[str, object]],
    svg: str | None = None,
    usage: dict[str, set[str]] | None = None,
) -> str:
    if svg is None:
        svg = parameter_map_svg(repo_root, rows)
    types = types_html(repo_root, rows, usage)
    caption = html_rich(
        "Parameter plane $c=x+iy$. White outline: numerical rendering of the "
        "border of $M$ (an illustration that the Lean proof does not use). A "
        "colour marks the parameters certified by the update with the same "
        "colour and number in the list and in the table below. The layers are stacked "
        "from the newest, largest region at the bottom to the oldest on top."
    )
    updates = fold_card(
        "sec-updates",
        "Updates after the literature baseline",
        f'<div class="table-wrap">\n{commit_table_html(rows)}\n</div>',
    )
    routes = fold_card(
        "sec-routes",
        'Next routes <span class="chip">planning priors</span>',
        f"""{routes_html()}
<p class="p-foot">The planned residual reduction is a relative planning prior for the set
that the published theorems leave open; it orders the routes and is unrelated to the
area of the grid.</p>
<p class="p-foot">The commit hook requires a Lean commit to improve the resolved share, the
share of classes with a Lean certificate, or the formalization-debt proxy
({float(rows[-1]['debt_percent']):.3f}% now), and to worsen none of them.</p>""",
    )
    return f"""<div class="progress-section">
<div class="p-info">
{stats_html(rows)}
{profile_html(rows)}
{callout_html()}
</div>
<figure class="p-card p-map">
<h2>{html_rich("Certified region on $M$")}</h2>
<div class="p-map-body">
<div class="p-map-view">
{svg}
<p class="p-open"><a href="progress_map.svg" target="_blank" rel="noopener">Open the map in its own tab</a></p>
</div>
<div class="p-map-list">
<h3>Updates that certified the regions</h3>
{map_legend_html(rows)}
</div>
</div>
<figcaption>{caption}</figcaption>
</figure>
{FOLD_BAR}
{updates}
{types}
{routes}
</div>"""


PROGRESS_CSS = """
.progress-section {
  --p-accent: #0369a1; --p-good: #15803d; --p-good-bg: rgba(21, 128, 61, 0.09);
  --p-soft: rgba(100, 116, 139, 0.08);
  display: grid; gap: 20px; max-width: 1640px; margin: 0 auto;
  grid-template-columns: minmax(0, 1fr);
  color: var(--text); font-size: 14px; line-height: 1.5;
}
:root[data-theme="dark"] .progress-section {
  --p-accent: #38bdf8; --p-good: #4ade80; --p-good-bg: rgba(74, 222, 128, 0.09);
  --p-soft: rgba(148, 163, 184, 0.08);
}
.progress-section code {
  font-family: "IBM Plex Mono", "SFMono-Regular", monospace; font-size: 12.5px;
}
.p-card, .stat {
  background: var(--panel); border: 1px solid var(--border);
  border-radius: 12px; padding: 18px 20px; margin: 0;
}
.p-card > h2 {
  margin: 0 0 14px; font-size: 12px; font-weight: 600;
  letter-spacing: 0.08em; text-transform: uppercase; color: var(--muted);
}
.p-card > h2 code { text-transform: none; letter-spacing: 0; }
.p-info { display: grid; gap: 14px; }
.p-info .callout { margin-top: 0; }
.stats { display: grid; gap: 14px; grid-template-columns: repeat(2, minmax(0, 1fr)); }
@media (max-width: 700px) { .stats { grid-template-columns: 1fr; } }
.stat.primary { grid-column: 1 / -1; border-color: var(--p-accent); }
@media (min-width: 1100px) {
  .stats { grid-template-columns: minmax(0, 2fr) repeat(4, minmax(0, 1fr)); }
  .stat.primary { grid-column: auto; }
}
.stat-label {
  font-size: 12px; font-weight: 600; letter-spacing: 0.06em;
  text-transform: uppercase; color: var(--muted);
}
.stat-value {
  font-size: 38px; font-weight: 700; line-height: 1.15; margin: 6px 0 2px;
  font-variant-numeric: tabular-nums;
}
.stat.primary .stat-value { font-size: 58px; color: var(--p-accent); }
.stat-sub { font-size: 13px; color: var(--muted); }
.callout {
  margin-top: 14px; padding: 14px 18px; background: var(--panel);
  border: 1px solid var(--border); border-left: 3px solid var(--p-accent);
  border-radius: 10px; color: var(--text);
}
.profile-grid { display: grid; gap: 10px; grid-template-columns: repeat(5, minmax(0, 1fr)); }
@media (max-width: 700px) { .profile-grid { grid-template-columns: repeat(2, minmax(0, 1fr)); } }
.profile-cell { padding: 8px 10px; border: 1px solid var(--border); border-radius: 10px; }
.profile-cell.total { border-color: var(--p-accent); }
.profile-cell .v { font-size: 22px; font-weight: 700; font-variant-numeric: tabular-nums; }
.profile-cell .k { font-size: 12px; color: var(--muted); letter-spacing: 0.04em; text-transform: uppercase; }
.chip {
  display: inline-block; padding: 1px 8px; border-radius: 999px;
  font-size: 11.5px; font-weight: 500; letter-spacing: 0; text-transform: none;
  border: 1px solid var(--border); color: var(--muted); white-space: nowrap;
}
.chip.down { color: var(--p-good); border-color: var(--p-good); }
.table-wrap { overflow-x: auto; }
.ctable { width: 100%; border-collapse: separate; border-spacing: 0; font-size: 13.5px; }
.ctable th {
  text-align: left; font-size: 12px; font-weight: 600; letter-spacing: 0.06em;
  text-transform: uppercase; color: var(--muted); padding: 8px 12px;
  border-bottom: 1px solid var(--border); white-space: nowrap;
}
.ctable td { padding: 10px 12px; vertical-align: top; border-bottom: 1px solid var(--border); }
.ctable th.c-area, .ctable td.c-area { text-align: right; }
.ctable td.c-no { white-space: nowrap; width: 64px; font-variant-numeric: tabular-nums; }
.ctable td.c-no b { font-weight: 600; }
.ctable td.c-date { color: var(--muted); white-space: nowrap; width: 96px; font-variant-numeric: tabular-nums; }
.ctable td.c-desc { min-width: 220px; }
.ctable td.c-area { white-space: nowrap; width: 150px; font-variant-numeric: tabular-nums; }
.ctable td.c-note { min-width: 260px; }
.ctable .sub { display: block; font-size: 12px; color: var(--muted); font-weight: 400; }
.ctable .chip { margin-top: 3px; }
.ctable tr.idle td { color: var(--muted); }
.ctable tr.idle td.c-area b { font-weight: 500; }
.ctable tr.drop td { background: var(--p-good-bg); }
.ctable tr.drop td:first-child { box-shadow: inset 3px 0 0 var(--p-good); }
.ctable tr.drop td.c-area b { color: var(--p-good); }
.ctable tr.baseline td { background: var(--p-soft); }
.swatch {
  display: inline-block; width: 11px; height: 11px; margin-right: 7px;
  border-radius: 3px; vertical-align: -1px;
}
.swatch.off { visibility: hidden; }
.swatch.outline { background: #07111f; box-shadow: inset 0 0 0 2px #f8fafc; }
math.tex {
  white-space: nowrap; text-transform: none; letter-spacing: normal;
  font-family: "STIX Two Math", "Latin Modern Math", "Cambria Math", "DejaVu Math TeX Gyre", math;
  font-size: 1.1em;
}
.p-map-body {
  display: grid; gap: 28px; align-items: start;
  grid-template-columns: minmax(0, 2fr) minmax(320px, 1fr);
}
@media (max-width: 1000px) { .p-map-body { grid-template-columns: 1fr; } }
.p-map svg { display: block; width: 100%; height: auto; border-radius: 8px; }
.p-map figcaption { margin-top: 14px; font-size: 12.5px; color: var(--muted); }
.p-open { margin: 8px 0 0; font-size: 12.5px; }
.p-open a { color: var(--p-accent); }
.p-map-list h3 {
  margin: 0 0 8px; font-size: 12px; font-weight: 600;
  letter-spacing: 0.08em; text-transform: uppercase; color: var(--muted);
}
.map-legend { list-style: none; margin: 0; padding: 0; font-size: 13px; }
.map-legend li { display: flex; align-items: baseline; gap: 6px; margin: 4px 0; }
.map-legend li span:last-child { color: var(--text); }
.map-legend .swatch { flex: none; }
.map-legend .no {
  flex: none; min-width: 1.6em; text-align: right; font-weight: 600;
  color: var(--muted); font-variant-numeric: tabular-nums;
}
.routes { display: grid; gap: 14px; grid-template-columns: repeat(auto-fit, minmax(260px, 1fr)); }
.route {
  border: 1px solid var(--border); border-top: 3px solid var(--route);
  border-radius: 10px; padding: 14px 16px; background: var(--p-soft);
}
.route-name { font-weight: 600; margin-bottom: 10px; }
.route-id {
  display: inline-block; min-width: 20px; margin-right: 8px; text-align: center;
  border-radius: 999px; background: var(--route); color: #07111f; font-size: 12px;
}
.route-facts { display: flex; gap: 22px; margin: 0 0 10px; }
.route-facts dt { font-size: 11.5px; color: var(--muted); }
.route-facts dd { margin: 0; font-size: 18px; font-weight: 600; font-variant-numeric: tabular-nums; }
.route-next { margin: 0; font-size: 13px; color: var(--muted); }
.route-next > span:first-child {
  display: block; font-size: 11.5px; letter-spacing: 0.06em;
  text-transform: uppercase; margin-bottom: 2px;
}
.p-foot { margin: 14px 0 0; font-size: 12.5px; color: var(--muted); }
.progress-section {
  --st-proved: #15803d; --st-reduced: #0e7490; --st-published: #64748b; --st-open: #d97706;
}
:root[data-theme="dark"] .progress-section {
  --st-proved: #4ade80; --st-reduced: #22d3ee; --st-published: #94a3b8; --st-open: #fbbf24;
}
.ty-lead { margin: 0 0 12px; }
.ty-overall { margin: 0 0 16px; }
.ty-overall .ty-legend { margin: 10px 0 0; }
.ty-bar.big { width: 100%; height: 24px; border-radius: 8px; }
.ty-bar.big .seg {
  display: flex; align-items: center; justify-content: center; min-width: 22px;
  font-size: 12px; font-weight: 600; color: #07111f;
}
.ty-bar.big .seg.open, .ty-bar.big .seg.reduced, .ty-bar.big .seg.published, .ty-bar.big .seg.proved { color: #07111f; }
.ty-legend { display: flex; flex-wrap: wrap; gap: 6px 18px; margin: 0 0 14px; font-size: 12.5px; color: var(--muted); }
.ty-legend .lg { display: inline-flex; align-items: center; gap: 6px; }
.ty-regimes { margin: 0 0 16px; padding-left: 18px; font-size: 12.5px; color: var(--muted); }
.lm {
  display: inline-block; min-width: 1.7em; padding: 0 6px; border-radius: 6px; text-align: center;
  font-family: "IBM Plex Mono", "SFMono-Regular", monospace; font-size: 11.5px; line-height: 1.7;
  border: 1px solid var(--st-open); color: var(--text); text-decoration: none;
}
a.lm:hover { filter: brightness(1.15); }
.lm.proved { border-color: var(--st-proved); background: var(--st-proved); color: #07111f; }
.lm.reduced { border-color: var(--st-reduced); background: rgba(14, 116, 144, 0.18); }
.lm.published { border-color: var(--st-published); background: rgba(100, 116, 139, 0.2); }
.lm.open { border-color: var(--st-open); border-style: dashed; background: transparent; }
.ty-tree { margin-top: 4px; }
.ty-ul { list-style: none; margin: 0; padding: 0 0 0 28px; }
.ty-tree > .ty-ul { padding-left: 0; }
.ty-ul .ty-ul { margin-top: 10px; }
.ty-li { position: relative; margin: 0 0 10px; }
.ty-ul .ty-ul > .ty-li::before {
  content: ""; position: absolute; left: -17px; top: 0; bottom: -10px;
  border-left: 1px solid var(--border);
}
.ty-ul .ty-ul > .ty-li:last-child::before { bottom: auto; height: 22px; }
.ty-ul .ty-ul > .ty-li::after {
  content: ""; position: absolute; left: -17px; top: 22px; width: 15px;
  border-top: 1px solid var(--border);
}
.ty-node {
  border: 1px solid var(--border); border-left: 4px solid var(--border); border-radius: 10px;
  padding: 7px 12px; background: var(--p-soft);
}
.ty-node.s-open { border-left-color: var(--st-open); }
.ty-node.s-reduced { border-left-color: var(--st-reduced); }
.ty-node.s-published { border-left-color: var(--st-published); }
.ty-node.s-proved { border-left-color: var(--st-proved); }
.ty-head { display: flex; flex-wrap: wrap; align-items: baseline; gap: 4px 10px; }
.ty-head a { color: var(--text); text-decoration: none; border-bottom: 1px dotted var(--muted); }
.ty-head a:hover { color: var(--p-accent); border-bottom-color: var(--p-accent); }
.ty-brief { margin-top: 2px; font-size: 13px; color: var(--muted); }
.ty-more { margin-top: 6px; }
.ty-more summary { cursor: pointer; font-size: 12px; color: var(--p-accent); }
.ty-text { margin: 6px 0 0; font-size: 13px; color: var(--muted); }
.ty-lean { margin: 6px 0 0; }
.ty-chain { display: flex; flex-wrap: wrap; align-items: center; gap: 8px 12px; margin-left: auto; }
.ty-bar {
  display: flex; width: 84px; height: 8px; overflow: hidden; border-radius: 4px;
  border: 1px solid var(--border); background: var(--p-soft);
}
.ty-bar .seg.proved { background: var(--st-proved); }
.ty-bar .seg.reduced { background: var(--st-reduced); }
.ty-bar .seg.published { background: var(--st-published); }
.ty-bar .seg.open { background: var(--st-open); }
.ty-chips { display: flex; flex-wrap: wrap; gap: 4px; }
.ty-meta { display: flex; flex-wrap: wrap; align-items: center; gap: 6px; margin-top: 6px; }
.ty-meta:empty { display: none; }
.ty-lean code { font-size: 11.5px; color: var(--muted); word-break: break-all; }
.chip.dim { color: var(--p-accent); border-color: var(--p-accent); }
.fr-chip { background: var(--p-soft); }
.ty-census { border-collapse: collapse; margin: 8px 0 0; font-size: 12px; font-variant-numeric: tabular-nums; }
.ty-census th, .ty-census td { padding: 2px 10px 2px 0; text-align: right; }
.ty-census th { color: var(--muted); font-weight: 500; }
.ty-census tbody th { text-align: left; padding-right: 16px; }
.fr-grid { display: grid; gap: 18px 16px; grid-template-columns: repeat(auto-fill, minmax(220px, 1fr)); }
.fr { margin: 0; display: grid; gap: 8px; align-content: start; }
.fr-img {
  position: relative; width: 100%; aspect-ratio: 1; overflow: hidden; border-radius: 10px;
  border: 1px solid var(--border); background: #0b1626;
}
.fr-img img { display: block; width: 100%; height: 100%; }
.fr-img .mk {
  position: absolute; left: 50%; top: 50%; width: 14px; height: 14px; margin: -7px 0 0 -7px;
  border: 2px solid #f8fafc; border-radius: 50%; box-shadow: 0 0 0 1px #07111f;
}
.fr figcaption { display: grid; gap: 4px; font-size: 13px; }
.fr figcaption .chip { justify-self: start; }
.fr small { display: block; color: var(--muted); font-size: 12px; }
.fr-type { font-size: 12px; color: var(--p-accent); }
.fr-chain { display: flex; flex-wrap: wrap; gap: 4px; }
.fr-note { color: var(--muted); font-size: 12.5px; }
.otable td.o-name { min-width: 260px; }
.otable td.o-size, .otable td.o-first {
  white-space: nowrap; color: var(--muted); font-variant-numeric: tabular-nums;
}
.otable th.o-cls { height: 170px; vertical-align: bottom; padding: 4px 2px; text-align: center; }
.otable th.o-cls span {
  display: inline-block; writing-mode: vertical-rl; transform: rotate(180deg);
  white-space: nowrap; font-size: 11.5px; letter-spacing: 0.02em; text-transform: none;
}
.otable td.o-cell { width: 28px; padding: 0; text-align: center; }
.otable td.o-cell.on::after {
  content: ""; display: inline-block; width: 9px; height: 9px; border-radius: 50%;
  background: var(--p-accent);
}
.otable td.o-all { text-align: center; color: var(--muted); font-size: 12px; }
.tl-wrap { overflow-x: auto; margin-top: 18px; }
.tl { display: block; width: 100%; min-width: 780px; height: auto; }
.tl-c { fill: var(--p-soft); stroke: var(--border); stroke-width: 0.6; }
.tl-c.on { fill: var(--p-accent); stroke: none; }
.tl-c.step { stroke: var(--text); stroke-width: 1; }
.tl text { fill: var(--muted); font-size: 10px; }
.ladder { display: grid; gap: 10px; border-left: 3px solid var(--p-accent); padding-left: 16px; }
.ladder-axis { font-size: 11.5px; letter-spacing: 0.08em; text-transform: uppercase; color: var(--muted); }
.rung {
  display: grid; grid-template-columns: 44px minmax(0, 1fr); gap: 14px; align-items: start;
  border: 1px solid var(--border); border-radius: 10px; padding: 10px 14px; background: var(--p-soft);
}
.rung-dim b { font-size: 26px; font-variant-numeric: tabular-nums; color: var(--p-accent); }
.rung-body { display: grid; gap: 4px; }
.rung small { display: block; color: var(--muted); font-size: 12px; }
.rung-other { font-size: 13px; color: var(--muted); }
.nk-wrap { margin: 14px 0 0; }
.nk-wrap .nk-fig { display: block; width: 100%; height: auto; border-radius: 10px; }
.nk-wrap:not(.nk-zoom) .nk-fig { max-width: 720px; margin: 0 auto; }
.nk-table td.nk-part { min-width: 220px; }
.nk-table td.nk-st { white-space: nowrap; }
.nk-setting { margin: 0 0 14px; padding: 10px 14px; border-left: 3px solid var(--p-accent); background: var(--p-soft); border-radius: 0 8px 8px 0; }
.nk-claims { list-style: none; margin: 0 0 6px; padding: 0; display: grid; gap: 12px; }
.nk-claim { border: 1px solid var(--border); border-radius: 10px; padding: 12px 14px; }
.nk-head { display: flex; flex-wrap: wrap; gap: 10px; align-items: baseline; justify-content: space-between; }
.nk-stmt { margin: 8px 0 6px; font-size: 14.5px; }
.nk-proof { margin: 0; font-size: 13px; color: var(--muted); }
.nk-pf { font-style: italic; color: var(--text); }
.nk-tag {
  display: inline-block; padding: 2px 8px; border-radius: 999px; font-size: 11.5px;
  border: 1px solid var(--border); background: var(--p-soft); color: var(--text);
}
.nk-tag.lean { border-color: var(--p-good); background: var(--p-good-bg); }
.nk-tag.mixed { border-color: var(--p-good); border-style: dashed; }
.nk-tag.literature { border-color: var(--p-accent); }
.nk-tag.derived { border-style: dashed; border-color: var(--p-accent); }
.nk-lean { margin-top: 6px; font-size: 12px; color: var(--muted); }
.nk-lean code { margin-right: 4px; }
.o-pic { display: inline-block; margin-top: 4px; font-size: 12px; color: var(--p-accent); }
.gal { display: grid; gap: 16px; grid-template-columns: repeat(auto-fill, minmax(min(100%, 600px), 1fr)); margin-top: 16px; }
.gal-card { margin: 0; padding: 10px; border: 1px solid var(--border); border-radius: 12px; display: grid; gap: 8px; align-content: start; scroll-margin-top: 12px; }
.gal-card:target { border-color: var(--p-accent); box-shadow: 0 0 0 2px var(--p-soft); }
.gal-fig .nk-fig { display: block; width: 100%; height: auto; border-radius: 8px; }
.gal-card figcaption { display: grid; gap: 4px; font-size: 13px; line-height: 1.45; }
.gal-head { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; }
.gal-ex { color: var(--p-accent); font-size: 12.5px; }
.gal-note { color: var(--muted); font-size: 12.5px; }
.gal-lean { font-size: 12px; color: var(--muted); }
.gal-lean code { margin-right: 4px; }
.gal-facts { font-size: 12px; color: var(--muted); }
.ss-tree { margin: 0 0 6px; padding: 10px 14px; border: 1px solid var(--border); border-radius: 10px; font-size: 13.5px; }
.ss-tree ul { list-style: none; margin: 4px 0 0; padding: 0 0 0 18px; border-left: 1px solid var(--border); }
.ss-tree > ul { padding-left: 0; border-left: 0; margin: 0; }
.ss-tree li { margin: 3px 0; }
.ss-tree a { color: var(--text); text-decoration: none; border-bottom: 1px dotted var(--muted); }
.ss-tree a:hover { color: var(--p-accent); border-color: var(--p-accent); }
.ss-grid { display: grid; gap: 16px; grid-template-columns: repeat(auto-fill, minmax(min(100%, 560px), 1fr)); }
.ss-card { margin: 0; padding: 10px; border: 1px solid var(--border); border-radius: 12px; display: grid; gap: 12px; align-items: start; grid-template-columns: 220px minmax(0, 1fr); scroll-margin-top: 12px; }
.ss-card:target { border-color: var(--p-accent); box-shadow: 0 0 0 2px var(--p-soft); }
@media (max-width: 560px) { .ss-card { grid-template-columns: 1fr; } }
.ss-card .gal-fig { display: grid; gap: 6px; }
.ss-card .gal-fig .nk-fig { display: block; width: 100%; height: auto; border-radius: 8px; }
.ss-card figcaption { display: grid; gap: 6px; font-size: 13px; line-height: 1.45; }
.ss-cap { font-size: 11.5px; color: var(--muted); }
.ss-in { font-size: 12px; }
.ss-st { white-space: nowrap; }
.ss-st.exact { border-color: var(--p-good); color: var(--p-good); }
.ss-st.family { border-style: dashed; }
.ss-st.dictionary { border-color: var(--p-accent); color: var(--p-accent); }
.ss-st.stage { border-style: dotted; }
""" + FOLD_CSS

STANDALONE_CSS = """
:root { --bg: #f5f7fb; --panel: #ffffff; --text: #0f172a; --muted: #475569;
  --border: #dbe2ea; }
:root[data-theme="dark"] { --bg: #0b1220; --panel: #101a2d; --text: #dbe7ff;
  --muted: #9db0cf; --border: #20304d; }
body { margin: 0; padding: 26px; background: var(--bg); color: var(--text);
  font-family: "IBM Plex Sans", "Segoe UI", sans-serif; }
"""


def standalone_html(fragment: str) -> str:
    return (
        '<!doctype html>\n<html lang="en"><head><meta charset="utf-8">'
        '<meta name="viewport" content="width=device-width,initial-scale=1">'
        '<link rel="icon" href="data:,">'
        "<title>MLC proof progress</title>"
        "<script>document.documentElement.dataset.theme = "
        "matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light';"
        "</script>"
        f"<style>{STANDALONE_CSS}{PROGRESS_CSS}</style></head>"
        f"<body>{fragment}<script>{FOLD_JS}"
        "mlcFolds.restore(document);"
        "(function(){var h=decodeURIComponent(location.hash.slice(1));"
        "var t=h&&document.getElementById(h);"
        "if(t){mlcFolds.openFor(t);t.scrollIntoView();}})();"
        "</script></body></html>\n"
    )


TEX_SPECIAL = {
    "\\": r"\textbackslash{}",
    "&": r"\&",
    "%": r"\%",
    "$": r"\$",
    "#": r"\#",
    "_": r"\_",
    "{": r"\{",
    "}": r"\}",
    "~": r"\textasciitilde{}",
    "^": r"\textasciicircum{}",
    "|": r"\textbar{}",
    "⊆": r"$\subseteq$",
    "π": r"$\pi$",
    "≤": r"$\leq$",
    "≥": r"$\geq$",
    "→": r"$\to$",
    "∈": r"$\in$",
    "∂": r"$\partial$",
    "μ": r"$\mu$",
    "×": r"$\times$",
    "−": r"$-$",
    "—": "---",
    "–": "--",
    "∅": r"$\emptyset$",
    "∞": r"$\infty$",
    "≈": r"$\approx$",
    "∖": r"$\setminus$",
}


def tex_escape(value: object) -> str:
    return "".join(TEX_SPECIAL.get(char, char) for char in str(value))


def tex_swatch(color: str | None) -> str:
    if not color:
        return ""
    return rf"\textcolor[HTML]{{{color.lstrip('#')}}}{{\rule{{1.1ex}}{{1.1ex}}}}\,"


def commits_tex(rows: list[dict[str, object]]) -> str:
    """The updates as records (``\\rec``, one line each): number and subject, then the date and the
    resolved share, then what the update resolved. The environment with the caption is in
    ``docs/report/progress.tex``."""
    lines = []
    for row in rows:
        headline, _ = share_label(row)
        delta = format_delta(row["delta"])
        share = "resolved share: " + tex_escape(headline)
        if row["baseline"]:
            share += " (Dudko 4.3, 4.4)"
        elif delta:
            share += " (" + tex_escape(delta) + ")"
        text = shown_note(row)
        note = "" if text is None else tex_rich(text)
        dot = tex_swatch(swatch_color(row))
        lines.append(
            r"\rec{" + dot + str(row["number"]) + r"\enspace " + tex_escape(row["subject"]) + "}{"
            + tex_escape(row["date"]) + ("" if headline == "—" else r"\recsep " + share) + "}{" + note + "}"
        )
    return "\n".join(lines) + "\n"


def routes_tex() -> str:
    lines = [
        r"\begin{tabularx}{\linewidth}"
        r"{@{}c>{\raggedright\arraybackslash}Xcc>{\raggedright\arraybackslash}X@{}}",
        r"\toprule",
        r"\# & Route & Planned residual reduction & Prior & Next theorem \\",
        r"\midrule",
    ]
    for route in PROGRESS_ROUTES:
        low, high = route["range"]
        lines.append(
            " & ".join(
                [
                    tex_swatch(str(route["color"])) + tex_escape(route["id"]),
                    tex_rich(route["name"]),
                    f"{low * 100:.0f}--{high * 100:.0f}" + r"\%",
                    f"{route['probability'] * 100:.0f}" + r"\%",
                    tex_rich(route["next"]),
                ]
            )
            + r" \\"
        )
    lines += [r"\bottomrule", r"\end{tabularx}"]
    return "\n".join(lines) + "\n"


def write_progress_assets(
    repo_root: Path, output_dir: Path, usage: dict[str, set[str]] | None = None
) -> None:
    from progress_ledger import check_problems, ledger_rows  # the ledger imports this module

    output_dir.mkdir(parents=True, exist_ok=True)
    rows = ledger_rows(repo_root)
    for problem in check_problems(repo_root):
        print(f"warning: {problem}", file=sys.stderr)
    svg = parameter_map_svg(repo_root, rows)
    fragment = progress_fragment_html(repo_root, rows, svg, usage)
    (output_dir / "progress_fragment.html").write_text(fragment, encoding="utf-8")
    (output_dir / "progress.html").write_text(
        standalone_html(fragment), encoding="utf-8"
    )
    (output_dir / "progress_map.svg").write_text(svg, encoding="utf-8")
    (output_dir / "progress_commits.tex").write_text(
        commits_tex(rows), encoding="utf-8"
    )
    (output_dir / "progress_routes.tex").write_text(routes_tex(), encoding="utf-8")
    from typology import types_table_tex

    (output_dir / "progress_types.tex").write_text(
        types_table_tex(lean_research_text(repo_root)), encoding="utf-8"
    )
    from necklace import write_necklace_assets
    from subsets import subsets_tex

    write_necklace_assets(output_dir)
    (output_dir / "progress_subsets.tex").write_text(subsets_tex(), encoding="utf-8")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    write_progress_assets(args.repo, args.output)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
