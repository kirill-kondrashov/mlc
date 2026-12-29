#!/usr/bin/env python3
"""The interactive graph of the necklace proof, one HTML file without external code.

The data are the elaborated Lean terms (`scripts/necklace_graph.lean`); nothing is drawn by hand. Two views, both laid out here:

* the main statements (`MAIN`): an arrow is a dependency in the proof terms that does not pass through another main statement, without the arrows that follow from others;
* all declarations of this repository that the proof uses, with the theorems of the external projects that they use directly.

  python3 scripts/necklace_graph.py                      # runs Lean, writes docs/necklace_graph.html; needs `lake build MlcUnconditional`
  python3 scripts/necklace_graph.py --data graph.json    # from saved data
"""

from __future__ import annotations

import argparse
import json
import subprocess
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
HERE = "https://github.com/kirill-kondrashov/mlc/blob/necklace_unification/"
KURIK = "https://github.com/KaarelKurik/mandelbrot-mlc/blob/1927e00ddc59c199d6968d699b3ab8f20c5e8296/lean/"

N = "MLC.Necklace."
Q = "MLC.Quadratic."
# Lean name -> the label of the main view. The existence of each name is checked.
MAIN = {
    N + "mandelbrot_locallyConnected": "M is locally connected (MLC)",
    N + "statement": "Necklace statement (NS)",
    N + "necklace_iff_locallyConnected": "NS ⇔ MLC",
    N + "locallyConnected_of_necklace": "NS ⇒ MLC",
    N + "necklace_of_locallyConnected": "MLC ⇒ NS",
    N + "dist_root_le": "distance to the root ≤ ω(2⁻ⁿ)",
    Q + "exists_landing_map": "rays land continuously if M is l.c.",
    "MLC.Dictionary.psiM_eq": "the two exterior maps agree",
    N + "locallyConnectedAt_or_infRen": "dichotomy at c",
    "MLC.Bridge.renorm_of_puzzlePeriod": "puzzle period = renormalization",
    Q + "nonempty_parameterRealization_of_puzzlePeriods_le": "Yoccoz's theorem by ray graphs",
    Q + "exists_pair_of_critical": "rays separate 0 from its orbit",
    Q + "exists_thickening_in": "thickening of critical pieces",
    "MLC.McL.almost": "McMullen, Theorem 7.3",
    N + "litRen": "renormalizations = copies at c",
    N + "fiber": "fiber criterion",
    N + "statement_of_fat_of_rigid": "fat levels + rigidity ⇒ NS",
    N + "tuning": "main components are discs",
    N + "fat_primitive": "primitive levels are fat",
    N + "fat_record": "satellite records are fat",
    "MLC.Bd.primitive_sizes₁": "Jaswal: size of primitive copies",
    "MLC.Wr.sizeW": "Jaswal: size of satellite copies",
    N + "rigidity_of_satellite": "rigidity, bounded satellite types",
    N + "shrinks_of_bounded_satellite": "bounded satellite nests shrink",
    N + "locallyConnectedAt_or_hard": "MLC outside the hard nests",
    N + "locallyConnected_of_divergentFat": "divergent constants ⇒ MLC",
    N + "DivergentFat": "OPEN: hard nests are fat, ∑κ = ∞",
    N + "shrinks_of_windows": "long bounded windows ⇒ shrinks",
    N + "exists_slow_growth": "slow growth ⇒ shrinks",
    N + "shrinks_of_fast": "fast satellite levels ⇒ shrinks",
    N + "diam_satellite_le": "satellite copy of period q: ≤ 9/q",
    N + "shrinks_of_den": "levels in limbs of large denominator ⇒ shrinks",
    N + "diam_le_den": "prime copy in a p/q-limb: ≤ 9/q",
    N + "accumulation_at": "large copies accumulate on a bad nest",
    N + "shrinks_of_tame": "fast levels of a tame family ⇒ shrinks",
    N + "shrinks_of_fast_levels": "fast levels of any type ⇒ shrinks",
    N + "shrinks_of_level_bound": "one bound for each level ⇒ shrinks",
    N + "statement_iff_finite": "NS ⇔ finitely many large copies of all levels",
    N + "exists_extremal": "not NS ⇒ an extremal nest",
    N + "satellite_iff_uniform": "satellite nests shrink ⇔ uniform estimate",
    N + "statement_iff_uniform": "NS ⇔ uniform estimate + bounded periods",
    N + "Uniform": "OPEN: small copies, uniformly in the word",
    N + "shrinks_of_charts": "univalent discs at infinitely many levels ⇒ shrinks",
    N + "shrinks_of_energy": "functions of bounded energy ⇒ shrinks",
    N + "statement_of_links": "two weak links ⇒ NS",
    N + "statement_of_coreLink": "ONE statement on the core ⇒ NS",
    N + "coreLink": "the one statement (by the estimates)",
    N + "statement_iff_core": "NS ⇔ NS for the core",
    "MLC.Quadratic.locallyConnectedSpace_of_rayNecklace": "NS by rays ⇒ MLC, without the external project",
    "MLC.Quadratic.rayNecklace_iff_locallyConnected": "NS by rays ⇔ MLC, without the external project",
    N + "small_of_gap": "large gap in the periods ⇒ small copy, without the external project",
    N + "locallyConnectedAt_of_fast": "fast levels ⇒ l.c., without the external project",
    N + "locallyConnectedSpace_iff_rayCoreLink": "what is left, by rays ⇔ MLC, without the external project",
    N + "locallyConnectedAt_of_lemniscates": "nested lemniscates of bounded degree ⇒ l.c.",
    "MLC.Records.eventually_le_of_records": "record argument of the a priori bounds",
    N + "locallyConnectedAt_of_rings": "rings of divergent moduli around copies by rays ⇒ l.c.",
    N + "locallyConnectedSpace_iff_links": "bounded types + the rest of the core ⇔ MLC, without the external project",
    N + "locallyConnectedAt_of_room": "room between copies by rays ⇒ l.c.",
    Q + "RayCopy.no_ray": "a copy does not cross rays of small period",
    "MLC.Covering.covering": "Covering Lemma, half plane",
    "MLC.Covering.quasi_additivity_width": "Quasi-Additivity Law, half plane",
    "MLC.Blaschke.Inner.exists_blaschke": "proper self-maps of the disc are Blaschke products",
    "MLC.Blaschke.exists_ratMap": "proper self-maps of the half plane",
    "MLC.Covering.covering_proper": "Covering Lemma, proper maps of discs",
    "MLC.Covering.quasi_additivity_domain": "Quasi-Additivity Law, any disc",
    "MLC.Waves.wave_lemma": "Wave Lemma, in a strip",
    "MLC.Waves.width_above_le_of_disc": "Wave Lemma for a disc, in round coordinates",
    "MLC.Waves.RingSystem.width_above_le_of_petals": "Wave Lemma for petals",
    "MLC.Qc.exists_hybrid": "straightening of quadratic-like maps",
    "MLC.Waves.width_through_cut_le": "arcs through a shortest cut",
    "MLC.Waves.exists_disjoint": "wide families have disjoint arcs",
    "MLC.Plane.Drawn.card_le": "at most 5n disjoint bridges",
    "MLC.Waves.MarkedCover.disjoint_image_region": "cores of different classes are disjoint",
    "MLC.Waves.MarkedCover.width_pairArcs_le_image": "width of a class in the cover and in the surface",
    "MLC.Waves.sameClass_of_component": "different classes enclose holes on both sides",
    "MLC.Waves.card_classes_le": "the number of classes between two holes is bounded",
    "MLC.Waves.exists_holeSystem": "a domain with holes and its marked covering",
    "MLC.Waves.HoleSystem.exists_finite_classes": "arcs between two holes: finitely many classes and a bounded rest",
    "MLC.Waves.exists_near_hole": "a hole is reached from outside without crossing the arcs",
    "MLC.Plane.ClassSystem.card_le": "the number of arcs of different classes is linear",
    "MLC.Waves.HoleSystem.exists_linear_classes": "arcs between holes: linearly many classes and a linear rest",
    "MLC.Waves.moves_of_region": "arcs with a simply connected region between them: one class",
    "MLC.Waves.HoleSystem.card_loops_le": "the number of classes of loops at the holes is linear",
    "MLC.Waves.exists_branch_below": "inverse branches as maps of the half plane",
    "MLC.Waves.IsChain.not_links": "lifts of an arc stay disjoint from an invariant system",
    "MLC.Waves.Deep.not_links_ortho": "deep ends are not linked with a perpendicular",
    "MLC.Waves.width_shallow_le": "arcs with shallow ends have bounded width",
    "MLC.Waves.width_le_div": "the series law for many pieces",
    "MLC.Waves.sum_sq_mul_width_le": "supply and demand of widths",
    "MLC.Waves.isSimplyConnected_part": "parts over a smaller domain are simply connected",
    "MLC.Waves.exists_sector": "a connected set near a hole is in one collar",
    "MLC.Waves.sameLifts_iff": "classes of arcs in a smaller domain and in a larger one",
    "MLC.Waves.pathWidth_le_of_cover": "classes of pieces and of their images",
    "MLC.Waves.HoleSystem.width_bridges_le": "narrow classes have linear width together",
    "MLC.Waves.HoledDomain.pathWidth_le": "the width of a class is carried by simple closed arcs",
    "MLC.Waves.HoledDomain.card_wide_le": "few classes are wide",
    "MLC.Waves.exists_stable_time": "a time at which the wide classes are stable",
    "MLC.Waves.exists_stable_system": "the stable system of wide classes",
    "MLC.Waves.exists_ringCov": "every full continuum has a ring around it",
    "MLC.Tiles.exists_islands": "the preimages of full continua",
    "MLC.Waves.exists_stable_system_green": "the stable system for a cycle of bushes",
    "MLC.Waves.width_bad_green": "few arcs are not good at a given time",
    "MLC.Waves.exists_outerSystem": "a covering with infinity over the outer boundary",
    "MLC.Waves.HoleSystem.sum_pathWidth_le": "the widths of different classes add up",
    "MLC.Waves.HoleSystem.sum_pathWidth_le_vertical": "the loss of width in a smaller domain",
    "MLC.Tiles.exists_essential": "arcs between bushes at one tile stay in it",
    "MLC.Waves.exists_trail_arc": "a piece can be replaced by the lift of a perpendicular",
    "MLC.Waves.exists_chain": "the essential pieces of a path form a finite chain",
    "MLC.Waves.Bridge.exists_chain": "the nontrivial pieces of a simple arc form a finite chain",
    "MLC.Tiles.preimage_outer": "the preimage of the outer component",
    "MLC.Waves.noTurn_of_pieces": "a path whose pieces do not turn does not turn",
    "MLC.Waves.reach_of_outer": "a hole in the outer component of the rest can be reached",
    "MLC.Waves.reach_step": "if the image of a bush can be reached, so can the bush",
    "MLC.Waves.reach_all": "at a primitive level every bush can be reached",
    "MLC.Waves.exists_wide_system": "disjoint perpendiculars of the wide classes",
    "MLC.Waves.exists_slide": "a ray in the corner between two arcs",
    "MLC.Waves.Nest.exists_stable_rays": "the stable system of a primitive level, with a ray at every small Julia set",
    "MLC.Waves.RayTo.lift": "the lift of a ray",
    "MLC.Waves.PrimCycle.island": "the bushes of a primitive level are islands of all times",
    "MLC.Waves.PrimCycle.exists_cut": "a cut of every order",
    "MLC.Waves.Level.same_side": "the islands of a piece are on one side of one cut",
    "MLC.Tiles.TwoSides.isWalk": "chains of islands are walks, with one cut",
    "MLC.Waves.Frame.lift_unique": "a lift is determined by the sides in its address",
    "MLC.Waves.Frame.width_fits_le": "the width of the pieces with given sides",
    "MLC.Waves.Frame.exists_walk": "the pieces of a good arc form a walk",
    "MLC.Waves.Frame.width_good_le": "good arcs between different flowers are narrow",
    "MLC.Waves.Nest.exists_frame": "the invariant system and the cuts of a primitive level",
    "MLC.Waves.same_of_reach": "one class of arcs for two holes that can be reached",
    "MLC.Waves.no_loop_of_reach": "no loops, if all holes can be reached",
    "MLC.Waves.IsWideSystem.unique": "one wide class for two bushes",
    "MLC.Waves.eq_id_of_gauges": "a self-map of the half plane with two gauges is the identity",
    "MLC.Waves.no_own_lift": "no class of arcs is its own lift",
    "MLC.Waves.Frame.width_own_le": "the arcs with a piece from one bush to the other are few",
    "MLC.Waves.Frame.width_two_le": "two pieces in one tile cost four times as much",
    "MLC.Waves.Frame.width_flower_le": "good arcs inside the flowers",
    "MLC.Waves.Frame.width_first_le": "the first pieces of the arcs at one bush",
    "MLC.Waves.PrimLevel.loss": "the loss of width in a smaller surface",
    "MLC.Waves.PrimLevel.outside_le": "the classes between different flowers",
    "MLC.Waves.PrimLevel.inside_le": "the classes inside the flowers",
    "MLC.Waves.Nest.horizontal_le": "horizontal widths are bounded by vertical ones at a primitive level",
    "MLC.Tiles.exists_large_loops": "a continuum whose loops around the others are not small",
    "MLC.Waves.subset_outer_of_pieces": "regions made of small pieces do not enclose holes",
    "MLC.Waves.exists_region": "the region of short curves around a continuum",
    "MLC.Waves.lintegral_curve_le": "the length of the image of a curve",
    "MLC.Waves.exists_shifted_curve": "a curve beside a given one",
    "MLC.Waves.area_avg_le": "the area of the averaged metric",
    "MLC.Waves.no_compact_component": "preimages of connected sets have no compact components",
    "MLC.Waves.exists_exterior": "the exterior of a continuum",
    "MLC.Waves.trivial_of_enclosing": "a path that encloses nothing is trivial",
    "MLC.Waves.trivial_of_small": "small paths at a bush are trivial",
    "MLC.Waves.ray_long": "half circles of the annular covering are long",
    "MLC.Waves.ray_inj": "the annular covering is injective on short arcs",
    "MLC.Waves.log_le_area": "width of the annular covering and area",
    "MLC.Waves.exists_generator": "the dilations of the annular covering are cyclic",
    "MLC.Waves.annular_width_le": "width of the annular covering of a bush",
    "MLC.Waves.exists_narrow": "a bush with a narrow annular covering",
    "MLC.Waves.PrimLevel.leaving_le": "width of the arcs that leave a bush",
    "MLC.Waves.gen_le": "comparison of annular coverings",
    "MLC.Waves.gen_all": "the annular widths of all bushes are comparable",
    "MLC.Waves.quad_meet": "half discs over different marks are disjoint",
    "MLC.Waves.isSimplyConnected_bushDisc": "the disc around a bush is simply connected",
    "MLC.Waves.cap_bushDisc_le": "capacity of a bush in its disc",
    "MLC.Waves.Nest.exists_discs": "discs around the bushes of a primitive level",
    "MLC.Waves.Nest.width_vertical_lift": "vertical arcs lift to vertical arcs",
    "MLC.Waves.width_vertical_le_cap": "the width of vertical arcs is at most the capacity",
    "MLC.Waves.Nest.capacity_growth": "the capacity of a primitive level",
    "MLC.Waves.arg_lt_of_lift": "the lift to the annular covering decreases the angle",
    "MLC.Waves.Return.closure_subset": "half collars are nested",
    "MLC.Waves.PrimCycle.exists_return": "the return map of a bush is quadratic-like",
    "MLC.Waves.escapes_disc": "points of a disc off a smaller one escape to the boundary",
    "MLC.Waves.holedDomain_disc": "a disc without full continua",
    "MLC.Waves.exists_outerSystem_disc": "the covering with infinity over the unit circle",
    "MLC.Waves.exists_islands_fold": "islands under a quadratic-like map",
    "MLC.Waves.touches_preimage_fold": "the outer component under a quadratic-like map",
    "MLC.Waves.RayTo.lift_fold": "rays to infinity lift under a quadratic-like map",
    "MLC.Waves.Nest.exists_level": "the levels of a quadratic-like map",
    "MLC.Covering.amplification_fold": "linear amplification for a quadratic-like map",
    "MLC.Waves.nest_green": "a primitive level of a polynomial",
    "MLC.Waves.exists_nest": "a primitive cycle of a quadratic-like map in round coordinates",
    "MLC.Waves.Nest.annular_le": "the annular widths of a primitive level and its capacity",
    "MLC.Waves.PrimCycle.width_inside": "a primitive level inside a bush",
    "MLC.Waves.PrimTower.bounded": "the widths of primitive levels of bounded type are bounded",
    "MLC.Waves.PrimTower.a_priori_bounds": "a priori bounds for primitive levels of bounded type",
    "MLC.Qc.qcConj_of_extensions": "conjugacy from uniform extensions",
    "MLC.Qc.exists_lift": "the lift of a quasiconformal map",
    "MLC.Qc.qcConj_of_lifts": "conjugacy by lifting",
    "MLC.Qc.eq_id_of_doubling": "rigidity of the doubling",
    "MLC.Qc.baExt_dilatation": "the extension of Beurling and Ahlfors",
    "MLC.Qc.tendsto_baExt": "its boundary values",
    "MLC.Qc.isQCAnalytic_glue": "gluing of quasiconformal maps",
    "MLC.Qc.isQCGeometric_glue": "gluing with one constant",
    "MLC.Qc.isQCAnalytic_of_off_lines": "quasiconformal maps that are smooth off lines",
    "MLC.Qc.exists_qc_extension": "the theorem of Beurling and Ahlfors",
    "MLC.Qc.flat_qc": "from the extension to horizontal lines",
    "MLC.Qc.exists_periodic_strip_map": "the lemma on the strip",
    "MLC.Qc.exists_quasiSym": "quasiconformal maps are quasisymmetric on the line",
    "MLC.Qc.isQCAnalytic_of_local": "quasiconformality is local",
    "MLC.Qc.exp_lift_qc": "lifts of quasiconformal maps under exp",
    "MLC.Qc.exp_lift_add": "the lift commutes with the period",
    "MLC.Qc.exists_exp_push": "from the cover down",
    "MLC.Qc.exists_symmetric_solution": "the solution with a symmetric coefficient keeps the axis",
    "MLC.Qc.exists_join_radius": "a uniform radius for normalized maps",
    "MLC.Qc.exists_join": "the joining on a ring",
    "MLC.Qc.exists_disc_solution": "the solution that keeps a disc",
    "MLC.Qc.exists_disc_extension": "embeddings of discs extend from smaller discs",
    "MLC.Qc.Htpy.lift": "homotopies of paths lift",
    "MLC.Qc.exists_lifts_of_paths": "many lifts by comparing paths",
    "MLC.Qc.exists_uniform_of_chain": "chains in a compact connected set",
    "MLC.Qc.bconj_near": "the conjugacy of the basins for near parameters",
    "MLC.Qc.exists_caps": "caps with one constant",
    "MLC.Qc.exists_join_lift": "the joining without full turns",
    "MLC.Qc.exists_push": "paths pushed out of discs",
    "MLC.Qc.Inv.comp": "the composition of invariant markings",
    "MLC.Qc.Inv.inverse": "the inverse of an invariant marking",
    "MLC.Qc.Subst.inv_new": "substitution in the discs of a level",
    "MLC.Qc.ringMap_htpy": "homotopies in the logarithmic coordinate",
    "MLC.Qc.Tube.subst": "substitution in the straightened coordinate",
    "MLC.Qc.Tube.ring_mark": "changes of a marking in the rings",
    "MLC.Qc.Mark.exists_lifts": "a marking with caps has many lifts",
    "MLC.Qc.Mark.next": "from one level to the next",
    "MLC.Qc.geometric_of_qcAt": "quasiconformality near every point",
    "MLC.Qc.exists_conj_extension": "the extension of a conjugacy by the identity",
    "MLC.Qc.exists_transition": "the transition between two straightenings",
    "MLC.Qc.exists_join_maps": "maps between straightenings for all sizes",
    "MLC.Qc.exists_recoord": "the change of the straightening for a marking",
    "MLC.Qc.exists_level_step": "the induction step over the levels",
    "MLC.Qc.qcConj_of_levels": "levels with one constant give a conjugacy",
    "MLC.Qc.qcConj_of_tower": "a tower with uniform data gives a conjugacy",
    "MLC.Qc.exists_near_frames": "frames for near parameters",
    "MLC.Qc.exists_near_base": "the map near the identity for a near parameter",
    "MLC.Qc.exists_scale_cover": "a conjugacy on a ring extends by scaling",
    "MLC.Qc.exists_near_cover": "the conjugacy for a near parameter",
    "MLC.Qc.NearDisc.near_mark": "the marking for a near parameter",
    "MLC.Qc.exists_near_margins": "uniform margins for the marking",
    "MLC.Qc.NearDisc.marking_qc": "uniform dilatation of the marking off the small Julia sets",
    "MLC.Waves.FoldTower.isSimplyConnected": "the discs of a quadratic-like map are simply connected",
    "MLC.Covering.area_step": "areas of disjoint sets under one map",
    "MLC.Covering.exists_tests_domains": "covering and quasi-additivity in one step",
    "MLC.Covering.sum_cap_le": "the same for capacities",
    "MLC.Qc.exists_family": "the family of an invariant coefficient",
    "MLC.Qc.locallyConnectedAt_of_qcConj": "conjugate parameters in all copies: local connectivity",
    "MLC.Covering.amplification_fc": "the vertical part of linear amplification",
    "MLC.Waves.MarkedCover.sum_classArcs_le": "the widths of different classes add",
    "MLC.Tiles.visits_growth": "many bushes separate two that are not in one flower",
    "MLC.Tiles.visits_congr": "steady sides within the cosets are enough",
    "MLC.Tiles.settled_family": "after p lifts the arcs start at one corner",
    "MLC.Tiles.exists_not_separating": "some bush does not separate the others",
    "MLC.Tiles.width_le_visits": "arcs that visit many islands are narrow",
    "MLC.Tiles.exists_halves": "the two sides of the preimage of a bush",
    "MLC.Tiles.Sides.isWalk": "chains of arcs between islands are walks",
    "MLC.Tiles.Sides.width_le": "arcs between different flowers are narrow",
    "MLC.Tiles.side_iff_of_link": "a common link gives the same sides",
    "MLC.Tiles.side_iff_of_homotopy": "homotopic arcs give the same sides",
    "MLC.Tiles.eventually_disjoint": "a homotopy of arcs moves the set continuously",
    "MLC.Tiles.root_sign": "two square roots near a bush differ by one sign",
    "MLC.Tiles.side_iff_of_trails": "one bush gives the same sides for all vertical arcs",
    "MLC.Waves.charts_eq": "no hole between them: one class",
    "MLC.Waves.orthoArcs_of_disjoint": "disjoint paths, disjoint perpendiculars",
    "MLC.Plane.not_linked": "arcs with linked ends meet",
    "MLC.Waves.exists_finite_classes": "finitely many classes carry the width",
    "MLC.Waves.mem_classArcs_of_path": "simple paths between holes belong to classes",
    "MLC.Waves.MarkedCover.width_classArcs": "width of a class, two-sided",
    "MLC.Waves.exists_markedCover": "intervals over the holes of a domain",
    "MLC.Waves.exists_ringEnd_of_ring": "a ring around a hole gives its interval",
    "MLC.Waves.exists_halfPlane_cover": "cover by the half plane, real Möbius maps",
    "MLC.Waves.MarkedCover.le_width": "width of a class from below",
    "MLC.Plane.card_loops_le": "at most 2n disjoint loops",
    "MLC.Waves.exists_wide_class": "thin-thick decomposition with loops",
    "MLC.Waves.exists_wide_pair": "thin-thick decomposition for n holes",
    "MLC.Plane.CutTree.full": "the cut domain is simply connected",
    "MLC.Waves.width_le_card": "width by discs at balanced points",
    "MLC.Waves.le_width_of_circles": "width from below by circle arcs",
    "MLC.Plane.not_three_tripods": "no three tripods to three holes",
    "MLC.Plane.card_tripods_le": "at most 2n^3 disjoint tripods",
    "MLC.Qc.exists_level_covers": "annular covers of the levels",
    "MLC.Waves.thin_thick": "thin-thick decomposition for a marked line",
    "MLC.Qc.Thick.exists_ring_width": "a ring around a small Julia set",
    "MLC.Qc.exists_separated_rings": "separated rings of all levels",
    "MLC.Qc.exists_growth_of_tame": "growth at the tame parameters",
    "MLC.Waves.inv_height_le_energy": "the width of a ring is at most the energy",
    "MLC.Necklace.locallyConnectedSpace_iff_tame_wild": "what is left, divided by tameness",
    "MLC.Qc.exists_growth_of_chains": "growth for the bounded types, from uniform first levels",
    "MLC.Qc.exists_growth": "exponential growth of the energies",
    "MLC.Qc.CapLt.pull": "cut-off functions under quasiconformal maps",
    "MLC.Qc.exists_straightening": "the straightening theorem",
    "MLC.Waves.RingSystem.width_above_le": "Wave Lemma for a covering of rings",
    "MLC.Waves.exists_ringSystem": "an iterate gives a system of rings",
    "MLC.Waves.exists_annular_cover": "annular covers of bounded domains",
    "MLC.Waves.exists_strip": "the universal cover of a ring is a strip",
    "MLC.Waves.width_above_le_of_plane": "sides of a tree in the plane have a definite size",
    "MLC.Quadratic.RayCopy.exists_two_centers": "the angles of a copy are near two angles",
    N + "diam_sq_le_of_room": "uniform room ⇒ geometric decay",
    "MLC.Neutral.sum_ne_zero": "the multiplier of a neutral cycle moves",
    "MLC.Detached.locallyConnectedSpace_iff_detachedLink": "one statement without the external project ⇔ MLC",
    N + "primitiveLink_of_amplification": "linear amplification ⇒ link 1",
    N + "primitiveLink": "link 1: primitive levels",
    N + "satelliteLink": "link 2: satellite nests",
    N + "satellite_shrinks_of_link": "link 2 ⇒ satellite nests shrink",
    N + "exists_core": "outside the core all nests shrink",
    Q + "strip_inequality": "inequality of an invariant strip",
    Q + "one_sided_inequality": "one-sided inequality (Levin)",
    N + "finite_large": "finitely many prime copies are large",
    N + "SeparatedAt.not_accumulate": "separated copies are not large",
    N + "Frame.separatedAt_primitive": "separating functions of bounded energy",
    N + "Frame.exists_time": "a time away from the graph, few returns",
    N + "exists_frame": "two graphs of rays where M is not l.c.",
    Q + "landing_eq_of_corners": "rays with the same corners land together",
    N + "log_le_energy": "energy ≥ log(b/a)/2π",
    N + "ParaFamily.exists_separator": "one energy bound for many domains",
    N + "paraFamily_of_pieces": "parameter pieces of many centres",
    Q + "critCount_le_of_subset": "critical returns are bounded",
    N + "root_mem_of_meets": "a root separates two copies",
    N + "sierpinski": "theorem of Sierpiński on continua",
    N + "finite_large_of_statement": "NS ⇒ finitely many large copies",
    N + "cardioidMap_eq": "the retraction is constant on a copy",
    Q + "continuous_cardioidMap": "retraction of M onto the cardioid",
    Q + "rayTurn_spec": "inequality of Yoccoz",
    N + "shrinks_of_rings": "rings of divergent height ⇒ shrinks",
    N + "divergentRings_iff": "divergent rings ⇔ NS",
    N + "DivergentRings": "OPEN: rings around hard nests",
    "MLC.Research.ConnectedNest.DivergentModuli.shrinking": "∑ moduli = ∞ ⇒ shrinks (Grötzsch)",
    "MLC.Problems.nonempty_rootInput": "Problems 4.3, 4.4: operational forms",
}
# Statements in our files whose proof is that of Kurik's project: put together from its theorems, or rebuilt without the package of the size estimates.
KURIK_MODULES = {"MlcUnconditional.Copies", "MlcUnconditional.Rigidity"}
KURIK_NAMES = {N + "rigidity_of_satellite"}
OPEN = {N + "Uniform", N + "DivergentFat", N + "DivergentRings"}


def load(path: str | None) -> dict:
    if path:
        return json.loads(Path(path).read_text())
    run = subprocess.run(["lake", "env", "lean", "--run", "scripts/necklace_graph.lean"], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
    return json.loads(run.stdout)


def heights(deps: dict[str, list[str]]) -> dict[str, int]:
    """The longest path to a leaf. Raises if there is a cycle."""
    users, left, h = defaultdict(list), {}, {}
    for n, ds in deps.items():
        left[n] = len(ds)
        for d in ds:
            users[d].append(n)
    todo = [n for n in deps if not left[n]]
    for n in todo:
        h[n] = 1 + max((h[d] for d in deps[n]), default=-1)
        for u in users[n]:
            left[u] -= 1
            if not left[u]:
                todo.append(u)
    if len(h) != len(deps):
        raise SystemExit("the dependency graph has a cycle")
    return h


def main_edges(deps: dict[str, list[str]], names: list[str]) -> dict[str, list[str]]:
    """Dependencies between the main statements, reduced transitively."""
    main, out = set(names), {}
    for n in names:
        seen, stack, found = set(), list(deps[n]), set()
        while stack:
            m = stack.pop()
            if m in seen:
                continue
            seen.add(m)
            if m in main:
                found.add(m)
            else:
                stack += deps[m]
        out[n] = found - {n}
    reach: dict[str, set[str]] = {}

    def below(n: str) -> set[str]:
        if n not in reach:
            reach[n] = set(out[n]).union(*(below(m) for m in out[n])) if out[n] else set()
        return reach[n]

    return {n: sorted(m for m in out[n] if not any(m in below(k) for k in out[n] if k != m)) for n in names}


def layout(deps: dict[str, list[str]], level: dict[str, int], dx: float, dy: float, wrap: int, inner: float) -> dict[str, tuple[float, float]]:
    """Layers by `level`, the order in a layer by the mean place of the neighbours; a long layer takes several rows."""
    nb = defaultdict(list)
    for n, ds in deps.items():
        for d in ds:
            nb[n].append(d)
            nb[d].append(n)
    rows = defaultdict(list)
    for n in sorted(deps):
        rows[level[n]].append(n)
    x = {n: i - len(r) / 2 for r in rows.values() for i, n in enumerate(r)}
    order = sorted(rows)
    for sweep in range(30):
        for k in order if sweep % 2 else reversed(order):
            r = rows[k]
            want = {n: sum(x[m] for m in nb[n]) / len(nb[n]) if nb[n] else x[n] for n in r}
            r.sort(key=lambda n: (want[n], n))
            for i, n in enumerate(r):
                x[n] = i - (len(r) - 1) / 2
    pos, y = {}, 0.0
    for k in reversed(order):
        r = rows[k]
        lines = -(-len(r) // wrap)
        for j in range(lines):
            part = r[j::lines]
            for i, n in enumerate(part):
                pos[n] = (round((i - (len(part) - 1) / 2) * dx, 1), round(y, 1))
            y += dy if j == lines - 1 else inner
    return pos


def level_up(deps: dict[str, list[str]], h: dict[str, int]) -> dict[str, int]:
    """Move a leaf up to just below its lowest user, so that its arrows are short."""
    users = defaultdict(list)
    for n, ds in deps.items():
        for d in ds:
            users[d].append(n)
    lv = dict(h)
    for n in sorted(deps, key=lambda n: -h[n]):
        if users[n]:
            lv[n] = min(lv[u] for u in users[n]) - 1
    return lv


def kind(n: dict) -> int:
    """0 proved here, 1 uses the size estimates, 2 the proof is external, 3 open."""
    if n["name"] in OPEN:
        return 3
    if n["size"]:
        return 1
    kurik = n["module"] in KURIK_MODULES or n["name"] in KURIK_NAMES
    return 2 if kurik or n["lib"] != "here" else 0


def source(n: dict) -> str:
    path = n["module"].replace(".", "/") + ".lean"
    base = {"here": HERE, "kurik": KURIK}.get(n["lib"])
    return f"{base}{path}#L{n['line']}" if base else ""


def build(data: dict) -> dict:
    nodes = {n["name"]: n for n in data["nodes"]}
    names = sorted(nodes)
    for n in nodes.values():
        n["deps"] = sorted(d for d in n["deps"] if d in nodes and d != n["name"])
    deps = {k: nodes[k]["deps"] for k in names}
    missing = [m for m in MAIN if m not in nodes]
    if missing:
        raise SystemExit("not in the graph: " + ", ".join(missing))
    full = layout(deps, level_up(deps, heights(deps)), 26, 60, 90, 27)
    md = main_edges(deps, list(MAIN))
    small = layout(md, level_up(md, heights(md)), 250, 130, 6, 78)
    index = {n: i for i, n in enumerate(names)}
    return {
        "nodes": [
            [k, kind(nodes[k]), nodes[k]["kind"], nodes[k]["doc"][:1500], nodes[k]["type"][:1500], source(nodes[k]), nodes[k]["module"], [index[d] for d in deps[k]], *full[k]]
            for k in names
        ],
        "main": [[index[k], MAIN[k], *small[k], [index[d] for d in md[k]]] for k in MAIN],
        "roots": [index[r] for r in data["roots"]],
    }


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--data", help="saved output of scripts/necklace_graph.lean")
    ap.add_argument("--output", default=str(ROOT / "docs" / "necklace_graph.html"))
    a = ap.parse_args()
    model = build(load(a.data))
    page = (Path(__file__).with_name("necklace_graph_page.html")).read_text()
    text = json.dumps(model, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
    Path(a.output).write_text(page.replace("/*DATA*/null", text))
    edges = sum(len(n[7]) for n in model["nodes"])
    print(f"{a.output}: {len(model['nodes'])} declarations, {edges} arrows, {len(model['main'])} main statements")


if __name__ == "__main__":
    main()
