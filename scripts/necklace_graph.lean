import Lean

/-! Extract the graph of the independent necklace programme from elaborated proof terms. -/

open Lean

def roots : List Name := [
  `MLC.boundedOrbitMLC_iff_links,
  `MLC.Detached.locallyConnectedSpace_iff_detachedLink,
  `MLC.Quadratic.locallyConnectedSpace_of_rayNecklace,
  `MLC.Quadratic.rayNecklace_iff_locallyConnected,
  `MLC.Covering.covering,
  `MLC.Covering.quasi_additivity_width,
  `MLC.Blaschke.Inner.exists_blaschke,
  `MLC.Blaschke.exists_ratMap,
  `MLC.Covering.covering_proper,
  `MLC.Covering.quasi_additivity_domain,
  `MLC.Waves.wave_lemma,
  `MLC.Waves.width_above_le_of_plane,
  `MLC.Waves.width_above_le_of_disc,
  `MLC.Waves.exists_strip,
  `MLC.Waves.exists_annular_cover,
  `MLC.Waves.exists_ringSystem,
  `MLC.Waves.RingSystem.width_above_le,
  `MLC.Waves.RingSystem.width_above_le_of_petals,
  `MLC.Qc.exists_straightening,
  `MLC.Qc.exists_hybrid,
  `MLC.Qc.CapLt.pull,
  `MLC.Qc.exists_growth,
  `MLC.Qc.exists_growth_of_chains,
  `MLC.Qc.exists_growth_of_tame,
  `MLC.Qc.Thick.exists_ring_width,
  `MLC.Waves.thin_thick,
  `MLC.Qc.exists_level_covers,
  `MLC.Waves.exists_wide_pair,
  `MLC.Waves.exists_wide_class,
  `MLC.Waves.MarkedCover.disjoint_image_region,
  `MLC.Waves.MarkedCover.le_width,
  `MLC.Waves.MarkedCover.width_pairArcs_le_image,
  `MLC.Waves.exists_halfPlane_cover,
  `MLC.Waves.exists_markedCover,
  `MLC.Waves.MarkedCover.width_classArcs,
  `MLC.Waves.mem_classArcs_of_path,
  `MLC.Waves.exists_finite_classes,
  `MLC.Waves.orthoArcs_of_disjoint,
  `MLC.Waves.injOn_orthoArc_of_simple,
  `MLC.Waves.charts_eq,
  `MLC.Waves.sameClass_of_component,
  `MLC.Waves.card_classes_le,
  `MLC.Waves.exists_holeSystem,
  `MLC.Waves.HoleSystem.exists_finite_classes,
  `MLC.Waves.exists_near_hole,
  `MLC.Plane.ClassSystem.card_le,
  `MLC.Waves.HoleSystem.exists_linear_classes,
  `MLC.Waves.moves_of_region,
  `MLC.Waves.HoleSystem.card_loops_le,
  `MLC.Waves.exists_branch_below,
  `MLC.Waves.IsChain.not_links,
  `MLC.Waves.Deep.not_links_ortho,
  `MLC.Waves.width_shallow_le,
  `MLC.Waves.width_le_div,
  `MLC.Waves.sum_sq_mul_width_le,
  `MLC.Waves.isSimplyConnected_part,
  `MLC.Waves.exists_sector,
  `MLC.Waves.sameLifts_iff,
  `MLC.Waves.pathWidth_le_of_cover,
  `MLC.Waves.HoleSystem.width_bridges_le,
  `MLC.Waves.HoledDomain.pathWidth_le,
  `MLC.Waves.HoledDomain.card_wide_le,
  `MLC.Waves.exists_stable_time,
  `MLC.Waves.exists_stable_system,
  `MLC.Waves.exists_ringCov,
  `MLC.Tiles.exists_islands,
  `MLC.Waves.exists_stable_system_green,
  `MLC.Waves.width_bad_green,
  `MLC.Waves.exists_outerSystem,
  `MLC.Waves.HoleSystem.sum_pathWidth_le,
  `MLC.Waves.HoleSystem.sum_pathWidth_le_vertical,
  `MLC.Tiles.exists_essential,
  `MLC.Waves.exists_trail_arc,
  `MLC.Waves.exists_chain,
  `MLC.Waves.Bridge.exists_chain,
  `MLC.Tiles.preimage_outer,
  `MLC.Waves.noTurn_of_pieces,
  `MLC.Waves.reach_of_outer,
  `MLC.Waves.reach_step,
  `MLC.Waves.reach_all,
  `MLC.Waves.exists_wide_system,
  `MLC.Waves.exists_slide,
  `MLC.Waves.Nest.exists_stable_rays,
  `MLC.Waves.RayTo.lift,
  `MLC.Waves.PrimCycle.island,
  `MLC.Waves.PrimCycle.exists_cut,
  `MLC.Waves.Level.same_side,
  `MLC.Tiles.TwoSides.isWalk,
  `MLC.Waves.Frame.lift_unique,
  `MLC.Waves.Frame.width_fits_le,
  `MLC.Waves.Frame.exists_walk,
  `MLC.Waves.Frame.width_good_le,
  `MLC.Waves.Nest.exists_frame,
  `MLC.Waves.same_of_reach,
  `MLC.Waves.no_loop_of_reach,
  `MLC.Waves.IsWideSystem.unique,
  `MLC.Waves.eq_id_of_gauges,
  `MLC.Waves.no_own_lift,
  `MLC.Waves.Frame.width_own_le,
  `MLC.Waves.Frame.width_two_le,
  `MLC.Waves.Frame.width_flower_le,
  `MLC.Waves.Frame.width_first_le,
  `MLC.Waves.PrimLevel.loss,
  `MLC.Waves.PrimLevel.outside_le,
  `MLC.Waves.PrimLevel.inside_le,
  `MLC.Waves.Nest.horizontal_le,
  `MLC.Tiles.exists_large_loops,
  `MLC.Waves.subset_outer_of_pieces,
  `MLC.Waves.exists_region,
  `MLC.Waves.lintegral_curve_le,
  `MLC.Waves.exists_shifted_curve,
  `MLC.Waves.area_avg_le,
  `MLC.Waves.no_compact_component,
  `MLC.Waves.exists_exterior,
  `MLC.Waves.trivial_of_enclosing,
  `MLC.Waves.trivial_of_small,
  `MLC.Waves.ray_long,
  `MLC.Waves.ray_inj,
  `MLC.Waves.log_le_area,
  `MLC.Waves.exists_generator,
  `MLC.Waves.annular_width_le,
  `MLC.Waves.exists_narrow,
  `MLC.Waves.PrimLevel.leaving_le,
  `MLC.Waves.gen_le,
  `MLC.Waves.gen_all,
  `MLC.Waves.quad_meet,
  `MLC.Waves.isSimplyConnected_bushDisc,
  `MLC.Waves.cap_bushDisc_le,
  `MLC.Waves.Nest.exists_discs,
  `MLC.Waves.Nest.width_vertical_lift,
  `MLC.Waves.width_vertical_le_cap,
  `MLC.Waves.Nest.capacity_growth,
  `MLC.Waves.arg_lt_of_lift,
  `MLC.Waves.Return.closure_subset,
  `MLC.Waves.PrimCycle.exists_return,
  `MLC.Waves.escapes_disc,
  `MLC.Waves.holedDomain_disc,
  `MLC.Waves.exists_outerSystem_disc,
  `MLC.Waves.exists_islands_fold,
  `MLC.Waves.touches_preimage_fold,
  `MLC.Waves.RayTo.lift_fold,
  `MLC.Waves.Nest.exists_level,
  `MLC.Covering.amplification_fold,
  `MLC.Waves.nest_green,
  `MLC.Waves.exists_nest,
  `MLC.Waves.Nest.annular_le,
  `MLC.Waves.PrimCycle.width_inside,
  `MLC.Waves.PrimTower.bounded,
  `MLC.Waves.PrimTower.a_priori_bounds,
  `MLC.Qc.qcConj_of_extensions,
  `MLC.Qc.exists_lift,
  `MLC.Qc.qcConj_of_lifts,
  `MLC.Qc.eq_id_of_doubling,
  `MLC.Qc.baExt_dilatation,
  `MLC.Qc.tendsto_baExt,
  `MLC.Qc.isQCAnalytic_glue,
  `MLC.Qc.isQCGeometric_glue,
  `MLC.Qc.isQCAnalytic_of_off_lines,
  `MLC.Qc.exists_qc_extension,
  `MLC.Qc.flat_qc,
  `MLC.Qc.exists_periodic_strip_map,
  `MLC.Qc.exists_quasiSym,
  `MLC.Qc.isQCAnalytic_of_local,
  `MLC.Qc.exp_lift_qc,
  `MLC.Qc.exp_lift_add,
  `MLC.Qc.exists_exp_push,
  `MLC.Qc.exists_symmetric_solution,
  `MLC.Qc.exists_join_radius,
  `MLC.Qc.exists_join,
  `MLC.Qc.exists_disc_solution,
  `MLC.Qc.exists_disc_extension,
  `MLC.Qc.Htpy.lift,
  `MLC.Qc.exists_lifts_of_paths,
  `MLC.Qc.exists_uniform_of_chain,
  `MLC.Qc.bconj_near,
  `MLC.Qc.exists_caps,
  `MLC.Qc.exists_join_lift,
  `MLC.Qc.exists_push,
  `MLC.Qc.Inv.comp,
  `MLC.Qc.Inv.inverse,
  `MLC.Qc.Subst.inv_new,
  `MLC.Qc.ringMap_htpy,
  `MLC.Qc.Tube.subst,
  `MLC.Qc.Tube.ring_mark,
  `MLC.Qc.Mark.exists_lifts,
  `MLC.Qc.Mark.next,
  `MLC.Qc.geometric_of_qcAt,
  `MLC.Qc.exists_conj_extension,
  `MLC.Qc.exists_transition,
  `MLC.Qc.exists_join_maps,
  `MLC.Qc.exists_recoord,
  `MLC.Qc.exists_level_step,
  `MLC.Qc.qcConj_of_levels,
  `MLC.Qc.qcConj_of_tower,
  `MLC.Qc.exists_near_frames,
  `MLC.Qc.exists_near_base,
  `MLC.Qc.exists_scale_cover,
  `MLC.Qc.exists_near_cover,
  `MLC.Qc.NearDisc.near_mark,
  `MLC.Qc.exists_near_margins,
  `MLC.Qc.NearDisc.marking_qc,
  `MLC.Qc.exists_near_sizes,
  `MLC.Qc.exists_uniform_near_mark,
  `MLC.Qc.exists_strip_height,
  `MLC.Waves.FoldTower.isSimplyConnected,
  `MLC.Covering.area_step,
  `MLC.Covering.exists_tests_domains,
  `MLC.Covering.sum_cap_le,
  `MLC.Qc.exists_family,
  `MLC.Qc.locallyConnectedAt_of_qcConj,
  `MLC.Qc.locallyConnectedAt_of_qcConj_on_pieces,
  `MLC.Qc.boundary_packing_of_not_locallyConnectedAt,
  `MLC.Qc.locallyConnectedAt_of_finite_classes,
  `MLC.Covering.amplification_fc,
  `MLC.Waves.MarkedCover.sum_classArcs_le,
  `MLC.Tiles.visits_growth,
  `MLC.Tiles.visits_congr,
  `MLC.Tiles.settled_family,
  `MLC.Tiles.exists_not_separating,
  `MLC.Tiles.width_le_visits,
  `MLC.Tiles.exists_halves,
  `MLC.Tiles.Sides.isWalk,
  `MLC.Tiles.Sides.width_le,
  `MLC.Tiles.side_iff_of_link,
  `MLC.Tiles.side_iff_of_homotopy,
  `MLC.Tiles.eventually_disjoint,
  `MLC.Tiles.root_sign,
  `MLC.Tiles.side_iff_of_trails,
  `MLC.Waves.exists_ringEnd_of_ring,
  `MLC.Waves.width_le_card,
  `MLC.Waves.width_through_cut_le,
  `MLC.Plane.CutTree.full,
  `MLC.Waves.le_width_of_circles,
  `MLC.Plane.not_three_tripods,
  `MLC.Plane.card_tripods_le,
  `MLC.Qc.exists_separated_rings,
  `MLC.Waves.inv_height_le_energy,
  `MLC.Necklace.locallyConnectedSpace_iff_tame_wild,
  `MLC.Necklace.small_of_gap,
  `MLC.Necklace.locallyConnectedAt_of_fast,
  `MLC.Necklace.locallyConnectedSpace_iff_rayCoreLink,
  `MLC.Necklace.locallyConnectedAt_of_room,
  `MLC.Necklace.summable_crossing_reciprocals,
  `MLC.Necklace.common_crossing,
  `MLC.Necklace.disjoint_blocks,
  `MLC.Necklace.half_diam_le_escapeSup,
  `MLC.Necklace.sepThree_sq_le,
  `MLC.Necklace.diam_extZ_band,
  `MLC.Necklace.side_tail_comparison,
  `MLC.Necklace.diam_sq_mul_areaProduct_le,
  `MLC.Necklace.locallyConnectedAt_of_areaProduct,
  `MLC.boundedOrbitMLC_iff_summableCopies,
  `MLC.Necklace.locallyConnectedSpace_iff_links,
  `MLC.Necklace.locallyConnectedAt_of_lemniscates,
  `MLC.Records.eventually_le_of_records,
  `MLC.Neutral.sum_ne_zero,
  `MLC.Quadratic.one_sided_inequality,
  `MLC.Necklace.paraFamily_of_pieces,
  `MLC.Quadratic.critCount_le_of_subset,
  `MLC.Quadratic.exists_landing_map,
  `MLC.Quadratic.nonempty_parameterRealization_of_puzzlePeriods_le,
  `MLC.Quadratic.exists_pair_of_critical,
  `MLC.Quadratic.exists_thickening_in,
  `MLC.Necklace.locallyConnectedAt_of_rings,
  `MLC.Quadratic.RayCopy.no_ray,
  `MLC.Waves.exists_disjoint,
  `MLC.Plane.Drawn.card_le,
  `MLC.Plane.not_linked,
  `MLC.Plane.card_loops_le,
  `MLC.Quadratic.RayCopy.exists_two_centers,
  `MLC.Quadratic.strip_inequality,
  `MLC.Necklace.Frame.exists_time,
  `MLC.Necklace.exists_frame,
  `MLC.Quadratic.landing_eq_of_corners,
  `MLC.Necklace.log_le_energy,
  `MLC.Necklace.ParaFamily.exists_separator,
  `MLC.Quadratic.continuous_cardioidMap,
  `MLC.Quadratic.rayTurn_spec,
  `MLC.Research.ConnectedNest.DivergentModuli.shrinking]

/-- The certificates of the grid: about 43000 generated declarations, not listed one by one. -/
def grid (m : Name) : Bool := (`Mlc.GridTiles).isPrefixOf m || m == `Mlc.GridCertified

def library (m : Name) : String :=
  match m.components.map toString with
  | "MlcUnconditional" :: _ | "Mlc" :: _ | "Yoccoz" :: _ | "Ray" :: _ => "here"
  | "NoWanderingDomains" :: _ | "Carleson" :: _ => "ported"
  | "TauCeti" :: _ => "TauCeti"
  | _ => "foundation"

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `MlcUnconditional, importAll := true }] {} (loadExts := true) (level := .private)
  for m in env.header.moduleNames do
    if m.getRoot == `MLC then throw <| IO.userError s!"unexpected external module {m}"
  for n in roots do
    unless env.contains n do throw <| IO.userError s!"unknown root {n}"
  let modOf (n : Name) : Name := match env.getModuleIdxFor? n with | some i => env.header.moduleNames[i.toNat]! | none => .anonymous
  let used (n : Name) : Array Name := match env.find? n with
    | none => #[]
    | some ci => ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++ (if let .inductInfo v := ci then v.ctors.toArray else #[])
  let range (n : Name) := declRangeExt.find? (level := .server) env n <|> declRangeExt.find? (level := .exported) env n
  -- the closure, without the foundation
  let t0 ← IO.monoMsNow
  let stamp (s : String) : IO Unit := do IO.eprintln s!"{s}: {(← IO.monoMsNow) - t0} ms"
  let mut deps : Std.HashMap Name (Array Name) := {}
  let mut todo := roots.toArray
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if deps.contains n then continue
    let ds := (used n).filter fun m => m != n && library (modOf m) != "foundation"
    deps := deps.insert n ds
    for m in ds do unless deps.contains m do todo := todo.push m
  stamp "closure"
  -- a declaration that is written in a file: no internal name, and it has a range of its own
  let written (n : Name) : Bool := !n.isInternalDetail && !n.hasMacroScopes && (range n).isSome && !(env.find? n matches some (.ctorInfo _) | some (.recInfo _)) && !env.isProjectionFn n
  let ctx : Core.Context := { fileName := "", fileMap := default, options := {}, maxHeartbeats := 0 }
  let mut out : Array Json := #[]
  let mut leaves : NameSet := {}
  for (n, _) in deps.toList do
    unless library (modOf n) == "here" && written n && !grid (modOf n) do continue
    -- pass through what is generated
    let mut seen : NameSet := {}
    let mut stack := deps.getD n #[]
    let mut ds : NameSet := {}
    while !stack.isEmpty do
      let m := stack.back!
      stack := stack.pop
      if seen.contains m || m == n then continue
      seen := seen.insert m
      if written m then
        ds := ds.insert m
        if grid (modOf m) then leaves := leaves.insert m
        if library (modOf m) != "here" then leaves := leaves.insert m
      else stack := stack ++ deps.getD m #[]
    out := out.push (← node env ctx n (ds.toList.toArray) (range n) (library (modOf n)) (modOf n))
  stamp "nodes"
  for n in leaves.toList do
    out := out.push (← node env ctx n #[] (range n) (library (modOf n)) (modOf n))
  IO.println (Json.mkObj [("roots", toJson (roots.map toString)), ("nodes", .arr out)]).compress
where
  node (env : Environment) (ctx : Core.Context) (n : Name) (ds : Array Name) (r : Option DeclarationRanges) (lib : String) (m : Name) : IO Json := do
    let some ci := env.find? n | return .null
    let ty ← try
        let (f, _) ← (Meta.MetaM.run' (Meta.ppExpr ci.type)).toIO ctx { env }
        pure (f.pretty 100)
      catch _ => pure ""
    let doc := (← findDocString? env n).getD ""
    let kind := match ci with
      | .thmInfo _ => "theorem" | .axiomInfo _ => "axiom" | .inductInfo _ => if isStructure env n then "structure" else "inductive" | .defnInfo _ => "def" | _ => "other"
    return Json.mkObj [("name", toString n), ("lib", lib), ("module", toString m), ("kind", kind), ("line", (r.map (·.range.pos.line)).getD 0), ("end", (r.map (·.range.endPos.line)).getD 0),
      ("doc", doc), ("type", ty), ("deps", toJson (ds.map toString))]
