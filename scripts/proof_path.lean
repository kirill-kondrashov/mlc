import Lean

/-!
How a theorem comes to use a given declaration: a shortest path in the graph of constants, and all declarations through which the target is entered (the direct users of the target that the theorem needs).

  lake env lean --run scripts/proof_path.lean MLC.Quad.prop_9_2 MLC.Necklace.statement_of_coreLink MLC.Necklace.necklace_iff_locallyConnected
-/

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `MlcUnconditional, importAll := true }] {} (loadExts := true) (level := .private)
  let target :: roots := args.map String.toName | IO.eprintln "target and roots"; return 1
  for n in target :: roots do
    if (env.find? n).isNone then IO.eprintln s!"unknown declaration: {n}"; return 1
  let own := fun n => match (env.getModuleIdxFor? n).map fun i => (env.header.moduleNames[i.toNat]!).getRoot.toString with
    | some "MLC" | some "MlcUnconditional" | some "Mlc" | some "NoWanderingDomains" | some "Carleson" | some "Yoccoz" | some "Ray" => true
    | _ => false
  for root in roots do
    let mut parent : NameMap Name := ({} : NameMap Name).insert root .anonymous
    let mut queue := #[root]
    let mut i := 0
    let mut users : Array Name := #[]
    while i < queue.size do
      let n := queue[i]!
      i := i + 1
      let some ci := env.find? n | continue
      for c in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
        if c == target && !users.contains n then users := users.push n
        if own c && !parent.contains c then
          parent := parent.insert c n
          queue := queue.push c
    IO.println s!"{root}: {if parent.contains target then "uses" else "does not use"} {target}"
    let mut n := target
    while parent.contains n && n != .anonymous do
      let m := ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
      IO.println s!"    {n}   [{m}]"
      n := (parent.find? n).get!
    IO.println s!"  direct users: {users}"
  return 0
