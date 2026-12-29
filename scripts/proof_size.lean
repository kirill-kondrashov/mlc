import Lean

/-!
What a theorem uses: the transitive closure of its constants, by library, with the number of source lines of the declarations.
Run after `lake build MlcUnconditional`:

  lake env lean --run scripts/proof_size.lean MLC.Necklace.locallyConnectedSpace_iff_links MLC.Qc.NearDisc.marking_qc
-/

open Lean

def library (m : Name) : String :=
  match m.components.map toString with
  | "Mathlib" :: _ | "Init" :: _ | "Std" :: _ | "Lean" :: _ | "Batteries" :: _ | "Aesop" :: _ | "Qq" :: _ => "foundation"
  | "MLC" :: _ => "external/MLC"
  | "NoWanderingDomains" :: _ | "Carleson" :: _ => "vendor/Li-Luo-Carleson"
  | "TauCeti" :: _ => "TauCeti"
  | "MlcUnconditional" :: _ => "here/MlcUnconditional"
  | "Mlc" :: _ | "Yoccoz" :: _ | "Ray" :: _ => "here/Mlc"
  | _ => "foundation"

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `MlcUnconditional, importAll := true }] {} (loadExts := true) (level := .private)
  for m in env.header.moduleNames do
    if m.getRoot == `MLC then
      IO.eprintln s!"unexpected external module: {m}"
      return 1
  -- a name that does not exist uses nothing: refuse it
  for n in args.map String.toName do
    if (env.find? n).isNone then
      IO.eprintln s!"unknown declaration: {n}"
      return 1
  for a in args do
    let root := a.toName
    let mut seen : NameSet := {}
    let mut todo := #[root]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some i := env.getModuleIdxFor? n | continue
      if library env.header.moduleNames[i.toNat]! == "foundation" then continue
      let some ci := env.find? n | continue
      for m in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
        unless seen.contains m do todo := todo.push m
      if let .inductInfo v := ci then
        for m in v.ctors do todo := todo.push m
    let mut decls : Std.HashMap String Nat := {}
    let mut spans : Std.HashMap Name (Std.HashSet (Nat × Nat)) := {}
    let mut mods : Std.HashMap Name Nat := {}
    for n in seen.toList do
      let some i := env.getModuleIdxFor? n | continue
      let m := env.header.moduleNames[i.toNat]!
      if library m == "foundation" then continue
      if let some r := declRangeExt.find? (level := .server) env n <|> declRangeExt.find? (level := .exported) env n then
        spans := spans.insert m ((spans.getD m {}).insert (r.range.pos.line, r.range.endPos.line))
        mods := mods.insert m ((mods.getD m 0) + 1)
    let mut lines : Std.HashMap String Nat := {}
    let mut nm : Std.HashMap String Nat := {}
    for (m, s) in spans.toList do
      let l := library m
      decls := decls.insert l (decls.getD l 0 + s.size)
      nm := nm.insert l (nm.getD l 0 + 1)
      lines := lines.insert l (lines.getD l 0 + s.fold (fun t (a, b) => t + (b - a + 1)) 0)
    IO.println s!"{root}"
    for (l, k) in decls.toList do
      IO.println s!"  {l}: {nm.getD l 0} files, {k} declarations, {lines.getD l 0} lines"
    if let some dir ← IO.getEnv "PROOF_SIZE_DIR" then
      IO.FS.writeFile s!"{dir}/{a}.modules" (String.intercalate "\n" (mods.toList.map fun (m, k) => s!"{m} {k}"))
  return 0
