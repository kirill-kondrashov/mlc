import Lean

/-!
Which of our theorems are general: their statements use only constants of Mathlib and Tau Ceti. Such a lemma belongs in one place, or should be replaced by a library lemma. Only theorems behind the given roots are listed, with the number of
our declarations that use them directly, and pairs with the same statement are marked.

  lake env lean --run scripts/general_lemmas.lean MLC.Necklace.necklace_iff_locallyConnected MLC.Necklace.statement_of_coreLink > list.tsv
-/

open Lean

def ours (m : Name) : Bool :=
  match m.components.map toString with
  | "MlcUnconditional" :: _ | "Mlc" :: _ | "Yoccoz" :: _ | "Ray" :: _ => true
  | _ => false

def library (m : Name) : Bool :=
  match m.components.map toString with
  | "MLC" :: _ | "NoWanderingDomains" :: _ | "Carleson" :: _ => false
  | _ => !ours m

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `MlcUnconditional, importAll := true }] {} (loadExts := true) (level := .private)
  let modOf := fun n => (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[]
  for a in args do
    if (env.find? a.toName).isNone then IO.eprintln s!"unknown declaration: {a}"; return 1
    todo := todo.push a.toName
  let mut uses : Std.HashMap Name Nat := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some m := modOf n | continue
    if !ours m then continue
    let some ci := env.find? n | continue
    let used := (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).foldl (fun (s : NameSet) c => s.insert c) {}
    for c in used.toList do
      uses := uses.insert c (uses.getD c 0 + 1)
      unless seen.contains c do todo := todo.push c
  let mut byType : Std.HashMap UInt64 (List Name) := {}
  let mut out : Array (Name × Name × Nat × Nat) := #[]
  for n in seen.toList do
    let some m := modOf n | continue
    if !ours m || n.isInternalDetail then continue
    let some (.thmInfo ci) := env.find? n | continue
    if ci.type.getUsedConstants.all fun c => (modOf c).any library then
      let some r := declRangeExt.find? (level := .server) env n <|> declRangeExt.find? (level := .exported) env n | continue
      out := out.push (m, n, r.range.pos.line, uses.getD n 0)
      byType := byType.insert ci.type.hash (n :: byType.getD ci.type.hash [])
  for (m, n, l, k) in out.qsort fun a b => toString a.1 < toString b.1 || (a.1 == b.1 && a.2.2.1 < b.2.2.1) do
    IO.println s!"{m}\t{l}\t{n}\t{k}"
  -- the statements, for a search in the libraries (scripts/general_lemmas.py)
  if let some dir ← IO.getEnv "GENERAL_LEMMAS_DIR" then
    let opts : Options := ({} : Options) |>.setBool `pp.fullNames true |>.setBool `pp.funBinderTypes true |>.setBool `pp.piBinderTypes true |>.setBool `pp.numericTypes true |>.setBool `pp.coercions.types true |>.setBool `pp.deepTerms true
    let opts := opts.set `pp.maxSteps (1000000 : Nat) |>.set `format.width (100000 : Nat)
    for (_, n, _, _) in out do
      let some ci := env.find? n | continue
      let (f, _) ← (Meta.MetaM.run' (Meta.ppExpr ci.type)).toIO { fileName := "", fileMap := default, options := opts } { env := env }
      IO.FS.writeFile s!"{dir}/{n}.txt" (toString f)
  for (_, ns) in byType.toList do
    if ns.length > 1 then IO.println s!"SAME\t{ns}"
  return 0
