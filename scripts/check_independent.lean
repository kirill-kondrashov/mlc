import Lean

/-! Audit the independent aggregate and the vendored analysis library.
Module names identify the source library. Our declarations also use the namespace MLC. -/
open Lean

unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules #[{ module := `MlcUnconditional, importAll := true }] {}
    (loadExts := true) (level := .private)
  for m in env.header.moduleNames do
    if m.getRoot == `MLC then
      IO.eprintln s!"Unexpected external module {m}"
      return 1
  let roots := [`MlcUnconditional, `NoWanderingDomains, `Carleson]
  let audit : CoreM (Nat × Array (Name × Name)) := do
    let mut count := 0
    let mut violations := #[]
    for (n, ci) in env.constants.toList do
      unless ci matches .thmInfo _ do continue
      let some i := env.getModuleIdxFor? n | continue
      unless roots.contains env.header.moduleNames[i.toNat]!.getRoot do continue
      count := count + 1
      for ax in ← collectAxioms n do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          violations := violations.push (n, ax)
    return (count, violations)
  let ((count, violations), _) ← audit.toIO {fileName := "check_independent", fileMap := default} {env}
  IO.println s!"Checked {count} theorems. Unexpected axioms: {violations.size}"
  for (n, ax) in violations do IO.eprintln s!"{n} uses {ax}"
  return if count > 0 && violations.isEmpty then 0 else 1
