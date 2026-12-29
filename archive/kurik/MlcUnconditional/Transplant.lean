import MLC.Main
import MlcUnconditional.NeutralLemmas

/-!
# The facts on the small copies without Jaswal's preprint on nearly neutral cycles

`transplant* t₁ t₂ …` copies the declarations `tᵢ` of the external project and everything below them that depends on a declaration `n` for which there is a new version `MLC.Free.n`. Every copied declaration refers to the new versions, and gets the name `MLC.Free.` in place of `MLC.`.
The kernel checks every copy, so nothing has to be trusted here. Theorems, definitions and structures are copied; axioms and opaque constants are refused.

The new versions at the start are the two lemmas of `NeutralLemmas.lean`. `Copies.lean` takes the copies `T` of `M` and the facts on them from here. `scripts/proof_size.lean` confirms that the results do not contain `Quad.prop_9_2`.
-/

open Lean Meta Elab Command

namespace MLC.Transplant

/-- The name of the new version. -/
def new (n : Name) : Name := `MLC.Free ++ (privateToUserName n).replacePrefix `MLC .anonymous

/-- Declarations of the external project. -/
def external (n : Name) : Bool := (`MLC).isPrefixOf (privateToUserName n) && !(`MLC.Free).isPrefixOf n

/-- The structures of the projections in an expression. -/
partial def projs (e : Expr) : StateM (Std.HashSet Expr × Array Name) Unit := do
  if (← get).1.contains e then return
  modify fun (s, a) => (s.insert e, a)
  match e with
  | .app g b => projs g; projs b
  | .lam _ t b _ | .forallE _ t b _ => projs t; projs b
  | .letE _ t v b _ => projs t; projs v; projs b
  | .mdata _ b => projs b
  | .proj n _ b => modify fun (s, a) => (s, a.push n); projs b
  | _ => return

/-- The constants that an expression refers to, also in projections. -/
def consts (e : Expr) : Array Name := e.getUsedConstants ++ ((projs e).run ({}, #[])).2.2

/-- The constants that a declaration refers to. -/
def refs (env : Environment) (n : Name) : Array Name := Id.run do
  let some ci := env.find? n | return #[]
  let mut a := consts ci.type
  if let some v := ci.value? (allowOpaque := true) then a := a ++ consts v
  if let .inductInfo v := ci then
    for c in v.ctors do
      if let some d := env.find? c then a := a ++ consts d.type
  if let .ctorInfo v := ci then a := a.push v.induct
  if let .recInfo v := ci then a := a ++ v.all.toArray
  return a.filter fun m => external m && m != n

/-- Copies the targets and everything below them that depends on a declaration with a new version or on `out`. `extra` replaces the uses of `out`. -/
def run (targets : List Name) (out : Option Name) (extra : Expr → Option Expr) : MetaM Nat := do
  let env₀ ← getEnv
  -- the declarations that depend on something with a new version, in the order of their dependence
  let mut memo : NameMap Bool := {}
  let mut order : Array Name := #[]
  let has := fun n => env₀.contains (new n)
  let stop := fun n => has n || out == some n
  let mut stack : List (Name × Bool) := targets.map fun t => (t, false)
  while !stack.isEmpty do
    let (n, done) := stack.head!
    stack := stack.tail!
    if done then
      let b := (refs env₀ n).any fun m => stop m || memo.getD m false
      memo := memo.insert n b
      if b then order := order.push n
    else
      if memo.contains n || stop n then continue
      memo := memo.insert n false
      stack := (n, true) :: stack
      for m in refs env₀ n do
        unless memo.contains m || stop m do stack := (m, false) :: stack
  let copied : NameSet := order.foldl (·.insert ·) {}
  let ren := fun n => if copied.contains n || (external n && has n) then new n else n
  let subst (e : Expr) : Expr := e.replace fun e => match extra e with
    | some e' => some e'
    | none => match e with
      | .const n us => let m := ren n; if m == n then none else some (.const m us)
      | .proj s i b => let m := ren s; if m == s then none else some (.proj m i b)
      | _ => none
  -- a replaced subterm is not searched again, so repeat
  let rec fix (fuel : Nat) (e : Expr) : Expr := match fuel with
    | 0 => e
    | k + 1 => let e' := subst e; if e' == e then e else fix k e'
  let clean (n : Name) (e : Expr) : MetaM Expr := do
    let e := fix 60 e
    if let some o := out then
      if (consts e).contains o then throwError "{n} uses {o} in another way"
    return e
  let mut count : Nat := 0
  for n in order do
    if (← getEnv).contains (new n) then continue
    let ci ← getConstInfo n
    match ci with
    | .thmInfo v => addDecl (.thmDecl { name := new n, levelParams := v.levelParams, type := ← clean n v.type, value := ← clean n v.value })
    | .defnInfo v => addDecl (.defnDecl { v with name := new n, type := ← clean n v.type, value := ← clean n v.value, all := [new n] })
    | .inductInfo v =>
      unless v.all.length == 1 do throwError "mutual inductive type: {n}"
      let ctors ← v.ctors.mapM fun c => do return ({ name := new c, type := ← clean c (← getConstInfo c).type } : Constructor)
      addDecl (.inductDecl v.levelParams v.numParams [{ name := new n, type := ← clean n v.type, ctors }] false)
    | .ctorInfo _ | .recInfo _ => throwError "missing with its type: {n}"
    | _ => throwError "not a theorem, a definition or a structure: {n}"
    count := count + 1
  return count

elab "transplant* " ts:ident+ : command => liftTermElabM do
  let k ← run (ts.toList.map (·.getId)) none fun _ => none
  logInfo m!"{k} declarations copied"

end MLC.Transplant

transplant* MLC.Tn.dht MLC.Tn.TT MLC.Tn.sys MLC.Tn.hyps MLC.Tn.root_data MLC.Tn.co_iff MLC.TnI.tuneRay MLC.Fbr.itin_fiber MLC.MilS.mil00bS MLC.MilS.mil00bL MLC.Tn.copy_wake MLC.Tn.good_of MLC.Tn.Sys.allCenters MLC.Tn.renorm_off MLC.Re.int_copy
  MLC.Tn.Sys.rot MLC.Bd.copyLit MLC.Tn.Sys.hdat MLC.Tn.s4_of_clos MLC.Tn.data4 MLC.Bd.cx₁ MLC.LitRen.portCopies_of' MLC.Tn.inn MLC.Wr.copy_of MLC.Wr.satFrom_zero MLC.Wr.sameCopies_iff MLC.Tn.Sys.word MLC.waveBd

#print axioms MLC.Free.waveBd
#print axioms MLC.Free.Tn.dht
