import MLC.Main
import MlcUnconditional.Copies

/-!
# The rigidity theorem without the estimates of the size of the copies

The external project proves (`Bus.dlfib_of_wave`, `waveBd`) that a parameter in infinitely many satellite copies with bounded relative periods is determined by its copies. The
proof is Kurik's; on paper the theorem is due to Dudko and Lyubich. It does not use the estimates of Jaswal on the size of the copies, but its proof term contains them: ten lemmas
take two structural facts, `ren` and `level_mem`, from the package `Ck.out : Bd.Out₀ _`, and this package also has the estimates as fields.

Here these facts are taken from `Copies.lean`, where they are proved without the package. The command `transplant` copies every theorem between `Ck.out` and the target, with

* `Bd.Out₀.ren Ck.out` replaced by `litRen`, `Bd.Out₀.level_mem Ck.out` by `level_mem`, `Bd.renPeriods_infinite₀ Ck.out` by `renPeriods_infinite_of`,
* every copied theorem replaced by its copy, in the namespace `MLC.Free`.

It fails if `Ck.out` is used in any other way. The kernel checks every copy, so nothing has to be trusted here. `scripts/proof_size.lean` confirms that the result does not
contain the estimates.
-/

open Lean Meta Elab Command

namespace MLC.Necklace

/-- Every parameter of a nest has infinitely many renormalizations. The external `Bd.renPeriods_infinite₀` without the package. -/
theorem renPeriods_infinite_of {c : M} {l : ℕ → T.P} (hl : T.Itin c l) : (renPeriods c).Infinite :=
  (Set.infinite_range_of_injective ((strictMono_nat_of_lt_succ fun n => T.lvlPeriod_lt l n).injective.comp (add_left_injective 1))).mono
    (by rintro _ ⟨n, rfl⟩; exact level_mem c l hl (n + 1) (by omega))

/-- Copies `target` and all the theorems below it that depend on `Ck.out`, with the package replaced by the facts of `Copies.lean`. -/
elab "transplant " t:ident : command => liftTermElabM do
  let target := t.getId
  let out := `MLC.Ck.out
  -- the constants of the external project between `out` and the target
  let mut memo : NameMap Bool := {}
  let mut order : Array Name := #[]
  let mut stack : List (Name × Bool) := [(target, false)]
  let deps : Name → MetaM (Array Name) := fun n => do
    let some ci := (← getEnv).find? n | return #[]
    return (ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).filter fun m => (`MLC).isPrefixOf m
  while !stack.isEmpty do
    let (n, done) := stack.head!
    stack := stack.tail!
    if done then
      let ds ← deps n
      let b := ds.any fun m => m == out || memo.getD m false
      memo := memo.insert n b
      if b then order := order.push n
    else
      if memo.contains n || n == out then continue
      memo := memo.insert n false
      stack := (n, true) :: stack
      for m in ← deps n do
        unless memo.contains m || m == out do stack := (m, false) :: stack
  let copied : NameSet := order.foldl (·.insert ·) {}
  let new : Name → Name := fun n => `MLC.Free ++ n.replacePrefix `MLC .anonymous
  let subst : Expr → Expr := fun e => e.replace fun e =>
    match e with
    | .const n us => if copied.contains n then some (.const (new n) us) else none
    | .app .. =>
      let f := e.getAppFn
      let as := e.getAppArgs
      if as.size ≥ 2 && as[1]!.isConstOf out then
        let rest := as.extract 2 as.size
        match f.constName? with
        | some `MLC.Bd.Out₀.ren => some (mkAppN (mkConst ``litRen) rest)
        | some `MLC.Bd.Out₀.level_mem => some (mkAppN (mkConst ``level_mem) rest)
        | some `MLC.Bd.renPeriods_infinite₀ => some (mkAppN (mkConst ``renPeriods_infinite_of) rest)
        | _ => none
      else none
    | _ => none
  let rec fix (fuel : Nat) (e : Expr) : Expr :=
    match fuel with
    | 0 => e
    | k + 1 => let e' := subst e; if e' == e then e else fix k e'
  for n in order do
    let ci ← getConstInfo n
    let some v := ci.value? (allowOpaque := true) | throwError "no value: {n}"
    unless ci matches .thmInfo _ do throwError "not a theorem: {n}"
    let type := fix 60 ci.type
    let value := fix 60 v
    if (value.getUsedConstants ++ type.getUsedConstants).contains out then throwError "{n} uses the package in another way"
    addDecl (.thmDecl { name := new n, levelParams := ci.levelParams, type, value })
  logInfo m!"{order.size} theorems copied: {order}"

transplant MLC.Bus.dlfib_of_wave

end MLC.Necklace

#print axioms MLC.Free.Bus.dlfib_of_wave
