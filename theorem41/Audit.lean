import Theorem41Solution
import Lean

/-! Audit of `mandelbrot_locallyConnected`. Run with `lake env lean Audit.lean`. It checks that

* the only axioms are `propext`, `Classical.choice`, `Quot.sound` (printed at the end);
* the proof uses the two-point theorems of this project and of `../palomar`;
* the proof does not use Kurik's theorems that shrink the copies or prove MLC;
* no proof it uses reads the size bounds `Out₀.primitive` and `Out₀.record`.

The last point is needed because Kurik's facts about the tunings are one record `Out₀` that also
holds his size bounds, and his form of the Dudko–Lyubich theorem takes the whole record, so the
constants of the size bounds are reached although they are never used. The check is tested on
`MLC.Bd.dich₀`, which reads them. -/

open Lean Elab Command

/-- every constant that the proof of `root` uses, directly or indirectly -/
def closureOf (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    unless seen.contains n do
      seen := seen.insert n
      if let some ci := env.find? n then
        todo := todo ++ ci.type.getUsedConstants ++
          (ci.value? (allowOpaque := true)).elim #[] Expr.getUsedConstants
  return seen

/-- the proof of `n` reads `Out₀.primitive` or `Out₀.record`, or takes an `Out₀` apart -/
def readsSizes (env : Environment) (n : Name) : Bool :=
  match (env.find? n).bind (·.value? (allowOpaque := true)) with
  | none => false
  | some v => (v.find? fun
      | .proj s i _ => s == `MLC.Bd.Out₀ && i ≥ 4
      | .const m _ => m == `MLC.Bd.Out₀.primitive || m == `MLC.Bd.Out₀.record ||
          m == `MLC.Bd.Out₀.casesOn || m == `MLC.Bd.Out₀.rec
      | _ => false).isSome

/-- the two-point argument of the preprint -/
def required : List Name :=
  [`TwoPoint.tendsto_diam_primitive, `TwoPoint.tendsto_diam_satellite,
   `TwoPoint.le_norm_deriv_of_isPeriodic, `MlcTwoPoint.tendsto_norm_sub_of_eventually_omits]

/-- Kurik's theorems that shrink the copies, and his proofs of MLC -/
def excluded : List Name :=
  [`MLC.shrink_primitive, `MLC.shrink_satellite, `MLC.Wr.shrink_weak, `MLC.Bd.dich₀,
   `MLC.Bd.reduction₀, `MLC.Bd.mlc_lyu, `MLC.mlc₈₁]

run_cmd liftTermElabM do
  let env ← getEnv
  let used := closureOf env ``mandelbrot_locallyConnected
  for n in required do
    unless env.contains n && used.contains n do throwError m!"required but not used: {n}"
  for n in excluded do
    unless env.contains n do throwError m!"unknown name {n}"
    if used.contains n then throwError m!"excluded but used: {n}"
  unless readsSizes env `MLC.Bd.dich₀ do throwError "the test of the size check fails"
  let readers := used.toList.filter (readsSizes env)
  unless readers.isEmpty do throwError m!"size bounds read by: {readers}"
  logInfo "audit passed: the two-point theorems are used, no size bound of the library is read"

#print axioms mandelbrot_locallyConnected
#print axioms MLC.Theorem41.theorem_4_1
