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

/-- Copies the target with the package `Ck.out` replaced by the facts of `Copies.lean`, and with the new versions of `Transplant.lean`. -/
elab "transplant " t:ident : command => liftTermElabM do
  let out := `MLC.Ck.out
  let k ← Transplant.run [t.getId] (some out) fun e =>
    if e.isApp then
      let as := e.getAppArgs
      if as.size ≥ 2 && as[1]!.isConstOf out then
        let rest := as.extract 2 as.size
        match e.getAppFn.constName? with
        | some `MLC.Bd.Out₀.ren => some (mkAppN (mkConst ``litRen) rest)
        | some `MLC.Bd.Out₀.level_mem => some (mkAppN (mkConst ``level_mem) rest)
        | some `MLC.Bd.renPeriods_infinite₀ => some (mkAppN (mkConst ``renPeriods_infinite_of) rest)
        | _ => none
      else none
    else none
  logInfo m!"{k} declarations copied"

transplant MLC.Bus.dlfib_of_wave

end MLC.Necklace

#print axioms MLC.Free.Bus.dlfib_of_wave
