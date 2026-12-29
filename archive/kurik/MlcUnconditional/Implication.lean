import Mlc.Research.CopyChains
import MLC.WrC
import MlcUnconditional.Copies
import MlcUnconditional.Renormalization

/-!
# The necklace statement implies MLC

* `Statement` (NS): along every nest of little copies of `M` the diameters tend to `0`.
* `locallyConnectedAt_or_infRen`: at every `c ∈ M`, `M` is locally connected at `c`, by the theorem of this repository for bounded puzzle periods, or `c` is in infinitely
  many little copies. The step between them is the bridge `Bridge.renorm_of_puzzlePeriod`.
* **`locallyConnected_of_necklace`**: NS implies that `M` is locally connected.

No estimate of the size of a copy is used. Yoccoz's theorem is used in the form of this repository; the proof of the external project and its transport along the tuning maps
are not used.
-/

open Set Filter Topology MeasureTheory Metric

namespace MLC.Necklace

noncomputable section

/-- **NS**: the diameters of the copies tend to `0` along every nest. -/
def Statement : Prop := ∀ l : ℕ → T.P, Tendsto (fun n => diam (T.copy (T.pre l n))) atTop (𝓝 0)

/-! ## The copies -/

theorem isCompact_copy (w : List T.P) : IsCompact (T.copy w) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 isCompact_M
  have hc : ∀ w : List T.P, Continuous (T.comp w) := by
    intro w
    induction w with
    | nil => exact continuous_id
    | cons i w ih => exact (T.cont i).comp ih
  exact isCompact_range (hc w)

theorem antitone_copy (l : ℕ → T.P) : Antitone fun n => T.copy (T.pre l n) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have e : T.pre l (n + 1) = T.pre l n ++ [l n] := by rw [T.pre_add]; simp [TuningData.pre]
  simp only [e]
  exact T.copy_append_subset _ _

/-! ## The necklace statement implies MLC -/

/-- **The dichotomy**: `M` is locally connected at `c`, by the theorem of this repository, or `c` is in infinitely many little copies. -/
theorem locallyConnectedAt_or_infRen (c : M) : Research.LocallyConnectedAtSet M c ∨ T.InfRen c := by
  have h : ∀ (S : Set ℂ) (hS : M = S), Research.LocallyConnectedAtSet S ⟨c, hS ▸ c.2⟩ → Research.LocallyConnectedAtSet M c := by
    rintro _ rfl h; exact h
  exact (Bridge.renPeriods_infinite_or (Dictionary.M_eq ▸ c.2)).imp (h _ Dictionary.M_eq) (Wr.infRen_of litRen)

/-- **The necklace statement implies that `M` is locally connected.** -/
theorem locallyConnected_of_necklace (h : Statement) : LocallyConnectedSpace M := by
  rw [Research.locallyConnectedSpace_iff_pointwise]
  intro c
  rcases locallyConnectedAt_or_infRen c with hc | hc
  · exact hc
  obtain ⟨l, hl⟩ := hc.exists_itin T
  have h1 := (Research.Nest.tendsto_diam_zero_iff (fun n => isCompact_copy _) (antitone_copy l)).1 (h l)
  intro U hU
  obtain ⟨V, hV, hVU, hVc⟩ := fiber c l hl (fun c' hc' => h1 (mem_iInter.2 hc') (mem_iInter.2 hl)) U hU
  exact ⟨V, hV, hVc.isPreconnected, hVU⟩

end

end MLC.Necklace
