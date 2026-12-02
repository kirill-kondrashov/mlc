import Mlc.Research.NestModulus
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Pseudo-Siegel nests and the degeneration of consecutive annuli

Theorem 4.2 of the survey (Dudko–Lyubich, arXiv:2210.09280) gives, for every neutral polynomial
`f_θ`, a sequence of nested pseudo-Siegel disks `Ẑ^{-1} ⊇ Ẑ^0 ⊇ Ẑ^1 ⊇ ⋯ ⊇ H_θ ∋ 0` with `f` injective on
each and `⋂ Ẑ^m = H_θ`, the Mother Hedgehog (Definition 1.4 there, read in the article, items (A) and
(B) aside). `PseudoSiegelNest` is the topological skeleton of that definition: open topological discs
with compact closure, nested, injectivity of `f`, and the intersection `H`. What is dropped is the
content of the definition: that each `Ẑ^m` is *almost invariant* under `f^{q_{m+1}}` (item (A)) and that
`∂Ẑ^m` has a nest of tilings of essentially bounded geometry (item (B)).

The programme asks for the width of a pseudo-Siegel level (`Mlc/Research/Problem43.lean`: "the
degeneration of a level once the pseudo-Siegel disks of its near-neutral steps have consumed the
invariant degeneration"). This module proves that this width cannot be read off the consecutive annuli of
the nest in the original plane:

* **`PseudoSiegelNest.toConnectedNest`**: the discs form a `ConnectedNest` around the fixed point.
* **Theorem `PseudoSiegelNest.sum_extWidth_le`**: if the hedgehog `H` contains a point at distance
  `δ > 0` from the fixed point `a` and the first disc lies in `B̄(a, R)`, the moduli of the first `n`
  annuli `Ẑ^{m} ∖ cl Ẑ^{m+1}` add up to at most `2π log (4 (R + δ) / δ) / (log 2)²`, for every `n`.
* **Theorem `PseudoSiegelNest.tendsto_extWidth_loops_zero`**: so the moduli of the consecutive annuli tend
  to `0` and their reciprocals, the degenerations, tend to `∞`.

So the a priori bounds of Theorem 4.2 are not bounds on the moduli of the annuli between consecutive
disks around the fixed point: they are bounds in renormalized coordinates (`Ẑ^{[m]}` becomes a
uniform quasidisk after the `m`-th sector renormalization), a statement about the sector
renormalizations `f_m`, not about a `LevelTower` whose `filled k`, `target k` are consecutive disks of the
nest. The records `FD.4.3`–`FD.4.6` of the tree state what definition is missing.
-/

namespace MLC.Research.WDY

open MeasureTheory ENNReal Set Metric Filter Topology MLC.Research Real

noncomputable section

/-- **The topological skeleton of a pseudo-Siegel nest** (Dudko–Lyubich, Definition 1.4, without the
almost invariance and the tilings): nested open topological discs `disk m` with compact closure around
a fixed point `a`, all containing the compact set `hedgehog ∋ a`, with `f` injective on each disc, and
with intersection the hedgehog. `disk m` is the disc `Ẑ^{m-1}`, so `disk 0` is `Ẑ^{-1}`. -/
structure PseudoSiegelNest (f : ℂ → ℂ) (a : ℂ) where
  disk : ℕ → Set ℂ
  hedgehog : Set ℂ
  isOpen_disk : ∀ m, IsOpen (disk m)
  simplyConnected_disk : ∀ m, SimplyConnectedSpace (disk m)
  isCompact_closure : ∀ m, IsCompact (closure (disk m))
  nested : ∀ m, disk (m + 1) ⊆ disk m
  hedgehog_subset : ∀ m, hedgehog ⊆ disk m
  mem_hedgehog : a ∈ hedgehog
  injOn : ∀ m, InjOn f (disk m)
  iInter_eq : ⋂ m, disk m = hedgehog

namespace PseudoSiegelNest

variable {f : ℂ → ℂ} {a : ℂ} (N : PseudoSiegelNest f a)

/-- The pseudo-Siegel discs form a nest of connected open sets around the fixed point. -/
def toConnectedNest : ConnectedNest Set.univ a where
  piece := N.disk
  open_piece := N.isOpen_disk
  contains := fun m => N.hedgehog_subset m N.mem_hedgehog
  connected := fun m => by
    haveI := N.simplyConnected_disk m
    haveI : PathConnectedSpace (N.disk m) := inferInstance
    rw [inter_univ]
    exact isConnected_iff_connectedSpace.mpr inferInstance
  compact_closure := N.isCompact_closure
  nested := N.nested

theorem hedgehog_subset_closure (m : ℕ) : N.hedgehog ⊆ closure (N.disk m) :=
  (N.hedgehog_subset m).trans subset_closure

/-- **The moduli of the consecutive annuli of a pseudo-Siegel nest have a bounded sum** as soon as the
hedgehog has a point at distance `δ > 0` from the fixed point. -/
theorem sum_extWidth_le {R δ : ℝ} (hδ : 0 < δ) (hR : closure (N.disk 0) ⊆ closedBall a R) {z : ℂ}
    (hz : z ∈ N.hedgehog) (hzδ : δ ≤ dist z a) (n : ℕ) :
    ∑ j ∈ Finset.range n, extWidth volume (N.toConnectedNest.loops j) ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (4 * (R + δ) / δ)) /
        ENNReal.ofReal (Real.log 2) ^ 2 :=
  N.toConnectedNest.sum_extWidth_loops_le hδ hR (n := n) (N.hedgehog_subset_closure n hz) hzδ

/-- **The moduli of the consecutive annuli tend to `0`.** If the Mother Hedgehog has a point other than
the fixed point, the annuli `Ẑ^m ∖ cl Ẑ^{m+1}` have moduli that add up to a finite number, so the moduli
tend to `0`: the degenerations `1 / mod` tend to `∞`. -/
theorem tendsto_extWidth_loops_zero {z : ℂ} (hz : z ∈ N.hedgehog) (hza : z ≠ a) :
    Tendsto (fun j => extWidth volume (N.toConnectedNest.loops j)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := (N.isCompact_closure 0).isBounded.subset_closedBall a
  have hδ : 0 < dist z a := dist_pos.2 hza
  set C : ℝ≥0∞ := ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (4 * (R + dist z a) / dist z a)) /
    ENNReal.ofReal (Real.log 2) ^ 2 with hC
  have hCfin : C ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top) (pow_ne_zero 2 (ENNReal.ofReal_pos.2 (Real.log_pos one_lt_two)).ne')
  refine ENNReal.tendsto_atTop_zero_of_tsum_ne_top ?_
  rw [ENNReal.tsum_eq_iSup_nat]
  refine ne_top_of_le_ne_top hCfin (iSup_le fun n => ?_)
  exact N.sum_extWidth_le hδ hR hz le_rfl n

/-- **The degenerations of the consecutive annuli tend to infinity.** -/
theorem tendsto_inv_extWidth_loops_top {z : ℂ} (hz : z ∈ N.hedgehog) (hza : z ≠ a) :
    Tendsto (fun j => (extWidth volume (N.toConnectedNest.loops j))⁻¹) atTop (𝓝 ⊤) := by
  have h := tendsto_inv_iff.2 (N.tendsto_extWidth_loops_zero hz hza)
  simpa using h

end PseudoSiegelNest

end

end MLC.Research.WDY
