import Mlc.Foundations.FDynChainFinite
import Mlc.Research.NestModulus
import Mlc.Research.Programme

/-!
# From a priori bounds in the dynamical plane to a parameter realization

The parameter-side programme (`Mlc/Research/NestModulus.lean`) already proves: if a `ConnectedNest` of
parameter pieces has annuli whose moduli add up to `∞` (`DivergentModuli`), the pieces shrink and the nest realizes
every return budget (`nonempty_parameterRealization`). What was missing is the link with the dynamical plane.

* `ParaTransfer B ℓ D`: the transfer datum. `D` is a `ConnectedNest` of parameter pieces around `c` in the
  Mandelbrot set, and the modulus of its `j`-th annulus is at least `1/K` of the modulus of the `j`-th ring of the
  chain of critical pieces `P_{ℓ j}(0) ∖ P_{ℓ(j+1)}(0)` of the dynamical puzzle (`K` a constant, `0 < K < ∞`). In
  the literature this is the transfer from the dynamical plane to the parameter plane (Yoccoz, Lyubich): it is
  the content of the parapuzzle. Here it is the only hypothesis on the parameter side.
* `divergentModuli_of_transfer`: if the moduli of the rings of the chain add up to `∞`, so do the moduli of the
  parameter annuli.
* `parameterRealization_of_transfer`: **a priori bounds plus transfer give a parameter realization.** If the budget
  of the chain has linear loss control (`tsum_ringModAB_eq_top`) and the transfer holds, then `c` has a
  `ParameterRealization` for every return budget: the parameter nest shrinks, and the point is locally connected in the
  Mandelbrot set (`ParameterRealization.locallyConnectedAt`).

By hand: this reduces the realization half of Problem 4.3 at a parameter `c` to two inputs: the uniform lower bound
on the moduli of the rings of the chain (the a priori bounds, as `LinearLossControl`) and the transfer to a
`ConnectedNest` in the parameter plane. Neither is proved here. No improvement on the literature.
-/

open Complex Filter Topology Set MeasureTheory
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- **The transfer datum.** The parameter annuli of `D` have modulus at least `1/K` of the dynamical rings of the
chain `ℓ`. -/
structure ParaTransfer (B : PuzzleBase c) (ℓ : ℕ → ℕ)
    (D : MLC.Research.ConnectedNest MandelbrotSet c) where
  K : ℝ≥0∞
  K_ne_zero : K ≠ 0
  K_ne_top : K ≠ ⊤
  transfer : ∀ j, B.ringModAB (ℓ j) (ℓ (j + 1)) 0 ≤ K * MLC.Research.extWidth volume (D.loops j)

namespace ParaTransfer

variable {B : PuzzleBase c} {ℓ : ℕ → ℕ} {D : MLC.Research.ConnectedNest MandelbrotSet c}

/-- **Divergent dynamical moduli give divergent parameter moduli.** -/
theorem divergentModuli_of_transfer (T : ParaTransfer B ℓ D) (htop : ∑' j, B.ringModAB (ℓ j) (ℓ (j + 1)) 0 = ⊤) :
    D.DivergentModuli := by
  intro C hC
  by_contra hcon
  push Not at hcon
  have hle : ∀ n, ∑ j ∈ Finset.range n, B.ringModAB (ℓ j) (ℓ (j + 1)) 0 ≤ T.K * C := fun n =>
    calc ∑ j ∈ Finset.range n, B.ringModAB (ℓ j) (ℓ (j + 1)) 0
        ≤ ∑ j ∈ Finset.range n, T.K * MLC.Research.extWidth volume (D.loops j) :=
          Finset.sum_le_sum fun j _ => T.transfer j
      _ = T.K * ∑ j ∈ Finset.range n, MLC.Research.extWidth volume (D.loops j) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ T.K * C := by gcongr; exact hcon n
  have := ENNReal.tsum_le_of_sum_range_le hle
  rw [htop] at this
  exact (ENNReal.mul_ne_top T.K_ne_top hC) (top_le_iff.1 this)

/-- **A priori bounds plus transfer give a parameter realization.** -/
theorem parameterRealization_of_transfer (T : ParaTransfer B ℓ D) (R : RingBudgetData B ℓ) (hLL : R.toBudget.LinearLossControl)
    (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c b) :=
  MLC.Research.ConnectedNest.nonempty_parameterRealization D
    (T.divergentModuli_of_transfer (R.tsum_ringModAB_eq_top hLL)) b

/-- **Uniform bounds on the rings plus transfer give a parameter realization.** For a compactly nested chain of
critical pieces through the critical point, with `0` in every domain, the only inputs are the uniform lower bound
`η` on the moduli of the rings (a priori bounds) and the transfer to a parameter nest `D`. -/
theorem parameterRealization_of_eta (T : ParaTransfer B ℓ D)
    (hnest : ∀ n, closure (B.piece (ℓ (n + 1)) 0) ⊆ B.piece (ℓ n) 0) (h0 : ∀ n, (0 : ℂ) ∈ B.domain n)
    (hη : ∃ η > (0 : ℝ), ∀ n, η ≤ B.ringModulus ℓ (n + 1)) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c b) :=
  T.parameterRealization_of_transfer (RingBudgetData.univalentOfNested hnest h0)
    ((RingBudgetData.univalentOfNested_linearLoss_iff hnest h0).2 hη) b

end ParaTransfer

/-- **The candidate system of chains with a transfer.** A parameter `c` is admissible with the budget `b` if there is
a ray datum at `c`, a chain of critical pieces `ℓ` with a budget `R` on its rings (`R.toBudget = b`), and a
parameter nest `D` in the Mandelbrot set with the transfer of the moduli. -/
def chainSystem : MLC.Research.CandidateSystem where
  admissible c b := ∃ (ψ : ℂ → ℂ) (h : IsInvBottcher c ψ) (d : RayData c ψ) (ρ : ℝ) (hρ : 0 < ρ) (ℓ : ℕ → ℕ)
    (R : RingBudgetData (d.toBase h hρ) ℓ) (D : MLC.Research.ConnectedNest MandelbrotSet c),
    Nonempty (ParaTransfer (d.toBase h hρ) ℓ D) ∧ R.toBudget = b

/-- **The realization half of Problem 4.3 holds for `chainSystem`.** Every admissible parameter of the system of
chains with a transfer, whose budget has linear loss control, has a `ParameterRealization`. What remains open is
the coverage: that every parameter of the boundary of the Mandelbrot set is admissible with such a budget. -/
theorem chainSystem_realization : chainSystem.Realization := by
  intro c _ b hadm hLL
  obtain ⟨ψ, h, d, ρ, hρ, ℓ, R, D, ⟨T⟩, rfl⟩ := hadm
  exact T.parameterRealization_of_transfer R hLL _

end

end MLC.Quadratic
