import Mlc.Foundations.FDynRingBudget
import Mlc.Foundations.FQcJoinBound
import Mlc.Foundations.FQcJoinLower

/-!
# The rings of a chain have finite positive moduli

For a chain of critical pieces `P_{ℓ n}(0)` that are compactly nested (`closure P_{ℓ(n+1)}(0) ⊆ P_{ℓ n}(0)`) and
whose centre `0` lies in every domain (the critical orbit never meets the rays `Γ`), each ring has a positive
and finite modulus:

* `PuzzleBase.ringModAB_pos`: `0 < mod (closure P_a(y) ∖ P_b(y))` as soon as `closure P_b(y) ⊆ P_a(y)`
  (`extLength_join_pos`, the pieces being bounded and open).
* `PuzzleBase.ringModAB_ne_top`: if moreover `y ∈ P_b(y)`, then `mod ≠ ∞`: the inner piece is open, so it
  contains a small segment around `y`, and `extLength_join_le_of_continuum` bounds the modulus above.
* `RingBudgetData.univalentOfNested`: the budget of the univalent chain without the two technical fields:
  they are proved from the nesting. The only remaining content of linear loss control for it is the uniform lower
  bound `η ≤ mod` (`univalentOfNested_linearLoss_iff`), i.e. the a priori bounds themselves.

By hand: this removes the finiteness and positivity from the list of open inputs of Problem 4.3 on the dynamical
side. No improvement on the literature.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

namespace PuzzleBase

variable (B : PuzzleBase c)

/-- **A ring of compactly nested pieces has a positive modulus.** -/
theorem ringModAB_pos {a b : ℕ} {y : ℂ} (hnest : closure (B.piece b y) ⊆ B.piece a y) :
    0 < B.ringModAB a b y :=
  MLC.Foundations.Qc.extLength_join_pos (B.isOpen_piece b y) (B.isOpen_piece a y) hnest
    (B.isBounded_piece a y)

/-- **A ring around a piece through its centre has a finite modulus.** -/
theorem ringModAB_ne_top {a b : ℕ} {y : ℂ} (hnest : closure (B.piece b y) ⊆ B.piece a y)
    (hy : y ∈ B.piece b y) : B.ringModAB a b y ≠ ⊤ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (B.isOpen_piece b y) y hy
  obtain ⟨R₀, hR₀⟩ := (B.isBounded_piece a y).closure.subset_ball y
  set D : ℝ := r / 2 with hD
  have hDpos : 0 < D := by positivity
  set R : ℝ := max R₀ (D + 1) with hR
  have hcl : closure (B.piece a y) ⊆ ball y R := hR₀.trans (ball_subset_ball (le_max_left _ _))
  have hDR : D < R := lt_max_of_lt_right (by linarith)
  have hq : y + (D : ℂ) ∈ closedBall y D := by
    rw [mem_closedBall, dist_eq_norm]; simp [abs_of_pos hDpos]
  have hE : closedBall y D ⊆ B.piece b y := fun z hz =>
    hball (lt_of_le_of_lt (mem_closedBall.1 hz) (by rw [hD]; linarith))
  have hbd := MLC.Foundations.Qc.extLength_join_le_of_continuum (Pin := B.piece b y)
    (Pout := B.piece a y) (E := closedBall y D) (p := y) (q := y + (D : ℂ)) (R := R) (D := D)
    (B.isOpen_piece b y) (B.isOpen_piece a y) hnest hcl (convex_closedBall y D).isPreconnected hE
    (mem_closedBall_self hDpos.le) hq hDpos (by rw [dist_eq_norm]; simp [abs_of_pos hDpos]) hDR
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbd

end PuzzleBase

namespace RingBudgetData

variable {B : PuzzleBase c} {ℓ : ℕ → ℕ}

/-- **The univalent budget of a compactly nested chain through the critical point.** Its finiteness and positivity
fields are proved. -/
def univalentOfNested (hnest : ∀ n, closure (B.piece (ℓ (n + 1)) 0) ⊆ B.piece (ℓ n) 0)
    (h0 : ∀ n, (0 : ℂ) ∈ B.domain n) : RingBudgetData B ℓ :=
  univalent
    (fun n => ENNReal.toReal_pos (B.ringModAB_pos (hnest n)).ne'
      (B.ringModAB_ne_top (hnest n) (B.mem_piece_self (h0 _))))
    (fun n => B.ringModAB_ne_top (hnest n) (B.mem_piece_self (h0 _)))

/-- **Linear loss control of the nested univalent chain is exactly the uniform lower bound on the ring
moduli**, with nothing else to check. -/
theorem univalentOfNested_linearLoss_iff (hnest : ∀ n, closure (B.piece (ℓ (n + 1)) 0) ⊆ B.piece (ℓ n) 0)
    (h0 : ∀ n, (0 : ℂ) ∈ B.domain n) :
    (univalentOfNested hnest h0).toBudget.LinearLossControl ↔
      ∃ η > (0 : ℝ), ∀ n, η ≤ B.ringModulus ℓ (n + 1) :=
  apriori_iff_linearLoss _ _

end RingBudgetData

end

end MLC.Quadratic
