import Mlc.Foundations.FDynVirtualRing
import Mlc.Research.ReturnBudget

/-!
# The return budget of a chain of virtual returns

The parameter-side programme (`MLC.Research.CandidateSystem.Realization`, Problem 4.3) is stated with a
`ReturnBudget`: sequences `degree, distortion, collar, attenuation, injection, modulus` with
`attenuation n * modulus n + injection n ≤ modulus (n+1)`. Nothing in the dynamical plane was attached to it. Here the
`modulus` of a budget is made the modulus of the ring between consecutive levels of a chain of critical pieces.

* `RingBudgetData B ℓ`: sequences `degree, distortion, collar, attenuation` with the budget inequality for the
  moduli `ringModulus n = mod (closure P_{ℓ n}(0) ∖ P_{ℓ(n+1)}(0))`, which are assumed finite. The inequality is the
  covering/Koebe input of a return; it is a field, not proved.
* `RingBudgetData.toBudget`: the `ReturnBudget` of the chain.
* `RingBudgetData.chain_shrinks_of_linearLoss`: if the budget has linear loss control, and the pieces of the chain
  are compactly nested, every connected subset of `⋂ P_{ℓ n}(0)` is a point. (Linear loss control makes the costs
  `modulus (n+1) / distortion n` add up to `∞`; they are bounded by the moduli, which therefore add up to `∞`
  too, and `chain_shrinks_of_divergent` applies.)
* `RingBudgetData.univalent`: the budget of a chain of univalent returns (degree `1`, distortion `1`, attenuation `0`,
  collar the next modulus); `apriori_iff_linearLoss`: for it, linear loss control is exactly a uniform lower bound
  on the moduli of the rings: the a priori bounds.

By hand: this attaches the a priori bounds of the dynamical plane to the interface of the parameter-side
programme. The uniform lower bound itself (Problem 4.3 for the chain) and the realization by parameter pieces are
not proved. No improvement on the literature.
-/

open Complex Filter Topology Set MeasureTheory
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- The real modulus of the ring between levels `ℓ n` and `ℓ (n+1)` of the chain of critical pieces. -/
def PuzzleBase.ringModulus (B : PuzzleBase c) (ℓ : ℕ → ℕ) (n : ℕ) : ℝ :=
  (B.ringModAB (ℓ n) (ℓ (n + 1)) 0).toReal

/-- **A return budget on the rings of a chain.** -/
structure RingBudgetData (B : PuzzleBase c) (ℓ : ℕ → ℕ) where
  degree : ℕ → ℝ
  distortion : ℕ → ℝ
  collar : ℕ → ℝ
  attenuation : ℕ → ℝ
  degree_pos : ∀ n, 0 < degree n
  distortion_ge_one : ∀ n, 1 ≤ distortion n
  collar_pos : ∀ n, 0 < collar n
  attenuation_nonneg : ∀ n, 0 ≤ attenuation n
  finite : ∀ n, B.ringModAB (ℓ n) (ℓ (n + 1)) 0 ≠ ⊤
  step : ∀ n, attenuation n * B.ringModulus ℓ n + collar n / degree n ≤ B.ringModulus ℓ (n + 1)

namespace RingBudgetData

variable {B : PuzzleBase c} {ℓ : ℕ → ℕ} (D : RingBudgetData B ℓ)

/-- The `ReturnBudget` of the chain. -/
def toBudget : MLC.Research.ReturnBudget where
  degree := D.degree
  distortion := D.distortion
  collar := D.collar
  attenuation := D.attenuation
  injection := fun n => D.collar n / D.degree n
  modulus := B.ringModulus ℓ
  degree_pos := D.degree_pos
  distortion_ge_one := D.distortion_ge_one
  collar_pos := D.collar_pos
  attenuation_nonneg := D.attenuation_nonneg
  initial_nonneg := ENNReal.toReal_nonneg
  injection_ge := fun _ => le_rfl
  step := D.step

/-- **Linear loss control makes the moduli of the rings of the chain add up to `∞`.** -/
theorem tsum_ringModAB_eq_top (hLL : D.toBudget.LinearLossControl) :
    ∑' j, B.ringModAB (ℓ j) (ℓ (j + 1)) 0 = ⊤ := by
  have hun := D.toBudget.unbounded_of_linearLossControl hLL
  by_contra hne
  set T : ℝ := (∑' j, B.ringModAB (ℓ j) (ℓ (j + 1)) 0).toReal with hT
  have hfin : ∀ N, (∑ j ∈ Finset.range N, B.ringModulus ℓ j) ≤ T := by
    intro N
    have h1 : ∑ j ∈ Finset.range N, B.ringModAB (ℓ j) (ℓ (j + 1)) 0 ≤
        ∑' j, B.ringModAB (ℓ j) (ℓ (j + 1)) 0 := ENNReal.sum_le_tsum _
    have h2 := ENNReal.toReal_mono hne h1
    rwa [ENNReal.toReal_sum (fun j _ => D.finite j)] at h2
  obtain ⟨n, hn⟩ := hun T
  have hcost : ∀ j, D.toBudget.cost j ≤ B.ringModulus ℓ (j + 1) := fun j => by
    show B.ringModulus ℓ (j + 1) / D.distortion j ≤ _
    exact div_le_self ENNReal.toReal_nonneg (D.distortion_ge_one j)
  have h3 : ∑ j ∈ Finset.range n, D.toBudget.cost j ≤ ∑ j ∈ Finset.range n, B.ringModulus ℓ (j + 1) :=
    Finset.sum_le_sum fun j _ => hcost j
  have h4 := hfin (n + 1)
  rw [Finset.sum_range_succ'] at h4
  have h5 : 0 ≤ B.ringModulus ℓ 0 := ENNReal.toReal_nonneg
  linarith

/-- **A chain with linear loss control shrinks to points.** -/
theorem chain_shrinks_of_linearLoss (hLL : D.toBudget.LinearLossControl)
    (hnest : ∀ j, closure (B.piece (ℓ (j + 1)) 0) ⊆ B.piece (ℓ j) 0) {E : Set ℂ}
    (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ B.piece (ℓ j) 0) : E.Subsingleton :=
  B.chain_shrinks_of_divergent hnest (D.tsum_ringModAB_eq_top hLL) hE hEP

/-- **The budget of a chain of univalent returns**: degree `1`, distortion `1`, attenuation `0`, and the collar of
level `n` is the modulus of the next ring. -/
def univalent (hpos : ∀ n, 0 < B.ringModulus ℓ n) (hfin : ∀ n, B.ringModAB (ℓ n) (ℓ (n + 1)) 0 ≠ ⊤) :
    RingBudgetData B ℓ where
  degree := fun _ => 1
  distortion := fun _ => 1
  collar := fun n => B.ringModulus ℓ (n + 1)
  attenuation := fun _ => 0
  degree_pos := fun _ => one_pos
  distortion_ge_one := fun _ => le_rfl
  collar_pos := fun n => hpos (n + 1)
  attenuation_nonneg := fun _ => le_rfl
  finite := hfin
  step := fun n => by simp

/-- **A priori bounds are linear loss control, for univalent returns.** The budget of a univalent chain has linear
loss control exactly when the moduli of the rings are bounded below by a positive constant. -/
theorem apriori_iff_linearLoss (hpos : ∀ n, 0 < B.ringModulus ℓ n)
    (hfin : ∀ n, B.ringModAB (ℓ n) (ℓ (n + 1)) 0 ≠ ⊤) :
    (univalent hpos hfin).toBudget.LinearLossControl ↔ ∃ η > (0 : ℝ), ∀ n, η ≤ B.ringModulus ℓ (n + 1) := by
  constructor
  · rintro ⟨η, hη, C, hC, hc, -⟩
    exact ⟨η, hη, hc⟩
  · rintro ⟨η, hη, hb⟩
    refine ⟨η, hη, 1, one_pos, hb, fun n => ?_⟩
    show (1 : ℝ) * 1 ≤ 1 * (n + 1)
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith

/-- **A priori bounds make a univalent chain shrink to points.** -/
theorem chain_shrinks_of_apriori (hpos : ∀ n, 0 < B.ringModulus ℓ n)
    (hfin : ∀ n, B.ringModAB (ℓ n) (ℓ (n + 1)) 0 ≠ ⊤) (hη : ∃ η > (0 : ℝ), ∀ n, η ≤ B.ringModulus ℓ (n + 1))
    (hnest : ∀ j, closure (B.piece (ℓ (j + 1)) 0) ⊆ B.piece (ℓ j) 0) {E : Set ℂ}
    (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ B.piece (ℓ j) 0) : E.Subsingleton :=
  (univalent hpos hfin).chain_shrinks_of_linearLoss ((apriori_iff_linearLoss hpos hfin).2 hη) hnest hE hEP

end RingBudgetData

end

end MLC.Quadratic
