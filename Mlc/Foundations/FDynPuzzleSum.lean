import Mlc.Foundations.FDynPuzzleMod
import Mlc.Foundations.FQcRingSum

/-!
# The Grötzsch sum of the puzzle rings

The moduli `ringMod j y` of the rings `closure P_j(y) ∖ P_{j+1}(y)` of a nest of puzzle pieces
add up to at most the modulus of the total ring `closure P₀(y) ∖ P_N(y)`
(`PuzzleBase.ringMod_sum_le`, from `extLength_ring_sum_le`), once the pieces are nested compactly.
Over a ray datum, compact nesting holds as soon as the closures of the depth-`1` pieces around
the orbit points `f^j y` (`j < N`) miss the rays (`puzzle_ring_modulus_sum`).

Together with `puzzle_ring_modulus_critical` and `puzzle_ring_modulus_univalent`, the sum of the
moduli of the rings along a nest is bounded by the modulus of the whole ring, and each term is
transported by `f` with the factor `1` or `2`: the two sides of the Yoccoz inequality.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- A point of the domain of depth `n` is in the domains of smaller depths. -/
lemma mem_domain_of_le {m n : ℕ} (h : m ≤ n) {y : ℂ} : y ∈ B.domain n → y ∈ B.domain m := by
  induction h with
  | refl => exact id
  | step _ ih => exact fun hy => ih (B.domain_succ_subset _ hy)

/-- **The Grötzsch sum of the rings of a nest of puzzle pieces**: if
`closure P_{j+1}(y) ⊆ P_j(y)` for `j < N`, the moduli of the rings add up to at most the modulus
of the total ring `closure P₀(y) ∖ P_N(y)`. -/
theorem ringMod_sum_le {N : ℕ} {y : ℂ}
    (hnest : ∀ j < N, closure (B.piece (j + 1) y) ⊆ B.piece j y) :
    ∑ j ∈ Finset.range N, B.ringMod j y ≤
      MLC.Research.extLength volume (MLC.Foundations.Qc.joinFamilyMeasures
        (closure (B.piece 0 y) \ B.piece N y) (frontier (B.piece N y))
        (frontier (B.piece 0 y))) :=
  MLC.Foundations.Qc.extLength_ring_sum_le (P := fun j => B.piece j y)
    (fun j _ => B.isOpen_piece j y) hnest

end PuzzleBase

/-- **The moduli of the puzzle rings add up** (stage S3, conditional route). Over a ray datum `d`:
if `y` lies in the domain of depth `N` and the closure of the depth-`1` piece around `f^j y` misses
the rays `Γ` for every `j < N`, then the pieces `P_j(y)` are nested compactly and
`∑_{j<N} mod(P_j(y) ∖ P_{j+1}(y)) ≤ mod(P₀(y) ∖ P_N(y))`, the moduli being extremal lengths of the
joining curves (the series law of Grötzsch). -/
theorem puzzle_ring_modulus_sum {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ)
    {ρ : ℝ} (hρ : 0 < ρ) {N : ℕ} {y : ℂ} (hy : y ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j < N, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] y)) ∩ d.Γ = ∅) :
    ∑ j ∈ Finset.range N, (d.toBase h hρ).ringMod j y ≤
      MLC.Research.extLength volume (MLC.Foundations.Qc.joinFamilyMeasures
        (closure ((d.toBase h hρ).piece 0 y) \ (d.toBase h hρ).piece N y)
        (frontier ((d.toBase h hρ).piece N y)) (frontier ((d.toBase h hρ).piece 0 y))) :=
  (d.toBase h hρ).ringMod_sum_le fun j hj =>
    (d.toBase h hρ).closure_piece_succ_subset
      ((d.toBase h hρ).mem_domain_of_le (Nat.succ_le_of_lt hj) hy) (hint j hj)

end

end MLC.Quadratic
