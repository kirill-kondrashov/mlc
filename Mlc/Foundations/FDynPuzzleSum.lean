import Mlc.Foundations.FDynPuzzleMod
import Mlc.Foundations.FQcRingSum
import Mlc.Foundations.FQcJoinBound
import Mlc.Foundations.FQcJoinLower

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

/-- The closure of a depth-`0` piece is bounded: it lies in the sublevel set of the Green
function. -/
lemma isBounded_closure_piece_zero (y : ℂ) : Bornology.IsBounded (closure (B.piece 0 y)) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ))
    (r := max (48 * (1 + ‖c‖)) (Real.exp B.ρ + 1))).subset ?_
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  have hz' := B.piece_subset_domain 0 y hz
  rw [domain_zero] at hz'
  exact mem_closedBall_zero_iff.2 (norm_le_of_green_le c (le_of_lt hz'.1))

/-- The pieces of the nest are bounded. -/
lemma isBounded_piece (n : ℕ) (y : ℂ) : Bornology.IsBounded (B.piece n y) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℂ))
    (r := max (48 * (1 + ‖c‖)) (Real.exp B.ρ + 1))).subset (fun z hz => ?_)
  have hz' := B.mem_domain_of_le (Nat.zero_le n) (B.piece_subset_domain n y hz)
  rw [domain_zero] at hz'
  exact mem_closedBall_zero_iff.2 (norm_le_of_green_le c (le_of_lt hz'.1))

/-- **A ring of compactly nested pieces has a positive modulus.** -/
theorem ringMod_pos {n : ℕ} {y : ℂ} (hnest : closure (B.piece (n + 1) y) ⊆ B.piece n y) :
    0 < B.ringMod n y :=
  MLC.Foundations.Qc.extLength_join_pos (B.isOpen_piece (n + 1) y) (B.isOpen_piece n y) hnest
    (B.isBounded_piece n y)

end PuzzleBase

/-- **A ring of the puzzle has a positive modulus** (stage S3, conditional route). Over a ray
datum `d`: if `y` lies in the domain of depth `n + 1` and the closure of the depth-`1` piece around
`f^n y` misses the rays, the ring `P_n(y) ∖ P_{n+1}(y)` has a positive modulus. -/
theorem puzzle_ring_modulus_pos {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ)
    {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ} {y : ℂ} (hy : y ∈ (d.toBase h hρ).domain (n + 1))
    (hint : closure ((d.toBase h hρ).piece 1 ((fc c)^[n] y)) ∩ d.Γ = ∅) :
    0 < (d.toBase h hρ).ringMod n y :=
  (d.toBase h hρ).ringMod_pos ((d.toBase h hρ).closure_piece_succ_subset hy hint)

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

/-- **Divergent moduli shrink the nest** (stage S3, conditional route; the shrinking half of
Yoccoz's argument). Over a ray datum `d`: if `y` lies in every domain, the closures of the depth-`1`
pieces around the orbit points `f^j y` miss the rays `Γ`, and the moduli of the rings
`P_j(y) ∖ P_{j+1}(y)` have divergent sum, then every connected subset of `⋂ P_j(y)` has at most one
point. -/
theorem puzzle_shrinks_of_divergent_moduli {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {y : ℂ} (hy : ∀ N, y ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] y)) ∩ d.Γ = ∅)
    (hdiv : ∑' j, (d.toBase h hρ).ringMod j y = ⊤) {E : Set ℂ} (hE : IsPreconnected E)
    (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j y) : E.Subsingleton :=
  MLC.Foundations.Qc.subsingleton_of_tsum_ring_eq_top (P := fun j => (d.toBase h hρ).piece j y)
    (fun j => (d.toBase h hρ).isOpen_piece j y)
    (fun j => (d.toBase h hρ).closure_piece_succ_subset (hy (j + 1)) (hint j))
    ((d.toBase h hρ).isBounded_closure_piece_zero y) hdiv hE hEP

end

end MLC.Quadratic
