import Mlc.Foundations.FDynVirtualChain
import Mlc.Foundations.FDynPuzzleSum
import Mlc.Foundations.FDynPuzzleRingAB
import Mlc.Foundations.FDynPuzzleNested
import Mlc.Foundations.FDynPuzzleUniform

/-!
# The moduli of the rings of a chain of virtual returns

Along a chain of nested critical pieces `P_{ℓ 0}(0) ⊇ P_{ℓ 1}(0) ⊇ …`, the ring between consecutive
levels is `closure P_{ℓ i}(0) ∖ P_{ℓ(i+1)}(0)`, with modulus `ringModAB (ℓ i) (ℓ (i+1)) 0`.

* `ringModAB_chain_sum_le`: if the levels are compactly nested, the moduli add up to at most the
  modulus of the total ring (the series law of Grötzsch, for any nest of puzzle pieces).
* `chain_shrinks_of_divergent`: if the moduli of the chain add up to `∞`, every connected subset of
  the intersection of the critical pieces `⋂ P_{ℓ i}(0)` is a point.
* `branch_noncritical`, `virtual_sheet_ring_modulus`: a branch of the return map to `P_m(0)` is
  univalent when the critical orbit does not return, and pulling the critical ring
  `P_{n+1}(0) ∖ P_{n+2}(0)` back by a branch (return time `j`, landing in `P_{n+2}(0)`) gives a ring
  of depth `n + j + 1` around the sheet with at least the same modulus.

By hand: the sum law is the cheap half of Yoccoz's argument. The lower bound of the sheet rings is the
Poincaré-type input of a virtual return; a *uniform* lower bound for the rings of the chain itself
(which is what makes the sum diverge) is the open input of Problem 4.4 and is not proved here.
-/

open Complex Filter Topology Set MeasureTheory
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- **The Grötzsch sum along a chain of critical pieces.** For depths `ℓ` with
`closure P_{ℓ(j+1)}(y) ⊆ P_{ℓ j}(y)` for `j < N`, the moduli of the rings between consecutive levels
add up to at most the modulus of the total ring. -/
theorem ringModAB_chain_sum_le {ℓ : ℕ → ℕ} {N : ℕ} {y : ℂ}
    (hnest : ∀ j < N, closure (B.piece (ℓ (j + 1)) y) ⊆ B.piece (ℓ j) y) :
    ∑ j ∈ Finset.range N, B.ringModAB (ℓ j) (ℓ (j + 1)) y ≤
      MLC.Research.extLength volume (MLC.Foundations.Qc.joinFamilyMeasures
        (closure (B.piece (ℓ 0) y) \ B.piece (ℓ N) y) (frontier (B.piece (ℓ N) y))
        (frontier (B.piece (ℓ 0) y))) :=
  by
  have := MLC.Foundations.Qc.extLength_ring_sum_le (P := fun j => B.piece (ℓ j) y) (N := N)
    (fun j _ => B.isOpen_piece (ℓ j) y) hnest
  simpa only [ringModAB, ringAB] using this

/-- **A chain with divergent moduli shrinks to points.** If the critical pieces of the depths `ℓ j` are
compactly nested and the moduli of the rings between consecutive levels add up to `∞`, every
connected subset of `⋂ P_{ℓ j}(y)` has at most one point. -/
theorem chain_shrinks_of_divergent {ℓ : ℕ → ℕ} {y : ℂ}
    (hnest : ∀ j, closure (B.piece (ℓ (j + 1)) y) ⊆ B.piece (ℓ j) y)
    (hdiv : ∑' j, B.ringModAB (ℓ j) (ℓ (j + 1)) y = ⊤) {E : Set ℂ} (hE : IsPreconnected E)
    (hEP : ∀ j, E ⊆ B.piece (ℓ j) y) : E.Subsingleton :=
  MLC.Foundations.Qc.subsingleton_of_tsum_ring_eq_top (P := fun j => B.piece (ℓ j) y)
    (fun j => B.isOpen_piece (ℓ j) y) hnest (B.isBounded_piece (ℓ 0) y).closure hdiv hE hEP

end PuzzleBase

/-- **The orbit of a non-central branch is non-critical.** For a branch `P_{m+j}(z)` of the first return
to `P_m(0)` not containing `0`, and any depth `n ≥ m`, the orbit steps `z, f z, …, f^j z` are all
univalent at depth `n`. -/
lemma branch_orbitSteps {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) {m n j : ℕ} {z : ℂ} (hn : m ≤ n) (hz : (d.toBase h hρ).ReturnsAt m 0 z j)
    (h0 : (0 : ℂ) ∉ (d.toBase h hρ).piece (m + j) z) : OrbitSteps h d hρ n j z ∅ := by
  set B := d.toBase h hρ with hB
  refine ⟨fun i k _ hi => absurd hi (by simp), fun i k hik _ hcrit => ?_⟩
  have hw : (fc c)^[i] z ∈ B.piece (n + k + 1) 0 := (B.critical_value_mem_piece_iff).1 hcrit
  have hdom0 : (0 : ℂ) ∈ B.domain (n + k + 1) := B.mem_domain_of_mem_piece hw
  have hsub : B.piece (n + k + 1) 0 ⊆ B.piece m 0 := B.piece_subset_of_le (by omega) hdom0
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · -- `z ∈ P_{n+j}(0)`, so `0 ∈ P_{n+j}(z) ⊆ P_{m+j}(z)`
    have hk : n + k + 1 = n + j := by omega
    rw [hk] at hw hdom0
    have hzp : z ∈ B.piece (n + j) 0 := by simpa using hw
    have h1 : (0 : ℂ) ∈ B.piece (n + j) z := by
      rw [B.piece_eq_of_mem hzp]; exact B.mem_piece_self hdom0
    exact h0 (B.piece_subset_of_le (by omega) (B.mem_domain_of_mem_piece h1) h1)
  · exact hz.2.2.2 i hi0 (by omega) (hsub hw)

/-- **The sheets of a virtual return over a thick critical ring are thick.** Over a ray datum `d`, let
the critical orbit not return to `P_m(0)`, let `P_{m+j}(z)` be a branch of the first return map to
`P_m(0)`, and let `n ≥ m` with the rings of depths `n + j`, `n + j + 1` around `z` genuine annuli. If the
image `f^j z` lies in `P_{n+2}(0)`, then
`mod(P_{n+1}(0) ∖ P_{n+2}(0)) ≤ mod(P_{n+j+1}(z) ∖ P_{n+j+2}(z))`:
the univalent pull-back of the critical ring does not lose modulus. -/
theorem virtual_sheet_ring_modulus {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {m n j : ℕ} {z : ℂ}
    (hn : m ≤ n) (hnr : (d.toBase h hρ).NonReturning m) (hz : (d.toBase h hρ).ReturnsAt m 0 z j)
    (hy : z ∈ (d.toBase h hρ).domain (n + j + 2))
    (hn0 : (d.toBase h hρ).NestedAt (n + j) z) (hn1 : (d.toBase h hρ).NestedAt (n + j + 1) z)
    (hv : (fc c)^[j] z ∈ (d.toBase h hρ).piece (n + 2) 0) :
    (d.toBase h hρ).ringMod (n + 1) 0 ≤ (d.toBase h hρ).ringMod (n + j + 1) z := by
  set B := d.toBase h hρ with hB
  have h0 : (0 : ℂ) ∉ B.piece (m + j) z := fun h0 =>
    hnr j hz.1 (hz.const h0).2.2.1
  have hO := branch_orbitSteps h d hρ hn hz h0
  have horb := puzzle_ring_modulus_orbit_nested h hc d hρ (n := n) (N := j) (y := z) hy
    (C := ∅) (by simp) hO hn0 hn1
  have hdomN : (fc c)^[j] z ∈ B.domain (n + 2) := B.piece_subset_domain _ _ hv
  have hdom0 : (0 : ℂ) ∈ B.domain (n + 2) := B.mem_domain_of_mem_piece hv
  have hcong : B.ringMod (n + 1) ((fc c)^[j] z) = B.ringMod (n + 1) 0 :=
    B.ringMod_congr hdomN hdom0 (B.piece_eq_of_mem hv)
  rw [hcong, Finset.card_empty, pow_zero, one_mul] at horb
  exact horb

end

end MLC.Quadratic
