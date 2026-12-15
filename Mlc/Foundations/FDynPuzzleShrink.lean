import Mlc.Foundations.FDynPuzzleUniform

/-!
# The pieces around a non-recurrent point shrink

If the forward orbit of `y` never enters the piece `P_m(c)` of the critical value, every step of the
orbit is univalent (the critical value avoids `P_{m+k}(f^{i+1} y)`), so by the tenth and eleventh
bricks every ring `P_j(y) ∖ P_{j+1}(y)`, `j > m`, has modulus at least a fixed `δ > 0`: the moduli
add up to `+∞`, and by the eighth brick no connected subset of `⋂ P_j(y)` has two points.

This is the first case of the Yoccoz argument, the one that needs no combinatorics of returns.
Over a ray datum: the interior condition (the closures of the depth-`1` pieces around the orbit
points miss the rays) and the count of the depth-`0` pieces are hypotheses.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- The pieces of larger depth are contained in the pieces of smaller depth. -/
lemma piece_add_subset (a : ℕ) {k : ℕ} {z : ℂ} (hz : z ∈ B.domain (a + k)) :
    B.piece (a + k) z ⊆ B.piece a z := by
  induction k with
  | zero => exact subset_rfl
  | succ k ih =>
    exact (B.piece_succ_subset hz).trans (ih (B.domain_succ_subset _ hz))

end PuzzleBase

/-- **The pieces around a non-recurrent point shrink** (stage S3, conditional route; the first case
of Yoccoz's argument). Over a ray datum `d`, suppose that finitely many pieces have depth `0`,
that `y` lies in every domain, that the closures of the depth-`1` pieces around the orbit points
miss the rays, and that the orbit of `y` never enters the piece `P_m(c)` of the critical value
`c` (`c ∉ P_m(f^{i+1} y)` for all `i`). Then every connected subset of `⋂ P_j(y)` has at most one
point. -/
theorem puzzle_shrinks_of_nonrecurrent {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (Set.range fun x : (d.toBase h hρ).domain 0 => (d.toBase h hρ).piece 0 x).Finite)
    {y : ℂ} (hy : ∀ N, y ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] y)) ∩ d.Γ = ∅) {m : ℕ}
    (hnr : ∀ i, c ∉ (d.toBase h hρ).piece m ((fc c)^[i + 1] y)) {E : Set ℂ}
    (hE : IsPreconnected E) (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j y) : E.Subsingleton := by
  set B := d.toBase h hρ with hB
  have hdom : ∀ a N, (fc c)^[N] y ∈ B.domain a := fun a N =>
    PuzzleBase.iterate_mem_domain (a := a) (i := N) (hy _)
  obtain ⟨δ, hδ, hδN⟩ := puzzle_ring_modulus_orbit_definite_of_zero h hc d hρ h0 (n := m)
    (S := {z | ∃ N, z = (fc c)^[N] y}) (by rintro _ ⟨N, rfl⟩; exact hdom _ _)
    (by
      rintro _ ⟨N, rfl⟩
      refine B.closure_piece_succ_subset (hdom _ _) ?_
      rw [← Function.iterate_add_apply]
      exact hint _)
  have hlow : ∀ N, δ ≤ B.ringMod (m + N + 1) y := by
    intro N
    have hO : OrbitGood h d hρ m N y ∅ := by
      refine ⟨fun i k _ hi => absurd hi (Finset.notMem_empty i), fun i k hik _ => ?_⟩
      have hz : (fc c)^[i + 1] y ∈ B.domain (m + k) := hdom _ _
      refine ⟨fun hcm => hnr i (B.piece_add_subset m hz (by
        rwa [Function.iterate_succ_apply'])), ?_, ?_⟩
      · rw [← Function.iterate_add_apply]; exact hint _
      · rw [← Function.iterate_add_apply]; exact hint _
    have := hδN N y ∅ (hy _) (Finset.empty_subset _) hO ⟨N, rfl⟩
    simpa using this
  have hdiv : ∑' j, B.ringMod j y = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = ∑' k : ℕ, δ := (ENNReal.tsum_const_eq_top_of_ne_zero hδ.ne').symm
      _ ≤ ∑' k : ℕ, B.ringMod (m + k + 1) y := ENNReal.tsum_le_tsum hlow
      _ ≤ ∑' j, B.ringMod j y :=
          ENNReal.tsum_comp_le_tsum_of_injective (f := fun k => m + k + 1)
            (fun a b hab => by simpa using hab) (fun j => B.ringMod j y)
  exact puzzle_shrinks_of_divergent_moduli h d hρ hy (fun j => hint j) hdiv hE hEP

end

end MLC.Quadratic
