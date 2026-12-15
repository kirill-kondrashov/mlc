import Mlc.Foundations.FDynPuzzleShrink

/-!
# A shrinking criterion from the good orbit lengths

The tenth and eleventh bricks give `mod_{n+N+1}(y) ≥ δ / 2^{|C_N|}` for every orbit length `N`
whose steps are good (`OrbitGood`), with `C_N` the set of critical steps and `δ > 0` independent of
`N`. The orbit lengths `N` for which this holds may be a proper subset `G` of `ℕ` (the others
meet a step in which the critical value lies in the ring itself), and `|C_N|` may grow. The moduli
`mod_{n+N+1}(y)` add up to `+∞` as soon as `∑_{N ∈ G} 2^{-|C_N|} = +∞`, which by the eighth brick
leaves no connected subset with two points in `⋂ P_j(y)`.

For a non-recurrent point `G = ℕ` and `C_N = ∅` (twelfth brick); for a slowly recurrent point the
condition is a statement about how many returns of the orbit to the neighbourhoods of the critical
value are still active at time `N`.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

/-- **The pieces around `y` shrink when the good orbit lengths are numerous enough** (stage S3,
conditional route). Over a ray datum `d` with finitely many pieces of depth `0`: let `y` lie in every
domain, let the closures of the depth-`1` pieces around the orbit points miss the rays, and let `G`
be a set of orbit lengths `N` for which the orbit `y, …, f^N y` has good steps with the set of
critical steps `C N` (`OrbitGood`). If `∑_{N ∈ G} 2^{-|C N|} = +∞`, every connected subset of
`⋂ P_j(y)` has at most one point. -/
theorem puzzle_shrinks_of_good_orbits {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (Set.range fun x : (d.toBase h hρ).domain 0 => (d.toBase h hρ).piece 0 x).Finite)
    {y : ℂ} (hy : ∀ N, y ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] y)) ∩ d.Γ = ∅) {n : ℕ}
    {G : Set ℕ} {C : ℕ → Finset ℕ} (hC : ∀ N ∈ G, C N ⊆ Finset.range N)
    (hO : ∀ N ∈ G, OrbitGood h d hρ n N y (C N))
    (hdiv : ∑' N : G, ((2 : ℝ≥0∞) ^ (C N).card)⁻¹ = ⊤) {E : Set ℂ} (hE : IsPreconnected E)
    (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j y) : E.Subsingleton := by
  set B := d.toBase h hρ with hB
  have hdom : ∀ a N, (fc c)^[N] y ∈ B.domain a := fun a N =>
    PuzzleBase.iterate_mem_domain (a := a) (i := N) (hy _)
  obtain ⟨δ, hδ, hδN⟩ := puzzle_ring_modulus_orbit_definite_of_zero h hc d hρ h0 (n := n)
    (S := {z | ∃ N, z = (fc c)^[N] y}) (by rintro _ ⟨N, rfl⟩; exact hdom _ _)
    (by
      rintro _ ⟨N, rfl⟩
      refine B.closure_piece_succ_subset (hdom _ _) ?_
      rw [← Function.iterate_add_apply]
      exact hint _)
  have hlow : ∀ N : G, δ * ((2 : ℝ≥0∞) ^ (C N).card)⁻¹ ≤ B.ringMod (n + N + 1) y := by
    intro N
    have := hδN N y (C N) (hy _) (hC N N.2) (hO N N.2) ⟨N, rfl⟩
    simpa [div_eq_mul_inv] using this
  have hdiv' : ∑' j, B.ringMod j y = ⊤ := by
    refine top_unique ?_
    calc (⊤ : ℝ≥0∞) = δ * ∑' N : G, ((2 : ℝ≥0∞) ^ (C N).card)⁻¹ := by
          rw [hdiv, ENNReal.mul_top hδ.ne']
      _ = ∑' N : G, δ * ((2 : ℝ≥0∞) ^ (C N).card)⁻¹ := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' N : G, B.ringMod (n + N + 1) y := ENNReal.tsum_le_tsum hlow
      _ ≤ ∑' j, B.ringMod j y :=
          ENNReal.tsum_comp_le_tsum_of_injective (f := fun N : G => n + N + 1)
            (fun a b hab => Subtype.ext (by simpa using hab)) (fun j => B.ringMod j y)
  exact puzzle_shrinks_of_divergent_moduli h d hρ hy (fun j => hint j) hdiv' hE hEP

/-! ### The classification of the steps by the closeness of the orbit to the critical value -/

/-- **Gap-free orbit lengths.** The orbit `y, …, f^N y` is gap-free at depth `n` when, at each step
(with `k` steps still to come), the critical value either lies in `P_{n+k+2}(f^{i+1} y)` (a critical
step) or avoids `P_{n+k}(f^{i+1} y)` (a univalent step): the two excluded values `n+k`, `n+k+1`
of the depth to which `f^{i+1} y` follows `c` are the gap. -/
def GapFree {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (n : ℕ) (y : ℂ) (N : ℕ) : Prop :=
  ∀ i k, i + k + 1 = N →
    c ∈ (d.toBase h hρ).piece (n + k + 1 + 1) (fc c ((fc c)^[i] y)) ∨
      c ∉ (d.toBase h hρ).piece (n + k) (fc c ((fc c)^[i] y))

/-- The critical steps of a gap-free orbit length. -/
def critSteps {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (n : ℕ) (y : ℂ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun i =>
    c ∈ (d.toBase h hρ).piece (n + (N - 1 - i) + 1 + 1) (fc c ((fc c)^[i] y))

/-- A gap-free orbit length has good steps. -/
theorem orbitGood_of_gapFree {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ)
    {ρ : ℝ} (hρ : 0 < ρ) {n N : ℕ} {y : ℂ}
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] y)) ∩ d.Γ = ∅)
    (hg : GapFree h d hρ n y N) : OrbitGood h d hρ n N y (critSteps h d hρ n y N) := by
  classical
  have hit : ∀ i a, closure ((d.toBase h hρ).piece 1
      ((fc c)^[a] (fc c ((fc c)^[i] y)))) ∩ d.Γ = ∅ := by
    intro i a
    rw [← Function.iterate_succ_apply' (fc c) i y, ← Function.iterate_add_apply]
    exact hint _
  have hit' : ∀ i a, closure ((d.toBase h hρ).piece 1 ((fc c)^[a] ((fc c)^[i] y))) ∩ d.Γ = ∅ := by
    intro i a
    rw [← Function.iterate_add_apply]
    exact hint _
  refine ⟨fun i k hik hi => ⟨?_, hit i _⟩, fun i k hik hi => ?_⟩
  · simp only [critSteps, Finset.mem_filter] at hi
    have : N - 1 - i = k := by omega
    rw [this] at hi
    exact hi.2
  · have hcr : c ∉ (d.toBase h hρ).piece (n + k) (fc c ((fc c)^[i] y)) := by
      rcases hg i k hik with hc | hc
      · exfalso
        apply hi
        simp only [critSteps, Finset.mem_filter, Finset.mem_range]
        have : N - 1 - i = k := by omega
        exact ⟨by omega, by rw [this]; exact hc⟩
      · exact hc
    exact ⟨hcr, hit' i _, hit' i _⟩

/-- **The pieces around `y` shrink when the gap-free orbit lengths are numerous enough** (stage S3,
conditional route). The criterion of `puzzle_shrinks_of_good_orbits`, with the set of orbit
lengths and the critical steps read off from the position of the critical value in the pieces
around the orbit points: `G = {N | the orbit y, …, f^N y is gap-free}`, `C_N =` the steps with
`c ∈ P_{n+k+2}(f^{i+1} y)`. -/
theorem puzzle_shrinks_of_gapFree {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (Set.range fun x : (d.toBase h hρ).domain 0 => (d.toBase h hρ).piece 0 x).Finite)
    {y : ℂ} (hy : ∀ N, y ∈ (d.toBase h hρ).domain N)
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] y)) ∩ d.Γ = ∅) {n : ℕ}
    (hdiv : ∑' N : {N | GapFree h d hρ n y N},
      ((2 : ℝ≥0∞) ^ (critSteps h d hρ n y N).card)⁻¹ = ⊤) {E : Set ℂ} (hE : IsPreconnected E)
    (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j y) : E.Subsingleton :=
  puzzle_shrinks_of_good_orbits h hc d hρ h0 hy hint (G := {N | GapFree h d hρ n y N})
    (C := critSteps h d hρ n y)
    (fun N _ => by
      intro i hi
      simp only [critSteps, Finset.mem_filter] at hi
      exact hi.1)
    (fun N hN => orbitGood_of_gapFree h d hρ hint hN) hdiv hE hEP

end

end MLC.Quadratic
