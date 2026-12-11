import Mlc.Foundations.FDynPuzzleGood

/-!
# The critical annuli and their children (the tableau of Branner–Hubbard and Yoccoz)

Along the orbit `0 = z₀ ↦ z₁ = c ↦ z₂ ↦ …` of the critical point, the position of a point `z` of the
orbit relative to the critical piece is recorded by the *semi-critical depth*: `z ∈ P_d(0)` exactly
when `d ≤ scd(z)`. The critical value is in `P_k(f z)` exactly when `z ∈ P_{k+1}(0)`
(`critical_value_mem_piece_iff`): the steps of the transport of the modulus (tenth brick), critical
or univalent, are read off from the returns of the orbit to the nested critical pieces.

A *child* of the critical ring `P_{n+1}(0) ∖ P_{n+2}(0)` is the ring `P_{n+N+1}(0) ∖ P_{n+N+2}(0)`
that `f^N` maps to it by an unramified double cover: the orbit is back in `P_{n+2}(0)` at time `N`,
and at the times `0 < i < N` in between it stays out of `P_{n+N-i}(0)`. Then the modulus of the child is at least half that of
the parent (`puzzle_ring_modulus_child`), the inequality on which the counting of the descendants of a
critical annulus rests.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- A point of a piece has its centre in the domain. -/
lemma mem_domain_of_mem_piece {n : ℕ} {x w : ℂ} (hw : w ∈ B.piece n x) : x ∈ B.domain n := by
  by_contra hx
  unfold piece at hw
  rw [connectedComponentIn_eq_empty hx] at hw
  exact hw

/-- `w ∈ P_n(x)` exactly when `x ∈ P_n(w)`. -/
lemma mem_piece_comm {n : ℕ} {x w : ℂ} : w ∈ B.piece n x ↔ x ∈ B.piece n w := by
  have key : ∀ {x w : ℂ}, w ∈ B.piece n x → x ∈ B.piece n w := by
    intro x w hw
    have hx : x ∈ B.domain n := B.mem_domain_of_mem_piece hw
    rw [B.piece_eq_of_mem hw]
    exact B.mem_piece_self hx
  exact ⟨key, key⟩

/-- **The critical value is in `P_k(f x)` exactly when `x` is in `P_{k+1}(0)`**: the piece
`P_{k+1}(0)` is the whole preimage of `P_k(c)`. -/
lemma critical_value_mem_piece_iff {k : ℕ} {x : ℂ} :
    c ∈ B.piece k (fc c x) ↔ x ∈ B.piece (k + 1) 0 := by
  constructor
  · intro hcx
    have hfx : fc c x ∈ B.domain k := B.mem_domain_of_mem_piece hcx
    have hx : x ∈ B.domain (k + 1) := by rw [domain_succ]; exact hfx
    have e := B.piece_succ_eq_preimage hx hcx
    have h0 : (0 : ℂ) ∈ B.piece (k + 1) x := by
      rw [e]
      show fc c 0 ∈ B.piece k (fc c x)
      simpa [fc] using hcx
    exact B.mem_piece_comm.1 h0
  · intro hx
    have h0 : (0 : ℂ) ∈ B.domain (k + 1) := B.mem_domain_of_mem_piece hx
    have hmem : fc c x ∈ fc c '' B.piece (k + 1) 0 := ⟨x, hx, rfl⟩
    rw [B.image_piece_succ h0] at hmem
    have hc0 : fc c 0 = c := by simp [fc]
    rw [hc0] at hmem
    exact B.mem_piece_comm.1 hmem

end PuzzleBase

/-- **A child has at least half the modulus of its parent** (stage S5, conditional route; the
halving of Yoccoz's argument along the critical orbit). Over a ray datum `d`: let the critical point
lie in the domain of depth `n + N + 2`, let the closures of the depth-`1` pieces around the orbit
points of `0` miss the rays, let the orbit be back in `P_{n+2}(0)` at time `N ≥ 1`, and let it stay
out of `P_{n+N-i}(0)` at the times `0 < i < N` in between. Then
`mod(P_{n+1}(0) ∖ P_{n+2}(0)) ≤ 2 · mod(P_{n+N+1}(0) ∖ P_{n+N+2}(0))`:
the only critical step is the first one, `0 ↦ c`. -/
theorem puzzle_ring_modulus_child {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {n N : ℕ} (hN : 1 ≤ N)
    (h0 : (0 : ℂ) ∈ (d.toBase h hρ).domain (n + N + 2))
    (hint : ∀ j, closure ((d.toBase h hρ).piece 1 ((fc c)^[j] 0)) ∩ d.Γ = ∅)
    (hret : (fc c)^[N] 0 ∈ (d.toBase h hρ).piece (n + 2) 0)
    (huni : ∀ i, 0 < i → i < N → (fc c)^[i] 0 ∉ (d.toBase h hρ).piece (n + N - i) 0) :
    (d.toBase h hρ).ringMod (n + 1) 0 ≤ 2 * (d.toBase h hρ).ringMod (n + N + 1) 0 := by
  set B := d.toBase h hρ with hB
  have hO : OrbitGood h d hρ n N 0 {0} := by
    refine ⟨fun i k hik hi => ?_, fun i k hik hi => ?_⟩
    · have hi0 : i = 0 := by simpa using hi
      subst hi0
      have hcN : c ∈ B.domain (n + N + 1) := by
        rw [PuzzleBase.domain_succ] at h0
        simpa [fc] using h0
      have hk : n + k + 1 + 1 = n + N + 1 := by omega
      refine ⟨?_, ?_⟩
      · have : fc c ((fc c)^[0] 0) = c := by simp [fc]
        rw [this, hk]
        exact B.mem_piece_self hcN
      · have := hint (n + k + 1 + 1)
        rwa [Function.iterate_succ_apply] at this
    · have hi0 : 0 < i := by
        rcases Nat.eq_zero_or_pos i with h | h
        · exact absurd (by simp [h]) hi
        · exact h
      have hiN : i < N := by omega
      refine ⟨?_, ?_, ?_⟩
      · intro hcrit
        have := (B.critical_value_mem_piece_iff).1 hcrit
        have hk : n + k + 1 = n + N - i := by omega
        rw [hk] at this
        exact huni i hi0 hiN this
      · rw [← Function.iterate_add_apply]
        exact hint _
      · rw [← Function.iterate_add_apply]
        exact hint _
  have hC : ({0} : Finset ℕ) ⊆ Finset.range N := by
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    simp [hi0]
    omega
  have horb := puzzle_ring_modulus_orbit h hc d hρ h0 hC hO
  have hdomN : (fc c)^[N] 0 ∈ B.domain (n + 2) := B.piece_subset_domain _ _ hret
  have hdom0 : (0 : ℂ) ∈ B.domain (n + 2) := B.mem_domain_of_mem_piece hret
  have hcong : B.ringMod (n + 1) ((fc c)^[N] 0) = B.ringMod (n + 1) 0 :=
    B.ringMod_congr hdomN hdom0 (B.piece_eq_of_mem hret)
  rw [hcong, Finset.card_singleton, pow_one] at horb
  exact horb

end

end MLC.Quadratic
