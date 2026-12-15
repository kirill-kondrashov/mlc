import Mlc.Foundations.FDynPuzzleOrbit

/-!
# A uniform lower bound for the moduli of the rings of one depth

The modulus `ringMod n z` of the ring `P_n(z) ∖ P_{n+1}(z)` depends on `z` only through the two
pieces, and the piece `P_{n+1}(z)` determines `P_n(z)`. If there are finitely many pieces of depth
`n + 1`, the moduli of the rings of depth `n` around the points of a set `S` where the rings are
compactly nested take finitely many values, all positive (`ringMod_pos`); hence they are bounded
below by a positive constant. The finiteness of the pieces of each depth (`q` pieces of depth `0`,
`2` preimages of each) is a hypothesis here; it is the count of the sectors cut by the rays at `α`.
-/

open Complex Filter Topology Metric Set MeasureTheory
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- The piece of depth `n + 1` determines the piece of depth `n`, hence the ring and its
modulus. -/
lemma ringMod_congr {n : ℕ} {z z' : ℂ} (hz : z ∈ B.domain (n + 1)) (hz' : z' ∈ B.domain (n + 1))
    (h : B.piece (n + 1) z = B.piece (n + 1) z') : B.ringMod n z = B.ringMod n z' := by
  have h1 : z' ∈ B.piece (n + 1) z := h ▸ B.mem_piece_self hz'
  have h2 : B.piece n z' = B.piece n z := B.piece_eq_of_mem (B.piece_succ_subset hz h1)
  unfold ringMod ring
  rw [h2, ← h]

/-- **Finitely many pieces of depth `n` give finitely many pieces of depth `n + 1`** (at most twice
as many): every piece of depth `n + 1` maps onto a piece of depth `n`, so it contains a preimage of
a chosen point of that piece, and a point has at most two preimages. -/
lemma finite_pieces_succ {n : ℕ}
    (hfin : (Set.range fun x : B.domain n => B.piece n x).Finite) :
    (Set.range fun x : B.domain (n + 1) => B.piece (n + 1) x).Finite := by
  classical
  let rep : Set ℂ → ℂ := fun Q => Classical.epsilon (fun w => w ∈ Q)
  have hfibre : ∀ w : ℂ, ((fun x' => B.piece (n + 1) x') '' (fc c ⁻¹' {w})).Finite := by
    intro w
    refine Set.Finite.image _ (Set.finite_of_encard_le_coe (k := 2) ?_)
    have h := encard_fc_fibre_le c w
    have e : {z | z ∈ (Set.univ : Set ℂ) ∧ fc c z = w} = fc c ⁻¹' {w} := by ext z; simp
    rw [e] at h
    exact_mod_cast h
  refine (hfin.biUnion fun Q _ => hfibre (rep Q)).subset ?_
  rintro _ ⟨⟨x, hx⟩, rfl⟩
  have hfx : fc c x ∈ B.domain n := by rw [domain_succ] at hx; exact hx
  simp only [Set.mem_iUnion]
  refine ⟨B.piece n (fc c x), ⟨⟨fc c x, hfx⟩, rfl⟩, ?_⟩
  have hne : ∃ w, w ∈ B.piece n (fc c x) := ⟨fc c x, B.mem_piece_self hfx⟩
  have hrep : rep (B.piece n (fc c x)) ∈ B.piece n (fc c x) := Classical.epsilon_spec hne
  have himg : rep (B.piece n (fc c x)) ∈ fc c '' B.piece (n + 1) x := by
    rw [B.image_piece_succ hx]; exact hrep
  obtain ⟨x', hx', hx'w⟩ := himg
  exact ⟨x', hx'w, B.piece_eq_of_mem hx'⟩

/-- **The count of the pieces of every depth from the count of depth `0`.** -/
theorem finite_pieces_of_zero (h0 : (Set.range fun x : B.domain 0 => B.piece 0 x).Finite) (n : ℕ) :
    (Set.range fun x : B.domain n => B.piece n x).Finite := by
  induction n with
  | zero => exact h0
  | succ n ih => exact B.finite_pieces_succ ih

/-- **A uniform lower bound for the moduli of the rings of one depth.** If there are finitely many
pieces of depth `n + 1`, and `S` is a set of points of the domain of depth `n + 1` around which the
rings of depth `n` are compactly nested, the moduli `ringMod n z`, `z ∈ S`, are bounded below by a
positive constant. -/
theorem exists_uniform_ringMod_pos {n : ℕ}
    (hfin : (Set.range fun x : B.domain (n + 1) => B.piece (n + 1) x).Finite) {S : Set ℂ}
    (hS : S ⊆ B.domain (n + 1)) (hnest : ∀ z ∈ S, closure (B.piece (n + 1) z) ⊆ B.piece n z) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ z ∈ S, δ ≤ B.ringMod n z := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun z hz => absurd hz (Set.notMem_empty z)⟩
  classical
  let p : Set ℂ → ℂ → Prop := fun Q z => z ∈ S ∧ B.piece (n + 1) z = Q
  let g : Set ℂ → ℝ≥0∞ := fun Q => B.ringMod n (Classical.epsilon (p Q))
  have hT : ((fun z => B.ringMod n z) '' S).Finite := by
    refine (hfin.image g).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have hp : ∃ w, p (B.piece (n + 1) z) w := ⟨z, hz, rfl⟩
    have hε := Classical.epsilon_spec hp
    refine ⟨B.piece (n + 1) z, ⟨⟨z, hS hz⟩, rfl⟩, ?_⟩
    exact B.ringMod_congr (hS hε.1) (hS hz) hε.2
  obtain ⟨a, ⟨z₀, hz₀, rfl⟩, hmin⟩ :=
    Set.exists_min_image _ id hT (hne.image _)
  refine ⟨B.ringMod n z₀, ?_, fun z hz => hmin _ ⟨z, hz, rfl⟩⟩
  exact B.ringMod_pos (hnest z₀ hz₀)

end PuzzleBase

/-- **A definite modulus along every good orbit** (stage S3, conditional route). Over a ray datum
`d`, if there are finitely many pieces of depth `n + 2` and `S` is a set of points of the domain of
depth `n + 2` around which the rings of depth `n + 1` are compactly nested, there is a constant
`δ > 0` such that for every orbit `y, …, f^N y` of good steps ending in `S`, the ring of depth
`n + N + 1` at the start has modulus at least `δ / 2^{#critical steps}`. -/
theorem puzzle_ring_modulus_orbit_definite {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {n : ℕ}
    (hfin : (Set.range fun x : (d.toBase h hρ).domain (n + 2) =>
      (d.toBase h hρ).piece (n + 2) x).Finite) {S : Set ℂ}
    (hS : S ⊆ (d.toBase h hρ).domain (n + 2))
    (hnest : ∀ z ∈ S, closure ((d.toBase h hρ).piece (n + 2) z) ⊆ (d.toBase h hρ).piece (n + 1) z) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (N : ℕ) (y : ℂ) (C : Finset ℕ),
      y ∈ (d.toBase h hρ).domain (n + N + 2) → C ⊆ Finset.range N →
      OrbitGood h d hρ n N y C → (fc c)^[N] y ∈ S →
      δ / 2 ^ C.card ≤ (d.toBase h hρ).ringMod (n + N + 1) y := by
  obtain ⟨δ, hδ, hδS⟩ := (d.toBase h hρ).exists_uniform_ringMod_pos (n := n + 1) hfin hS hnest
  exact ⟨δ, hδ, fun N y C hy hC hO hyS =>
    puzzle_ring_modulus_orbit_lower h hc d hρ hy hC hO (hδS _ hyS)⟩

/-- **A definite modulus along every good orbit, from the count of the depth-`0` pieces.** The
same as `puzzle_ring_modulus_orbit_definite`, with the hypothesis that there are finitely many pieces
of depth `0` (the sectors cut by the rays at `α`: `q` of them); the pieces of every depth are then
finitely many. -/
theorem puzzle_ring_modulus_orbit_definite_of_zero {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (h0 : (Set.range fun x : (d.toBase h hρ).domain 0 => (d.toBase h hρ).piece 0 x).Finite)
    {n : ℕ} {S : Set ℂ} (hS : S ⊆ (d.toBase h hρ).domain (n + 2))
    (hnest : ∀ z ∈ S, closure ((d.toBase h hρ).piece (n + 2) z) ⊆ (d.toBase h hρ).piece (n + 1) z) :
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ (N : ℕ) (y : ℂ) (C : Finset ℕ),
      y ∈ (d.toBase h hρ).domain (n + N + 2) → C ⊆ Finset.range N →
      OrbitGood h d hρ n N y C → (fc c)^[N] y ∈ S →
      δ / 2 ^ C.card ≤ (d.toBase h hρ).ringMod (n + N + 1) y :=
  puzzle_ring_modulus_orbit_definite h hc d hρ ((d.toBase h hρ).finite_pieces_of_zero h0 (n + 2)) hS
    hnest

end

end MLC.Quadratic
