import Mlc.Foundations.FDynPuzzleSingle

/-!
# The trapped critical orbit

The shrinking of the critical nest (`puzzle_shrinks_of_critical_orbit_single`) needs infinitely many
genuine critical rings. This file separates the complementary case.

* `PuzzleBase.nestedAt_iff_interior`: the ring of depth `n` around `y` is genuine exactly when the
  depth-`1` piece around `f^n y` has a closure missing the rays.
* `CriticalTrapped`: from some time on, every point of the critical orbit lies in a depth-`1` piece
  whose closure meets the rays.
* `critical_nest_shrinks_or_trapped`: the critical nest shrinks, or the critical orbit is trapped.
* `CriticalTrapped.nest_touches`: a trapped orbit makes the critical nest touch itself at every
  depth from some depth on: `closure P_{n+1}(0)` meets `∂P_n(0)`.
* `CriticalTrapped.exists_recurrent_piece`: a trapped orbit returns infinitely often to one fixed
  depth-`1` piece whose closure meets the rays.

By hand: the trapped case is where the renormalization theory lives. The orbit stays in the
sectors at `α`, which `f` permutes with the rotation number of `α`, and the touching nest is the
signature of a satellite renormalization. Nothing here proves that; the unbounded satellite case is
the open problem 4.3.
-/

open Complex Filter Topology Set
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- **A genuine ring is the same as an interior orbit point.** The ring of depth `n` around `y` is a
genuine annulus iff the closure of the depth-`1` piece around `f^n y` misses the rays. -/
theorem nestedAt_iff_interior {y : ℂ} (hy : ∀ N, y ∈ B.domain N) (n : ℕ) :
    B.NestedAt n y ↔ closure (B.piece 1 ((fc c)^[n] y)) ∩ B.Γ = ∅ := by
  constructor
  · intro hn
    have h0 := hn.iterate (hy (n + 1)) (i := n) le_rfl
    rw [Nat.sub_self] at h0
    refine Set.eq_empty_of_forall_notMem fun z hz => ?_
    have hzP : z ∈ B.piece 0 ((fc c)^[n] y) := h0 hz.1
    have hzD : z ∈ B.base0 := by
      rw [← B.domain_zero]; exact B.piece_subset_domain _ _ hzP
    exact hzD.2 hz.2
  · intro hΓ
    have hdom : (fc c)^[n] y ∈ B.domain 1 :=
      PuzzleBase.iterate_mem_domain (a := 1) (i := n) (hy _)
    have h0 : B.NestedAt 0 ((fc c)^[n] y) :=
      B.nestedAt_of_interior (n := 0) (by simpa using hdom) (by simpa using hΓ)
    simpa using PuzzleBase.NestedAt.of_iterate (p := 0) (N := n) (hy _) h0

end PuzzleBase

/-- The critical orbit is **trapped**: from some time on, every orbit point lies in a depth-`1`
piece whose closure meets the rays. -/
def CriticalTrapped {c : ℂ} (B : PuzzleBase c) : Prop :=
  ∃ X, ∀ j, X ≤ j → (closure (B.piece 1 ((fc c)^[j] 0)) ∩ B.Γ).Nonempty

lemma not_criticalTrapped_iff {c : ℂ} (B : PuzzleBase c) :
    ¬ CriticalTrapped B ↔ ∀ X, ∃ j, X ≤ j ∧ closure (B.piece 1 ((fc c)^[j] 0)) ∩ B.Γ = ∅ := by
  unfold CriticalTrapped
  push_neg
  exact Iff.rfl

/-- **The critical nest shrinks, or the critical orbit is trapped.** Over a ray datum, with `0` in
every domain and no point `z_j`, `j ≥ 1`, in all the pieces `P_n(0)`. -/
theorem critical_nest_shrinks_or_trapped {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0) :
    (∀ E : Set ℂ, IsPreconnected E → (∀ j, E ⊆ (d.toBase h hρ).piece j 0) → E.Subsingleton) ∨
      CriticalTrapped (d.toBase h hρ) := by
  by_cases hT : CriticalTrapped (d.toBase h hρ)
  · exact Or.inr hT
  · exact Or.inl fun E hE hEP =>
      puzzle_shrinks_of_critical_orbit_single h hc d hρ hy hfin
        ((not_criticalTrapped_iff _).1 hT) hE hEP

/-- **The critical nest shrinks when infinitely many critical rings are genuine annuli.** -/
theorem puzzle_shrinks_of_infinitely_many_genuine {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ)
    (hc : c ∈ MandelbrotSet) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ (d.toBase h hρ).piece n 0)
    (hnest : ∀ X, ∃ n, X ≤ n ∧ (d.toBase h hρ).NestedAt n 0) {E : Set ℂ} (hE : IsPreconnected E)
    (hEP : ∀ j, E ⊆ (d.toBase h hρ).piece j 0) : E.Subsingleton :=
  puzzle_shrinks_of_critical_orbit_single h hc d hρ hy hfin
    (fun X => let ⟨n, hn, hN⟩ := hnest X; ⟨n, hn, ((d.toBase h hρ).nestedAt_iff_interior hy n).1 hN⟩)
    hE hEP

namespace CriticalTrapped

variable {c : ℂ} {B : PuzzleBase c}

/-- **A trapped critical orbit makes the critical nest touch itself at every depth from some depth
on**: `closure P_{n+1}(0)` meets the frontier of `P_n(0)`. -/
theorem nest_touches (hy : ∀ N, (0 : ℂ) ∈ B.domain N) (hT : CriticalTrapped B) :
    ∃ X, ∀ n, X ≤ n → (closure (B.piece (n + 1) 0) ∩ frontier (B.piece n 0)).Nonempty := by
  obtain ⟨X, hX⟩ := hT
  refine ⟨X, fun n hn => ?_⟩
  have hnn : ¬ B.NestedAt n 0 := fun hN => by
    obtain ⟨z, hz⟩ := hX n hn
    have := (B.nestedAt_iff_interior hy n).1 hN
    exact (Set.eq_empty_iff_forall_notMem.1 this) z hz
  unfold PuzzleBase.NestedAt at hnn
  obtain ⟨z, hz1, hz2⟩ := Set.not_subset.1 hnn
  refine ⟨z, hz1, ?_⟩
  rw [(B.isOpen_piece n 0).frontier_eq]
  exact ⟨closure_mono (B.piece_anti (Nat.le_succ n) (hy _)) hz1, hz2⟩

/-- **A trapped critical orbit returns infinitely often to one depth-`1` piece whose closure meets
the rays** (finitely many pieces of depth `1`, pigeonhole). -/
theorem exists_recurrent_piece {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) (hy : ∀ N, (0 : ℂ) ∈ (d.toBase h hρ).domain N)
    (hT : CriticalTrapped (d.toBase h hρ)) :
    ∃ Q ∈ Set.range (fun x : (d.toBase h hρ).domain 1 => (d.toBase h hρ).piece 1 x),
      (closure Q ∩ d.Γ).Nonempty ∧ ∀ X, ∃ j, X ≤ j ∧ (fc c)^[j] 0 ∈ Q := by
  set B := d.toBase h hρ with hB
  obtain ⟨X, hX⟩ := hT
  have hfin := B.finite_pieces_of_zero (puzzle_depth0_finite h d hρ) 1
  haveI : Finite ↥(Set.range fun x : B.domain 1 => B.piece 1 x) := hfin.to_subtype
  have hdom : ∀ j, (fc c)^[j] 0 ∈ B.domain 1 := fun j =>
    PuzzleBase.iterate_mem_domain (a := 1) (i := j) (hy _)
  let g : ℕ → ↥(Set.range fun x : B.domain 1 => B.piece 1 x) := fun j =>
    ⟨B.piece 1 ((fc c)^[X + j] 0), ⟨⟨_, hdom _⟩, rfl⟩⟩
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber g
  have hinf : (g ⁻¹' {q}).Infinite := Set.infinite_coe_iff.1 hq
  obtain ⟨j₀, hj₀⟩ := hinf.nonempty
  refine ⟨q.1, q.2, ?_, fun X' => ?_⟩
  · have hq0 : q.1 = B.piece 1 ((fc c)^[X + j₀] 0) := by
      have := congrArg Subtype.val hj₀
      exact this.symm
    rw [hq0]
    exact hX (X + j₀) (by omega)
  · obtain ⟨j, hj, hjgt⟩ := hinf.exists_gt X'
    refine ⟨X + j, by omega, ?_⟩
    have hqj : q.1 = B.piece 1 ((fc c)^[X + j] 0) := (congrArg Subtype.val hj).symm
    rw [hqj]
    exact B.mem_piece_self (hdom _)

end CriticalTrapped

end

end MLC.Quadratic
