import MlcUnconditional.RayCrossing

/-!
# Puzzle periods at the parameters of a copy, and the intersection of two copies

* **`RayCopy.puzzlePeriod_of_mem`**: let `x` be in all the parameter pieces of a copy of period `q` at `c`. A puzzle period of `x`, by rays of a period `p < q`, is a puzzle period of `c`.
* **`RayCopy.countable_inter`**: two copies of the periods `q₁ < q₂` have only countably many common points, if the rays of the first one have a period `< q₂`, and `c₂` has no puzzle period in `[q₁, q₂)`.

This is step 3 of `docs/plans/gap_copies.md`. Nothing of the external project is imported.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Quadratic

noncomputable section

open MLC.Necklace (rel_const critF_eq_iterate value_mem_famDom landing_iterate lands_of_system)

namespace RayCopy

variable {c : ℂ} {q : ℕ}

/-- **Transfer of a puzzle period to the center.** -/
theorem puzzlePeriod_of_mem (C : RayCopy c q) (hc : c ∈ MandelbrotSet) (hq : 1 ≤ q) {x : ℂ} (hx : ∀ n, x ∈ C.para n) (hxM : x ∈ MandelbrotSet) {k p q' : ℕ} {σ : Fin k → Fin k} {θ : Fin k → ℝ}
    {ρ : ℝ} (hk : 1 ≤ k) (hp : 1 ≤ p) (hpq : p < q) (hρ : 0 < ρ) (hθ : ∀ i, ∃ m : ℤ, θ (σ i) = 2 * θ i + m) (hper : ∀ i, σ^[p] i = i)
    (hsys : ∃ E A, RaySystem x σ θ E A ∧ ∀ i, ∃ j, A j = A i ∧ ∀ m : ℤ, θ j ≠ θ i + m) (hq' : 1 ≤ q') (hall : ∀ N, (fc x)^[q'] 0 ∈ famPiece (sysGraph σ θ) ρ N x 0)
    (hmin : ∀ j, 1 ≤ j → j < q' → ∃ N, (fc x)^[j] 0 ∉ famPiece (sysGraph σ θ) ρ N x 0) : PuzzlePeriod c q' := by
  obtain ⟨E, A, h, htwo⟩ := hsys
  have hl := lands_of_system hxM h
  have hrep : ∀ i, 1 < ‖deriv ((fc x)^[p]) (A i)‖ := fun i => (h.repelling hp hper i).2
  have hy : ∀ N, (x, (0 : ℂ)) ∈ famDom (sysGraph σ θ) ρ N := fun N =>
    (connectedComponentIn_nonempty_iff (F := {w | (x, w) ∈ famDom (sysGraph σ θ) ρ N})).1 ⟨_, hall N⟩
  have hxA : ∀ i, A i ≠ x := fun i e => by
    refine (value_mem_famDom hy 0).2 ?_
    show x ∈ sysGraph σ θ x
    rw [h.graph_eq]
    exact ⟨i, Or.inl e.symm⟩
  obtain ⟨W, Y, hWo, hxW, -, -, -, -, -, hW, hconv⟩ := exists_convex_domain hxM hθ hp hper hl hrep hxA htwo
  have F := raySystemInner hWo hW (h.saturated_of_periodic hp hper)
  have G := F.toGraphFamily
  -- one parameter piece of every depth contains `x` and `c`
  have key : ∀ N, c ∈ famParaPiece (sysGraph σ θ) ρ W N x := fun N => by
    obtain ⟨n₀, h₀⟩ := C.subset_famParaPiece hc hq hp hpq hθ hper hρ N
    exact h₀ n₀ le_rfl W G (fun y hy => by obtain ⟨E', A', h1, -⟩ := hW y hy; exact ⟨E', A', h1⟩) hconv ⟨x, hx n₀, hxW⟩ x (hx n₀) (C.self_mem_para n₀)
  have hcW : c ∈ W := (connectedComponentIn_subset _ _ (key 0)).1
  obtain ⟨E', A', h', hA'⟩ := hW c hcW
  refine ⟨hq', k, σ, θ, A', p, ρ, hk, hp, hρ, hθ, hper, lands_of_system hc h', fun i => (h'.repelling hp hper i).2, fun i => by
    obtain ⟨j, h1, h2⟩ := htwo i; exact ⟨j, (hA' _ _).2 h1, h2⟩, fun N => ?_, fun j h1 h2 => ?_⟩
  · have h3 := rel_const (e := N) (k := q' - 1) G hρ (n := N + q') (by omega) (c₀ := c) (b := x)
      (by
        have h5 : famParaPiece (sysGraph σ θ) ρ W (N + q') x = famParaPiece (sysGraph σ θ) ρ W (N + q') c := connectedComponentIn_eq (key (N + q'))
        rw [← h5]
        exact mem_connectedComponentIn ⟨hxW, value_mem_famDom hy _⟩)
      (by rw [critF_eq_iterate, Nat.sub_add_cancel hq']; exact hall N)
    rwa [critF_eq_iterate, Nat.sub_add_cancel hq'] at h3
  · obtain ⟨N, hN⟩ := hmin j h1 h2
    refine ⟨N, fun h4 => hN ?_⟩
    have h3 := rel_const (e := N) (k := j - 1) G hρ (n := N + j) (by omega) (key (N + j)) (by rw [critF_eq_iterate, Nat.sub_add_cancel h1]; exact h4)
    rwa [critF_eq_iterate, Nat.sub_add_cancel h1] at h3

/-- The points of the copy that are not in all the open pieces. -/
lemma countable_diff (C : RayCopy c q) : {x | x ∈ C.carrier ∧ ¬ ∀ n, x ∈ C.para n}.Countable := by
  refine (countable_iUnion fun n => (C.finite_frontier n).countable).mono fun x ⟨hx, hn⟩ => ?_
  push Not at hn
  obtain ⟨n, hn⟩ := hn
  refine mem_iUnion.2 ⟨n, C.subset_mandelbrot hx, ?_⟩
  rw [(C.isOpen_para n).frontier_eq]
  exact ⟨mem_iInter.1 hx n, hn⟩

/-- **Two copies have few common points.** -/
theorem countable_inter {c₁ : ℂ} {q₁ : ℕ} (C₁ : RayCopy c₁ q₁) (hq₁ : 1 ≤ q₁) :
    ∃ P, ∀ (c₂ : ℂ) (q₂ : ℕ) (C₂ : RayCopy c₂ q₂), c₂ ∈ MandelbrotSet → P < q₂ → ¬ PuzzlePeriod c₂ q₁ → (C₁.carrier ∩ C₂.carrier).Countable := by
  obtain ⟨k, σ, θ, p, hk, hp, hΓ, hθ, hper, -, hsys⟩ := C₁.sys
  refine ⟨p, fun c₂ q₂ C₂ hc₂ hP hno => ((C₁.countable_diff).union C₂.countable_diff).mono fun x ⟨h1, h2⟩ => ?_⟩
  by_cases hx₁ : ∀ n, x ∈ C₁.para n
  swap
  · exact .inl ⟨h1, hx₁⟩
  by_cases hx₂ : ∀ n, x ∈ C₂.para n
  swap
  · exact .inr ⟨h2, hx₂⟩
  refine (hno ?_).elim
  obtain ⟨M, hM⟩ := C₁.exists_depth
  refine C₂.puzzlePeriod_of_mem hc₂ (by omega) hx₂ (C₂.subset_mandelbrot h2) hk hp hP C₁.pos hθ hper (hsys x (C₁.mem_W (hx₁ 0))) hq₁ (fun N => ?_) fun j h3 h4 => ⟨M + 1, ?_⟩
  · rw [← hΓ]; exact C₁.ret_at hq₁ le_rfl (hx₁ _)
  · rw [← hΓ]; exact C₁.least_at hM le_rfl (hx₁ _) h3 h4

end RayCopy

end

end MLC.Quadratic
