import Mlc.Foundations.FDynSectorIter

/-!
# Pieces of every depth over `q` rays are at least `q`, and the sheets are distinct off the critical value

* `piece_ne_of_image_ne`: two points of the domain of depth `n` whose images `f^n x`, `f^n y` lie in different pieces
  of depth `0` lie in different pieces of depth `n` (`f^n` maps a piece of depth `n` onto a piece of depth `0`).
* `puzzle_depth_ge_sectors`: for a cyclic chain of `q` rays at `α`, at every depth `n` there are `q` points of the
  domain of depth `n` in pairwise different pieces of depth `n`: the pull-backs `ray (φ_i / 2^n) (s / 2^n)` of
  the `q` sector points.
* `sheets_distinct_of_noncritical`: if the piece of depth `0` below does not contain the critical value, the two preimage
  sheets lie in different pieces of depth `1` (the converse of `sheets_same_piece_of_critical`).

By hand: the count `q` does not grow with the depth here; the growth of the number of pieces needs the separation of
the pull-back rays, which land at preimages of `α`, not at `α`. No improvement on the literature.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ψ : ℂ → ℂ}

namespace PuzzleBase

variable {B : PuzzleBase c}

/-- **Different images give different pieces.** -/
lemma piece_ne_of_image_ne {n : ℕ} {x y : ℂ} (hx : x ∈ B.domain n) (hy : y ∈ B.domain n)
    (hne : B.piece 0 ((fc c)^[n] x) ≠ B.piece 0 ((fc c)^[n] y)) : B.piece n x ≠ B.piece n y := by
  intro heq
  apply hne
  rw [← B.image_piece_iterate hx, ← B.image_piece_iterate hy, heq]

end PuzzleBase

/-- **At least `q` pieces of every depth.** Over a ray datum, for a cyclic chain of `q` angles of `Θ`, at every
depth `n` there are `q` points of the domain of depth `n` in pairwise different pieces of depth `n`. -/
theorem puzzle_depth_ge_sectors (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℕ} (hq : 0 < q) (t : ℕ → ℝ) (hmono : ∀ i < q, t i < t (i + 1)) (hwrap : t q = t 0 + 1)
    (hΘ : ∀ i < q, ∃ θ ∈ d.Θ, (θ : ℝ) = t i) (n : ℕ) :
    ∃ y : Fin q → ℂ, (∀ i, y i ∈ (d.toBase h hρ).domain n) ∧
      Function.Injective fun i => (d.toBase h hρ).piece n (y i) := by
  obtain ⟨φ, s, hs0, hsρ, hoff, hxD, hne⟩ := exists_sector_points h d hρ hq t hmono hwrap hΘ
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hsn : 0 < s / 2 ^ n := by positivity
  have hmul : ∀ i : Fin q, 2 ^ n * (φ i / 2 ^ n) = φ i := fun i => by field_simp
  have hmuls : 2 ^ n * (s / 2 ^ n) = s := by field_simp
  have hdom : ∀ i : Fin q, extRay ψ (φ i / 2 ^ n) (s / 2 ^ n) ∈ (d.toBase h hρ).domain n :=
    fun i => extRay_mem_domain_iter h d hρ n hsn (by rw [hmuls]; exact hsρ)
      (fun θ hθ k => by rw [hmul]; exact hoff i i.2 θ hθ k)
  have himg : ∀ i : Fin q, (fc c)^[n] (extRay ψ (φ i / 2 ^ n) (s / 2 ^ n)) = extRay ψ (φ i) s :=
    fun i => by rw [iterate_extRay_double h n _ hsn, hmul, hmuls]
  refine ⟨fun i => extRay ψ (φ i / 2 ^ n) (s / 2 ^ n), hdom, ?_⟩
  have key : ∀ i j : Fin q, i < j →
      (d.toBase h hρ).piece n (extRay ψ (φ i / 2 ^ n) (s / 2 ^ n)) ≠
        (d.toBase h hρ).piece n (extRay ψ (φ j / 2 ^ n) (s / 2 ^ n)) := fun i j hij =>
    PuzzleBase.piece_ne_of_image_ne (hdom i) (hdom j)
      (by rw [himg, himg]; exact hne i j hij j.2)
  intro i j hij
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hlt
  · exact key i j hlt hij
  · exact key j i hlt hij.symm

/-- **The two sheets over a non-critical piece are in different pieces of depth `1`.** -/
theorem sheets_distinct_of_noncritical (h : IsInvBottcher c ψ) (hc : c ∈ MandelbrotSet)
    (d : RayData c ψ) {ρ : ℝ} (hρ : 0 < ρ) {φ s : ℝ} (hs : 0 < s)
    (hx : extRay ψ φ s ∈ (d.toBase h hρ).domain 1)
    (hnc : c ∉ (d.toBase h hρ).piece 0 (fc c (extRay ψ φ s))) :
    (d.toBase h hρ).piece 1 (extRay ψ (φ + 1 / 2) s) ≠ (d.toBase h hρ).piece 1 (extRay ψ φ s) := by
  intro heq
  have hmem : extRay ψ (φ + 1 / 2) s ∈ (d.toBase h hρ).piece 1 (extRay ψ φ s) := by
    rw [← heq]
    have hx1 : extRay ψ (φ + 1 / 2) s ∈ (d.toBase h hρ).domain 1 := by
      rw [PuzzleBase.domain_succ]
      show fc c (extRay ψ (φ + 1 / 2) s) ∈ (d.toBase h hρ).domain 0
      rw [fc_extRay_antipode h φ hs]
      rw [PuzzleBase.domain_succ] at hx; exact hx
    exact (d.toBase h hρ).mem_piece_self hx1
  exact hnc (critical_of_sheets_same_piece h hc d hρ hs hx hmem)

end

end MLC.Quadratic
