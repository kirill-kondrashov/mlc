import Mlc.Foundations.FDynPacman
import Mlc.Foundations.FDynPuzzleMod

/-!
# The pinch of the pacman over the rays at `α`

A first return `IsPacman m k` that is not genuine has points of the closure of the domain `P_{m+k}(0)`
outside the range `P_m(0)`: the *pinch set* `closure P_{m+k}(0) ∖ P_m(0)` (`PuzzleBase.pinchSet`).
It lies in the frontier of `P_m(0)` and is mapped by `f^m` into the rays `Γ` (`pinch_mem_Γ`). Over a
ray datum `d` (the rays at the fixed point `α`) this file splits it:

* `pinch_dichotomy`: a pinch point `w` is either over `α` (`f^m w = α`, `G w = 0`, so `w ∈ K_c`), or
  outside `K_c` over an open ray (`G w > 0`, `f^m w ∈ Γ`).
* `fc_iterate_fibre_finite`, `pinch_alpha_finite`: the pinch points over `α` are among the at most
  `2^m` preimages of `α` under `f^m`.
* `pinch_alpha_image`: `f^k` maps a pinch point over `α` to a point of the frontier of `P_m(0)` over
  `α`: the pinch is forward invariant under the first return, through a finite set.

By hand: for a satellite renormalization the pinch is a single point over `α`, where `q ≥ 2` rays
land, and the sectors cut by these rays are what the pacman lives in. The count of the sectors, the
Leau–Fatou description of the dynamics at `α` (the snail lemma), and the lower bound of the cut
moduli uniform in `q` are not proved here. Note also that pinching *cannot* be removed from the moduli
by deleting the finite set over `α`: the two frontiers touch there, so the family of curves joining them
has extremal length `0`; this is why the cut along the rays is needed.
-/

open Complex Filter Topology Set
open scoped ENNReal

namespace MLC.Quadratic

noncomputable section

/-- **The preimages of a point under `f^m` form a finite set** (at most `2^m` points). -/
theorem fc_iterate_fibre_finite (c : ℂ) (m : ℕ) (a : ℂ) : {w : ℂ | (fc c)^[m] w = a}.Finite := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    have hsub : {w : ℂ | (fc c)^[m + 1] w = a} ⊆
        ⋃ v ∈ {v : ℂ | (fc c)^[m] v = a}, {w : ℂ | fc c w = v} := by
      intro w hw
      simp only [mem_iUnion, mem_ofPred_eq]
      exact ⟨fc c w, by simpa [Function.iterate_succ_apply] using hw, rfl⟩
    refine Set.Finite.subset ((ih a).biUnion fun v _ => ?_) hsub
    have := encard_fc_fibre_le c v
    simp only [mem_univ, true_and] at this
    exact Set.finite_of_encard_le_coe (k := 2) this

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- **The pinch set of a first return**: the points of the closure of the domain `P_{m+k}(0)` that
are not in the range `P_m(0)`. The return is genuine exactly when it is empty. -/
def pinchSet (m k : ℕ) : Set ℂ := closure (B.piece (m + k) 0) \ B.piece m 0

lemma genuine_iff_pinchSet_empty (m k : ℕ) : B.Genuine m k ↔ B.pinchSet m k = ∅ := by
  unfold Genuine pinchSet
  rw [Set.sdiff_eq_empty]

/-- A point of the domain of depth `m` is not mapped by `f^m` into `Γ`. -/
lemma iterate_not_mem_Γ_of_mem_piece {m : ℕ} {x z : ℂ} (hz : z ∈ B.piece m x) :
    (fc c)^[m] z ∉ B.Γ := by
  have hd : z ∈ B.domain m := B.piece_subset_domain _ _ hz
  have : (fc c)^[m] z ∈ B.base0 := hd
  exact this.2

end PuzzleBase

/-- **The pinch points over `α` and over the open rays.** Over a ray datum `d`, let `0 < k`, `0` in the
domain of depth `m + k` and `w` a pinch point of the first return. Then either `f^m w = α` and
`G w = 0`, or `G w > 0` and `f^m w` lies in `Γ ∖ {α}`. -/
theorem pinch_dichotomy {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) {m k : ℕ} (hk : 0 < k) (hx : (0 : ℂ) ∈ (d.toBase h hρ).domain (m + k)) {w : ℂ}
    (hw : w ∈ (d.toBase h hρ).pinchSet m k) :
    ((fc c)^[m] w = d.α ∧ green_function c w = 0) ∨
      (0 < green_function c w ∧ (fc c)^[m] w ∈ d.Γ \ {d.α}) := by
  have hΓ : (fc c)^[m] w ∈ d.Γ := (d.toBase h hρ).pinch_mem_Γ hk hx hw.1 hw.2
  have hg : green_function c ((fc c)^[m] w) = 2 ^ m * green_function c w :=
    PuzzleBase.green_iterate m w
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  by_cases hα : (fc c)^[m] w = d.α
  · left
    refine ⟨hα, ?_⟩
    obtain ⟨θ, hθ⟩ := d.nonempty
    rw [hα, d.green_landing h hθ] at hg
    have := mul_eq_zero.1 hg.symm
    exact this.resolve_left h2m.ne'
  · right
    refine ⟨?_, hΓ, hα⟩
    rcases hΓ with hΓ | hΓ
    · exact absurd hΓ hα
    · simp only [mem_iUnion] at hΓ
      obtain ⟨θ, hθ, s, hs0, hseq⟩ := hΓ
      have hs : (0 : ℝ) ≤ s := hs0
      have hgs : green_function c ((fc c)^[m] w) = s := by
        rw [← hseq]; exact d.green_rayG h hθ hs
      rcases hs.eq_or_lt with rfl | hspos
      · exfalso
        apply hα
        rw [← hseq, rayG_zero]
      · rw [hg] at hgs
        have : 0 < 2 ^ m * green_function c w := by rw [hgs]; exact hspos
        exact pos_of_mul_pos_right this h2m.le

/-- **The pinch points over `α` form a finite set**: they are preimages of `α` under `f^m`. -/
theorem pinch_alpha_finite {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) (m k : ℕ) :
    {w : ℂ | w ∈ (d.toBase h hρ).pinchSet m k ∧ (fc c)^[m] w = d.α}.Finite :=
  (fc_iterate_fibre_finite c m d.α).subset fun _ hw => hw.2

/-- **The pinch over `α` is carried by the first return into the frontier over `α`.** Over a ray
datum, if `IsPacman m k` and `w` is a pinch point with `f^m w = α`, then `f^k w` lies in the frontier of
`P_m(0)` and `f^m (f^k w) = α`: the first return maps the pinch over `α` into the finite set of points
of the frontier of `P_m(0)` over `α`. -/
theorem pinch_alpha_image {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) {ρ : ℝ}
    (hρ : 0 < ρ) {m k : ℕ} (hP : (d.toBase h hρ).IsPacman m k) {w : ℂ}
    (hw : w ∈ (d.toBase h hρ).pinchSet m k) (hα : (fc c)^[m] w = d.α) :
    (fc c)^[k] w ∈ frontier ((d.toBase h hρ).piece m 0) ∧ (fc c)^[m] ((fc c)^[k] w) = d.α := by
  set B := d.toBase h hρ with hB
  have hfix : (fc c)^[m] ((fc c)^[k] w) = d.α := by
    rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hα]
    exact Function.iterate_fixed d.fixed k
  have hcl : (fc c)^[k] w ∈ closure (B.piece m 0) := by
    have := image_closure_subset_closure_image (continuous_iterate_fc c k)
      (s := B.piece (m + k) 0) ⟨w, hw.1, rfl⟩
    rwa [hP.image] at this
  refine ⟨?_, hfix⟩
  rw [(B.isOpen_piece m 0).frontier_eq]
  refine ⟨hcl, fun hmem => ?_⟩
  exact B.iterate_not_mem_Γ_of_mem_piece hmem (by rw [hfix]; exact Or.inl rfl)

end

end MLC.Quadratic
