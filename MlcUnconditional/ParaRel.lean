import MlcUnconditional.ReturnCount
import Mlc.Research.YoccozCut
import Mlc.Research.GraphFamilyInner
import Mlc.Research.RaySystemFamily
import Mlc.Research.PieceClosure

/-!
# Relations between pieces over a parameter piece

* **`rel_const`**: "a point of the critical orbit is in the piece of `0`" holds at the center of a parameter piece, if it holds somewhere in this piece.
* `critF_eq_iterate`, `value_mem_famDom`: the critical value and the critical point.
* `landing_iterate`, `lands_of_system`: the landing points of a system of rays.

Nothing of the external project is imported.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Necklace

open Quadratic

noncomputable section

/-! ## The relations over a parameter piece -/

/-- The value of the orbit in the piece of `0`, over a parameter piece. -/
theorem rel_const {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (F : GraphFamily W Γ Θ) {ρ : ℝ} (hρ : 0 < ρ) {n e k : ℕ} (hek : e + k ≤ n) {c₀ b : ℂ} (hb : b ∈ famParaPiece Γ ρ W n c₀)
    (h : critF k b ∈ famPiece Γ ρ e b 0) : critF k c₀ ∈ famPiece Γ ρ e c₀ 0 := by
  set S := famParaPiece Γ ρ W n c₀ with hS
  have hc₀ : c₀ ∈ S := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨b, hb⟩)
  have hSc : IsPreconnected S := isPreconnected_connectedComponentIn
  have hsub : ∀ x ∈ S, x ∈ W ∧ (x, x) ∈ famDom Γ ρ n := fun x hx => connectedComponentIn_subset _ _ hx
  have hmono : ∀ x ∈ S, ∀ m ≤ n + 1, (x, (0 : ℂ)) ∈ famDom Γ ρ m := fun x hx m hm => by
    have h1 := hsub x hx
    have h2 : (0 : ℂ) ∈ (F.base h1.1 hρ).domain (n + 1) := by
      rw [PuzzleBase.domain_succ]
      show fc x 0 ∈ (F.base h1.1 hρ).domain n
      rw [show fc x 0 = x by simp [fc_eq]]; exact h1.2
    exact (antitone_nat_of_succ_le fun m => (F.base h1.1 hρ).domain_succ_subset m) hm h2
  have hval : ∀ x ∈ S, (x, critF k x) ∈ famDom Γ ρ e := fun x hx => by
    rw [critF_mem_famDom]
    have h1 := hsub x hx
    exact (antitone_nat_of_succ_le fun m => (F.base h1.1 hρ).domain_succ_subset m) hek h1.2
  have hcont : Continuous fun x : ℂ => (x, (0 : ℂ), critF k x) := continuous_id.prodMk (continuous_const.prodMk (differentiable_critF k).continuous)
  by_contra hn
  obtain ⟨x, hx, h1, h2⟩ := hSc {x | ∃ U ∈ 𝓝 x, ∀ y ∈ U, critF k y ∈ famPiece Γ ρ e y 0} {x | ∃ U ∈ 𝓝 x, ∀ y ∈ U, critF k y ∉ famPiece Γ ρ e y 0}
    (isOpen_iff_mem_nhds.2 fun x ⟨U, hU, h⟩ => by
      filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, h⟩)
    (isOpen_iff_mem_nhds.2 fun x ⟨U, hU, h⟩ => by
      filter_upwards [eventually_mem_nhds_iff.2 hU] with y hy using ⟨U, hy, h⟩)
    (fun x hx => by
      by_cases hr : critF k x ∈ famPiece Γ ρ e x 0
      · exact Or.inl ⟨_, (hcont.tendsto x).eventually (F.mem_piece_eventually (hsub x hx).1 hρ hr), fun y hy => hy⟩
      · refine Or.inr ⟨_, (hcont.tendsto x).eventually (F.not_mem_piece_eventually (hsub x hx).1 hρ ?_ (hmono x hx e (by omega)) (hval x hx) hr), fun y hy => hy⟩
        exact (antitone_nat_of_succ_le fun m => (F.base (hsub x hx).1 hρ).domain_succ_subset m) (by omega : e ≤ n) (hsub x hx).2)
    ⟨b, hb, _, (hcont.tendsto b).eventually (F.mem_piece_eventually (hsub b hb).1 hρ h), fun y hy => hy⟩
    ⟨c₀, hc₀, _, (hcont.tendsto c₀).eventually (F.not_mem_piece_eventually (hsub c₀ hc₀).1 hρ
      ((antitone_nat_of_succ_le fun m => (F.base (hsub c₀ hc₀).1 hρ).domain_succ_subset m) (by omega : e ≤ n) (hsub c₀ hc₀).2) (hmono c₀ hc₀ e (by omega)) (hval c₀ hc₀) hn), fun y hy => hy⟩
  obtain ⟨U, hU, h1⟩ := h1
  obtain ⟨U', hU', h2⟩ := h2
  exact h2 x (mem_of_mem_nhds hU') (h1 x (mem_of_mem_nhds hU))

lemma critF_eq_iterate (k : ℕ) (x : ℂ) : critF k x = (fc x)^[k + 1] 0 := by
  rw [Function.iterate_succ_apply, show fc x 0 = x by simp [fc_eq]]; rfl

variable {x : ℂ} {ρ : ℝ}

lemma mem_famDom_zero (Γ : ℂ → Set ℂ) (ρ : ℝ) (q : ℂ × ℂ) : q ∈ famDom Γ ρ 0 ↔ green_function q.1 q.2 < ρ ∧ q.2 ∉ Γ q.1 := Iff.rfl

lemma value_mem_famDom {Γ : ℂ → Set ℂ} (h : ∀ N, (x, (0 : ℂ)) ∈ famDom Γ ρ N) (N : ℕ) : (x, x) ∈ famDom Γ ρ N := by
  have h1 := h (N + 1)
  unfold famDom at h1 ⊢
  simp only [mem_ofPred_eq, Function.iterate_succ_apply] at h1 ⊢
  rwa [show fc x 0 = x by simp [fc_eq]] at h1

variable {k₀ : ℕ} {σ : Fin k₀ → Fin k₀} {θ : Fin k₀ → ℝ} {A : Fin k₀ → ℂ} {E : Fin k₀ → ℝ → ℂ}

lemma landing_iterate (h : RaySystem x σ θ E A) (n : ℕ) (i : Fin k₀) : (fc x)^[n] (A i) = A (σ^[n] i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, h.fixed, Function.iterate_succ_apply']

lemma lands_of_system (hx : x ∈ MandelbrotSet) (h : RaySystem x σ θ E A) (i : Fin k₀) : Lands x (θ i) (A i) := by
  refine (h.lands i).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact h.eq i s (by rw [show eG x = 1 from exp_green_zero_of_mem hx]; exact hs)

end

end MLC.Necklace
