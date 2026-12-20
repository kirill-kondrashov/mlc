import Mlc.Research.Collar

/-!
# Round pieces and scale laws: the phase–parameter transfer for necklace chains

Lemma T (and its virtual form VT) asks for a connected parameter nest with divergent moduli. For
the chains of the necklace statement the numerical laws of `docs/necklace/structure.md` and the
scale estimate (2.1) of Redkin's Part I (`docs/redkin/README.md`) give the shape of the nest:
the `j`-th piece sits at the scale `s_j`, the next scale satisfies `s_{j+1} ≲ s_j / q_{j+1}²`, and
the next centre lies well inside the previous piece. This module turns that shape into a proved
criterion. **It proves no estimate of the quadratic family**: the geometric facts about the pieces
are hypotheses of the theorems, and the single geometric claim that they contain is the
*roundness of the parameter pieces* (RP): a piece of the `j`-th level contains the disk of radius
`α s_j` around its centre and its closure lies in the disk of radius `β s_j`, with `α, β`
independent of the denominators.

* `isCollar_of_round` is the collar with the identity chart: a closed disk inside `V`, around a
  disk that contains `E`, is a collar of dilatation one (`IsCollar`).
* `ConnectedNest.divergentModuli_of_round` : round pieces with centres `w_j`, inner radii `a_j`
  and outer radii `b_j`, with `M b_{j+1} ≤ a_j − |w_{j+1} − w_j|` for a fixed `M > 1`, have divergent
  moduli, so they shrink (`DivergentModuli.shrinking`).
* `ConnectedNest.divergentModuli_of_scale_law` : the scale law `s_{j+1} q_{j+1}² ≤ C s_j` and the
  threshold `4 β C ≤ α q_{j+1}²` give the separation, so the nest of round pieces has divergent
  moduli. The threshold holds for every level past a finite index when `q_j → ∞`.

What this means for Problem 4.3 and Problem 4.4. The criterion is the phase–parameter step for the
chains whose denominators grow, with the roundness of the pieces as the only analytic input; it
does not give the a priori bounds of the pseudo-Siegel degeneration (Lemmas G and D) and it uses
no near-parabolic renormalization. A proof of RP with `α, β` independent of the denominators would
be the missing quasi-circle estimate of Lemma T at these parameters (question Q09 of the programme).
-/

namespace MLC.Research

open Metric Set Real

noncomputable section

/-- **A round collar.** If `E` lies in the closed disk of radius `r` around `w₀` and the closed disk
of radius `R > r` around `w₀` lies in `V`, then `V ∖ E` has a collar of dilatation `1` and modulus
`log (R / r) / 2π`: the chart is the identity. -/
theorem isCollar_of_round {E V : Set ℂ} {w₀ : ℂ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hE : E ⊆ closedBall w₀ r) (hV : closedBall w₀ R ⊆ V) : IsCollar E V 1 r R :=
  ⟨one_pos, hr, hrR, univ, id, w₀,
    QcEmbedding.of_holomorphic isOpen_univ differentiableOn_id (injOn_id _) (by simp),
    measurable_id, subset_univ _, by simpa using hE, by simpa using hV⟩

namespace ConnectedNest

variable {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c)

/-- **Round pieces have divergent moduli.** The piece `j` contains the closed disk of radius `a j`
around `w j`; the closure of the piece `j + 1` lies in the closed disk of radius `b (j + 1)` around
`w (j + 1)`; and the separation `M b (j + 1) ≤ a j − |w (j + 1) − w j|` holds with a fixed `M > 1`.
Then every annulus has a round collar of modulus at least `log M / 2π`, so the moduli add up to
infinity. -/
theorem divergentModuli_of_round {w : ℕ → ℂ} {a b : ℕ → ℝ} {M : ℝ} (hM : 1 < M)
    (hin : ∀ j, closedBall (w j) (a j) ⊆ D.piece j)
    (hout : ∀ j, closure (D.piece (j + 1)) ⊆ closedBall (w (j + 1)) (b (j + 1)))
    (hb : ∀ j, 0 < b (j + 1))
    (hsep : ∀ j, M * b (j + 1) ≤ a j - ‖w (j + 1) - w j‖) : D.DivergentModuli := by
  refine D.divergentModuli_of_collars (K₀ := 1) (μ₀ := Real.log M) one_pos
    (Real.log_pos hM) fun j => ?_
  have hbj := hb j
  have hsepj := hsep j
  have hMb : b (j + 1) < M * b (j + 1) := by nlinarith
  have hrR : b (j + 1) < a j - ‖w (j + 1) - w j‖ := lt_of_lt_of_le hMb hsepj
  refine ⟨1, b (j + 1), a j - ‖w (j + 1) - w j‖, le_rfl, ?_, isCollar_of_round hbj hrR (hout j) ?_⟩
  · apply Real.log_le_log (by linarith)
    rw [le_div_iff₀ hbj]
    linarith
  · intro z hz
    apply hin j
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    calc ‖z - w j‖ = ‖(z - w (j + 1)) + (w (j + 1) - w j)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖z - w (j + 1)‖ + ‖w (j + 1) - w j‖ := norm_add_le _ _
      _ ≤ a j := by linarith

/-- **The scale law gives the separation.** The pieces are round at the scales `s j`: the piece `j`
contains the closed disk of radius `α s_j` around `w j`, the closure of the piece `j + 1` lies in the
closed disk of radius `β s_{j+1}` around `w (j + 1)`, the next centre is within `α s_j / 2` of the
previous one, the scales obey `s_{j+1} q_{j+1}² ≤ C s_j` (the estimate (2.1) of Redkin, the law of the
necklace), and `4 β C ≤ α q_{j+1}²`. Then the moduli of the nest add up to infinity. -/
theorem divergentModuli_of_scale_law {w : ℕ → ℂ} {s q : ℕ → ℝ} {α β C : ℝ}
    (hβ : 0 < β)
    (hs : ∀ j, 0 < s j) (hq : ∀ j, 0 < q j)
    (hin : ∀ j, closedBall (w j) (α * s j) ⊆ D.piece j)
    (hout : ∀ j, closure (D.piece (j + 1)) ⊆ closedBall (w (j + 1)) (β * s (j + 1)))
    (hdist : ∀ j, ‖w (j + 1) - w j‖ ≤ α * s j / 2)
    (hscale : ∀ j, s (j + 1) * q (j + 1) ^ 2 ≤ C * s j)
    (hlarge : ∀ j, 4 * β * C ≤ α * q (j + 1) ^ 2) : D.DivergentModuli := by
  refine D.divergentModuli_of_round (w := w) (a := fun j => α * s j) (b := fun j => β * s j)
    (M := 2) (by norm_num) hin hout (fun j => mul_pos hβ (hs (j + 1))) fun j => ?_
  have hqj := hq (j + 1)
  have hsj := hs j
  have h1 := hscale j
  have h2 := hlarge j
  have h3 := hdist j
  have hq2 : 0 < q (j + 1) ^ 2 := by positivity
  -- `4 β C s_j ≤ α q² s_j` and `s_{j+1} q² ≤ C s_j` give `4 β s_{j+1} ≤ α s_j`
  have h4 : 4 * β * (s (j + 1) * q (j + 1) ^ 2) ≤ 4 * β * (C * s j) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : 4 * β * C * s j ≤ α * q (j + 1) ^ 2 * s j :=
    mul_le_mul_of_nonneg_right h2 hsj.le
  have h6 : (4 * β * s (j + 1)) * q (j + 1) ^ 2 ≤ (α * s j) * q (j + 1) ^ 2 := by nlinarith
  have h7 : 4 * β * s (j + 1) ≤ α * s j := le_of_mul_le_mul_right h6 hq2
  show 2 * (β * s (j + 1)) ≤ α * s j - ‖w (j + 1) - w j‖
  linarith

/-- **The pieces of a round nest shrink.** -/
theorem shrinks_of_scale_law {w : ℕ → ℂ} {s q : ℕ → ℝ} {α β C : ℝ}
    (hβ : 0 < β)
    (hs : ∀ j, 0 < s j) (hq : ∀ j, 0 < q j)
    (hin : ∀ j, closedBall (w j) (α * s j) ⊆ D.piece j)
    (hout : ∀ j, closure (D.piece (j + 1)) ⊆ closedBall (w (j + 1)) (β * s (j + 1)))
    (hdist : ∀ j, ‖w (j + 1) - w j‖ ≤ α * s j / 2)
    (hscale : ∀ j, s (j + 1) * q (j + 1) ^ 2 ≤ C * s j)
    (hlarge : ∀ j, 4 * β * C ≤ α * q (j + 1) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε :=
  (D.divergentModuli_of_scale_law hβ hs hq hin hout hdist hscale hlarge).shrinking hε

end ConnectedNest

end

end MLC.Research
