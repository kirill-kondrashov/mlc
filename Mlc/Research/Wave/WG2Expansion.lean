import Mlc.Research.ContractionModel

/-!
# Expansion of a branch with a holomorphic inverse in the hyperbolic metric (Schwarz lemma)

The pullback argument and the landing of periodic rays in the pacman renormalization theory
(Dudko–Lyubich–Selinger, arXiv:1703.01206, Lemma 3.9 and the proof of Lemma 3.10) use that the return
map `f` expands the hyperbolic metric of a domain `W` ("by the Schwarz lemma, `f | W` is expanding with
respect to the hyperbolic metric of `W`"): the inverse branch maps `W` into itself. This module proves
the statement in the unit disc, for the pseudo-hyperbolic distance of `ContractionModel.lean`: if
`h` is a holomorphic self-map of the disc, and `f` is defined on a subset `E` of the disc (the image
`h(D)` of the pulled back disc `D_p`) with `h ∘ f = id` on `E`, then `f` does not decrease the
pseudo-hyperbolic distance of points of `E` (`pseudoHyperbolic_expanding`), and so do its iterates when
`E` is forward invariant (`pseudoHyperbolic_expanding_iterate`).

What is not modelled: the domains `W` of the dynamics (conformal maps to the disc), the existence of the
univalent pullback `D_p ⋐ D`, and the first return maps of sector maps.
-/

namespace MLC.Research.WG2

open MLC.Research.ContractionModel Metric Set

noncomputable section

/-- **Expansion of a branch with a holomorphic inverse.** Let `h` be a holomorphic self-map of the unit
disc, and `f` a map defined on a subset `E` of the disc (the pulled back disc `D_p = h(D)` in the
applications), mapping `E` into the disc with `h (f z) = z` for `z ∈ E`. Then the pseudo-hyperbolic
distance does not decrease under `f`: `‖mob w z‖ ≤ ‖mob (f w) (f z)‖` for `z, w ∈ E`. -/
theorem pseudoHyperbolic_expanding {E : Set ℂ} {f h : ℂ → ℂ} (hd : DifferentiableOn ℂ h (ball 0 1))
    (hh : MapsTo h (ball 0 1) (ball 0 1)) (hf : MapsTo f E (ball 0 1))
    (hleft : ∀ z ∈ E, h (f z) = z) {z w : ℂ} (hz : z ∈ E) (hw : w ∈ E) :
    ‖mob w z‖ ≤ ‖mob (f w) (f z)‖ := by
  have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.mp (hf hz)
  have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.mp (hf hw)
  have := schwarz_pick hd hh hfz hfw
  rw [hleft z hz, hleft w hw] at this
  exact this

/-- The same statement for the iterates of a branch on a forward invariant set `E`: every iterate
`f^[n]` does not decrease the pseudo-hyperbolic distance of points of `E` (apply the one-step
statement `n` times along the orbit). -/
theorem pseudoHyperbolic_expanding_iterate {E : Set ℂ} {f h : ℂ → ℂ}
    (hd : DifferentiableOn ℂ h (ball 0 1)) (hh : MapsTo h (ball 0 1) (ball 0 1))
    (hf : MapsTo f E (ball 0 1)) (hE : MapsTo f E E) (hleft : ∀ z ∈ E, h (f z) = z) (n : ℕ)
    {z w : ℂ} (hz : z ∈ E) (hw : w ∈ E) : ‖mob w z‖ ≤ ‖mob (f^[n] w) (f^[n] z)‖ := by
  induction n generalizing z w with
  | zero => simp
  | succ n ih =>
    have h1 := pseudoHyperbolic_expanding hd hh hf hleft hz hw
    have h2 := ih (hE hz) (hE hw)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact h1.trans h2

end

end MLC.Research.WG2
