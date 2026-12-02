import Mlc.Research.Stacking

/-!
# Links from the leaves of the virtual tree to the repository

Three leaves of the decomposition of Problem 4.4 (`VT.2.1.4.1.1`, `VT.2.1.4.2.1`, `VT.3.1.3.2.2.1`)
are proved by repository theorems.  This module restates them under the names of the tree, so that
the nodes name theorems that compile with the other `WVT` files.  Nothing new is proved here.

* `virtualJumpCap_of_collars`: collars of bounded dilatation and definite modulus at the levels that follow
  a jump, at levels of relative period above `P₀`, give the cap `2π K₀ / μ₀` on those jumps (Lemma
  VG2 in the collar form of `LevelTower.largePeriodJumpCap_of_collars`).
* `linearDichotomy_of_stacked_annuli`: stacked annuli for every threshold give the linear dichotomy
  (Lemma VD2, `LevelTower.linearDichotomy_of_stacked`).
* `extWidth_loopFamily_mono`: the extremal width of the separating loops of an annulus is monotone
  in the annulus (`loopFamily_mono` and `extWidth_mono`).

The collars and the stacked annuli themselves are the open hypotheses (nodes `VT.2.1.4.1.2` and
`VT.2.1.4.2.2`).
-/

namespace MLC.Research.WVT

open MeasureTheory Real

noncomputable section

/-- **Collars at the large-period jumps give the cap (Lemma VG2, collar form).** -/
theorem virtualJumpCap_of_collars (T : LevelTower) {P₀ : ℕ} {C₀ K₀ μ₀ : ℝ} (hK₀ : 0 < K₀) (hμ₀ : 0 < μ₀)
    (h : ∀ m, P₀ < T.rel m → T.Jumps C₀ m → ∃ Kd r R : ℝ, Kd ≤ K₀ ∧
      μ₀ ≤ Real.log (R / r) ∧ IsCollar (T.filled (m + 1)) (T.target (m + 1)) Kd r R) :
    T.LargePeriodJumpCap P₀ C₀ (2 * π * K₀ / μ₀) :=
  T.largePeriodJumpCap_of_collars hK₀ hμ₀ h

/-- **Stacked annuli give the linear dichotomy (Lemma VD2, stacked form).** -/
theorem linearDichotomy_of_stacked_annuli (T : LevelTower)
    (h : ∀ C : ℝ, 0 < C → ∃ c' : ℝ, 0 < c' ∧ ∃ A' : ℝ, 0 ≤ A' ∧ T.StackedAnnuli C c' A') :
    T.LinearDichotomy :=
  T.linearDichotomy_of_stacked h

/-- **Monotonicity of the extremal width of separating loops.** If `A ⊆ A'`, `K' ⊆ K` and
`O ⊆ O'`, every loop in `A` that separates `K` from the complement of `O` is a loop in `A'` that
separates `K'` from the complement of `O'`, so the extremal width is larger for the larger family. -/
theorem extWidth_loopFamily_mono {A A' K K' O O' : Set ℂ} (hA : A ⊆ A') (hK : K' ⊆ K)
    (hO : O ⊆ O') :
    extWidth volume (loopFamily A K O) ≤ extWidth volume (loopFamily A' K' O') :=
  extWidth_mono (loopFamily_mono hA hK hO)

end

end MLC.Research.WVT
