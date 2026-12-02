import Mlc.Foundations.FKoebeClass
import Mlc.Research.Wave.WT1Inv

/-!
# Univalent maps preserve the loop width

The repository proves the two-sided quasi-invariance of the extremal width of the `C¹` loop
families `loopFamily A K O` under `C¹` embeddings of dilatation `K`
(`MLC.Research.WT1.extWidth_loopFamily_quasi_invariant`), and the exact modulus of conformal round
annuli under the hypothesis that the derivative does not vanish
(`MLC.Research.WT1.extWidth_loopFamily_conformal_round`). Since a univalent holomorphic map has a
nonvanishing derivative (`deriv_ne_zero_of_injOn`), both hold for every univalent map:

* **Theorem `extWidth_loopFamily_univalent_eq`**: for `ψ` holomorphic and injective on an open set
  `Ω ⊇ closure O` (`O` open, relatively compact) the loop width of `(ψ(A), ψ(K₀), ψ(O))` equals the
  loop width of `(A, K₀, O)`: conformal invariance of the width of loop families.
* **Theorem `extWidth_loopFamily_univalent_round`**: the image of a round annulus
  `r < |z - a| < R` under a univalent map of `B(a, R')`, `R' > R`, has loop width
  `log(R/r)/2π`.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric MeasureTheory

/-- **Conformal invariance of the loop width** under univalent maps. -/
theorem extWidth_loopFamily_univalent_eq {Ω : Set ℂ} {ψ : ℂ → ℂ} (hΩ : IsOpen Ω)
    (hψ : DifferentiableOn ℂ ψ Ω) (hinj : InjOn ψ Ω) (hψm : Measurable ψ) {A K₀ O : Set ℂ}
    (hO : IsOpen O) (hOc : IsCompact (closure O)) (hOΩ : closure O ⊆ Ω) (hAO : A ⊆ O)
    (hKO : K₀ ⊆ O) :
    MLC.Research.extWidth volume (MLC.Research.loopFamily (ψ '' A) (ψ '' K₀) (ψ '' O)) =
      MLC.Research.extWidth volume (MLC.Research.loopFamily A K₀ O) := by
  have h := MLC.Research.WT1.extWidth_loopFamily_quasi_invariant
    (qcEmbedding_of_injOn hΩ hψ hinj) one_pos hψm hO hOc hOΩ hAO hKO
  simp only [inv_one, ENNReal.ofReal_one, one_mul] at h
  exact le_antisymm h.1 h.2

/-- **The modulus of a conformal image of a round annulus** is `log(R/r)/2π`. -/
theorem extWidth_loopFamily_univalent_round {a : ℂ} {r R R' : ℝ} (hr : 0 < r) (hrR : r < R)
    (hRR' : R < R') {ψ : ℂ → ℂ} (hψm : Measurable ψ) (hd : DifferentiableOn ℂ ψ (ball a R'))
    (hinj : InjOn ψ (ball a R')) :
    MLC.Research.extWidth volume (MLC.Research.loopFamily (ψ '' (ball a R \ closedBall a r))
      (ψ '' closedBall a r) (ψ '' ball a R)) = ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) :=
  MLC.Research.WT1.extWidth_loopFamily_conformal_round hr hrR hRR' hψm hd hinj
    fun _ hz => deriv_ne_zero_of_injOn isOpen_ball hd hinj hz

end MLC.Foundations.Koebe
