import Mlc.Foundations.FHypAnnulus
import Mlc.Foundations.FHypGrotzsch
import Mlc.Research.RoundAnnulus
import Mlc.Research.QuasiInvariance

/-!
# The hyperbolic core geodesic and the repository's modulus of the round annulus

The repository defines the modulus of an annular region as the extremal width of its separating
`C¹` loops (`MLC.Research.extWidth`, `MLC.Research.loopFamily`) and computes it for the round
annulus (`MLC.Research.extWidth_loopFamily_round_open`: `log (R/r) / 2π`). We connect it with the
hyperbolic geometry of `FHypAnnulus.lean` (register entry R201 (b)):

* `roundAnnulus_eq`: `{1 < |z| < R} = B(0, R) ∖ B̄(0, 1)`, the open ring of the repository;
* **`circleHypLength_sqrt_eq_pi_div_extWidth`**: the core geodesic of `A_R` has hyperbolic length
  `2π² / log R = π / mod(A_R) = π · W(A_R)`, with `mod(A_R)` the repository's extremal width
  `log R / 2π` of the loops of `A_R` and `W(A_R) = 2π / log R` its reciprocal (the degeneration
  of `LevelTower.lean`);
* `qcEmbedding_one_of_biholomorphic` (towards R201 (a)): a holomorphic bijection `F : Ω → Ω'`
  with holomorphic inverse is a `C¹` embedding of dilatation `K = 1` in the sense of the
  repository (`MLC.Research.QcEmbedding`), and so is its inverse: the quasi-invariance constant of
  the loop width is `K_d = 1` in both directions for conformal maps (for instance a conformal map
  of a ring domain onto a round annulus, whose existence is not proved here);
* `roundModulus_eq_extWidth`: the modulus `log(1/s)/2π` of the round case of R206
  (`FHypGrotzsch.lean`) is the repository's extremal width of the loops of `{s < |z| < 1}`.
-/

namespace MLC.Foundations.Hyp

open Complex Metric Set Real MeasureTheory

noncomputable section

theorem roundAnnulus_eq (R : ℝ) : roundAnnulus R = ball (0 : ℂ) R \ closedBall 0 1 := by
  ext z
  simp [roundAnnulus, and_comm]

/-- The repository's modulus of `A_R`: the extremal width of its separating loops is
`log R / 2π`. -/
theorem extWidth_roundAnnulus {R : ℝ} (hR : 1 < R) :
    MLC.Research.extWidth volume (MLC.Research.loopFamily (roundAnnulus R) (closedBall 0 1)
      (ball 0 R)) = ENNReal.ofReal (Real.log R / (2 * π)) := by
  rw [roundAnnulus_eq, MLC.Research.extWidth_loopFamily_round_open one_pos hR, div_one]

/-- **R201 (b) for the round annulus.** The hyperbolic core geodesic of `A_R = {1 < |z| < R}` has
length `2π² / log R = π / mod(A_R) = π · (2π / log R)`, where `mod(A_R)` is the repository's
extremal width of the loops of `A_R`. -/
theorem circleHypLength_sqrt_eq_pi_div_extWidth {R : ℝ} (hR : 1 < R) :
    circleHypLength R (Real.sqrt R) = π / (MLC.Research.extWidth volume
      (MLC.Research.loopFamily (roundAnnulus R) (closedBall 0 1) (ball 0 R))).toReal ∧
    circleHypLength R (Real.sqrt R) = π * (2 * π / Real.log R) := by
  have hL := Real.log_pos hR
  rw [extWidth_roundAnnulus hR, ENNReal.toReal_ofReal (by positivity)]
  refine ⟨coreLength_eq_pi_div_modulus hR, ?_⟩
  rw [circleHypLength_sqrt hR]
  ring

/-- **Conformal maps have dilatation `1` in both directions.** A holomorphic bijection
`F : Ω → Ω'` of open sets with holomorphic inverse `G` gives `QcEmbedding Ω F 1` and
`QcEmbedding Ω' G 1` (the derivative does not vanish, by the chain rule for `G ∘ F = id`). -/
theorem qcEmbedding_one_of_biholomorphic {Ω Ω' : Set ℂ} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    {F G : ℂ → ℂ} (hFd : DifferentiableOn ℂ F Ω) (hGd : DifferentiableOn ℂ G Ω')
    (hF : MapsTo F Ω Ω') (hG : MapsTo G Ω' Ω) (hGF : LeftInvOn G F Ω) (hFG : RightInvOn G F Ω') :
    MLC.Research.QcEmbedding Ω F 1 ∧ MLC.Research.QcEmbedding Ω' G 1 := by
  have hne : ∀ {A B : Set ℂ} {f g : ℂ → ℂ}, IsOpen A → IsOpen B → DifferentiableOn ℂ f A →
      DifferentiableOn ℂ g B → MapsTo f A B → LeftInvOn g f A → ∀ z ∈ A, deriv f z ≠ 0 := by
    intro A B f g hA hB hfd hgd hf hgf z hz
    have hev : g ∘ f =ᶠ[nhds z] id :=
      Filter.eventually_of_mem (hA.mem_nhds hz) fun x hx => hgf hx
    have h1 := hev.deriv_eq
    rw [deriv_comp z (hgd.differentiableAt (hB.mem_nhds (hf hz)))
      (hfd.differentiableAt (hA.mem_nhds hz)), deriv_id] at h1
    exact right_ne_zero_of_mul (h1 ▸ one_ne_zero)
  exact ⟨MLC.Research.QcEmbedding.of_holomorphic hΩ hFd (InvOn.bijOn ⟨hGF, hFG⟩ hF hG).injOn
      (hne hΩ hΩ' hFd hGd hF hGF),
    MLC.Research.QcEmbedding.of_holomorphic hΩ' hGd (InvOn.bijOn ⟨hFG, hGF⟩ hG hF).injOn
      (hne hΩ' hΩ hGd hFd hG hFG)⟩

/-- The round modulus of R206 is the repository's extremal width of the loops of
`{s < |z| < 1}`. -/
theorem roundModulus_eq_extWidth {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ENNReal.ofReal (roundModulus s) = MLC.Research.extWidth volume
      (MLC.Research.loopFamily (ball (0 : ℂ) 1 \ closedBall 0 s) (closedBall 0 s) (ball 0 1)) := by
  rw [MLC.Research.extWidth_loopFamily_round_open hs hs1, roundModulus]

end

end MLC.Foundations.Hyp
