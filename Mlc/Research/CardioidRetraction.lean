import Mlc.Research.IndifferentCycle
import Mlc.Research.MainCardioid

/-!
# The retraction of `M` onto the closed main cardioid

Let `cardioidMap c = mult c` on the closed main cardioid `W = {|mult c| ≤ 1}`; for `c ∈ M` off `W` let it be the root of unity of the rays at the fixed
point `α` (`cycleMap` for the period `1`). **It is a continuous map of `M` to the closed unit disc** (`continuous_cardioidMap`), locally constant off
`W` (`cardioidMap_eventually_eq`), and its values off `W` are roots of unity (`cardioidMap_pow`): every limb goes to its root. As `mult` is a
homeomorphism of `W` onto the disc (`MainCardioid.lean`), `M` retracts onto `W`.

Lemma T at the irrational points of the boundary of the main cardioid (`nonempty_parameterRealization_cardioid_irrational`; Yoccoz) is the case of a
fixed point of `nonempty_parameterRealization_of_indifferent`; the retraction is not used for it.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

open MLC.Research.WG1

noncomputable section

lemma deriv_iterate_one_alpha (c : ℂ) : deriv ((fc c)^[1]) (mult c / 2) = mult c := by
  rw [Function.iterate_one]; exact (deriv_fc_alpha c).deriv

/-- The retraction of `M` onto the closed main cardioid, in the coordinate `mult`: a limb goes to its root. -/
def cardioidMap (c : MandelbrotSet) : ℂ := cycleMap (fun c => mult c / 2) 1 c

lemma cardioidMap_of_le {c : MandelbrotSet} (h : ‖mult c‖ ≤ 1) : cardioidMap c = mult c :=
  (cycleMap_of_le (ζ := fun c => mult c / 2) (n := 1) ((congrArg norm (deriv_iterate_one_alpha c)).trans_le h)).trans (deriv_iterate_one_alpha c)

lemma alpha_fixed (c : ℂ) : (fc c)^[1] (mult c / 2) = mult c / 2 ∧ Function.minimalPeriod (fc c) (mult c / 2) = 1 :=
  ⟨fc_alpha c, Function.minimalPeriod_eq_one_iff_isFixedPt.2 (fc_alpha c)⟩

/-- The retraction is locally constant off the closed main cardioid. -/
lemma cardioidMap_eventually_eq {c : MandelbrotSet} (h : 1 < ‖mult c‖) : ∀ᶠ c' in 𝓝 c, cardioidMap c' = cardioidMap c :=
  cycleMap_eventually_eq (ζ := fun c => mult c / 2) (n := 1) ((continuousAt_mult c.2).div_const 2) (Eventually.of_forall alpha_fixed) (by rwa [deriv_iterate_one_alpha])

/-- **The retraction is continuous.** -/
theorem continuous_cardioidMap : Continuous cardioidMap :=
  continuous_iff_continuousAt.2 fun c => continuousAt_cycleMap (ζ := fun c => mult c / 2) (n := 1) ((continuousAt_mult c.2).div_const 2) (Eventually.of_forall alpha_fixed)

lemma cardioidMap_pow {c : MandelbrotSet} (h : 1 < ‖mult c‖) : ∃ Q : ℕ, 1 ≤ Q ∧ cardioidMap c ^ Q = 1 := by
  have h1 : 1 < ‖deriv ((fc c)^[1]) (mult c / 2)‖ := by rwa [deriv_iterate_one_alpha]
  exact (cycleRoot_cycleMap (ζ := fun c => mult c / 2) h1 (alpha_fixed c).1 (alpha_fixed c).2).pow_eq_one c.2 (alpha_fixed c).1 h1

lemma norm_cardioidMap_le (c : MandelbrotSet) : ‖cardioidMap c‖ ≤ 1 := by
  rcases lt_or_ge 1 ‖mult c‖ with h | h
  · obtain ⟨Q, hQ, e⟩ := cardioidMap_pow h
    exact (Complex.norm_eq_one_of_pow_eq_one e (by omega)).le
  · rwa [cardioidMap_of_le h]

/-- **Lemma T at the irrational points of the boundary of the main cardioid**: `c = ω/2 - ω²/4`, `ω = e^{2πiθ}`, `θ` irrational. -/
theorem nonempty_parameterRealization_cardioid_irrational {θ : ℝ} (hθ : Irrational θ) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (exp (2 * π * I * θ) / 2 - exp (2 * π * I * θ) ^ 2 / 4) b) := by
  have hn : ‖exp (2 * π * I * θ)‖ = 1 := by
    rw [show 2 * π * I * θ = ((2 * π * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hd : deriv ((fc (paramOfMultiplier (exp (2 * π * I * θ))))^[1]) (mult (paramOfMultiplier (exp (2 * π * I * θ))) / 2) = exp (2 * π * I * θ) := by
    rw [deriv_iterate_one_alpha, mult_paramOfMultiplier hn.le]
  refine nonempty_parameterRealization_of_indifferent (c := paramOfMultiplier (exp (2 * π * I * θ))) le_rfl (alpha_fixed _).1 (by rw [hd, hn])
    (fun k hk h => ?_) b
  rw [hd, ← Complex.exp_nat_mul] at h
  obtain ⟨j, hj⟩ := Complex.exp_eq_one_iff.1 h
  have h1 : ((k * θ : ℝ) : ℂ) = ((j : ℝ) : ℂ) := by
    push_cast
    exact mul_right_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hj)
  exact (hθ.natCast_mul (by omega : k ≠ 0)).ne_int j (Complex.ofReal_injective h1)

end

end MLC.Quadratic
