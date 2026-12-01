import Mlc.Research.ExtremalLength
import Mlc.Research.Wave.WG1Flower
/-!
# Pushing a family forward under an iterate of the petal dynamics

The transform rules of the pull-off (Dudko–Lyubich, arXiv:2309.02107, §3 and the proof of the
non-spiraling case in §6) push a lamination forward by `f_*` and the immersion `ι^*`, and the Wave
Lemma pays the degree of the iterate (`2^{-n}` in the published proof). The pullback law of
`Mlc/Research/ExtremalLength.lean` (`extWidth_pullback_le`: if `φ` carries the curves of `Γ_X` to
curves of `Γ_Y` and `φ_*(J² m_X) ≤ d m_Y`, then `W(Γ_X) ≤ d W(Γ_Y)`) bounds the loss by the
multiplicity `d` of the area formula. This module combines it with the count of critical visits of
`WG1Flower`: if the multiplicity of the iterate `f^n` on a petal-piece is `2^{v}`, `v` the number of
passes of the petal index through the critical petal, then `d = 2^v ≤ 2^{n/q+1}` and the loss is at
most `2^{n/q+1}`, independent of `q` and `p`, in place of `2^n`.

Not proved: that the multiplicity of a dynamical iterate on a petal-piece equals `2^{v}`
(`hmult` is a hypothesis).
-/

namespace MLC.Research.WG1

open MeasureTheory ENNReal MLC.Research

noncomputable section

/-- **The loss of a push-forward is at most `2^{n/q+1}`, uniformly in `q`.** Let `φ` carry the curves
of `Γ_X` to curves of `Γ_Y` (with the weights `J`) and let the area multiplicity of `φ` be at most
`2^{v}`, where `v` is the number of visits of the orbit `k + p j` (`j < n`, `gcd p q = 1`) of the
petal index to the critical petal. Then `W(Γ_X) ≤ 2^{n/q+1} W(Γ_Y)`. -/
theorem width_pullback_critical_visits {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {mX : Measure α} {mY : Measure β} {ΓX : Set (Measure α)} {ΓY : Set (Measure β)}
    {φ : α → β} {J : α → ℝ≥0∞} {q p k n : ℕ} (hp : IsUnit (p : ZMod q))
    (hφ : Measurable φ) (hJ : Measurable J)
    (hmult : (mX.withDensity fun x => J x ^ 2).map φ ≤
      ((2 ^ visits q p k n {0} : ℕ) : ℝ≥0∞) • mY)
    (hcurve : ∀ μ ∈ ΓX, (μ.withDensity J).map φ ∈ ΓY) :
    extWidth mX ΓX ≤ ((2 ^ (n / q + 1) : ℕ) : ℝ≥0∞) * extWidth mY ΓY := by
  have hd0 : ((2 ^ visits q p k n {0} : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (pow_pos (by norm_num : 0 < 2) _).ne'
  have hdtop : ((2 ^ visits q p k n {0} : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h := extWidth_pullback_le hφ hJ hd0 hdtop hmult hcurve
  have hle : ((2 ^ visits q p k n {0} : ℕ) : ℝ≥0∞) ≤ ((2 ^ (n / q + 1) : ℕ) : ℝ≥0∞) := by
    exact_mod_cast critical_degree_le (k := k) hp
  exact h.trans (mul_le_mul_of_nonneg_right hle (zero_le _))

end

end MLC.Research.WG1
