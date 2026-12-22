import Mlc.Foundations.FIllMobius
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The thickening estimate for moduli is false as stated (register entry R213, node `G.3.2.2.2.3.2.2.2`)

The node `G.3.2.2.2.3.2.2.2` claims: if `g` is the Green function of `ℂ ∖ fill A` with pole at `∞`
and the closed `ε`-neighbourhood `N_ε(A)` lies in `{g ≤ t}`, then

  `mod(V ∖ fill N_ε(A)) ≥ mod(V ∖ fill A) − t / 2π`.

The register entry R213 says that this is false and that the Grötzsch inequality gives only the
reverse inequality `mod(V ∖ {g ≤ t}) + t/2π ≤ mod(V ∖ fill A)`. This module proves both in the
repository's model of the modulus (the extremal width of the separating `C¹` loops,
`RoundAnnulus.lean`), for `V = 𝔻` and `A` a closed disc (so `fill A = A` and `N_ε(A)` is a disc).

* **`extWidth_loopFamily_add_le`** (the Grötzsch inequality for separating loops): if `A₁`, `A₂` are
  disjoint measurable subsets of `A`, the loops of `A₁` separating `K₁ ⊇ K` from `∁O₁ ⊇ ∁O` and those
  of `A₂` separating `K₂ ⊇ K` from `∁O₂ ⊇ ∁O` have widths adding up to at most the width of the loops
  of `A` separating `K` from `∁O`.
* **`diskGreen a ρ`**: `z ↦ log |(z − a)/ρ|`, the Green function of `ℂ ∖ B̄(a, ρ)` with pole at `∞`
  (Ransford, *Potential theory in the complex plane*, §4.4): harmonic off `a`
  (`harmonicAt_diskGreen`), zero on the circle, positive outside, `g − log|z|` bounded at `∞`;
  `{g ≤ t} = B̄(a, ρ eᵗ)` (`setOf_diskGreen_le`).
* **`discModulus_add_le`** (the correct direction): for `B(a, ρ eᵗ) ⊆ 𝔻`,
  `mod(𝔻 ∖ {g ≤ t}) + t/2π ≤ mod(𝔻 ∖ B̄(a, ρ))`.
* **`not_thickeningClaim`** (the refutation): for `A = B̄(2/5, 2/5)`, `ε = 1/10`,
  `N_ε(A) = B̄(2/5, 1/2) = {g ≤ log (5/4)}`, and
  `mod(𝔻 ∖ N_ε(A)) + log(5/4)/2π < mod(𝔻 ∖ A)`. The moduli come from
  `discModulus_apolloDisc` (`FIllMobius.lean`): `mod(𝔻 ∖ A) = log 2 / 2π` and
  `mod(𝔻 ∖ N_ε(A)) ≤ log(25/16)/2π`, and `125/64 < 2`.

What is not proved: the correct form of the entry (a modulus of continuity of `A ↦ mod(V ∖ fill A)`
uniform over continua of diameter `≥ δ`), which needs the Riemann map of the complement.
-/

namespace MLC.Foundations.Ill

open MeasureTheory ENNReal Set Metric Real MLC.Research

noncomputable section

/-- **The Grötzsch inequality for separating loops.** -/
theorem extWidth_loopFamily_add_le {A A₁ A₂ K K₁ K₂ O O₁ O₂ : Set ℂ} (hA₁ : MeasurableSet A₁)
    (hA₂ : MeasurableSet A₂) (hdisj : Disjoint A₁ A₂) (h₁ : A₁ ⊆ A) (h₂ : A₂ ⊆ A) (hK₁ : K ⊆ K₁)
    (hK₂ : K ⊆ K₂) (hO₁ : O₁ ⊆ O) (hO₂ : O₂ ⊆ O) :
    extWidth volume (loopFamily A₁ K₁ O₁) + extWidth volume (loopFamily A₂ K₂ O₂) ≤
      extWidth volume (loopFamily A K O) := by
  refine (extWidth_parallel hA₁ hA₂ hdisj ?_ ?_).trans (extWidth_mono ?_)
  · rintro _ ⟨γ, hγ, hA, -, rfl⟩
    exact loopMeasure_compl_eq_zero hγ hA₁ hA
  · rintro _ ⟨γ, hγ, hA, -, rfl⟩
    exact loopMeasure_compl_eq_zero hγ hA₂ hA
  · exact union_subset (loopFamily_mono h₁ hK₁ hO₁) (loopFamily_mono h₂ hK₂ hO₂)

/-! ### The Green function of the complement of a disc -/

/-- **The Green function of `ℂ ∖ B̄(a, ρ)` with pole at `∞`**: `g(z) = log |(z − a)/ρ|`. -/
def diskGreen (a : ℂ) (ρ : ℝ) (z : ℂ) : ℝ := Real.log ‖(z - a) / (ρ : ℂ)‖

lemma diskGreen_eq {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    diskGreen a ρ z = Real.log (‖z - a‖ / ρ) := by
  rw [diskGreen, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]

/-- The Green function is harmonic off the centre. -/
theorem harmonicAt_diskGreen {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ≠ a) :
    InnerProductSpace.HarmonicAt (diskGreen a ρ) z := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have han : AnalyticAt ℂ (fun w : ℂ => (w - a) / (ρ : ℂ)) z := by fun_prop
  exact han.harmonicAt_log_norm (div_ne_zero (sub_ne_zero.2 hz) hρ')

/-- The Green function vanishes on the circle `|z − a| = ρ`. -/
theorem diskGreen_eq_zero_of_mem_sphere {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ}
    (hz : z ∈ sphere a ρ) : diskGreen a ρ z = 0 := by
  rw [diskGreen_eq hρ, mem_sphere, dist_eq_norm] at *
  rw [hz, div_self hρ.ne', Real.log_one]

/-- The Green function is positive outside the closed disc. -/
theorem diskGreen_pos {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz : z ∉ closedBall a ρ) :
    0 < diskGreen a ρ z := by
  rw [mem_closedBall, dist_eq_norm, not_le] at hz
  rw [diskGreen_eq hρ]
  exact Real.log_pos ((one_lt_div hρ).2 hz)

/-- The Green function has a logarithmic pole at `∞`: `|g(z) − log |z|| ≤ |log ρ| + log 2` for
`|z| ≥ 2 |a|`, `z ≠ 0`. -/
theorem abs_diskGreen_sub_log_le {a : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {z : ℂ} (hz0 : z ≠ 0)
    (hz : 2 * ‖a‖ ≤ ‖z‖) : |diskGreen a ρ z - Real.log ‖z‖| ≤ |Real.log ρ| + Real.log 2 := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hup : ‖z - a‖ ≤ 3 / 2 * ‖z‖ := by
    have := norm_sub_le z a; linarith
  have hlo : 1 / 2 * ‖z‖ ≤ ‖z - a‖ := by
    have := norm_sub_norm_le z a; linarith
  have hza : 0 < ‖z - a‖ := lt_of_lt_of_le (by positivity) hlo
  rw [diskGreen_eq hρ, Real.log_div hza.ne' hρ.ne']
  have h1 : Real.log ‖z - a‖ - Real.log ‖z‖ ≤ Real.log 2 := by
    rw [← Real.log_div hza.ne' hzpos.ne']
    exact Real.log_le_log (div_pos hza hzpos) (by rw [div_le_iff₀ hzpos]; linarith)
  have h2 : -Real.log 2 ≤ Real.log ‖z - a‖ - Real.log ‖z‖ := by
    rw [← Real.log_div hza.ne' hzpos.ne', ← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hzpos]; linarith)
  rw [abs_le]
  constructor <;> cases abs_cases (Real.log ρ) <;> linarith

/-- **The sublevel sets of the Green function are the concentric discs**: `{g ≤ t} = B̄(a, ρ eᵗ)`. -/
theorem setOf_diskGreen_le {a : ℂ} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    {z | diskGreen a ρ z ≤ t} = closedBall a (ρ * Real.exp t) := by
  ext z
  simp only [mem_ofPred_eq, mem_closedBall, dist_eq_norm, diskGreen_eq hρ]
  rcases (norm_nonneg (z - a)).eq_or_lt with h | h
  · rw [← h, zero_div, Real.log_zero]
    exact ⟨fun _ => by positivity, fun _ => ht⟩
  · rw [Real.log_le_iff_le_exp (div_pos h hρ), div_le_iff₀ hρ, mul_comm]

/-! ### The correct direction: Grötzsch -/

/-- **The Grötzsch direction of the thickening estimate**, for a disc: removing the sublevel set
`{g ≤ t} = B̄(a, ρ eᵗ)` costs at least `t / 2π` of modulus. -/
theorem discModulus_add_le {a : ℂ} {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hsub : ball a (ρ * Real.exp t) ⊆ ball (0 : ℂ) 1) :
    discModulus {z | diskGreen a ρ z ≤ t} + ENNReal.ofReal (t / (2 * π)) ≤
      discModulus (closedBall a ρ) := by
  rw [setOf_diskGreen_le hρ ht.le]
  have hlt : ρ < ρ * Real.exp t := lt_mul_of_one_lt_right hρ (Real.one_lt_exp_iff.2 ht)
  have hround := extWidth_loopFamily_round_open (c := a) hρ hlt
  have hlog : Real.log (ρ * Real.exp t / ρ) = t := by
    rw [mul_div_cancel_left₀ _ hρ.ne', Real.log_exp]
  rw [hlog] at hround
  rw [← hround]
  unfold discModulus discLoops
  refine extWidth_loopFamily_add_le (measurableSet_ball.diff measurableSet_closedBall)
    (measurableSet_ball.diff measurableSet_closedBall) ?_
    (sdiff_subset_sdiff_right (closedBall_subset_closedBall hlt.le))
    (sdiff_subset_sdiff hsub (subset_refl _)) (closedBall_subset_closedBall hlt.le) subset_rfl
    subset_rfl hsub
  rw [Set.disjoint_left]
  rintro z ⟨-, hz⟩ ⟨hz', -⟩
  exact hz (ball_subset_closedBall hz')

/-! ### The counterexample -/

/-- **The thickening claim of the node, for discs in the unit disc**: whenever the closed
`ε`-neighbourhood `N_ε(A)` of the disc `A = B̄(a, ρ)` lies in `𝔻` and in the sublevel set
`{g ≤ t}` of its Green function, `mod(𝔻 ∖ N_ε(A)) ≥ mod(𝔻 ∖ A) − t / 2π`. -/
def ThickeningClaim : Prop :=
  ∀ (a : ℂ) (ρ ε t : ℝ), 0 < ρ → 0 < ε → 0 ≤ t →
    cthickening ε (closedBall a ρ) ⊆ ball (0 : ℂ) 1 →
    cthickening ε (closedBall a ρ) ⊆ {z | diskGreen a ρ z ≤ t} →
    discModulus (closedBall a ρ) ≤
      discModulus (cthickening ε (closedBall a ρ)) + ENNReal.ofReal (t / (2 * π))

lemma apolloDisc_half : apolloDisc (1 / 2) (1 / 2) = closedBall ((2 / 5 : ℝ) : ℂ) (2 / 5) := by
  unfold apolloDisc apolloCenter apolloRadius
  norm_num

lemma apolloDisc_sub : apolloDisc (15 / 26) (16 / 25) ⊆ closedBall ((2 / 5 : ℝ) : ℂ) (1 / 2) := by
  unfold apolloDisc apolloCenter apolloRadius
  refine closedBall_subset_closedBall' ?_
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  norm_num [abs_of_neg, abs_of_pos]

/-- **The thickening claim is false**: `A = B̄(2/5, 2/5)`, `ε = 1/10`, `t = log (5/4)`. -/
theorem not_thickeningClaim : ¬ ThickeningClaim := by
  intro h
  have hN : cthickening (1 / 10) (closedBall ((2 / 5 : ℝ) : ℂ) (2 / 5)) =
      closedBall ((2 / 5 : ℝ) : ℂ) (1 / 2) := by
    rw [cthickening_closedBall (by norm_num) (by norm_num)]; norm_num
  have hlog54 : 0 ≤ Real.log (5 / 4) := Real.log_nonneg (by norm_num)
  have hclaim := h ((2 / 5 : ℝ) : ℂ) (2 / 5) (1 / 10) (Real.log (5 / 4)) (by norm_num)
    (by norm_num) hlog54 ?_ ?_
  rotate_left
  · rw [hN]
    refine closedBall_subset_ball' ?_
    rw [dist_eq_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
    norm_num [abs_of_pos]
  · rw [hN, setOf_diskGreen_le (by norm_num) hlog54, Real.exp_log (by norm_num)]
    norm_num
  rw [hN, ← apolloDisc_half] at hclaim
  have hA := discModulus_apolloDisc (s := 1 / 2) (r := 1 / 2) (by norm_num [abs_of_pos])
    (by norm_num) (by norm_num)
  have hB := discModulus_anti apolloDisc_sub
  rw [discModulus_apolloDisc (by norm_num [abs_of_pos]) (by norm_num) (by norm_num)] at hB
  rw [hA] at hclaim
  have hpi : 0 < 2 * π := by positivity
  have key : ENNReal.ofReal (Real.log (1 / (1 / 2)) / (2 * π)) ≤
      ENNReal.ofReal (Real.log (1 / (16 / 25)) / (2 * π)) +
        ENNReal.ofReal (Real.log (5 / 4) / (2 * π)) :=
    hclaim.trans (add_le_add hB le_rfl)
  have hl1 : 0 ≤ Real.log (1 / (16 / 25)) / (2 * π) :=
    div_nonneg (Real.log_nonneg (by norm_num)) hpi.le
  have hl2 : 0 ≤ Real.log (5 / 4) / (2 * π) := div_nonneg hlog54 hpi.le
  rw [← ENNReal.ofReal_add hl1 hl2, ENNReal.ofReal_le_ofReal_iff (add_nonneg hl1 hl2),
    ← add_div, div_le_div_iff_of_pos_right hpi,
    ← Real.log_mul (by norm_num) (by norm_num)] at key
  have : Real.log (1 / (16 / 25) * (5 / 4)) < Real.log (1 / (1 / 2)) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end

end MLC.Foundations.Ill
