import Mlc.Foundations.FKoebeLocal
import Mathlib.Analysis.Complex.TaylorSeries
import Mlc.Research.QuasiInvariance

/-!
# The class `S` of normalized univalent functions

Following Pommerenke, *Univalent functions*, §1.1, and Duren, *Univalent functions*, §1.1:

* **Definition `IsSchlicht f`** (`f ∈ S`): `f` is holomorphic and injective on the unit disc
  `𝔻 = ball 0 1`, `f 0 = 0` and `f' 0 = 1`.
* **Definition `coeff f n`**: the Taylor coefficient `aₙ = f⁽ⁿ⁾(0) / n!`; `hasSum_coeff` is the
  Taylor expansion `f z = Σ aₙ zⁿ` on `𝔻` (Mathlib's `Complex.hasSum_taylorSeries_on_ball`), and
  `coeff_two` writes `a₂ = f''(0)/2`.
* **Non-vacuity**: the identity (`isSchlicht_id`) and the **Koebe function**
  `k(z) = z/(1-z)²` (`isSchlicht_koebe`) belong to `S`, and `a₂(k) = 2` (`coeff_two_koebe`), so the
  bound `|a₂| ≤ 2` of Bieberbach (`FKoebeBieberbach.lean`) is attained.
* `IsSchlicht.deriv_ne_zero`: the derivative of `f ∈ S` vanishes nowhere on `𝔻`
  (`deriv_ne_zero_of_injOn`), and `qcEmbedding_of_injOn`: a univalent map is a `C¹` embedding of
  dilatation `1` in the sense of the repository (`MLC.Research.QcEmbedding`), with no hypothesis on
  its derivative.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology
open scoped Nat

/-- **The class `S`**: `f` is holomorphic and injective on the unit disc, `f 0 = 0`, `f' 0 = 1`
(Pommerenke, *Univalent functions*, §1.1; Duren, §1.1). -/
structure IsSchlicht (f : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  injOn : InjOn f (ball 0 1)
  map_zero : f 0 = 0
  deriv_zero : deriv f 0 = 1

/-- The `n`-th Taylor coefficient `aₙ = f⁽ⁿ⁾(0)/n!` of `f` at `0`. -/
noncomputable def coeff (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / n !

/-- The Taylor expansion `f z = Σ aₙ zⁿ` of a holomorphic function on the unit disc. -/
lemma hasSum_coeff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : HasSum (fun n => coeff f n * z ^ n) (f z) := by
  convert Complex.hasSum_taylorSeries_on_ball hf hz using 1
  ext n
  simp only [coeff, sub_zero, smul_eq_mul]
  field_simp

lemma coeff_zero (f : ℂ → ℂ) : coeff f 0 = f 0 := by simp [coeff]

lemma coeff_one (f : ℂ → ℂ) : coeff f 1 = deriv f 0 := by simp [coeff]

/-- `a₂ = f''(0)/2`. -/
lemma coeff_two (f : ℂ → ℂ) : coeff f 2 = deriv (deriv f) 0 / 2 := by
  simp [coeff, iteratedDeriv_succ]

lemma IsSchlicht.coeff_zero {f : ℂ → ℂ} (hf : IsSchlicht f) : coeff f 0 = 0 := by
  simp [Koebe.coeff_zero, hf.map_zero]

lemma IsSchlicht.coeff_one {f : ℂ → ℂ} (hf : IsSchlicht f) : coeff f 1 = 1 := by
  simp [Koebe.coeff_one, hf.deriv_zero]

/-- The derivative of a function of class `S` vanishes nowhere on the disc. -/
lemma IsSchlicht.deriv_ne_zero {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    deriv f z ≠ 0 :=
  deriv_ne_zero_of_injOn isOpen_ball hf.differentiableOn hf.injOn hz

/-- A function of class `S` vanishes only at `0`. -/
lemma IsSchlicht.ne_zero {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (hz0 : z ≠ 0) : f z ≠ 0 := by
  intro h
  exact hz0 (hf.injOn hz (mem_ball_self one_pos) (h.trans hf.map_zero.symm))

/-- **A univalent map is a conformal embedding**: a holomorphic injective map on an open set is a
`C¹` embedding of dilatation `1` (`MLC.Research.QcEmbedding`). -/
theorem qcEmbedding_of_injOn {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) : MLC.Research.QcEmbedding U f 1 :=
  MLC.Research.QcEmbedding.of_holomorphic hU hf hinj fun _ hz =>
    deriv_ne_zero_of_injOn hU hf hinj hz

/-! ### Non-vacuity: the identity and the Koebe function -/

/-- The identity belongs to `S`. -/
lemma isSchlicht_id : IsSchlicht id where
  differentiableOn := differentiableOn_id
  injOn := injOn_id _
  map_zero := rfl
  deriv_zero := deriv_id 0

/-- The **Koebe function** `k(z) = z/(1-z)²`, the extremal function of the class `S`. -/
noncomputable def koebe (z : ℂ) : ℂ := z / (1 - z) ^ 2

lemma one_sub_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 - z ≠ 0 := by
  intro h
  have : z = 1 := by linear_combination -h
  rw [this, mem_ball_zero_iff, norm_one] at hz
  exact lt_irrefl _ hz

lemma hasDerivAt_koebe {z : ℂ} (hz : 1 - z ≠ 0) :
    HasDerivAt koebe ((1 + z) / (1 - z) ^ 3) z := by
  have h1 : HasDerivAt (fun w : ℂ => (1 - w) ^ 2) (2 * (1 - z) * (-1)) z := by
    have := ((hasDerivAt_id z).const_sub 1).fun_pow 2
    simpa [mul_comm] using this
  have h := (hasDerivAt_id z).div h1 (pow_ne_zero 2 hz)
  refine h.congr_deriv ?_
  simp only [id]
  field_simp
  ring

lemma deriv_koebe_eventually :
    deriv koebe =ᶠ[𝓝 0] fun z => (1 + z) / (1 - z) ^ 3 := by
  have : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ball (0 : ℂ) 1 := isOpen_ball.eventually_mem (mem_ball_self one_pos)
  filter_upwards [this] with z hz
  exact (hasDerivAt_koebe (one_sub_ne_zero_of_mem_ball hz)).deriv

/-- The Koebe function belongs to `S`. -/
theorem isSchlicht_koebe : IsSchlicht koebe where
  differentiableOn z hz :=
    (hasDerivAt_koebe (one_sub_ne_zero_of_mem_ball hz)).differentiableAt.differentiableWithinAt
  injOn z₁ hz₁ z₂ hz₂ h := by
    have h1 := one_sub_ne_zero_of_mem_ball hz₁
    have h2 := one_sub_ne_zero_of_mem_ball hz₂
    have hprod : (z₁ - z₂) * (1 - z₁ * z₂) = 0 := by
      simp only [koebe] at h
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.1 hprod with h' | h'
    · exact sub_eq_zero.1 h'
    · exfalso
      have hlt : ‖z₁ * z₂‖ < 1 := by
        rw [norm_mul]
        rw [mem_ball_zero_iff] at hz₁ hz₂
        nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      have : z₁ * z₂ = 1 := by linear_combination -h'
      rw [this, norm_one] at hlt
      exact lt_irrefl _ hlt
  map_zero := by simp [koebe]
  deriv_zero := by
    rw [(hasDerivAt_koebe (by norm_num)).deriv]
    norm_num

/-- The second coefficient of the Koebe function is `2`. -/
theorem coeff_two_koebe : coeff koebe 2 = 2 := by
  rw [coeff_two, deriv_koebe_eventually.deriv_eq]
  have h1 : HasDerivAt (fun w : ℂ => (1 - w) ^ 3) (3 * (1 - 0) ^ 2 * (-1)) 0 := by
    have := ((hasDerivAt_id (0 : ℂ)).const_sub 1).fun_pow 3
    simpa [mul_comm] using this
  have h : HasDerivAt (fun z : ℂ => (1 + z) / (1 - z) ^ 3) _ 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).div h1 (by norm_num)
  rw [h.deriv]
  norm_num

end MLC.Foundations.Koebe
