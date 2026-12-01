import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A univalent holomorphic map has a nonvanishing derivative

**Theorem `deriv_ne_zero_of_injOn`.** If `f` is holomorphic and injective on an open set `U ⊆ ℂ`,
then `f' (z₀) ≠ 0` for every `z₀ ∈ U` (Ahlfors, *Complex analysis*, ch. 4, §3.3; Conway, IV.7.6;
Pommerenke, *Univalent functions*, §1.1).

The proof is the classical local normal form: if `f'(z₀) = 0`, then `f - f(z₀)` has a zero of order
`n ≥ 2` at `z₀` (it is not locally constant since `f` is injective), so `f - f(z₀) = ψⁿ` near `z₀`
with `ψ(z₀) = 0`, `ψ'(z₀) ≠ 0`; by the inverse function theorem `ψ` maps a neighbourhood of `z₀`
onto a neighbourhood of `0`, which contains two distinct points `w` and `e^{2πi/n} w` with the
same `n`-th power, and their preimages have the same image under `f`.

This is the hypothesis `deriv φ z ≠ 0` of `MLC.Research.QcEmbedding.of_holomorphic`, which is
therefore automatic for univalent maps (`MLC.Foundations.Koebe.qcEmbedding_of_injOn` below).
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology Real

/-- **A univalent holomorphic map has a nonvanishing derivative.** -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    deriv f z₀ ≠ 0 := by
  intro hd
  have ha : AnalyticAt ℂ f z₀ := hf.analyticAt (hU.mem_nhds hz₀)
  set g : ℂ → ℂ := fun z => f z - f z₀ with hg_def
  have hga : AnalyticAt ℂ g z₀ := ha.sub analyticAt_const
  -- `g` is not locally zero
  have hne_top : analyticOrderAt g z₀ ≠ ⊤ := by
    intro htop
    rw [analyticOrderAt_eq_top] at htop
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 ((hU.eventually_mem hz₀).and htop)
    have hmem : dist (z₀ + (ε / 2 : ℝ)) z₀ < ε := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      linarith
    obtain ⟨h1U, h1g⟩ := hball hmem
    have heq : z₀ + (ε / 2 : ℝ) = z₀ := hinj h1U hz₀ (sub_eq_zero.1 h1g)
    have : ((ε / 2 : ℝ) : ℂ) = 0 := by linear_combination heq
    have : ε / 2 = 0 := by exact_mod_cast this
    linarith
  -- the order is at least two
  have h2 : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt g z₀ := by
    rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hga]
    intro i hi
    interval_cases i
    · simp [g]
    · rw [iteratedDeriv_one]
      have : deriv g z₀ = deriv f z₀ := by
        simp only [g]
        exact deriv_sub_const (f z₀)
      rw [this, hd]
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 hne_top
  have hn2 : 2 ≤ n := by
    rw [← hn] at h2
    exact_mod_cast h2
  obtain ⟨h, hha, hh0, hgh⟩ := (hga.analyticOrderAt_eq_natCast).1 hn.symm
  have hn0 : n ≠ 0 := by omega
  -- an `n`-th root of `h`
  set c : ℂ := h z₀ ^ ((n : ℂ)⁻¹) with hc_def
  set k : ℂ → ℂ := fun z => (h z / h z₀) ^ ((n : ℂ)⁻¹) with hk_def
  have hslit : h z₀ / h z₀ ∈ slitPlane := by rw [div_self hh0]; exact one_mem_slitPlane
  have hka : AnalyticAt ℂ k z₀ := (hha.div analyticAt_const hh0).cpow analyticAt_const hslit
  have hk0 : k z₀ = 1 := by simp [k, div_self hh0]
  have hc0 : c ≠ 0 := by
    rw [hc_def, Ne, cpow_eq_zero_iff]
    exact fun h' => hh0 h'.1
  set ψ : ℂ → ℂ := fun z => (z - z₀) * (c * k z) with hψ_def
  have hψa : AnalyticAt ℂ ψ z₀ := (analyticAt_id.sub analyticAt_const).mul
    (analyticAt_const.mul hka)
  have hψ0 : ψ z₀ = 0 := by simp [ψ]
  have hψd : HasStrictDerivAt ψ c z₀ := by
    have h1 : HasDerivAt ψ (1 * (c * k z₀) + (z₀ - z₀) * deriv (fun z => c * k z) z₀) z₀ :=
      ((hasDerivAt_id z₀).sub_const z₀).mul
        (analyticAt_const.mul hka).differentiableAt.hasDerivAt
    have h2 : deriv ψ z₀ = c := by
      rw [h1.deriv, hk0]
      ring
    exact h2 ▸ hψa.hasStrictDerivAt
  have hpow : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ g z = ψ z ^ n := by
    filter_upwards [hU.mem_nhds hz₀, hgh] with z hzU hz
    refine ⟨hzU, ?_⟩
    rw [hz, smul_eq_mul]
    simp only [ψ, k, c, mul_pow, cpow_nat_inv_pow _ hn0]
    field_simp
  -- the image of a neighbourhood of `z₀` under `ψ` is a neighbourhood of `0`
  have himg : ψ '' {z | z ∈ U ∧ g z = ψ z ^ n} ∈ 𝓝 (0 : ℂ) := by
    rw [← hψ0, ← hψd.map_nhds_eq hc0]
    exact image_mem_map hpow
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 himg
  set ω : ℂ := exp (2 * π * I / n) with hω_def
  have hω : IsPrimitiveRoot ω n := isPrimitiveRoot_exp n hn0
  have hω1 : ω ≠ 1 := hω.ne_one (by omega)
  have hωn : ‖ω‖ = 1 := hω.norm'_eq_one hn0
  set w₁ : ℂ := ((ε / 2 : ℝ) : ℂ) with hw₁
  have hw₁n : ‖w₁‖ = ε / 2 := by
    rw [hw₁, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hw₁0 : w₁ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw₁n
    linarith
  have hm₁ : w₁ ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, hw₁n]
    linarith
  have hm₂ : w₁ * ω ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, norm_mul, hw₁n, hωn, mul_one]
    linarith
  obtain ⟨z₁, ⟨hz₁U, hz₁g⟩, hz₁⟩ := hball hm₁
  obtain ⟨z₂, ⟨hz₂U, hz₂g⟩, hz₂⟩ := hball hm₂
  have hgeq : g z₁ = g z₂ := by
    rw [hz₁g, hz₂g, hz₁, hz₂, mul_pow, hω.pow_eq_one, mul_one]
  have hfeq : f z₁ = f z₂ := by
    simp only [g] at hgeq
    linear_combination hgeq
  have hzeq : z₁ = z₂ := hinj hz₁U hz₂U hfeq
  have : w₁ = w₁ * ω := by rw [← hz₂, ← hzeq, hz₁]
  apply hω1
  have := mul_left_cancel₀ hw₁0 (this.symm.trans (mul_one w₁).symm)
  exact this

end MLC.Foundations.Koebe
