import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.AEEqFun

/-!
# The zero-area route to the absence of line fields (register entry R214, node `G.3.4.4.3.1`)

The node `G.3.4.4.3.1` proposes to kill every invariant Beltrami coefficient supported on `J(f_c)`
by the zero area of `J(f_c)`. The register entry R214 says that the zero area fails for some
parameters (Avila–Lyubich arXiv:1504.02986; Dudko–Lyubich arXiv:1808.10425, as recorded at
`G.3.3.3.1`), and that the correct target is the absence of invariant line fields.

The abstract core, proved here, is that the support condition alone decides vanishing exactly by
the area:

* **`ae_eq_zero_of_support_null`**: a function vanishing off a null set vanishes almost everywhere.
* **`exists_lineField_of_pos`**: on a measurable set `J` of positive area there is a measurable
  line field (`|μ| = 1` on `J`, `μ = 0` off `J`) that does not vanish almost everywhere.
* **`support_forces_zero_iff`**: for measurable `J`, "every function supported on `J` vanishes
  a.e." holds if and only if `J` has area zero.

So on a Julia set of positive area, the absence of line fields must use the invariance
`μ = f_c^* μ` (McMullen's rigidity arguments), which is a statement about the dynamics, open for the
satellite classes of the entry and not formalized here.
-/

namespace MLC.Foundations.Ill

open MeasureTheory Set

/-- A function vanishing off a null set vanishes almost everywhere. -/
theorem ae_eq_zero_of_support_null {J : Set ℂ} (hJ : volume J = 0) (μ : ℂ → ℂ)
    (h : ∀ z ∉ J, μ z = 0) : μ =ᵐ[volume] 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hJ] with z hz
  exact h z hz

/-- **A line field on a set of positive area**: the indicator of `J`. -/
theorem exists_lineField_of_pos {J : Set ℂ} (hJm : MeasurableSet J) (hJ : 0 < volume J) :
    ∃ μ : ℂ → ℂ, Measurable μ ∧ (∀ z ∉ J, μ z = 0) ∧ (∀ z ∈ J, ‖μ z‖ = 1) ∧
      ¬ μ =ᵐ[volume] 0 := by
  refine ⟨J.indicator 1, measurable_const.indicator hJm, fun z hz => indicator_of_notMem hz _,
    fun z hz => by simp [indicator_of_mem hz], fun hae => ?_⟩
  have h0 : volume {z | J.indicator (1 : ℂ → ℂ) z ≠ 0} = 0 := by
    rw [Filter.EventuallyEq, ae_iff] at hae
    simpa using hae
  have hset : {z | J.indicator (1 : ℂ → ℂ) z ≠ 0} = J := by
    ext z
    by_cases hz : z ∈ J <;> simp [hz]
  rw [hset] at h0
  exact hJ.ne' h0

/-- **The support decides the vanishing exactly by the area.** -/
theorem support_forces_zero_iff {J : Set ℂ} (hJm : MeasurableSet J) :
    (∀ μ : ℂ → ℂ, Measurable μ → (∀ z ∉ J, μ z = 0) → μ =ᵐ[volume] 0) ↔ volume J = 0 := by
  refine ⟨fun h => ?_, fun hJ μ _ hμ => ae_eq_zero_of_support_null hJ μ hμ⟩
  by_contra hne
  obtain ⟨μ, hm, hsupp, -, hnot⟩ := exists_lineField_of_pos hJm (pos_iff_ne_zero.2 hne)
  exact hnot (h μ hm hsupp)

end MLC.Foundations.Ill
