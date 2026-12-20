import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Redkin's comparison of logarithms and the one-level transfer

Source: D. Redkin, *Shrinking satellite copies of the Mandelbrot set with angles ±1/q and growing
denominators* (Zenodo, doi:10.5281/zenodo.25247529), §2.2 and Lemma 2.3. The preprint is a **claim**
(AI-assisted, not independently verified; `docs/issues/101-satellite-copies-preprint.md`,
`docs/redkin/README.md`). This file proves, **without any analytic hypothesis about the Mandelbrot
set**, the real and complex inequalities of its backward step. Its theorems are statements about
numbers `Z, T, R, w, D` and complex numbers `M, Λ` only.

* `ratio_bounds` and `sub_bound` are (2.6)–(2.7): if `(A − a)² ≤ D A a` with `A, a > 0` then
  `K⁻¹ ≤ A / a ≤ K` and, for complex `Λ, M` with `|Λ − M|² ≤ D Re Λ Re M`,
  `|Λ − M| ≤ (K − 1) Re M` and `|Λ − M| ≤ √D √(Re Λ Re M)`, where `K = 1 + D/2 + √(D + D²/4)`
  and `K + K⁻¹ − 2 = D` (`K_add_inv`).
* `one_level_transfer` is Lemma 2.3 with the order of the constants of its proof: given the constants of
  the estimates (2.2), (2.3), (2.5) and the start constant `B₀`, there are `B ≥ B₀`, `η > 0` and a threshold
  `Q` such that `R ≤ 2B/T` and `w ≤ η Z T` give `|Λ| ≤ B/Z`, with no loss that multiplies from step to step.
  It is split into the two stages of the proof of Lemma 2.3: first `|Λ| ≤ c*` (2.9) without (2.2)
  (`norm_le_cs_core`), at every parameter of the copy; then `|Λ| ≤ B/Z` once (2.2) is available, which
  Proposition 2.1 gives only when `R ≤ c*` holds on the whole copy.
  Here `M` is the parent logarithm of (2.3) (`|M − 2πiθ| ≤ C₁R/Z²`, `Re M ≤ C₁R²/Z²`, `|θ| = 1/Z`),
  `Λ` the logarithm of the comparison (2.5) (`|Λ − M|² ≤ D Re Λ Re M`, `D ≤ C_cmp w²`), and
  `Re Λ ≤ C₂|Λ|²` is (2.2) when `|Λ| ≤ c*`.
-/

namespace MLC.Research.RedkinLogs

open Real

/-- The constant `K = 1 + D/2 + √(D + D²/4)` of (2.6). -/
noncomputable def K (D : ℝ) : ℝ := 1 + D / 2 + Real.sqrt (D + D ^ 2 / 4)

section Algebra

variable {D : ℝ}

theorem sqrt_sq_eq (hD : 0 ≤ D) : Real.sqrt (D + D ^ 2 / 4) ^ 2 = D + D ^ 2 / 4 :=
  Real.sq_sqrt (by positivity)

theorem one_le_K (hD : 0 ≤ D) : 1 ≤ K D := by
  unfold K
  have := Real.sqrt_nonneg (D + D ^ 2 / 4)
  linarith

/-- `K` and its inverse: `K⁻¹ = 1 + D/2 − √(D + D²/4)`. -/
theorem K_inv (hD : 0 ≤ D) : (K D)⁻¹ = 1 + D / 2 - Real.sqrt (D + D ^ 2 / 4) := by
  have h := sqrt_sq_eq hD
  refine inv_eq_of_mul_eq_one_right ?_
  unfold K
  nlinarith [h]

/-- (2.6): `K + K⁻¹ − 2 = D`. -/
theorem K_add_inv (hD : 0 ≤ D) : K D + (K D)⁻¹ - 2 = D := by
  rw [K_inv hD]; unfold K; ring

/-- `(K − 1)² = D K`. -/
theorem K_sub_one_sq (hD : 0 ≤ D) : (K D - 1) ^ 2 = D * K D := by
  unfold K
  have h := sqrt_sq_eq hD
  nlinarith [h]

/-- `K − 1 ≤ D + √D`. -/
theorem K_sub_one_le (hD : 0 ≤ D) : K D - 1 ≤ D + Real.sqrt D := by
  unfold K
  have hs : Real.sqrt (D + D ^ 2 / 4) ≤ Real.sqrt D + D / 2 := by
    apply Real.sqrt_le_iff.2
    refine ⟨by positivity, ?_⟩
    have h1 : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
    have h2 : 0 ≤ Real.sqrt D := Real.sqrt_nonneg D
    nlinarith [mul_nonneg h2 hD]
  linarith

/-- (2.7), the first part: `K⁻¹ ≤ A/a ≤ K` when `(A − a)² ≤ D A a`. -/
theorem ratio_bounds {A a : ℝ} (hD : 0 ≤ D) (ha : 0 < a) (h : (A - a) ^ 2 ≤ D * A * a) :
    (K D)⁻¹ ≤ A / a ∧ A / a ≤ K D := by
  set x := A / a with hx
  have hxa : A = x * a := by rw [hx]; field_simp
  have h' : (x - 1) ^ 2 ≤ D * x := by
    have : (x * a - a) ^ 2 ≤ D * (x * a) * a := by rw [← hxa]; exact h
    have h2 : a ^ 2 * (x - 1) ^ 2 ≤ a ^ 2 * (D * x) := by nlinarith [this]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hs := sqrt_sq_eq hD
  have hc : (x - (1 + D / 2)) ^ 2 ≤ Real.sqrt (D + D ^ 2 / 4) ^ 2 := by
    rw [hs]; nlinarith [h']
  have habs := abs_le_of_sq_le_sq' hc (Real.sqrt_nonneg _)
  rw [K_inv hD]
  unfold K
  constructor <;> linarith [habs.1, habs.2]

end Algebra

/-- (2.7): for complex `Λ, M` with `|Λ − M|² ≤ D Re Λ Re M`, positive real parts:
`|Λ − M| ≤ (K − 1) Re M` and `|Λ − M| ≤ √D √(Re Λ Re M)`. -/
theorem sub_bound {D : ℝ} {Λ M : ℂ} (hD : 0 ≤ D) (hΛ : 0 < Λ.re) (hM : 0 < M.re)
    (h : ‖Λ - M‖ ^ 2 ≤ D * Λ.re * M.re) :
    ‖Λ - M‖ ≤ (K D - 1) * M.re ∧ ‖Λ - M‖ ≤ Real.sqrt D * Real.sqrt (Λ.re * M.re) := by
  have hre : (Λ.re - M.re) ^ 2 ≤ ‖Λ - M‖ ^ 2 := by
    have := Complex.abs_re_le_norm (Λ - M)
    have h2 : |(Λ - M).re| ^ 2 ≤ ‖Λ - M‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) this 2
    simpa [sq_abs] using h2
  have hratio := (ratio_bounds hD hM (hre.trans h)).2
  have hA : Λ.re ≤ K D * M.re := by
    have := (div_le_iff₀ hM).1 hratio
    simpa using this
  constructor
  · have hK1 : 0 ≤ K D - 1 := by linarith [one_le_K hD]
    have h2 : ‖Λ - M‖ ^ 2 ≤ ((K D - 1) * M.re) ^ 2 := by
      calc ‖Λ - M‖ ^ 2 ≤ D * Λ.re * M.re := h
        _ ≤ D * (K D * M.re) * M.re := by
          have := mul_le_mul_of_nonneg_left hA hD
          nlinarith [this, hM.le]
        _ = ((K D - 1) * M.re) ^ 2 := by rw [mul_pow, K_sub_one_sq hD]; ring
    exact abs_le_of_sq_le_sq' h2 (mul_nonneg hK1 hM.le) |>.2
  · have h2 : ‖Λ - M‖ ^ 2 ≤ (Real.sqrt D * Real.sqrt (Λ.re * M.re)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hD, Real.sq_sqrt (by positivity)]
      calc ‖Λ - M‖ ^ 2 ≤ D * Λ.re * M.re := h
        _ = D * (Λ.re * M.re) := by ring
    exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- `K − 1 ≤ (C₀ + √C₀) w²` for `D ≤ C₀ w²` and `w ≥ 1`. -/
theorem K_sub_one_le_weight {C₀ D w : ℝ} (hC₀ : 0 ≤ C₀) (hD : 0 ≤ D) (hDw : D ≤ C₀ * w ^ 2)
    (hw : 1 ≤ w) : K D - 1 ≤ (C₀ + Real.sqrt C₀) * w ^ 2 := by
  have hw0 : 0 ≤ w := by linarith
  have h1 : K D - 1 ≤ D + Real.sqrt D := K_sub_one_le hD
  have h2 : Real.sqrt D ≤ Real.sqrt C₀ * w := by
    calc Real.sqrt D ≤ Real.sqrt (C₀ * w ^ 2) := Real.sqrt_le_sqrt hDw
      _ = Real.sqrt C₀ * w := by rw [Real.sqrt_mul hC₀, Real.sqrt_sq hw0]
  have h3 : w ≤ w ^ 2 := by nlinarith
  have h5 : Real.sqrt C₀ * w ≤ Real.sqrt C₀ * w ^ 2 :=
    mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
  have h6 : (C₀ + Real.sqrt C₀) * w ^ 2 = C₀ * w ^ 2 + Real.sqrt C₀ * w ^ 2 := by ring
  linarith

/-- The two smallness constants of the proof of Lemma 2.3: `δ₀` with
`(C₀ + √C₀) C δ₀² ≤ c*/3` (the first difference bound stays below `c*/3`) and `√C₀ C δ₀ ≤ 1/2`
(the second difference bound halves). -/
theorem exists_small {C C₀ cs : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hcs : 0 < cs) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ (C₀ + Real.sqrt C₀) * C * δ₀ ^ 2 ≤ cs / 3 ∧
      Real.sqrt C₀ * C * δ₀ ≤ 1 / 2 := by
  set S := C₀ + Real.sqrt C₀ with hS
  have hs0 : 0 ≤ Real.sqrt C₀ := Real.sqrt_nonneg _
  have hS0 : 0 ≤ S := by positivity
  have hSC : 0 ≤ S * C := mul_nonneg hS0 (by linarith)
  have hp : 0 ≤ Real.sqrt C₀ * C := mul_nonneg hs0 (by linarith)
  have hq1 : 0 < cs / (3 * (S * C + 1)) := by positivity
  have hq2 : 0 < 1 / (2 * (Real.sqrt C₀ * C + 1)) := by positivity
  refine ⟨min (min 1 (cs / (3 * (S * C + 1)))) (1 / (2 * (Real.sqrt C₀ * C + 1))),
    lt_min (lt_min one_pos hq1) hq2, ?_, ?_⟩
  · set δ₀ := min (min 1 (cs / (3 * (S * C + 1)))) (1 / (2 * (Real.sqrt C₀ * C + 1))) with hδ₀
    have hδ0 : 0 < δ₀ := lt_min (lt_min one_pos hq1) hq2
    have hδ1 : δ₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ2 : δ₀ ≤ cs / (3 * (S * C + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    have h1 : δ₀ ^ 2 ≤ δ₀ := by nlinarith
    have h2 : S * C * δ₀ ^ 2 ≤ S * C * δ₀ := mul_le_mul_of_nonneg_left h1 hSC
    have h3 : S * C * δ₀ ≤ S * C * (cs / (3 * (S * C + 1))) := mul_le_mul_of_nonneg_left hδ2 hSC
    have h4 : S * C * (cs / (3 * (S * C + 1))) ≤ cs / 3 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hcs]
    linarith
  · set δ₀ := min (min 1 (cs / (3 * (S * C + 1)))) (1 / (2 * (Real.sqrt C₀ * C + 1))) with hδ₀
    have hδ3 : δ₀ ≤ 1 / (2 * (Real.sqrt C₀ * C + 1)) := min_le_right _ _
    have h1 : Real.sqrt C₀ * C * δ₀ ≤ Real.sqrt C₀ * C * (1 / (2 * (Real.sqrt C₀ * C + 1))) :=
      mul_le_mul_of_nonneg_left hδ3 hp
    have h2 : Real.sqrt C₀ * C * (1 / (2 * (Real.sqrt C₀ * C + 1))) ≤ 1 / 2 := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith

/-- The first stage of the core of Lemma 2.3: without the quadratic estimate (2.2), the smallness
`w R / Z ≤ δ₀` already gives `|Λ| ≤ c*` (the bound (2.9)). It holds at every parameter of the copy, so
that `R ≤ c*` on the whole copy follows before (2.2) is applied. -/
theorem norm_le_cs_core {C C₀ cs δ₀ Z R w D : ℝ} {μ M Λ : ℂ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀)
    (hcs : 0 < cs) (hsmall : (C₀ + Real.sqrt C₀) * C * δ₀ ^ 2 ≤ cs / 3)
    (hZ1 : 1 ≤ Z) (hZ2 : 6 * π / cs ≤ Z) (hZ3 : 3 * C ≤ Z)
    (hR : 0 ≤ R) (hRcs : R ≤ cs) (hw : 1 ≤ w) (hx : w * R / Z ≤ δ₀)
    (hμ : ‖μ‖ ≤ 2 * π / Z) (hM1 : ‖M - μ‖ ≤ C * R / Z ^ 2) (hM2 : M.re ≤ C * R ^ 2 / Z ^ 2)
    (hMre : 0 < M.re) (hΛre : 0 < Λ.re) (hD : 0 ≤ D) (hDw : D ≤ C₀ * w ^ 2)
    (hcmp : ‖Λ - M‖ ^ 2 ≤ D * Λ.re * M.re) :
    ‖Λ‖ ≤ cs := by
  have hpi := Real.pi_pos
  have hZpos : 0 < Z := by linarith
  have hC0' : 0 ≤ C := by linarith
  have hx0 : 0 ≤ w * R / Z := by positivity
  obtain ⟨hd1, -⟩ := sub_bound hD hΛre hMre hcmp
  have hKw := K_sub_one_le_weight hC₀ hD hDw hw
  have hSC : 0 ≤ (C₀ + Real.sqrt C₀) * C := mul_nonneg (by positivity) hC0'
  have hdiff1 : ‖Λ - M‖ ≤ cs / 3 := by
    have h1 : (K D - 1) * M.re ≤ ((C₀ + Real.sqrt C₀) * w ^ 2) * (C * R ^ 2 / Z ^ 2) :=
      mul_le_mul hKw hM2 hMre.le (by positivity)
    have h2 : ((C₀ + Real.sqrt C₀) * w ^ 2) * (C * R ^ 2 / Z ^ 2) =
        (C₀ + Real.sqrt C₀) * C * (w * R / Z) ^ 2 := by field_simp
    have h3 : (w * R / Z) ^ 2 ≤ δ₀ ^ 2 := pow_le_pow_left₀ hx0 hx 2
    have h4 : (C₀ + Real.sqrt C₀) * C * (w * R / Z) ^ 2 ≤ (C₀ + Real.sqrt C₀) * C * δ₀ ^ 2 :=
      mul_le_mul_of_nonneg_left h3 hSC
    linarith
  have hMn : ‖M‖ ≤ 2 * π / Z + C * R / Z ^ 2 := by
    calc ‖M‖ = ‖μ + (M - μ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖μ‖ + ‖M - μ‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hμ hM1
  have hpiZ : 2 * π / Z ≤ cs / 3 := by
    rw [div_le_iff₀ hZpos]
    have := (div_le_iff₀ hcs).1 hZ2
    linarith
  have hCRZ : C * R / Z ^ 2 ≤ C * cs / Z := by
    rw [div_le_div_iff₀ (by positivity) hZpos]
    have h2 : C * R ≤ C * cs := mul_le_mul_of_nonneg_left hRcs hC0'
    have h3 : C * R * Z ≤ C * cs * Z := mul_le_mul_of_nonneg_right h2 hZpos.le
    have h4 : C * cs * Z ≤ C * cs * Z ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  have hCR : C * R / Z ^ 2 ≤ cs / 3 := by
    refine hCRZ.trans ?_
    rw [div_le_iff₀ hZpos]
    have : C * cs * 3 ≤ cs * Z := by nlinarith
    linarith
  calc ‖Λ‖ = ‖M + (Λ - M)‖ := by rw [add_sub_cancel]
    _ ≤ ‖M‖ + ‖Λ - M‖ := norm_add_le _ _
    _ ≤ cs := by linarith

/-- The core of Lemma 2.3 with the thresholds as hypotheses: `Z ≥ 1`, `Z ≥ 6π/c*`, `Z ≥ 3C`,
`R ≤ c*` and the smallness `w R / Z ≤ δ₀`. The bound `4π + 2 C c*` does not depend on `B`. -/
theorem transfer_core {C C₀ cs δ₀ Z R w D : ℝ} {μ M Λ : ℂ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀)
    (hcs : 0 < cs) (hsmall : (C₀ + Real.sqrt C₀) * C * δ₀ ^ 2 ≤ cs / 3)
    (hhalf : Real.sqrt C₀ * C * δ₀ ≤ 1 / 2) (hZ1 : 1 ≤ Z) (hZ2 : 6 * π / cs ≤ Z) (hZ3 : 3 * C ≤ Z)
    (hR : 0 ≤ R) (hRcs : R ≤ cs) (hw : 1 ≤ w) (hx : w * R / Z ≤ δ₀)
    (hμ : ‖μ‖ ≤ 2 * π / Z) (hM1 : ‖M - μ‖ ≤ C * R / Z ^ 2) (hM2 : M.re ≤ C * R ^ 2 / Z ^ 2)
    (hMre : 0 < M.re) (hΛre : 0 < Λ.re) (hD : 0 ≤ D) (hDw : D ≤ C₀ * w ^ 2)
    (hcmp : ‖Λ - M‖ ^ 2 ≤ D * Λ.re * M.re) (hquad : ‖Λ‖ ≤ cs → Λ.re ≤ C * ‖Λ‖ ^ 2) :
    ‖Λ‖ ≤ (4 * π + 2 * C * cs) / Z := by
  have hpi := Real.pi_pos
  have hZpos : 0 < Z := by linarith
  have hC0' : 0 ≤ C := by linarith
  have hx0 : 0 ≤ w * R / Z := by positivity
  obtain ⟨hd1, hd2⟩ := sub_bound hD hΛre hMre hcmp
  have hKw := K_sub_one_le_weight hC₀ hD hDw hw
  have hSC : 0 ≤ (C₀ + Real.sqrt C₀) * C := mul_nonneg (by positivity) hC0'
  have hdiff1 : ‖Λ - M‖ ≤ cs / 3 := by
    have h1 : (K D - 1) * M.re ≤ ((C₀ + Real.sqrt C₀) * w ^ 2) * (C * R ^ 2 / Z ^ 2) :=
      mul_le_mul hKw hM2 hMre.le (by positivity)
    have h2 : ((C₀ + Real.sqrt C₀) * w ^ 2) * (C * R ^ 2 / Z ^ 2) =
        (C₀ + Real.sqrt C₀) * C * (w * R / Z) ^ 2 := by field_simp
    have h3 : (w * R / Z) ^ 2 ≤ δ₀ ^ 2 := pow_le_pow_left₀ hx0 hx 2
    have h4 : (C₀ + Real.sqrt C₀) * C * (w * R / Z) ^ 2 ≤ (C₀ + Real.sqrt C₀) * C * δ₀ ^ 2 :=
      mul_le_mul_of_nonneg_left h3 hSC
    linarith
  have hMn : ‖M‖ ≤ 2 * π / Z + C * R / Z ^ 2 := by
    calc ‖M‖ = ‖μ + (M - μ)‖ := by rw [add_sub_cancel]
      _ ≤ ‖μ‖ + ‖M - μ‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hμ hM1
  have hpiZ : 2 * π / Z ≤ cs / 3 := by
    rw [div_le_iff₀ hZpos]
    have := (div_le_iff₀ hcs).1 hZ2
    linarith
  have hCRZ : C * R / Z ^ 2 ≤ C * cs / Z := by
    rw [div_le_div_iff₀ (by positivity) hZpos]
    have h2 : C * R ≤ C * cs := mul_le_mul_of_nonneg_left hRcs hC0'
    have h3 : C * R * Z ≤ C * cs * Z := mul_le_mul_of_nonneg_right h2 hZpos.le
    have h4 : C * cs * Z ≤ C * cs * Z ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    linarith
  have hCR : C * R / Z ^ 2 ≤ cs / 3 := by
    refine hCRZ.trans ?_
    rw [div_le_iff₀ hZpos]
    have : C * cs * 3 ≤ cs * Z := by nlinarith
    linarith
  have hΛc : ‖Λ‖ ≤ cs := by
    calc ‖Λ‖ = ‖M + (Λ - M)‖ := by rw [add_sub_cancel]
      _ ≤ ‖M‖ + ‖Λ - M‖ := norm_add_le _ _
      _ ≤ cs := by linarith
  have hA : Λ.re ≤ C * ‖Λ‖ ^ 2 := hquad hΛc
  have hsq : Real.sqrt (Λ.re * M.re) ≤ C * ‖Λ‖ * R / Z := by
    have hnn : 0 ≤ C * ‖Λ‖ * R / Z := by positivity
    rw [Real.sqrt_le_left hnn]
    have h1 : Λ.re * M.re ≤ (C * ‖Λ‖ ^ 2) * (C * R ^ 2 / Z ^ 2) :=
      mul_le_mul hA hM2 hMre.le (by positivity)
    calc Λ.re * M.re ≤ (C * ‖Λ‖ ^ 2) * (C * R ^ 2 / Z ^ 2) := h1
      _ = (C * ‖Λ‖ * R / Z) ^ 2 := by field_simp
  have hdiff2 : ‖Λ - M‖ ≤ ‖Λ‖ / 2 := by
    have h1 : Real.sqrt D ≤ Real.sqrt C₀ * w := by
      calc Real.sqrt D ≤ Real.sqrt (C₀ * w ^ 2) := Real.sqrt_le_sqrt hDw
        _ = Real.sqrt C₀ * w := by rw [Real.sqrt_mul hC₀, Real.sqrt_sq (by linarith)]
    have h2 : ‖Λ - M‖ ≤ (Real.sqrt C₀ * w) * (C * ‖Λ‖ * R / Z) :=
      hd2.trans (mul_le_mul h1 hsq (Real.sqrt_nonneg _) (by positivity))
    have h3 : (Real.sqrt C₀ * w) * (C * ‖Λ‖ * R / Z) =
        (Real.sqrt C₀ * C * (w * R / Z)) * ‖Λ‖ := by ring
    have h4 : Real.sqrt C₀ * C * (w * R / Z) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ Real.sqrt C₀ * C)
      linarith
    have h5 : (Real.sqrt C₀ * C * (w * R / Z)) * ‖Λ‖ ≤ 1 / 2 * ‖Λ‖ :=
      mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
    linarith
  have hΛM : ‖Λ‖ ≤ 2 * ‖M‖ := by
    have : ‖Λ‖ ≤ ‖M‖ + ‖Λ - M‖ := by
      calc ‖Λ‖ = ‖M + (Λ - M)‖ := by rw [add_sub_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  have h2 : 2 * (2 * π / Z + C * cs / Z) = (4 * π + 2 * C * cs) / Z := by field_simp; ring
  linarith

/-- **Lemma 2.3 (one level of transfer), pointwise form with the order of the constants of its
proof.** The constants `C` (of (2.2) and (2.3)), `C₀` (the weight: `D ≤ C₀ w²`) and `c*` are given
first. Every `B ≥ C'' = 4π + 2 C c*` is admissible, and `C''` does not depend on `B`, so that nothing
multiplies from step to step. Then `η₀` with `2 B η₀ ≤ δ₀` and the thresholds `Z₀` (for `Z = q_{j+1}`)
and `T ≥ 2B/c*` (for `T = q_{j+2}`) follow.

Here `μ = 2πiθ` is the centre of the parent logarithm (`‖μ‖ ≤ 2π/Z`), `M` the parent logarithm
(2.3), and `Λ` the logarithm of the comparison (2.5); the conclusion bounds the norm of `Λ`, which
bounds `ρ(λ)`. The conclusion has two stages: `|Λ| ≤ c*` with no use of (2.2), and `|Λ| ≤ B/Z` given (2.2)
for `|Λ| ≤ c*`. -/
theorem one_level_transfer {C C₀ cs B : ℝ} (hC : 1 ≤ C) (hC₀ : 0 ≤ C₀) (hcs : 0 < cs)
    (hB : 4 * π + 2 * C * cs ≤ B) :
    ∃ η₀ Z₀ : ℝ, 0 < η₀ ∧ ∀ (Z T R w D : ℝ) (μ M Λ : ℂ),
      Z₀ ≤ Z → 2 * B / cs ≤ T → 0 ≤ R → 1 ≤ w → R ≤ 2 * B / T → w ≤ η₀ * Z * T →
      ‖μ‖ ≤ 2 * π / Z → ‖M - μ‖ ≤ C * R / Z ^ 2 → M.re ≤ C * R ^ 2 / Z ^ 2 →
      0 < M.re → 0 < Λ.re → 0 ≤ D → D ≤ C₀ * w ^ 2 → ‖Λ - M‖ ^ 2 ≤ D * Λ.re * M.re →
      ‖Λ‖ ≤ cs ∧ ((‖Λ‖ ≤ cs → Λ.re ≤ C * ‖Λ‖ ^ 2) → ‖Λ‖ ≤ B / Z) := by
  obtain ⟨δ₀, hδ₀, hsmall, hhalf⟩ := exists_small hC hC₀ hcs
  have hpi := Real.pi_pos
  have hCcs : 0 < C * cs := mul_pos (by linarith) hcs
  have hBpos : 0 < B := by linarith
  refine ⟨δ₀ / (2 * B), max 1 (max (6 * π / cs) (3 * C)), by positivity, ?_⟩
  intro Z T R w D μ M Λ hZ hT hR hw hRB hwB hμ hM1 hM2 hMre hΛre hD hDw hcmp
  have hZ1 : 1 ≤ Z := (le_max_left _ _).trans hZ
  have hZ2 : 6 * π / cs ≤ Z := ((le_max_left _ _).trans (le_max_right _ _)).trans hZ
  have hZ3 : 3 * C ≤ Z := ((le_max_right _ _).trans (le_max_right _ _)).trans hZ
  have hZpos : 0 < Z := by linarith
  have hTpos : 0 < T := by
    have : 0 < 2 * B / cs := by positivity
    linarith
  have hRcs : R ≤ cs := by
    have h1 : 2 * B / T ≤ cs := by
      rw [div_le_iff₀ hTpos]
      have := (div_le_iff₀ hcs).1 hT
      linarith
    linarith
  have hRT : R * T ≤ 2 * B := (le_div_iff₀ hTpos).1 hRB
  have hx : w * R / Z ≤ δ₀ := by
    have h1 : w * R ≤ (δ₀ / (2 * B) * Z * T) * R := mul_le_mul_of_nonneg_right hwB hR
    have h2 : (δ₀ / (2 * B) * Z * T) * R = δ₀ / (2 * B) * Z * (R * T) := by ring
    have h3 : δ₀ / (2 * B) * Z * (R * T) ≤ δ₀ / (2 * B) * Z * (2 * B) :=
      mul_le_mul_of_nonneg_left hRT (by positivity)
    have h4 : δ₀ / (2 * B) * Z * (2 * B) = δ₀ * Z := by field_simp
    rw [div_le_iff₀ hZpos]
    linarith
  refine ⟨norm_le_cs_core hC hC₀ hcs hsmall hZ1 hZ2 hZ3 hR hRcs hw hx hμ hM1 hM2 hMre hΛre hD hDw
    hcmp, fun hquad => ?_⟩
  exact (transfer_core hC hC₀ hcs hsmall hhalf hZ1 hZ2 hZ3 hR hRcs hw hx hμ hM1 hM2 hMre hΛre hD
    hDw hcmp hquad).trans (div_le_div_of_nonneg_right hB hZpos.le)

end MLC.Research.RedkinLogs
