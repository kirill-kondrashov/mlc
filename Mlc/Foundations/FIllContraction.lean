import Mlc.Research.Wave.WVTContraction

/-!
# The contraction model restates the exponential bound (register entry R222, node `TC.3.2.2.6`)

`WVTContraction.lean` proves that a `VirtualContractionModel T` (spaces `X k`, `1`-Lipschitz steps
`R k`, widths `W k` that are `e^{2 dist}`-quasi-invariant, an orbit of bounded displacement) gives
`T.ExpGrowth` (Lemma VT1). The register entry R222 says that the converse holds for every
`WidthTower`, so that the hypothesis of the edge `TC.3.2.2.6` restates its conclusion.

* **Theorem `nonempty_virtualContractionModel_iff`**: for every width tower `T`,
  `Nonempty (VirtualContractionModel T) ↔ T.ExpGrowth`. The model built from `ExpGrowth` is the
  affine one of the entry: `X k = ℝ`, `R k x = x + δ` with `e^{2δ} = max Δ 1`, and
  `W k x = W_k e^{2 (x − k δ)}`.

So the five fields of the model carry no information beyond VT1 unless the spaces, the steps and
the widths are tied to the dynamics (the Teichmüller leaves with the Kobayashi metric, the virtual
renormalization and the virtual width), which this module does not do.
-/

namespace MLC.Foundations.Ill

open Set MLC.Research MLC.Research.WVT

noncomputable section

lemma comp_add_const (δ : ℝ) (n : ℕ) :
    comp (X := fun _ => ℝ) (fun _ x => x + δ) n 0 = n * δ := by
  induction n with
  | zero => simp [comp_zero]
  | succ n ih =>
    rw [comp_succ, ih]
    push_cast
    ring

/-- **The model of an exponentially growing tower**: the affine model of the entry. -/
def affineModel (T : WidthTower) {A Δ : ℝ} (hΔ : 0 < Δ) (h : ∀ k, T.width k ≤ A * Δ ^ k) :
    VirtualContractionModel T where
  X := fun _ => ℝ
  metric := fun _ => inferInstance
  S := fun _ => univ
  R := fun _ x => x + Real.log (max Δ 1) / 2
  maps := fun _ _ _ => mem_univ _
  lip := fun _ => LipschitzOnWith.of_dist_le_mul fun x _ y _ => by
    rw [dist_add_right]; simp
  W := fun k x => T.width k * Real.exp (2 * (x - k * (Real.log (max Δ 1) / 2)))
  W_nonneg := fun k _ => mul_nonneg (T.width_pos k).le (Real.exp_pos _).le
  quasi := fun k z _ y _ => by
    rw [← mul_assoc, mul_comm (Real.exp _) (T.width k), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (T.width_pos k).le
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : z - y ≤ dist z y := by rw [Real.dist_eq]; exact le_abs_self _
    linarith
  x₀ := 0
  x₀_mem := mem_univ _
  width_eq := fun n => by
    show T.width n = T.width n * Real.exp (2 * (comp (X := fun _ => ℝ)
      (fun _ x => x + Real.log (max Δ 1) / 2) n 0 - n * (Real.log (max Δ 1) / 2)))
    rw [comp_add_const]
    simp
  a := fun _ => 0
  a_mem := fun _ => mem_univ _
  δ := Real.log (max Δ 1) / 2
  disp := fun k => by
    simp only [Real.dist_eq, sub_zero, zero_add]
    rw [abs_of_nonneg]
    exact div_nonneg (Real.log_nonneg (le_max_right _ _)) zero_le_two
  d₀ := 0
  init := by simp
  w₀ := A
  width_a := fun k => by
    show T.width k * Real.exp (2 * (0 - k * (Real.log (max Δ 1) / 2))) ≤ A
    have hD : 0 < max Δ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    have hW := T.width_pos k
    have hAΔ : 0 < A * Δ ^ k := lt_of_lt_of_le hW (h k)
    have hA : 0 < A := pos_of_mul_pos_left hAΔ (pow_nonneg hΔ.le k)
    have hpow : Δ ^ k ≤ max Δ 1 ^ k := pow_le_pow_left₀ hΔ.le (le_max_left _ _) k
    have hexp : Real.exp ((k : ℝ) * Real.log (max Δ 1)) = max Δ 1 ^ k := by
      rw [Real.exp_nat_mul, Real.exp_log hD]
    have e : Real.exp (2 * (0 - k * (Real.log (max Δ 1) / 2))) =
        (Real.exp ((k : ℝ) * Real.log (max Δ 1)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [e, hexp]
    have hDk : 0 < max Δ 1 ^ k := pow_pos hD k
    rw [← div_eq_mul_inv, div_le_iff₀ hDk]
    calc T.width k ≤ A * Δ ^ k := h k
      _ ≤ A * max Δ 1 ^ k := by gcongr

/-- **The hypothesis of the edge `TC.3.2.2.6` restates its conclusion**: a width tower has a
virtual contraction model if and only if it grows at most exponentially. -/
theorem nonempty_virtualContractionModel_iff (T : WidthTower) :
    Nonempty (VirtualContractionModel T) ↔ T.ExpGrowth := by
  refine ⟨fun ⟨M⟩ => M.expGrowth, fun ⟨A, Δ, hΔ, h⟩ => ⟨affineModel T hΔ h⟩⟩

end

end MLC.Foundations.Ill
