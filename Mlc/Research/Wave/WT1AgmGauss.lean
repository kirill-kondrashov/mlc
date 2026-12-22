import Mlc.Research.Wave.WT1Agm
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Asymptotic
import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Gauss

/-!
# Gauss's formula and the logarithmic asymptotics of the AGM (node T.2.1.2.3.2.2.1.1.2.1)

For `0 < k < 1` and `k' = √(1 - k²)`, with `K` the complete elliptic integral of the first kind
(`TauCeti.Real.legendreK`) and `AGM(1, k)` the common limit of the iteration `agmSeq 1 k` of
`WT1Agm.lean` (`agmLim`, `agmSeq_tendsto_agmLim`):

* `legendreK_eq_agmLim`, `legendreK_compl_eq_agmLim`: `K(k) = π / (2 AGM(1, k'))` and
  `K(k') = π / (2 AGM(1, k))` (Gauss);
* `tendsto_agmLim_sub_log`: `π / (2 AGM(1, k)) - log (4/k) → 0` as `k → 0⁺`;
* `agmLim_isEquivalent`: `AGM(1, k) ~ π / (2 log (4/k))` as `k → 0⁺`;
* `grotzschMu_eq_agmLim`, `tendsto_grotzschMu_sub_log`: for `μ(k) = (π/2) K(k')/K(k)`, one has
  `μ(k) = (π/2) AGM(1, k')/AGM(1, k)` and `μ(k) - log (4/k) → 0` as `k → 0⁺`.

Gauss's formula and the asymptotics of `K` at modulus one are theorems of Tau Ceti
(`legendreK_eq_pi_div_two_mul_agm`, `tendsto_legendreK_sub_log_nhdsLT_one`); this file identifies the
limit of `agmSeq` with the AGM of Mathlib and derives the rest. That `μ(k)` is the modulus of the
Grötzsch ring is not proved here. Source: Borwein–Borwein, *Pi and the AGM*, Ch. 1.
-/

namespace MLC.Research.WT1

open Filter Topology Set Asymptotics
open scoped NNReal

noncomputable section

/-- The arithmetic-geometric mean of two real numbers, as Mathlib's `NNReal.agm`. -/
def agmLim (a b : ℝ) : ℝ := NNReal.agm a.toNNReal b.toNNReal

/-- The iteration `agmSeq` is Mathlib's `NNReal.agmSequences`, with the two means exchanged and the
index shifted by one. -/
theorem agmSeq_eq_agmSequences (x y : ℝ≥0) (n : ℕ) :
    agmSeq x y (n + 1) = (((NNReal.agmSequences x y n).2 : ℝ), ((NNReal.agmSequences x y n).1 : ℝ)) := by
  induction n with
  | zero => simp [agmSeq, agmStep, NNReal.agmSequences_zero]
  | succ n ih =>
    rw [agmSeq_succ, ih, NNReal.agmSequences_succ']
    simp [agmStep, add_comm, mul_comm]

/-- **Both sequences of the iteration converge to `agmLim`.** -/
theorem agmSeq_tendsto_agmLim {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Tendsto (fun n => (agmSeq a b n).1) atTop (𝓝 (agmLim a b)) ∧
      Tendsto (fun n => (agmSeq a b n).2) atTop (𝓝 (agmLim a b)) := by
  have h := agmSeq_eq_agmSequences a.toNNReal b.toNNReal
  rw [Real.coe_toNNReal a ha, Real.coe_toNNReal b hb] at h
  constructor
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp only [h]
    exact (NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_snd_agm
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp only [h]
    exact (NNReal.continuous_coe.tendsto _).comp NNReal.tendsto_agmSequences_fst_agm

/-- `b ≤ AGM(1, b) ≤ 1` for `0 < b ≤ 1`. -/
theorem agmLim_one_mem {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) : b ≤ agmLim 1 b ∧ agmLim 1 b ≤ 1 := by
  obtain ⟨L, h1, h2, h3, -⟩ := agm_tendsto hb hb1
  have : L = agmLim 1 b :=
    tendsto_nhds_unique h3 (agmSeq_tendsto_agmLim zero_le_one hb.le).1
  exact this ▸ ⟨h1, h2⟩

lemma sq_compl {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 :=
  Real.sq_sqrt (by nlinarith [hk.1, hk.2])

lemma sqrt_compl {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) : √(1 - √(1 - k ^ 2) ^ 2) = k := by
  rw [sq_compl hk, sub_sub_cancel, Real.sqrt_sq hk.1.le]

/-- **Gauss's formula**: `K(k) = π / (2 AGM(1, k'))`. -/
theorem legendreK_eq_agmLim {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Real.legendreK k = Real.pi / (2 * agmLim 1 √(1 - k ^ 2)) := by
  rw [TauCeti.Real.legendreK_eq_pi_div_two_mul_agm (by nlinarith [hk.1, hk.2]), agmLim,
    Real.toNNReal_one]

/-- **Gauss's formula for the complementary modulus**: `K(k') = π / (2 AGM(1, k))`. -/
theorem legendreK_compl_eq_agmLim {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    TauCeti.Real.legendreK √(1 - k ^ 2) = Real.pi / (2 * agmLim 1 k) := by
  rw [TauCeti.Real.legendreK_eq_pi_div_two_mul_agm
    (by rw [sq_compl hk]; nlinarith [hk.1]), sqrt_compl hk, agmLim, Real.toNNReal_one]

/-- `K(k') - log (4/k) → 0` as `k → 0⁺`. -/
theorem tendsto_legendreK_compl_sub_log :
    Tendsto (fun k : ℝ => TauCeti.Real.legendreK √(1 - k ^ 2) - Real.log (4 / k))
      (𝓝[>] 0) (𝓝 0) := by
  have hIoo : ∀ᶠ k : ℝ in 𝓝[>] 0, k ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  have hc : Tendsto (fun k : ℝ => √(1 - k ^ 2)) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun k : ℝ => √(1 - k ^ 2) := by fun_prop
      simpa using (h.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [hIoo] with k hk
      show √(1 - k ^ 2) < 1
      rw [Real.sqrt_lt' one_pos]
      nlinarith [hk.1]
  refine (TauCeti.Real.tendsto_legendreK_sub_log_nhdsLT_one.comp hc).congr' ?_
  filter_upwards [hIoo] with k hk
  simp only [Function.comp_apply, sqrt_compl hk]

/-- **The AGM at a small modulus**: `π / (2 AGM(1, k)) - log (4/k) → 0` as `k → 0⁺`. -/
theorem tendsto_agmLim_sub_log :
    Tendsto (fun k : ℝ => Real.pi / (2 * agmLim 1 k) - Real.log (4 / k)) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_legendreK_compl_sub_log.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with k hk
  rw [legendreK_compl_eq_agmLim hk]

lemma tendsto_log_four_div : Tendsto (fun k : ℝ => Real.log (4 / k)) (𝓝[>] 0) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  refine (tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).congr fun k => ?_
  rw [div_eq_mul_inv]

/-- **`AGM(1, k) ~ π / (2 log (4/k))` as `k → 0⁺`.** -/
theorem agmLim_isEquivalent :
    (fun k : ℝ => agmLim 1 k) ~[𝓝[>] 0] fun k => Real.pi / (2 * Real.log (4 / k)) := by
  have h1 : (fun k : ℝ => Real.pi / (2 * agmLim 1 k)) ~[𝓝[>] 0] fun k => Real.log (4 / k) := by
    refine (isLittleO_one_iff ℝ).2 tendsto_agmLim_sub_log |>.trans_isBigO ?_
    refine (isLittleO_const_left.2 (Or.inr ?_)).isBigO
    exact tendsto_norm_atTop_atTop.comp tendsto_log_four_div
  have h2 := (IsEquivalent.refl (u := fun _ : ℝ => Real.pi / 2) (l := 𝓝[>] (0 : ℝ))).div h1
  refine (h2.congr_left ?_).congr_right (Eventually.of_forall fun k => ?_)
  · filter_upwards [Ioo_mem_nhdsGT one_pos] with k hk
    have := hk.1.trans_le (agmLim_one_mem hk.1 hk.2.le).1
    have := Real.pi_pos
    show Real.pi / 2 / (Real.pi / (2 * agmLim 1 k)) = agmLim 1 k
    field_simp
  · show Real.pi / 2 / Real.log (4 / k) = Real.pi / (2 * Real.log (4 / k))
    rw [div_div]

/-- The function `μ(k) = (π/2) K(k')/K(k)` of the Grötzsch ring. -/
def grotzschMu (k : ℝ) : ℝ :=
  Real.pi / 2 * (TauCeti.Real.legendreK √(1 - k ^ 2) / TauCeti.Real.legendreK k)

lemma compl_mem {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) : 0 < √(1 - k ^ 2) ∧ √(1 - k ^ 2) ≤ 1 :=
  ⟨Real.sqrt_pos.2 (by nlinarith [hk.1, hk.2]), Real.sqrt_le_one.2 (by nlinarith [hk.1])⟩

/-- `μ(k) = AGM(1, k') K(k')`. -/
lemma grotzschMu_eq_mul {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    grotzschMu k = agmLim 1 √(1 - k ^ 2) * TauCeti.Real.legendreK √(1 - k ^ 2) := by
  have h := (compl_mem hk).1.trans_le (agmLim_one_mem (compl_mem hk).1 (compl_mem hk).2).1
  have := Real.pi_pos
  rw [grotzschMu, legendreK_eq_agmLim hk]
  field_simp

/-- **`μ(k) = (π/2) AGM(1, k')/AGM(1, k)`.** -/
theorem grotzschMu_eq_agmLim {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 1) :
    grotzschMu k = Real.pi / 2 * (agmLim 1 √(1 - k ^ 2) / agmLim 1 k) := by
  rw [grotzschMu_eq_mul hk, legendreK_compl_eq_agmLim hk]
  ring

/-- **`μ(k) = log (4/k) + o(1)` as `k → 0⁺`.** -/
theorem tendsto_grotzschMu_sub_log :
    Tendsto (fun k : ℝ => grotzschMu k - Real.log (4 / k)) (𝓝[>] 0) (𝓝 0) := by
  have hIoo : ∀ᶠ k : ℝ in 𝓝[>] 0, k ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  -- `1 - k² ≤ AGM(1, k') ≤ 1`
  have hA : ∀ k ∈ Ioo (0 : ℝ) 1, 1 - k ^ 2 ≤ agmLim 1 √(1 - k ^ 2) ∧ agmLim 1 √(1 - k ^ 2) ≤ 1 := by
    intro k hk
    obtain ⟨h0, h1⟩ := compl_mem hk
    obtain ⟨h2, h3⟩ := agmLim_one_mem h0 h1
    exact ⟨by nlinarith [sq_compl hk], h3⟩
  have hsq : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hA1 : Tendsto (fun k : ℝ => agmLim 1 √(1 - k ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hsq.const_sub 1)
      tendsto_const_nhds ?_ ?_
    · filter_upwards [hIoo] with k hk using (hA k hk).1
    · filter_upwards [hIoo] with k hk using (hA k hk).2
  -- `k² log (4/k) → 0`
  have hkl : Tendsto (fun k : ℝ => k ^ 2 * Real.log (4 / k)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun k : ℝ => Real.log k * k ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := 2) (by norm_num)
    have h2 := (hsq.mul_const (Real.log 4)).sub h1
    rw [zero_mul, sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [hIoo] with k hk
    rw [Real.log_div (by norm_num) hk.1.ne']
    ring
  have herr : Tendsto (fun k : ℝ => (1 - agmLim 1 √(1 - k ^ 2)) * Real.log (4 / k)) (𝓝[>] 0)
      (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hkl
    · filter_upwards [hIoo] with k hk
      exact mul_nonneg (by linarith [(hA k hk).2])
        (Real.log_nonneg (by rw [le_div_iff₀ hk.1]; linarith [hk.2]))
    · filter_upwards [hIoo] with k hk
      exact mul_le_mul_of_nonneg_right (by linarith [(hA k hk).1])
        (Real.log_nonneg (by rw [le_div_iff₀ hk.1]; linarith [hk.2]))
  have h := (hA1.mul tendsto_legendreK_compl_sub_log).sub herr
  rw [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hIoo] with k hk
  rw [grotzschMu_eq_mul hk]
  ring

end

end MLC.Research.WT1
