import MlcUnconditional.BaGlobal
import MlcUnconditional.Straightening
import NoWanderingDomains.QC.Calculus.Compactness

/-!
# Quasiconformal maps are quasisymmetric on the line

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the joining of two conjugacies. The statement is known (Beurling and Ahlfors, 1956); the proof is by the compactness of normalized quasiconformal maps. No code of Kurik, no result of Jaswal.

* **`exists_quasiSym`**: a `Q`-quasiconformal map of the plane that is increasing on the real line and keeps it is `M`-quasisymmetric there, with `M` that depends on `Q` only.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains

namespace MLC.Qc

noncomputable section

/-- An affine change of the variables on both sides. -/
lemma isQCGeometric_affine_affine {f : ℂ → ℂ} {Q : ℝ} (hf : IsQCGeometric f Q) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (a₀ b₀ : ℂ) : IsQCGeometric (fun z => b * f (a * z + a₀) + b₀) Q := by
  have h1 := isQCGeometric_comp_affine hf ha a₀
  obtain ⟨β, hβ, h2⟩ := isQCAnalytic_of_isQCGeometric h1.1 h1
  exact isQCGeometric_of_isQCAnalytic h1.1 hβ (isQCAnalytic_affine h2 hb b₀)

/-- **The bound for normalized maps.** A `Q`-quasiconformal map with `f 0 = 0`, `f 1 = 1` does not take `-1` to a point near `0`. -/
lemma exists_far_from_zero (Q : ℝ) : ∃ δ : ℝ, 0 < δ ∧ ∀ f : ℂ → ℂ, IsQCGeometric f Q → f 0 = 0 → f 1 = 1 → δ ≤ ‖f (-1)‖ := by
  by_contra hno
  push Not at hno
  choose f hf h0 h1 h2 using fun n : ℕ => hno (1 / (n + 1)) (by positivity)
  obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendstoLocallyUniformly_isQCGeometric hf zero_ne_one zero_ne_one h0 h1
  have t : ∀ z, Tendsto (fun k => f (φ k) z) atTop (𝓝 (g z)) := fun z => (tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ z)
  have g0 : g 0 = 0 := tendsto_nhds_unique (t 0) (tendsto_const_nhds.congr fun k => (h0 _).symm)
  have g1 : g (-1) = 0 := by
    refine tendsto_nhds_unique (t (-1)) (squeeze_zero_norm (fun k => (h2 (φ k)).le) ?_)
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
  have := hg.2.1.isHomeomorph.injective (g0.trans g1.symm)
  norm_num at this

/-- **Quasiconformal maps are quasisymmetric on the line.** -/
theorem exists_quasiSym (Q : ℝ) : ∃ M : ℝ, ∀ (f : ℂ → ℂ) (u : ℝ → ℝ), IsQCGeometric f Q → (∀ x : ℝ, f x = u x) → StrictMono u → QuasiSym u M := by
  obtain ⟨δ, hδ, H⟩ := exists_far_from_zero Q
  refine ⟨1 / δ, fun f u hf hu hm => ?_⟩
  have hc : Continuous u := by
    have h1 : Continuous fun x : ℝ => (f x).re := Complex.continuous_re.comp (hf.2.1.isHomeomorph.continuous.comp Complex.continuous_ofReal)
    exact h1.congr fun x => by rw [hu, Complex.ofReal_re]
  -- one side against the other, `s = t` or `s = -t`
  have key : ∀ x s : ℝ, s ≠ 0 → |u (x + s) - u x| ≤ 1 / δ * |u (x - s) - u x| := fun x s hs => by
    set d : ℝ := u (x + s) - u x with hd
    have hd0 : d ≠ 0 := sub_ne_zero.2 fun e => hs (by have := hm.injective e; linarith)
    have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    have g := isQCGeometric_affine_affine hf hsc (inv_ne_zero hdc) (x : ℂ) (-((d : ℂ)⁻¹ * u x))
    have e0 : (d : ℂ)⁻¹ * f ((s : ℂ) * 0 + x) + -((d : ℂ)⁻¹ * u x) = 0 := by rw [mul_zero, zero_add, hu]; ring
    have e1 : (d : ℂ)⁻¹ * f ((s : ℂ) * 1 + x) + -((d : ℂ)⁻¹ * u x) = 1 := by
      rw [show (s : ℂ) * 1 + x = ((x + s : ℝ) : ℂ) by push_cast; ring, hu, ← sub_eq_add_neg, ← mul_sub, ← Complex.ofReal_sub, ← hd, inv_mul_cancel₀ hdc]
    have h3 := H _ g e0 e1
    have e2 : (d : ℂ)⁻¹ * f ((s : ℂ) * -1 + x) + -((d : ℂ)⁻¹ * u x) = ((d⁻¹ * (u (x - s) - u x) : ℝ) : ℂ) := by
      rw [show (s : ℂ) * -1 + x = ((x - s : ℝ) : ℂ) by push_cast; ring, hu]; push_cast; ring
    simp only [e2] at h3
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, inv_mul_eq_div, le_div_iff₀ (abs_pos.2 hd0)] at h3
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]; linarith
  refine ⟨hc, hm, fun x t ht => ?_, fun x t ht => ?_⟩
  · have h1 := key x t ht.ne'
    rwa [abs_of_pos (sub_pos.2 (hm (by linarith))), abs_sub_comm, abs_of_pos (sub_pos.2 (hm (by linarith)))] at h1
  · have h1 := key x (-t) (neg_ne_zero.2 ht.ne')
    rw [← sub_eq_add_neg, sub_neg_eq_add] at h1
    rwa [abs_sub_comm, abs_of_pos (sub_pos.2 (hm (by linarith))), abs_of_pos (sub_pos.2 (hm (by linarith)))] at h1

end

end MLC.Qc
