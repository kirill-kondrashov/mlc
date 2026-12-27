import Mlc.Research.RayChain
import MLC.TnAA

/-!
# The dictionary between this repository and the external proof

Both proofs have their own quadratic maps, filled Julia sets, Böttcher coordinates and external rays. They are the same objects:

* `f_eq`, `M_eq`, `fill_eq`: the map, the Mandelbrot set, the filled Julia set;
* **`psiU_eq`**: the inverse Böttcher coordinates agree, by the uniqueness theorem of the external proof;
* **`dynRay_exp`**, **`lands_iff`**: the rays agree (our parameter is the radius `e^t`, theirs is the potential `t`), and so does landing.
-/

open Set Filter Topology Metric Complex
open scoped Real

namespace MLC.Dictionary

variable {c : ℂ}

theorem f_eq (c : ℂ) : f c = Quadratic.fc c := rfl

theorem fill_eq (c : ℂ) : Prim.fill c = Quadratic.K c := by
  ext z
  rw [Prim.fill, mem_ofPred_eq, isBounded_iff_forall_norm_le]
  simp only [forall_mem_range]
  exact Iff.rfl

theorem M_eq : M = Quadratic.MandelbrotSet := by
  ext c
  rw [M, mem_ofPred_eq, isBounded_iff_forall_norm_le]
  simp only [forall_mem_range]
  exact Iff.rfl

/-- **The inverse Böttcher coordinates agree.** -/
theorem psiU_eq (hc : c ∈ Quadratic.MandelbrotSet) {w : ℂ} (hw : 1 < ‖w‖) : Quadratic.psiU c w = Btt.Yb w c := by
  have h := Quadratic.isInvBottcher_psiU hc
  refine ArmWire.boettcher_unique (c := c) ⟨h.diff, h.inj, fun w hw => (h.sq w hw).symm, ?_⟩ (Btt.boett (M_eq ▸ hc)) hw
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR⟩ := h.asymp ε hε
  have h1 : ∀ᶠ w : ℂ in Bornology.cobounded ℂ, R < ‖w‖ := tendsto_norm_cobounded_atTop.eventually_gt_atTop R
  filter_upwards [h1] with w hw
  rw [dist_eq_norm]; exact hR w hw

/-- **The external rays agree.** -/
theorem dynRay_exp (hc : c ∈ Quadratic.MandelbrotSet) (θ : ℝ) {t : ℝ} (ht : 0 < t) : Quadratic.dynRay c θ (Real.exp t) = Btt.Rb c θ t := by
  rw [← Quadratic.extRay_eq_dynRay, Quadratic.extRay, psiU_eq hc (Quadratic.one_lt_norm_exp_ray ht)]
  show Btt.Yb _ c = Btt.Yb _ c
  congr 2; push_cast; ring

/-- **Landing agrees.** -/
theorem lands_iff (hc : c ∈ Quadratic.MandelbrotSet) {θ : ℝ} {w : ℂ} : Quadratic.Lands c θ w ↔ Pseudo.Lands Btt.Rb c θ w := by
  have hexp : Tendsto Real.exp (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Real.continuous_exp.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using Real.one_lt_exp_iff.2 ht
  have hlog : Tendsto Real.log (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (Real.continuousAt_log one_ne_zero).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using Real.log_pos ht
  constructor
  · intro h
    refine (h.comp hexp).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht using dynRay_exp hc θ ht
  · intro h
    refine (Tendsto.comp (show Tendsto (Btt.Rb c θ) _ _ from h) hlog).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs : (1 : ℝ) < s := hs
    rw [Function.comp_apply, ← dynRay_exp hc θ (Real.log_pos hs), Real.exp_log (by linarith)]

end MLC.Dictionary
