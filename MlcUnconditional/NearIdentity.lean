import MlcUnconditional.QcDiffeo
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Small perturbations of the identity, and chains

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "One level". No code of Kurik, no result of Jaswal.

* `exists_plane_cutoff`: a smooth cutoff function with a bounded derivative between two closed sets that leave a bounded part of the plane.
* `smooth_term`: a cutoff function times a small holomorphic function is smooth with a small derivative.
* `isDiffeo_of_small`: the identity plus a map with a derivative of norm at most `1/4` is a quasiconformal diffeomorphism.
* **`exists_uniform_of_chain`**: a relation with a constant that holds for near points of a compact connected set, and is kept by inversion and composition with a control of the constants, holds for all pairs with one constant.
-/

open Set Filter Topology Metric Complex
open scoped ContDiff

namespace MLC.Qc

/-- **A cutoff function** with a bounded derivative. -/
theorem exists_plane_cutoff {A B : Set ℂ} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (hb : Bornology.IsBounded (A ∪ B)ᶜ) :
    ∃ (l : ℂ → ℝ) (L : ℝ), 0 ≤ L ∧ ContDiff ℝ 1 l ∧ (∀ z, l z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ A, l z = 1) ∧ (∀ z ∈ B, l z = 0) ∧ ∀ z, ‖fderiv ℝ l z‖ ≤ L := by
  obtain ⟨l, h1, h2, h3, h4⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (E := ℂ) (n := 1) hB hA hAB.symm
  have hr : ∀ z, l z ∈ Icc (0 : ℝ) 1 := fun z => h2 (mem_range_self z)
  obtain ⟨L, hL⟩ := hb.isCompact_closure.exists_bound_of_continuousOn (h1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨l, max L 0, le_max_right _ _, h1, hr, fun z hz => (h4 z).1 hz, fun z hz => (h3 z).1 hz, fun z => ?_⟩
  by_cases hz : z ∈ (A ∪ B)ᶜ
  · exact (hL z (subset_closure hz)).trans (le_max_left _ _)
  · have h0 : fderiv ℝ l z = 0 := by
      rcases not_not.1 hz with hz | hz
      · exact IsLocalMax.fderiv_eq_zero (.of_forall fun w => by rw [(h4 z).1 hz]; exact (hr w).2)
      · exact IsLocalMin.fderiv_eq_zero (.of_forall fun w => by rw [(h3 z).1 hz]; exact (hr w).1)
    rw [h0, norm_zero]; exact le_max_right _ _

/-- **A cutoff function times a small holomorphic function.** -/
theorem smooth_term {l : ℂ → ℝ} {L r e : ℝ} (hl : ContDiff ℝ 1 l) (h01 : ∀ z, l z ∈ Icc (0 : ℝ) 1) (hL : ∀ z, ‖fderiv ℝ l z‖ ≤ L) (hr : 0 < r) {W : Set ℂ} (hW : IsOpen W) (hlW : ∀ z, l z ≠ 0 → ball z r ⊆ W) {u : ℂ → ℂ} (hu : DifferentiableOn ℂ u W) (he : 0 ≤ e) (hue : ∀ z ∈ W, ‖u z‖ ≤ e) :
    ContDiff ℝ 1 (fun z => (l z : ℂ) * u z) ∧ ∀ z, ‖fderiv ℝ (fun z => (l z : ℂ) * u z) z‖ ≤ e * (L + 2 / r) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hsupp : tsupport l ⊆ W := fun z hz => by
    obtain ⟨w, hw, hzw⟩ := Metric.mem_closure_iff.1 hz r hr
    exact hlW w hw (by rwa [mem_ball])
  have hlc : ContDiff ℝ 1 (fun z => (l z : ℂ)) := Complex.ofRealCLM.contDiff.comp hl
  have hout : ∀ z ∉ W, (fun z => (l z : ℂ) * u z) =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [(isClosed_tsupport l).isOpen_compl.mem_nhds fun h => hz (hsupp h)] with w hw
    rw [image_eq_zero_of_notMem_tsupport hw, ofReal_zero, zero_mul]
  refine ⟨contDiff_iff_contDiffAt.2 fun z => ?_, fun z => ?_⟩
  · by_cases hz : z ∈ W
    · exact hlc.contDiffAt.mul (((hu.analyticAt (hW.mem_nhds hz)).contDiffAt (n := 1)).restrict_scalars ℝ)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout z hz)
  · by_cases hz : z ∈ W
    swap
    · rw [(hout z hz).fderiv_eq, fderiv_fun_const, Pi.zero_apply, norm_zero]; positivity
    have d1 : HasFDerivAt (fun z => (l z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ l z)) z := Complex.ofRealCLM.hasFDerivAt.comp z ((hl.differentiable one_ne_zero) z).hasFDerivAt
    have d2 : HasFDerivAt u ((ContinuousLinearMap.toSpanSingleton ℂ (deriv u z)).restrictScalars ℝ) z := (hu.differentiableAt (hW.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have d3 : HasFDerivAt (fun z => (l z : ℂ) * u z) _ z := d1.mul d2
    rw [d3.fderiv]
    have n1 : ‖Complex.ofRealCLM.comp (fderiv ℝ l z)‖ ≤ L := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [Complex.ofRealCLM_norm, one_mul]; exact hL z)
    have n2 : ‖(l z : ℂ)‖ * ‖deriv u z‖ ≤ 2 / r * e := by
      by_cases h0 : l z = 0
      · rw [h0, ofReal_zero, norm_zero, zero_mul]; positivity
      · have hb := hlW z h0
        have h3 : ‖deriv u z‖ ≤ e / (r / 2) := norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) ((hu.mono hb).diffContOnCl_ball (closedBall_subset_ball (by linarith))) fun w hw => hue w (hb (by rw [mem_sphere] at hw; rw [mem_ball, hw]; linarith))
        have h4 : ‖(l z : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (h01 z).1]; exact (h01 z).2
        calc ‖(l z : ℂ)‖ * ‖deriv u z‖ ≤ 1 * (e / (r / 2)) := mul_le_mul h4 h3 (norm_nonneg _) zero_le_one
          _ = 2 / r * e := by field_simp
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have h5 : (((l z : ℂ) • (ContinuousLinearMap.toSpanSingleton ℂ (deriv u z)).restrictScalars ℝ) + u z • Complex.ofRealCLM.comp (fderiv ℝ l z)) v = (l z : ℂ) * (v * deriv u z) + u z * Complex.ofRealCLM.comp (fderiv ℝ l z) v := by simp
    rw [h5]
    have h6 := (Complex.ofRealCLM.comp (fderiv ℝ l z)).le_opNorm v
    calc _ ≤ ‖(l z : ℂ) * (v * deriv u z)‖ + ‖u z * Complex.ofRealCLM.comp (fderiv ℝ l z) v‖ := norm_add_le _ _
      _ = (‖(l z : ℂ)‖ * ‖deriv u z‖) * ‖v‖ + ‖u z‖ * ‖Complex.ofRealCLM.comp (fderiv ℝ l z) v‖ := by rw [norm_mul, norm_mul, norm_mul]; ring
      _ ≤ (2 / r * e) * ‖v‖ + e * (L * ‖v‖) := by
        gcongr
        · exact hue z hz
        · exact h6.trans (by gcongr)
      _ = _ := by ring

/-- **The identity plus a map with a small derivative.** -/
theorem isDiffeo_of_small {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) (hb : ∀ z, ‖fderiv ℝ u z‖ ≤ 1 / 4) : IsDiffeo (fun z => z + u z) (1 / 3) := by
  refine isDiffeo_of_near (a := 1) one_ne_zero (contDiff_id.add hu) (A := ContinuousLinearMap.id ℝ ℂ) (fun v => by simp) fun z => ?_
  have h1 : fderiv ℝ (fun z => z + u z) z = ContinuousLinearMap.id ℝ ℂ + fderiv ℝ u z := ((hasFDerivAt_id z).add ((hu.differentiable one_ne_zero) z).hasFDerivAt).fderiv
  rw [h1, add_sub_cancel_left, norm_one]; exact hb z

/-- **Chains in a compact connected set.** -/
theorem exists_uniform_of_chain {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) (hc : IsPreconnected S) {P : ℕ → X → X → Prop} (mono : ∀ {m n x y}, m ≤ n → P m x y → P n x y)
    (loc : ∀ x ∈ S, ∃ n, ∀ᶠ y in 𝓝[S] x, P n x y) (symm : ∀ n, ∃ m, ∀ x ∈ S, ∀ y ∈ S, P n x y → P m y x) (trans : ∀ n n', ∃ m, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, P n x y → P n' y z → P m x z) : ∃ n, ∀ x ∈ S, ∀ y ∈ S, P n x y := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact ⟨0, fun x hx => absurd hx (notMem_empty x)⟩
  -- every point is reached from `a`
  have h1 : ∀ y ∈ S, ∃ n, P n a y := by
    intro y hy
    refine hc.induction₂ (P := fun x y => (∃ n, P n x y)) ?_ ?_ ?_ ha hy
    · intro x hx
      obtain ⟨n, hn⟩ := loc x hx
      filter_upwards [hn] with y hy using ⟨n, hy⟩
    · rintro x y z hx hy hz ⟨n, hn⟩ ⟨n', hn'⟩
      obtain ⟨m, hm⟩ := trans n n'
      exact ⟨m, hm x hx y hy z hz hn hn'⟩
    · rintro x y hx hy ⟨n, hn⟩
      obtain ⟨m, hm⟩ := symm n
      exact ⟨m, hm x hx y hy hn⟩
  -- with one constant
  obtain ⟨n, hn⟩ : ∃ n, ∀ y ∈ S, P n a y := by
    refine hS.induction_on (p := fun T => ∃ n, ∀ y ∈ T, P n a y) ⟨0, fun y hy => absurd hy (notMem_empty y)⟩ (fun s t hst ⟨n, hn⟩ => ⟨n, fun y hy => hn y (hst hy)⟩)
      (fun s t ⟨n, hn⟩ ⟨n', hn'⟩ => ⟨max n n', fun y hy => hy.elim (fun h => mono (le_max_left _ _) (hn y h)) fun h => mono (le_max_right _ _) (hn' y h)⟩) fun x hx => ?_
    obtain ⟨n, hn⟩ := h1 x hx
    obtain ⟨n', hn'⟩ := loc x hx
    obtain ⟨m, hm⟩ := trans n n'
    exact ⟨_, inter_mem hn' self_mem_nhdsWithin, m, fun y hy => hm a ha x hx y hy.2 hn hy.1⟩
  obtain ⟨m, hm⟩ := symm n
  obtain ⟨k, hk⟩ := trans m n
  exact ⟨k, fun x hx y hy => hk x hx a ha y hy (hm a ha x hx (hn x hx)) (hn y hy)⟩

end MLC.Qc
