import MlcUnconditional.NearIdentity
import MlcUnconditional.JoinInner

/-!
# Moving a point in a connected open set

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "One level". No code of Kurik, no result of Jaswal.

* **`exists_point_push`**: for two points of a connected open set `O` there is a quasiconformal diffeomorphism of the plane that takes one to the other and is the identity off a compact subset of `O`.
-/

open Set Filter Topology Metric Complex

namespace MLC.Qc

/-- The identity is a diffeomorphism. -/
lemma isDiffeo_id : IsDiffeo (fun z => z) 0 := by
  have h := isDiffeo_mul (a := 1) one_ne_zero
  simpa using h

/-- Moving a point a little. -/
lemma exists_push_near {O : Set ℂ} (hO : IsOpen O) {a : ℂ} (ha : a ∈ O) : ∀ᶠ b in 𝓝 a, ∃ (h : ℂ → ℂ) (C : Set ℂ), IsDiffeo h (1 / 3) ∧ IsCompact C ∧ C ⊆ O ∧ (∀ z ∉ C, h z = z) ∧ h a = b := by
  obtain ⟨r, hr, hrO⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds ha)
  obtain ⟨l, L, hL, l1, l2, l3, l4, l5⟩ := exists_plane_cutoff (A := closedBall a (r / 2)) (B := (ball a r)ᶜ) isClosed_closedBall isOpen_ball.isClosed_compl
    (disjoint_left.2 fun z h1 h2 => h2 (closedBall_subset_ball (by linarith) h1)) (isBounded_ball.subset fun z hz => by
      by_contra h; exact hz (.inr h))
  have hM : 0 < 1 / (4 * (L + 1)) := by positivity
  filter_upwards [ball_mem_nhds a hM] with b hb
  have hb' : ‖b - a‖ < 1 / (4 * (L + 1)) := by rwa [mem_ball, dist_eq_norm] at hb
  have hlc : ContDiff ℝ 1 (fun z => (l z : ℂ)) := Complex.ofRealCLM.contDiff.comp l1
  have hd : ∀ z, HasFDerivAt (fun z => (l z : ℂ) * (b - a)) ((b - a) • Complex.ofRealCLM.comp (fderiv ℝ l z)) z := fun z => by
    have d1 : HasFDerivAt (fun z => (l z : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ l z)) z := Complex.ofRealCLM.hasFDerivAt.comp z ((l1.differentiable one_ne_zero) z).hasFDerivAt
    exact d1.mul_const (b - a)
  refine ⟨fun z => z + (l z : ℂ) * (b - a), closedBall a r, isDiffeo_of_small (hlc.mul contDiff_const) fun z => ?_, isCompact_closedBall _ _, hrO, fun z hz => ?_, ?_⟩
  · rw [(hd z).fderiv, norm_smul]
    have h1 : ‖Complex.ofRealCLM.comp (fderiv ℝ l z)‖ ≤ L := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by rw [Complex.ofRealCLM_norm, one_mul]; exact l5 z)
    calc ‖b - a‖ * ‖Complex.ofRealCLM.comp (fderiv ℝ l z)‖ ≤ 1 / (4 * (L + 1)) * L := mul_le_mul hb'.le h1 (norm_nonneg _) hM.le
      _ ≤ 1 / 4 := by rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  · have h1 : l z = 0 := l4 z fun h => hz (ball_subset_closedBall h)
    simp [h1]
  · have h1 : l a = 1 := l3 a (mem_closedBall_self (by positivity))
    simp [h1]

/-- **Moving a point in a connected open set.** -/
theorem exists_point_push {O : Set ℂ} (hO : IsOpen O) (hc : IsPreconnected O) {a b : ℂ} (ha : a ∈ O) (hb : b ∈ O) : ∃ (h : ℂ → ℂ) (k : ℝ) (C : Set ℂ), IsDiffeo h k ∧ IsCompact C ∧ C ⊆ O ∧ (∀ z ∉ C, h z = z) ∧ h a = b := by
  have symm : ∀ {a b : ℂ}, (∃ (h : ℂ → ℂ) (k : ℝ) (C : Set ℂ), IsDiffeo h k ∧ IsCompact C ∧ C ⊆ O ∧ (∀ z ∉ C, h z = z) ∧ h a = b) → ∃ (h : ℂ → ℂ) (k : ℝ) (C : Set ℂ), IsDiffeo h k ∧ IsCompact C ∧ C ⊆ O ∧ (∀ z ∉ C, h z = z) ∧ h b = a := by
    rintro a b ⟨h, k, C, h1, h2, h3, h4, h5⟩
    have e1 : ∀ z, (h1.homeo.homeomorph h).symm (h z) = z := fun z => (h1.homeo.homeomorph h).symm_apply_apply z
    refine ⟨(h1.homeo.homeomorph h).symm, k, C, h1.inverse fun w => (h1.homeo.homeomorph h).apply_symm_apply w, h2, h3, fun z hz => ?_, by rw [← h5, e1]⟩
    conv_lhs => rw [← h4 z hz]
    exact e1 z
  refine hc.induction₂' (fun a b => ∃ (h : ℂ → ℂ) (k : ℝ) (C : Set ℂ), IsDiffeo h k ∧ IsCompact C ∧ C ⊆ O ∧ (∀ z ∉ C, h z = z) ∧ h a = b) (fun a ha => ?_) ?_ ha hb
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (exists_push_near hO ha)] with b hb
    obtain ⟨h, C, h1, h2⟩ := hb
    exact ⟨⟨h, _, C, h1, h2⟩, symm ⟨h, _, C, h1, h2⟩⟩
  · rintro a b c - - - ⟨h, k, C, h1, h2, h3, h4, h5⟩ ⟨h', k', C', h1', h2', h3', h4', h5'⟩
    refine ⟨h' ∘ h, _, C ∪ C', h1'.comp h1, h2.union h2', union_subset h3 h3', fun z hz => ?_, by rw [Function.comp_apply, h5, h5']⟩
    rw [mem_union, not_or] at hz
    rw [Function.comp_apply, h4 z hz.1, h4' z hz.2]

end MLC.Qc
