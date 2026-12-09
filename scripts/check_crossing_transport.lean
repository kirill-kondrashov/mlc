import Mlc.Foundations.FQcCrossing
import Mlc.Foundations.FQcAnnulus
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Joining-curve transport, retracing at a branch point, and sharp annulus distortion. -/

open MLC.Foundations.Qc MLC.Research MeasureTheory Set
open scoped ENNReal

private abbrev line := segment' (-1) 2 0
private abbrev sqMap (z : ℂ) := z ^ 2

private theorem line_apply (t : ℝ) : line t = ((-1 + 3 * t : ℝ) : ℂ) := by
  apply Complex.ext <;> norm_num [segment', rc]
  ring

private theorem line_rect : IsRectifiable line := by
  refine ⟨isSimpleCurve_segment' (by norm_num) _, ?_⟩
  rw [hausdorffMeasure_trace_segment' (by norm_num)]
  exact ENNReal.ofReal_ne_top

private theorem line_join : line ∈ joinFamily (trace line) {-1} {2} := by
  refine ⟨line_rect.1, Subset.rfl, ⟨-1, ⟨0, by simp, ?_⟩, rfl⟩, ⟨2, ⟨1, by simp, ?_⟩, rfl⟩⟩
  all_goals norm_num [line_apply]

example : ∃ δ ∈ joinFamily (trace line) {-1} {2}, IsRectifiable δ ∧
    curveMeasure δ ≤ curveMeasure line := by
  have h := exists_rectifiable_joinCurve_image (f := id) isOpen_univ differentiableOn_id
    measurable_id (subset_univ _) (by norm_num) line_join line_rect
  obtain ⟨δ, hδ, hr, _, _, _, _, hμ⟩ := h
  exact ⟨δ, by simpa using hδ, hr, by simpa using hμ⟩

private theorem endpoints_disjoint : Disjoint (sqMap '' {-1}) (sqMap '' {2}) := by
  norm_num [sqMap]

-- At times 0 and 2/3 the parameters represent -1 and +1. The branch point is visited in between.
example : ¬ InjOn (sqMap ∘ line) (Ico 0 1) ∧
    line (1 / 3) = 0 ∧ deriv sqMap (line (1 / 3)) = 0 := by
  have hz : line (1 / 3) = 0 := by norm_num [line_apply]
  refine ⟨fun h => ?_, hz, by rw [hz]; simp⟩
  have he := h (x₁ := 0) (by norm_num) (x₂ := 2 / 3) (by norm_num)
    (by norm_num [Function.comp_apply, line_apply, sqMap])
  norm_num at he

example : ∃ δ ∈ joinFamily (sqMap '' trace line) {1} {4}, IsRectifiable δ ∧
    InjOn δ (Icc 0 1) ∧ δ 0 = 1 ∧ δ 1 = 4 ∧ trace δ ⊆ sqMap '' trace line ∧
    curveMeasure δ ≤ ((curveMeasure line).withDensity (fun z => ENNReal.ofReal ‖deriv sqMap z‖)).map sqMap := by
  simpa only [image_singleton, mem_singleton_iff, show sqMap (-1) = 1 by norm_num [sqMap],
    show sqMap 2 = 4 by norm_num [sqMap]] using
    exists_rectifiable_joinCurve_image (f := sqMap) isOpen_univ (differentiable_id.pow 2).differentiableOn
      (by fun_prop : Measurable sqMap) (subset_univ _) endpoints_disjoint line_join line_rect

private theorem square_fibre_bound (w : ℂ) :
    {z ∈ (univ : Set ℂ) | sqMap z = w}.encard ≤ (2 : ℕ) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  calc _ ≤ ({a, -a} : Set ℂ).encard :=
          encard_le_encard fun z hz => sq_eq_sq_iff_eq_or_eq_neg.mp (hz.2.trans ha.symm)
       _ ≤ ({-a} : Set ℂ).encard + 1 := encard_insert_le _ _
       _ = _ := by simp only [encard_singleton, one_add_one_eq_two, Nat.cast_ofNat]

private theorem square_annulus : sqMap '' closedAnnulus 1 2 = closedAnnulus 1 4 := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    change 1 ≤ ‖z ^ 2‖ ∧ ‖z ^ 2‖ ≤ 4
    rw [norm_pow]
    change 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2 at hz
    constructor <;> nlinarith [norm_nonneg z]
  · intro hw
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
    have hn : ‖z‖ ^ 2 = ‖w‖ := by rw [← norm_pow, hz]
    change 1 ≤ ‖w‖ ∧ ‖w‖ ≤ 4 at hw
    refine ⟨z, ?_, hz⟩
    change 1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2
    constructor <;> nlinarith [norm_nonneg z]

private theorem square_sphere {r : ℝ} (hr : 0 ≤ r) :
    sqMap '' Metric.sphere 0 r = Metric.sphere 0 (r ^ 2) := by
  ext w
  simp only [Metric.mem_sphere, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    simp only [Metric.mem_sphere, dist_zero_right] at hz
    simp [sqMap, norm_pow, hz]
  · intro hw
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
    have hn : ‖z‖ ^ 2 = r ^ 2 := by rw [← norm_pow, hz, hw]
    refine ⟨z, ?_, hz⟩
    simp only [Metric.mem_sphere, dist_zero_right]
    nlinarith [norm_nonneg z]

-- The full crossing-family theorem applies to a nondegenerate annulus.
-- Its holomorphic source is the whole plane, including the critical point of z².
example : extLength volume (joinFamilyMeasures (closedAnnulus 1 4)
      (Metric.sphere 0 1) (Metric.sphere 0 4)) ≤
    2 * extLength volume (joinFamilyMeasures (closedAnnulus 1 2)
      (Metric.sphere 0 1) (Metric.sphere 0 2)) := by
  have hs1 : sqMap '' Metric.sphere 0 1 = Metric.sphere 0 1 := by
    simpa using square_sphere (r := 1) (by norm_num)
  have hs2 : sqMap '' Metric.sphere 0 2 = Metric.sphere 0 4 := by
    have h := square_sphere (r := 2) (by norm_num)
    norm_num at h
    exact h
  have hdis : Disjoint (sqMap '' Metric.sphere 0 1) (sqMap '' Metric.sphere 0 2) := by
    rw [hs1, hs2]
    exact disjoint_left.mpr fun z h1 h4 => by
      simp only [Metric.mem_sphere, dist_zero_right] at h1 h4
      linarith
  simpa only [square_annulus, hs1, hs2, Nat.cast_ofNat] using
    extLength_joinFamily_image_le (f := sqMap) isOpen_univ
      (differentiable_id.pow 2).differentiableOn (by fun_prop : Measurable sqMap)
      (subset_univ (closedAnnulus 1 2)) hdis (by decide : 0 < 2) square_fibre_bound

private theorem annulus_extLength {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    extLength volume (joinFamilyMeasures (closedAnnulus r R)
      (Metric.sphere 0 r) (Metric.sphere 0 R)) =
      ENNReal.ofReal (Real.log (R / r) / (2 * Real.pi)) := by
  have hlog : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  have h := congrArg Inv.inv (modulus_annulusFamily hr hrR)
  change ((extLength volume (joinFamilyMeasures (closedAnnulus r R)
    (Metric.sphere 0 r) (Metric.sphere 0 R)))⁻¹)⁻¹ = _ at h
  rw [inv_inv, ← ENNReal.ofReal_inv_of_pos (by positivity)] at h
  simpa only [inv_div] using h

-- The factor two is attained, with both extremal lengths finite and positive.
example :
    0 < extLength volume (joinFamilyMeasures (closedAnnulus 1 2)
      (Metric.sphere 0 1) (Metric.sphere 0 2)) ∧
    extLength volume (joinFamilyMeasures (closedAnnulus 1 2)
      (Metric.sphere 0 1) (Metric.sphere 0 2)) < ⊤ ∧
    extLength volume (joinFamilyMeasures (closedAnnulus 1 4)
      (Metric.sphere 0 1) (Metric.sphere 0 4)) =
      2 * extLength volume (joinFamilyMeasures (closedAnnulus 1 2)
        (Metric.sphere 0 1) (Metric.sphere 0 2)) := by
  rw [annulus_extLength (by norm_num) (by norm_num),
    annulus_extLength (by norm_num) (by norm_num)]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by positivity, ENNReal.ofReal_lt_top, ?_⟩
  norm_num only [div_one]
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  ring

#print axioms MLC.Foundations.Qc.exists_rectifiable_simple_subarc
#print axioms MLC.Foundations.Qc.exists_rectifiable_joinCurve_image
#print axioms MLC.Foundations.Qc.joinFamilyMeasures
#print axioms MLC.Foundations.Qc.extLength_joinFamily_image_le
