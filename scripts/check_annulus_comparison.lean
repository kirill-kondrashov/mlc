import Mlc.Foundations.FQcAnnulusComparison
import Mlc.Foundations.FFormIterate

/-! Sharp loop-width comparison on marked annuli and its level-tower specialization. -/

open Set Metric MeasureTheory MLC.Foundations.Qc MLC.Research
open scoped ENNReal

noncomputable section

private abbrev disk (R : ℝ) := ball (0 : ℂ) R
private abbrev filled (r : ℝ) := closedBall (0 : ℂ) r
private abbrev width (r R : ℝ) := extWidth volume (loopFamily (disk R \ filled r) (filled r) (disk R))

private def roundChart {r R : ℝ} (hr : 0 < r) (hrR : r < R) : RoundAnnulusChart (filled r) (disk R) where
  isClosed_inner := isClosed_closedBall
  isOpen_outer := isOpen_ball
  inner_subset_outer := closedBall_subset_ball hrR
  r := r
  R := R
  inner_pos := hr
  inner_lt_outer := hrR
  chart := OpenPartialHomeomorph.refl ℂ
  holomorphic := differentiableOn_id
  holomorphic_inv := differentiableOn_id
  measurable := measurable_id
  measurable_inv := measurable_id
  ring_subset := subset_univ _
  image_ring := (image_id _).trans (closedAnnulus_eq_closure_diff_interior hr hrR)
  image_ends := Or.inl ⟨(image_id _).trans (frontier_closedBall _ hr.ne').symm,
    (image_id _).trans (frontier_ball _ (hr.trans hrR).ne').symm⟩

example : width 1 2 ≤ (1 : ℝ≥0∞) * width 1 2 := by
  let C := roundChart one_pos (by norm_num : (1 : ℝ) < 2)
  rw [← Nat.cast_one (R := ℝ≥0∞)]
  exact extWidth_loopFamily_le_of_fibre_bound (d := 1) C C isOpen_univ differentiableOn_id
    measurable_id (subset_univ _) (mapsTo_id _) (Or.inl ⟨mapsTo_id _, mapsTo_id _⟩) one_pos
    (fun w => by simp)

private theorem square_bound (w : ℂ) : {z ∈ (univ : Set ℂ) | z ^ 2 = w}.encard ≤ (2 : ℕ) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
  calc _ ≤ ({a, -a} : Set ℂ).encard :=
          encard_le_encard fun z hz => sq_eq_sq_iff_eq_or_eq_neg.mp (hz.2.trans ha.symm)
       _ ≤ ({-a} : Set ℂ).encard + 1 := encard_insert_le _ _
       _ = _ := by simp only [encard_singleton, one_add_one_eq_two, Nat.cast_ofNat]

private theorem square_width_le : width 1 4 ≤ 2 * width 1 2 := by
  apply extWidth_loopFamily_le_of_fibre_bound (d := 2)
    (roundChart one_pos (by norm_num)) (roundChart one_pos (by norm_num))
    isOpen_univ (differentiable_id.pow 2).differentiableOn (by fun_prop)
    (subset_univ _) _ _ (by decide) square_bound
  · rw [← closedAnnulus_eq_closure_diff_interior one_pos (by norm_num : (1 : ℝ) < 2),
      ← closedAnnulus_eq_closure_diff_interior one_pos (by norm_num : (1 : ℝ) < 4)]
    intro z hz
    change 1 ≤ ‖z ^ 2‖ ∧ ‖z ^ 2‖ ≤ 4
    rw [norm_pow]
    obtain ⟨h₁, h₂⟩ := hz
    constructor <;> nlinarith
  · left
    rw [frontier_closedBall _ one_ne_zero, frontier_ball _ (by norm_num : (2 : ℝ) ≠ 0),
      frontier_ball _ (by norm_num : (4 : ℝ) ≠ 0)]
    constructor <;> intro z hz <;> apply mem_sphere_zero_iff_norm.mpr <;>
      change ‖z ^ 2‖ = _ <;> norm_num [norm_pow, mem_sphere_zero_iff_norm.mp hz]

-- The upper bound is attained with both actual loop widths strictly between zero and infinity.
example : width 1 4 ≤ 2 * width 1 2 ∧ width 1 4 = 2 * width 1 2 ∧
    0 < width 1 2 ∧ width 1 2 < ⊤ ∧ 0 < width 1 4 ∧ width 1 4 < ⊤ := by
  refine ⟨square_width_le, ?_⟩
  have round {R : ℝ} (hR : 1 < R) : width 1 R = ENNReal.ofReal (Real.log R / (2 * Real.pi)) := by
    simpa only [div_one] using extWidth_loopFamily_round_open (c := 0) one_pos hR
  rw [round (by norm_num), round (by norm_num)]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨?_, by positivity, ENNReal.ofReal_lt_top, by positivity, ENNReal.ofReal_lt_top⟩
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  ring

private abbrev punctured := ({0} : Set ℂ)ᶜ

private def inversion : OpenPartialHomeomorph ℂ ℂ where
  toFun := Inv.inv
  invFun := Inv.inv
  source := punctured
  target := punctured
  map_source' := fun _ => inv_ne_zero
  map_target' := fun _ => inv_ne_zero
  left_inv' := fun z _ => inv_inv z
  right_inv' := fun z _ => inv_inv z
  open_source := isClosed_singleton.isOpen_compl
  open_target := isClosed_singleton.isOpen_compl
  continuousOn_toFun := continuousOn_inv₀
  continuousOn_invFun := continuousOn_inv₀

private theorem inv_sphere (r : ℝ) : Inv.inv '' sphere (0 : ℂ) r = sphere 0 r⁻¹ := by
  ext z
  rw [image_inv_eq_inv, mem_inv, mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm, norm_inv]
  exact inv_eq_iff_eq_inv

private theorem inv_ring : Inv.inv '' closedAnnulus 1 2 = closedAnnulus (1 / 2) 1 := by
  ext z
  rw [image_inv_eq_inv, mem_inv]
  change (1 ≤ ‖z⁻¹‖ ∧ ‖z⁻¹‖ ≤ 2) ↔ 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1
  rw [norm_inv]
  by_cases hz : z = 0
  · norm_num [hz]
  · have hn := norm_pos_iff.mpr hz
    rw [← one_div, le_div_iff₀ hn, div_le_iff₀ hn, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    constructor <;> rintro ⟨_, _⟩ <;> constructor <;> linarith

private theorem inv_ends : Inv.inv '' sphere (0 : ℂ) 1 = frontier (disk 1) ∧
    Inv.inv '' sphere (0 : ℂ) 2 = frontier (filled (1 / 2)) := by
  rw [inv_sphere, inv_sphere, frontier_ball _ one_ne_zero,
    frontier_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0), one_div, inv_one]
  exact ⟨rfl, rfl⟩

private def invertedChart : RoundAnnulusChart (filled (1 / 2)) (disk 1) where
  isClosed_inner := isClosed_closedBall
  isOpen_outer := isOpen_ball
  inner_subset_outer := closedBall_subset_ball (by norm_num)
  r := 1
  R := 2
  inner_pos := one_pos
  inner_lt_outer := by norm_num
  chart := inversion
  holomorphic := fun _ hz => (differentiableAt_inv hz).differentiableWithinAt
  holomorphic_inv := fun _ hz => (differentiableAt_inv hz).differentiableWithinAt
  measurable := measurable_inv
  measurable_inv := measurable_inv
  ring_subset := by
    rintro z ⟨hz, -⟩ (rfl : z = 0)
    norm_num at hz
  image_ring := inv_ring.trans (closedAnnulus_eq_closure_diff_interior (by norm_num) (by norm_num))
  image_ends := Or.inr inv_ends

example : extLength volume (joinFamilyMeasures (closure (disk 1) \ interior (filled (1 / 2)))
    (frontier (filled (1 / 2))) (frontier (disk 1))) = width (1 / 2) 1 :=
  invertedChart.extLength_joinFamily_eq_extWidth

-- Inversion serves both as the target parametrization and as the inter-annulus map.
example : width (1 / 2) 1 ≤ 1 * width 1 2 := by
  let S := roundChart one_pos (by norm_num : (1 : ℝ) < 2)
  have hround := closedAnnulus_eq_closure_diff_interior one_pos (by norm_num : (1 : ℝ) < 2)
  rw [← Nat.cast_one (R := ℝ≥0∞)]
  refine extWidth_loopFamily_le_of_fibre_bound (d := 1) S invertedChart isClosed_singleton.isOpen_compl
    invertedChart.holomorphic invertedChart.measurable (hround ▸ invertedChart.ring_subset)
    (mapsTo_iff_image_subset.mpr (hround ▸ invertedChart.image_ring.le)) ?_ one_pos ?_
  · right
    rw [frontier_closedBall _ one_ne_zero, frontier_ball _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact ⟨mapsTo_iff_image_subset.mpr inv_ends.1.le, mapsTo_iff_image_subset.mpr inv_ends.2.le⟩
  · intro w
    rw [Nat.cast_one]
    apply encard_le_one_iff_subsingleton.mpr
    intro x hx y hy
    exact inv_injective (hx.2.trans hy.2.symm)

-- This is the per-level inequality required by Form.virtualComparison_of_degree_bound.
example {c : ℂ} (N : ConnectedNest MLC.Quadratic.MandelbrotSet c) (L : LevelTower) (k d : ℕ)
    (S : RoundAnnulusChart (closure (N.piece (k + 1))) (N.piece k))
    (T : RoundAnnulusChart (L.filled k) (L.target k)) {U : Set ℂ} {f : ℂ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfm : Measurable f)
    (hGU : closure (N.piece k) \ interior (closure (N.piece (k + 1))) ⊆ U)
    (hG : MapsTo f (closure (N.piece k) \ interior (closure (N.piece (k + 1))))
      (closure (L.target k) \ interior (L.filled k)))
    (hends : (MapsTo f (frontier (closure (N.piece (k + 1)))) (frontier (L.filled k)) ∧
        MapsTo f (frontier (N.piece k)) (frontier (L.target k))) ∨
      (MapsTo f (frontier (closure (N.piece (k + 1)))) (frontier (L.target k)) ∧
        MapsTo f (frontier (N.piece k)) (frontier (L.filled k))))
    (hd : 0 < d) (hcard : ∀ w : ℂ, {z ∈ U | f z = w}.encard ≤ d) :
    L.modulus k ≤ (d : ℝ≥0∞) * extWidth volume (N.loops k) :=
  extWidth_loopFamily_le_of_fibre_bound S T hU hf hfm hGU hG hends hd hcard

#print axioms MLC.Foundations.Qc.RoundAnnulusChart
#print axioms MLC.Foundations.Qc.closedAnnulus_eq_closure_diff_interior
#print axioms MLC.Foundations.Qc.joinFamily_comm
#print axioms MLC.Foundations.Qc.RoundAnnulusChart.extLength_joinFamily_eq_extWidth
#print axioms MLC.Foundations.Qc.extWidth_loopFamily_le_of_fibre_bound

end
