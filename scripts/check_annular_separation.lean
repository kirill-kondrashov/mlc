import Mlc.Foundations.FQcAnnularChart

open Set Metric MeasureTheory MLC.Research

namespace AnnularSeparationChecks

noncomputable section

private abbrev disk (r : ℝ) := ball (0 : ℂ) r
private abbrev filled (r : ℝ) := closedBall (0 : ℂ) r
private abbrev ringWidth (r R : ℝ) :=
  extWidth volume (loopFamily (disk R \ filled r) (filled r) (disk R))
private abbrev punctured := ({0} : Set ℂ)ᶜ

private theorem nested {r R : ℝ} (h : r < R) : filled r ⊆ disk R :=
  closedBall_subset_ball h

private theorem ring_punctured {r R : ℝ} (hr : 0 < r) :
    closure (disk R) \ interior (filled r) ⊆ punctured := by
  rintro z ⟨-, hz⟩ (rfl : z = 0)
  exact hz (interior_closedBall (0 : ℂ) hr.ne' ▸ mem_ball_self hr)

private theorem middle_separates : Separates (circleLoop (3 / 2)) (filled 1) (disk 2) := by
  simpa only [zero_add] using separates_circle (c := 0) (s := 3 / 2)
    (K := filled 1) (O := disk 2)
    (fun z hz => (mem_closedBall_iff_norm.mp hz).trans (by norm_num))
    (fun w hw => (by norm_num : (3 : ℝ) / 2 ≤ 2).trans (le_of_not_gt (mt mem_ball_iff_norm.mpr hw)))

-- The end-preserving branch, with a chart domain omitting the centre.
example : Separates (id ∘ circleLoop (3 / 2)) (filled 1) (disk 2) :=
  middle_separates.image_annular isClosed_closedBall isOpen_ball isClosed_closedBall isOpen_ball
    (nested (by norm_num)) (g := id) continuous_id.continuousOn (fun _ _ => rfl)
    (Or.inl ⟨mapsTo_id _, mapsTo_id _⟩)

example : ringWidth 1 2 = ringWidth 1 2 :=
  extWidth_loopFamily_annular_eq isClosed_closedBall isOpen_ball (nested (by norm_num))
    isClosed_closedBall isOpen_ball (nested (by norm_num))
    isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
    (ring_punctured (by norm_num)) (ring_punctured (by norm_num))
    (f := id) (g := id) differentiableOn_id differentiableOn_id measurable_id measurable_id
    (mapsTo_id _) (mapsTo_id _) (leftInvOn_id _) (leftInvOn_id _) (image_id _)
    (Or.inl ⟨image_id _, image_id _⟩)

private theorem inv_sphere (r : ℝ) :
    Inv.inv '' sphere (0 : ℂ) r = sphere 0 r⁻¹ := by
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    simpa only [mem_sphere, dist_zero_right, norm_inv] using congrArg Inv.inv
      (show ‖z‖ = r by simpa only [mem_sphere, dist_zero_right] using hz)
  · intro hw
    refine ⟨w⁻¹, ?_, inv_inv w⟩
    simpa only [mem_sphere, dist_zero_right, norm_inv, inv_inv] using congrArg Inv.inv
      (show ‖w‖ = r⁻¹ by simpa only [mem_sphere, dist_zero_right] using hw)

private theorem inv_inner :
    Inv.inv '' frontier (filled 1) = frontier (disk 1) := by
  simpa only [frontier_closedBall _ one_ne_zero, frontier_ball _ one_ne_zero, inv_one] using
    inv_sphere 1

private theorem inv_outer :
    Inv.inv '' frontier (disk 2) = frontier (filled (1 / 2)) := by
  rw [frontier_ball _ (by norm_num : (2 : ℝ) ≠ 0),
    frontier_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0), one_div]
  exact inv_sphere 2

private theorem inv_closed_ring :
    Inv.inv '' (closure (disk 2) \ interior (filled 1)) =
      closure (disk 1) \ interior (filled (1 / 2)) := by
  rw [closure_ball _ (by norm_num : (2 : ℝ) ≠ 0), interior_closedBall _ one_ne_zero,
    closure_ball _ one_ne_zero, interior_closedBall _ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have reciprocal {r R : ℝ} (hr : 0 < r) {z : ℂ} (hz : r ≤ ‖z‖ ∧ ‖z‖ ≤ R) :
      R⁻¹ ≤ ‖z⁻¹‖ ∧ ‖z⁻¹‖ ≤ r⁻¹ := by
    rw [norm_inv]
    have hpos := hr.trans_le hz.1
    exact ⟨(inv_le_inv₀ (hpos.trans_le hz.2) hpos).2 hz.2, (inv_le_inv₀ hpos hr).2 hz.1⟩
  ext w
  simp only [mem_image, mem_diff, mem_closedBall, mem_ball, dist_zero_right, not_lt]
  constructor
  · rintro ⟨z, ⟨hR, hr⟩, rfl⟩
    simpa [one_div] using (reciprocal (by norm_num) ⟨hr, hR⟩).symm
  · rintro ⟨hR, hr⟩
    refine ⟨w⁻¹, ?_, inv_inv w⟩
    simpa using (reciprocal (by norm_num) ⟨hr, hR⟩).symm

private theorem inv_maps : MapsTo Inv.inv punctured punctured := fun _ hz => inv_ne_zero hz
private theorem holo_inv : DifferentiableOn ℂ Inv.inv punctured :=
  fun _ hz => (differentiableAt_inv hz).differentiableWithinAt

-- The test loop and its inverse image lie strictly between the marked circles.
example (t : ℝ) : ‖circleLoop (3 / 2) t‖ = 3 / 2 ∧ ‖(circleLoop (3 / 2) t)⁻¹‖ = 2 / 3 := by
  rw [norm_inv, circleLoop_eq, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I]
  norm_num

-- The inverse chart pulls the ends back in exchanged order.
example : Separates (Inv.inv ∘ circleLoop (3 / 2)) (filled (1 / 2)) (disk 1) := by
  apply middle_separates.image_annular isClosed_closedBall isOpen_ball isClosed_closedBall
    isOpen_ball (nested (by norm_num)) (continuousOn_inv₀.mono (ring_punctured (by norm_num)))
    (fun z _ => inv_inv z)
  have back {S T : Set ℂ} (h : Inv.inv '' S = T) : MapsTo Inv.inv T S :=
    (show LeftInvOn Inv.inv Inv.inv S from fun z _ => inv_inv z).mapsTo h.ge
  exact Or.inr ⟨back inv_outer, back inv_inner⟩

private theorem inverted_width : ringWidth (1 / 2) 1 = ringWidth 1 2 :=
  extWidth_loopFamily_annular_eq isClosed_closedBall isOpen_ball (nested (by norm_num))
    isClosed_closedBall isOpen_ball (nested (by norm_num))
    isClosed_singleton.isOpen_compl isClosed_singleton.isOpen_compl
    (ring_punctured (by norm_num)) (ring_punctured (by norm_num)) holo_inv holo_inv
    measurable_inv measurable_inv inv_maps inv_maps (fun z _ => inv_inv z) (fun z _ => inv_inv z)
    inv_closed_ring (Or.inr ⟨inv_inner, inv_outer⟩)

example : ringWidth (1 / 2) 1 = ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) ∧
    0 < ringWidth (1 / 2) 1 ∧ ringWidth (1 / 2) 1 < ⊤ := by
  rw [inverted_width]
  have hw : ringWidth 1 2 = ENNReal.ofReal (Real.log 2 / (2 * Real.pi)) := by
    simpa only [div_one] using extWidth_loopFamily_round_open (c := 0) one_pos
      (by norm_num : (1 : ℝ) < 2)
  rw [hw]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨rfl, ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩

-- No assignment at zero extends the punctured-plane inversion continuously.
example (F : ℂ → ℂ) (hF : EqOn F Inv.inv punctured) : ¬ ContinuousAt F 0 := by
  have hlim : Filter.Tendsto F (nhdsWithin 0 punctured) (Bornology.cobounded ℂ) :=
    Filter.tendsto_inv₀_nhdsNE_zero.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin hF.symm)
  exact not_continuousAt_of_tendsto hlim nhdsWithin_le_nhds (Metric.disjoint_nhds_cobounded _)

end

end AnnularSeparationChecks

#print axioms MLC.Research.exists_annular_subinterval
#print axioms MLC.Research.Separates.image_annular
#print axioms MLC.Research.extWidth_loopFamily_annular_eq
