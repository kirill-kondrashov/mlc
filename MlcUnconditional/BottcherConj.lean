import MlcUnconditional.ExtensionLimits
import Mlc.Foundations.FDynExtNorm
import Mlc.Research.GraphFamilyInner

/-!
# The conjugacy of the basins of infinity

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "One level". No code of Kurik, no result of Jaswal.

* `bconj x y`: the conformal conjugacy of `z² + x` to `z² + y` off the filled Julia sets, the composition of the Böttcher maps.
* **`bconj_near`**: it is uniformly near the identity on `{G ≥ s}`, if `y` is near `x`.
-/

open Set Filter Topology Metric Complex

namespace MLC.Qc

open MLC.Quadratic MLC.Research

noncomputable section

/-- **The conjugacy of the basins of infinity.** -/
def bconj (x y z : ℂ) : ℂ := psiU y (phiU (x, z))

variable {x y w z : ℂ}

lemma phiU_mem (hx : x ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hz : z ∉ K x) : phiU (x, z) ∈ Omc y := by
  have h1 : z ∈ Uc x := by rw [Uc_eq_compl_K hx]; exact hz
  have h2 := bottcherU_mem_Omc (goodLog_choice x).1 h1
  rw [Omc_eq_of_mem hx] at h2
  rw [Omc_eq_of_mem hy]; exact h2

lemma phiU_bconj (hx : x ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hz : z ∉ K x) : phiU (y, bconj x y z) = phiU (x, z) := (psiU_mem (phiU_mem hx hy hz)).2

lemma bconj_notMem (hx : x ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hz : z ∉ K x) : bconj x y z ∉ K y := Uc_notMem_K (psiU_mem (phiU_mem hx hy hz)).1

lemma bconj_self (hx : x ∈ MandelbrotSet) (hz : z ∉ K x) : bconj x x z = z := psiC_bottcherU' (goodLog_choice x) (by rw [Uc_eq_compl_K hx]; exact hz)

lemma bconj_bconj (hx : x ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hz : z ∉ K x) : bconj y w (bconj x y z) = bconj x w z := by
  unfold bconj; rw [show phiU (y, psiU y (phiU (x, z))) = _ from phiU_bconj hx hy hz]

lemma green_bconj (hx : x ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hz : z ∉ K x) : green_function y (bconj x y z) = green_function x z := by
  have h1 : z ∈ Uc x := by rw [Uc_eq_compl_K hx]; exact hz
  have h2 := norm_phiU (q := (y, bconj x y z)) (psiU_mem (phiU_mem hx hy hz)).1
  rw [phiU_bconj hx hy hz, norm_phiU (q := (x, z)) h1] at h2
  exact (Real.exp_injective h2).symm

lemma bconj_fc (hx : x ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) (hz : z ∉ K x) : bconj x y (fc x z) = fc y (bconj x y z) := by
  have h1 : z ∈ Uc x := by rw [Uc_eq_compl_K hx]; exact hz
  unfold bconj
  rw [← psiU_sq (phiU_mem hx hy hz)]
  congr 1
  exact bottcherU_fc (goodLog_choice x).1 h1

lemma differentiableOn_bconj (hx : x ∈ MandelbrotSet) (hy : y ∈ MandelbrotSet) : DifferentiableOn ℂ (bconj x y) (K x)ᶜ := by
  have h1 : DifferentiableOn ℂ (bottcherU x (LogChoice x)) (Uc x) := bottcherU_differentiableOn (goodLog_choice x).1.eq_log (goodLog_choice x).1.diff
  rw [Uc_eq_compl_K hx] at h1
  exact (differentiableOn_psiU y).comp h1 fun z hz => phiU_mem hx hy hz

/-- Far out the inverse of the Böttcher map is near the identity, uniformly in the parameter. -/
lemma psiU_far {e : ℝ} (he : 0 < e) : ∃ T : ℝ, ∀ y ∈ MandelbrotSet, ∀ w : ℂ, T ≤ ‖w‖ → ‖psiU y w - w‖ ≤ e := by
  obtain ⟨F, hF⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn continuous_farRadius.continuousOn
  set A : ℝ := max F (6 / e) with hA
  obtain ⟨T, hT⟩ := ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) A)).exists_bound_of_continuousOn continuous_green_joint.continuousOn
  refine ⟨Real.exp T + 1, fun y hy w hw => ?_⟩
  have hy2 : ‖y‖ ≤ 2 := by
    by_contra h; exact not_mem_M_of_norm_gt (not_le.1 h) hy
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT (0, 0) ⟨by simp, by rw [mem_closedBall_zero_iff, norm_zero]; exact le_max_of_le_right (by positivity)⟩)
  have hwO : w ∈ Omc y := by
    rw [Omc_eq_of_mem hy]; show 1 < ‖w‖
    linarith [Real.exp_pos T, Real.one_le_exp hT0]
  obtain ⟨h1, h2⟩ := psiU_mem hwO
  have h3 : ‖w‖ = Real.exp (green_function y (psiU y w)) := by
    have := norm_phiU (q := (y, psiU y w)) h1
    rw [← this]; exact congrArg norm h2.symm
  have h4 : A < ‖psiU y w‖ := by
    by_contra h
    have h5 := hT (y, psiU y w) ⟨mem_closedBall_zero_iff.2 hy2, mem_closedBall_zero_iff.2 (not_lt.1 h)⟩
    have h6 := Real.exp_le_exp.2 ((le_abs_self _).trans h5)
    simp only at h6
    linarith
  have h7 : farRadius y < ‖psiU y w‖ := ((le_abs_self _).trans (hF y (mem_closedBall_zero_iff.2 hy2))).trans_lt ((le_max_left _ _).trans_lt h4)
  have h8 := bottcherU_eq_bottcher (goodLog_choice y).1.eq_log h7
  have h9 : R y < ‖psiU y w‖ := (R_le_big y).trans_lt ((le_max_left _ _).trans_lt h7)
  have h10 := norm_bottcher_sub_le (c := y) (z := psiU y w) h9
  rw [← h8, h2, norm_sub_rev] at h10
  refine h10.trans ?_
  have h11 : 6 / e < ‖psiU y w‖ := (le_max_right _ _).trans_lt h4
  have h12 : 0 < ‖psiU y w‖ := lt_trans (by positivity) h11
  rw [div_le_iff₀ h12]
  rw [div_lt_iff₀ he] at h11
  nlinarith

/-- **The conjugacy is near the identity for near parameters.** -/
theorem bconj_near (hx : x ∈ MandelbrotSet) {s e : ℝ} (hs : 0 < s) (he : 0 < e) : ∀ᶠ y in 𝓝 x, y ∈ MandelbrotSet → ∀ z, s ≤ green_function x z → ‖bconj x y z - z‖ ≤ e := by
  obtain ⟨T, hT⟩ := psiU_far (e := e / 2) (by positivity)
  have hC : IsCompact (closedBall (0 : ℂ) T ∩ {w | Real.exp s ≤ ‖w‖}) := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hs1 : 1 < Real.exp s := Real.one_lt_exp_iff.2 hs
  have h1 : ∀ᶠ y in 𝓝 x, ∀ w ∈ closedBall (0 : ℂ) T ∩ {w | Real.exp s ≤ ‖w‖}, ‖psiU y w - psiU x w‖ < e := by
    refine hC.eventually_forall_of_forall_eventually (P := fun y w => ‖psiU y w - psiU x w‖ < e) fun w hw => ?_
    have hwO : w ∈ Omc x := by rw [Omc_eq_of_mem hx]; exact hs1.trans_le hw.2
    have c1 : ContinuousAt (fun p : ℂ × ℂ => psiU p.1 p.2) (x, w) := continuousOn_psiU.continuousAt (isOpen_Dom.mem_nhds hwO)
    have c2 : ContinuousAt (fun p : ℂ × ℂ => psiU x p.2) (x, w) := ((differentiableOn_psiU x).continuousOn.continuousAt ((isOpen_Omc x).mem_nhds hwO)).comp (f := fun p : ℂ × ℂ => p.2) (x := (x, w)) continuousAt_snd
    have c3 := (c1.sub c2).norm
    have : ‖psiU x w - psiU x w‖ < e := by rw [sub_self, norm_zero]; exact he
    exact c3.eventually (gt_mem_nhds this)
  filter_upwards [h1] with y hy hyM z hz
  have hzK : z ∉ K x := fun h => by rw [(green_function_eq_zero_iff_mem_K x z).2 h] at hz; linarith
  have hw := norm_phiU (q := (x, z)) (show z ∈ Uc x by rw [Uc_eq_compl_K hx]; exact hzK)
  have hid : psiU x (phiU (x, z)) = z := bconj_self hx hzK
  by_cases h : ‖phiU (x, z)‖ ≤ T
  · have := hy (phiU (x, z)) ⟨mem_closedBall_zero_iff.2 h, by show Real.exp s ≤ _; rw [hw]; exact Real.exp_le_exp.2 hz⟩
    rw [hid] at this
    exact this.le
  · have a1 := hT y hyM _ (not_le.1 h).le
    have a2 := hT x hx _ (not_le.1 h).le
    rw [hid] at a2
    calc ‖bconj x y z - z‖ = ‖(psiU y (phiU (x, z)) - phiU (x, z)) - (z - phiU (x, z))‖ := by unfold bconj; congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ e := by linarith

end

end MLC.Qc
