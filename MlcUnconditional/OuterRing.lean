import MlcUnconditional.GoodArcs

/-!
# The outer boundary of a disc below a level of the Green function

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Sections 11 and 12. No code of Kurik, no result of Jaswal.

* `exists_ringCov_outer`: the level `{G = s}` is a hole of the surface `{G < s} ∖ ⋃ K i` with an annular covering.
* **`exists_outerSystem`**: so there is a covering of the surface by the half plane with infinity over the outer boundary. All marks over all the sets `K i` are bounded intervals for it.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Quadratic MLC.Tiles

noncomputable section

variable {c : ℂ} {k : ℕ} {K : Fin k → Set ℂ}

/-- The level of the Green function. -/
def levelSet (c : ℂ) (s : ℝ) : Set ℂ := {z | green_function c z = s}

lemma isCompact_levelSet (s : ℝ) : IsCompact (levelSet c s) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_eq (continuous_green_function c) continuous_const) ((isBounded_sublevel (s + 1)).subset fun z hz => by
    show green_function c z < s + 1
    rw [show green_function c z = s from hz]; linarith)

/-- **The outer boundary has an annular covering.** -/
theorem exists_ringCov_outer (hc : c ∈ MandelbrotSet) (h1 : 1 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nontrivial) (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) {s : ℝ} (hs : 0 < s) : ∃ Q, RingCov (surface c K s) (levelSet c s) Q := by
  obtain ⟨ψ, h⟩ := exists_isInvBottcher hc
  have hpi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set i₁ : Fin k := ⟨0, by omega⟩
  -- the coordinate of the ring
  set q : ℂ → ℂ := fun w => exp ((s : ℂ) + 2 * Real.pi * I * w) with hq
  have hqd : Differentiable ℂ q := by fun_prop
  have hqn : ∀ w, ‖q w‖ = Real.exp (s - 2 * Real.pi * w.im) := fun w => by
    simp only [hq, norm_exp]; congr 1; simp [mul_re, mul_im]; ring
  have hq1 : ∀ w, q (w + 1) = q w := fun w => by simp only [hq]; rw [mul_add, mul_one, ← add_assoc, exp_add _ (2 * Real.pi * I), exp_two_pi_mul_I, mul_one]
  set a := s / (2 * Real.pi) with ha
  have ha0 : 0 < a := div_pos hs h2pi
  have hq2 : ∀ w : ℂ, w.im < a → 1 < ‖q w‖ := fun w hw => by
    rw [hqn, Real.one_lt_exp_iff]
    have := (lt_div_iff₀ h2pi).1 hw; linarith
  set P : ℂ → ℂ := ψ ∘ q with hP
  have hPG : ∀ w : ℂ, w.im < a → green_function c (P w) = s - 2 * Real.pi * w.im := fun w hw => by
    simp only [hP, Function.comp_apply]; rw [h.green _ (hq2 w hw), hqn, Real.log_exp]
  have hPd : DifferentiableOn ℂ P {w | w.im < a} := h.diff.comp hqd.differentiableOn fun w hw => hq2 w hw
  have hG0 : ∀ z ∈ MLC.Quadratic.K c, green_function c z = 0 := fun z hz => (green_function_eq_zero_iff_mem_K c z).2 hz
  have hsub : strip a ⊆ {w : ℂ | w.im < a} := fun w hw => hw.2
  have hYm : ∀ y, 0 < green_function c y → green_function c y < s → y ∈ surface c K s := fun y h1 h2 => ⟨h2, fun h' => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 h'
    rw [hG0 y (hKJ i hi)] at h1; exact lt_irrefl _ h1⟩
  have hPY : MapsTo P (strip a) (surface c K s) := fun w hw => by
    have h3 := hPG w hw.2
    have h4 : 0 < w.im := hw.1
    have h5 := (lt_div_iff₀ h2pi).1 (show w.im < s / (2 * Real.pi) from hw.2)
    exact hYm _ (by rw [h3]; linarith) (by rw [h3]; nlinarith)
  have hlev : (levelSet c s).Nonempty := by
    refine ⟨ψ (exp s), ?_⟩
    show green_function c _ = s
    have hn : ‖exp (s : ℂ)‖ = Real.exp s := by rw [norm_exp, ofReal_re]
    rw [h.green _ (by rw [hn]; exact Real.one_lt_exp_iff.2 hs), hn, Real.log_exp]
  have hsurf := isOpen_surface (c := c) hK s
  have hKs : ∀ i, Disjoint (K i) (surface c K s) := fun i => disjoint_left.2 fun z hz h => h.2 (mem_iUnion.2 ⟨i, hz⟩)
  refine exists_ringCov_of_ring hsurf ((isBounded_sublevel s).subset sdiff_subset) (isCompact_levelSet s) hlev (disjoint_left.2 fun z hz h' => ?_) (hKn i₁) (hKs i₁) ha0 (hPd.mono hsub) hPY (fun w _ => by simp only [hP, Function.comp_apply, hq1]) (fun w hw v hv e => ?_) (fun ε hε => ?_) (fun η hη => ?_) (n := 1) one_ne_zero fun z₁ hz₁ => ?_
  · have h3 : green_function c z < s := h'.1
    rw [show green_function c z = s from hz] at h3; exact lt_irrefl _ h3
  · -- injective up to translations
    have e1 : q w = q v := h.inj (hq2 w hw.2) (hq2 v hv.2) e
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 e1.symm
    refine ⟨n, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
    linear_combination hn
  · -- points of high level are close to the level `s`
    set W : Set ℂ := {y | green_function c y ≤ s} ∩ {y | ε ≤ infDist y (levelSet c s)} with hW
    have hWc : IsCompact W := (Metric.isCompact_of_isClosed_isBounded (isClosed_le (continuous_green_function c) continuous_const) ((isBounded_sublevel (s + 1)).subset fun z (hz : green_function c z ≤ s) => show green_function c z < s + 1 by linarith)).inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
    obtain ⟨m, hm, hmW⟩ : ∃ m < s, ∀ y ∈ W, green_function c y ≤ m := by
      rcases W.eq_empty_or_nonempty with h0 | h0
      · exact ⟨s - 1, by linarith, fun y hy => by rw [h0] at hy; exact absurd hy (notMem_empty _)⟩
      · obtain ⟨y₀, hy₀, hmax⟩ := hWc.exists_isMaxOn h0 (continuous_green_function c).continuousOn
        refine ⟨green_function c y₀, lt_of_le_of_ne hy₀.1 fun e => ?_, fun y hy => hmax hy⟩
        have h3 : ε ≤ infDist y₀ (levelSet c s) := hy₀.2
        rw [infDist_zero_of_mem (show y₀ ∈ levelSet c s from e)] at h3; linarith
    refine ⟨(s - m) / (2 * Real.pi), div_pos (by linarith) h2pi, fun w hw hwi => ?_⟩
    have h3 := hPG w hw.2
    have h4 : 0 < w.im := hw.1
    have h5 := (lt_div_iff₀ h2pi).1 hwi
    by_contra hno
    have := hmW (P w) ⟨by show green_function c (P w) ≤ s; rw [h3]; nlinarith, not_lt.1 hno⟩
    rw [h3] at this; linarith
  · -- the points near the level are covered
    set m := max 0 (s - 2 * Real.pi * η) with hm
    have hms : m < s := max_lt hs (by nlinarith)
    obtain ⟨ε, hε, h3⟩ := (isCompact_levelSet (c := c) s).exists_thickening_subset_open (isOpen_lt continuous_const (continuous_green_function c)) (fun z (hz : green_function c z = s) => show m < green_function c z by rw [hz]; exact hms)
    refine ⟨ε, hε, fun y hy hlt => ?_⟩
    have h4 : m < green_function c y := h3 ((mem_thickening_iff_infDist_lt hlev).2 hlt)
    have h5 : green_function c y < s := hy.1
    have h6 : 0 < green_function c y := (le_max_left _ _).trans_lt h4
    have h7 : s - 2 * Real.pi * η < green_function c y := (le_max_right _ _).trans_lt h4
    obtain ⟨ζ, hζ, rfl⟩ := h.surj y fun hK => by rw [hG0 y hK] at h6; exact lt_irrefl _ h6
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (by linarith)
    rw [h.green _ hζ] at h5 h6 h7
    set w : ℂ := (log ζ - s) / (2 * Real.pi * I) with hw
    have hqw : q w = ζ := by simp only [hq, hw]; rw [mul_div_cancel₀ _ two_pi_I_ne_zero, add_sub_cancel, exp_log hζ0]
    have hwi : Real.log ‖ζ‖ = s - 2 * Real.pi * w.im := by rw [← hqw, hqn, Real.log_exp]
    rw [hwi] at h5 h6 h7
    refine ⟨w, ⟨by nlinarith, (lt_div_iff₀ h2pi).2 (by linarith)⟩, by nlinarith, by simp only [hP, Function.comp_apply]; rw [hqw]⟩
  · -- the ring goes once around the points of a bush
    set H : Set ℂ := {w | w.im < a} with hH
    have hHc : Convex ℝ H := convex_halfSpace_im_lt a
    have hHo : IsOpen H := isOpen_lt continuous_im continuous_const
    have hz₁K : z₁ ∈ MLC.Quadratic.K c := hKJ i₁ hz₁
    obtain ⟨L, hL, hLe⟩ := MLC.Foundations.Riem.exists_log_of_isSimplyConnected hHo (MLC.Foundations.Riem.isSimplyConnected_of_convex hHc ⟨0, by show (0 : ℂ).im < a; simpa using ha0⟩) (hPd.sub_const z₁) fun w hw h' => h.not_mem _ (hq2 w hw) (by have e : ψ (q w) = z₁ := sub_eq_zero.1 h'; rw [e]; exact hz₁K)
    have hH1 : ∀ w ∈ H, w + 1 ∈ H := fun w hw => by
      have hw' : w.im < a := hw
      show (w + 1).im < a; simpa using hw'
    obtain ⟨n, hn⟩ := log_unique_on hHc.isPreconnected (L₁ := fun w => L (w + 1)) (L₂ := L) (hL.continuousOn.comp (by fun_prop) hH1) hL.continuousOn fun w hw => by
      rw [hLe _ (hH1 w hw), hLe w hw]; simp only [hP, Function.comp_apply, hq1]
    -- far away the map is close to the identity
    obtain ⟨R, hR⟩ := h.asymp (1 / 4) (by norm_num)
    set B := max (max R (4 * ‖z₁‖)) 1 with hB
    have hB1 : 1 ≤ B := le_max_right _ _
    have hB0 : 0 < B := lt_of_lt_of_le one_pos hB1
    set H' : Set ℂ := {w | w.im < min 0 ((s - Real.log B) / (2 * Real.pi)) } with hH'
    have hH'H : H' ⊆ H := fun w hw => (show w.im < min 0 _ from hw).trans_le ((min_le_left _ _).trans ha0.le)
    have hbig : ∀ w ∈ H', B < ‖q w‖ := fun w hw => by
      rw [hqn, ← Real.log_lt_iff_lt_exp hB0]
      have hw' : w.im < min 0 ((s - Real.log B) / (2 * Real.pi)) := hw
      have := (lt_div_iff₀ h2pi).1 (hw'.trans_le (min_le_right _ _)); linarith
    have hq0 : ∀ w, q w ≠ 0 := fun w => exp_ne_zero _
    set u : ℂ → ℂ := fun w => (P w - z₁) / q w with hu
    have hu1 : ∀ w ∈ H', ‖u w - 1‖ < 1 := fun w hw => by
      have hb := hbig w hw
      have hb0 : 0 < ‖q w‖ := hB0.trans hb
      have e : u w - 1 = (ψ (q w) / q w - 1) - z₁ / q w := by simp only [hu, hP, Function.comp_apply]; ring
      have h3 := hR (q w) (((le_max_left _ _).trans (le_max_left _ _)).trans_lt hb)
      have h4 : ‖z₁ / q w‖ ≤ 1 / 4 := by
        rw [norm_div, div_le_iff₀ hb0]
        have := ((le_max_right R (4 * ‖z₁‖)).trans (le_max_left _ _)).trans_lt hb; linarith
      rw [e]; exact (norm_sub_le _ _).trans_lt (by linarith)
    have hu2 : ∀ w ∈ H', u w ∈ slitPlane := fun w hw => by
      left
      have h3 := (abs_re_le_norm (u w - 1)).trans_lt (hu1 w hw)
      rw [sub_re, one_re, abs_lt] at h3; linarith [h3.1]
    have hH'c : Convex ℝ H' := convex_halfSpace_im_lt _
    have huc : ContinuousOn u H' := ((hPd.mono hH'H).continuousOn.sub continuousOn_const).div hqd.continuous.continuousOn fun w _ => hq0 w
    obtain ⟨m, hm⟩ := log_unique_on hH'c.isPreconnected (L₁ := fun w => L w - (s + 2 * Real.pi * I * w)) (L₂ := fun w => log (u w)) ((hL.continuousOn.mono hH'H).sub (by fun_prop)) (huc.clog hu2) fun w hw => by
      rw [exp_sub, hLe w (hH'H hw), exp_log (slitPlane_ne_zero (hu2 w hw))]
    -- a point far away
    set w₀ : ℂ := ((min 0 ((s - Real.log B) / (2 * Real.pi)) - 1 : ℝ) : ℂ) * I with hw₀
    have hw₀i : w₀.im = min 0 ((s - Real.log B) / (2 * Real.pi)) - 1 := by simp [hw₀]
    have hw₀H : w₀ ∈ H' := by show w₀.im < min 0 ((s - Real.log B) / (2 * Real.pi)); rw [hw₀i]; linarith
    have hw₁H : w₀ + 1 ∈ H' := by show (w₀ + 1).im < min 0 ((s - Real.log B) / (2 * Real.pi)); rw [add_im, one_im, add_zero, hw₀i]; linarith
    have hun : u (w₀ + 1) = u w₀ := by simp only [hu, hP, Function.comp_apply, hq1]
    have hn1 : n = 1 := by
      have e1 := hm _ hw₀H
      have e2 := hm _ hw₁H
      have e3 := hn w₀ (hH'H hw₀H)
      simp only [hun] at e1 e2 e3
      have e4 : (n : ℂ) * (2 * Real.pi * I) = 1 * (2 * Real.pi * I) := by linear_combination e2 - e1 - e3
      exact_mod_cast mul_right_cancel₀ two_pi_I_ne_zero e4
    refine ⟨L, hL.continuousOn.mono hsub, fun w hw => hLe w (hsub hw), fun w hw => ?_⟩
    have := hn w (hsub hw)
    rw [hn1] at this; exact this

/-- The holes of the surface together with its outer boundary, which has the number `0`. -/
def withOuter (c : ℂ) (K : Fin k → Set ℂ) (s : ℝ) : Fin (k + 1) → Set ℂ := Fin.cons (levelSet c s) K

/-- **The covering with infinity over the outer boundary.** -/
theorem exists_outerSystem (hc : c ∈ MandelbrotSet) (h2 : 2 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) {s : ℝ} (hs : 0 < s)
    (hconn : IsPreconnected (surface c K s)) {Pa : Fin k → ℂ → ℂ} (hR : ∀ i, RingCov (surface c K s) (K i) (Pa i)) :
    ∃ (P₁ P₀ : ℂ → ℂ) (l : Fin (k + 1) → ℝ), HoleSystem (surface c K s) (withOuter c K s) (Fin.cons P₁ Pa) l 0 P₀ := by
  obtain ⟨P₁, hP₁⟩ := exists_ringCov_outer hc (by omega) hK hKn hKJ hs
  have hG0 : ∀ z ∈ MLC.Quadratic.K c, green_function c z = 0 := fun z hz => (green_function_eq_zero_iff_mem_K c z).2 hz
  have hcov : ∀ i : Fin (k + 1), RingCov (surface c K s) (withOuter c K s i) ((Fin.cons P₁ Pa : Fin (k + 1) → ℂ → ℂ) i) := Fin.cases hP₁ hR
  choose l hl using fun i => (hcov i).ring
  have hlev : (levelSet c s).Nonempty := by
    obtain ⟨ψ, h⟩ := exists_isInvBottcher hc
    refine ⟨ψ (exp s), ?_⟩
    have hn : ‖exp (s : ℂ)‖ = Real.exp s := by rw [norm_exp, ofReal_re]
    show green_function c _ = s
    rw [h.green _ (by rw [hn]; exact Real.one_lt_exp_iff.2 hs), hn, Real.log_exp]
  have hd0 : ∀ i, Disjoint (levelSet c s) (K i) := fun i => disjoint_left.2 fun z hz h => by
    have h3 : green_function c z = s := hz
    rw [hG0 z (hKJ i h)] at h3; exact hs.ne h3
  have hdisj : ∀ i j : Fin (k + 1), i ≠ j → Disjoint (withOuter c K s i) (withOuter c K s j) := by
    refine Fin.cases (Fin.cases (fun h => absurd rfl h) fun j _ => hd0 j) fun i => Fin.cases (fun _ => (hd0 i).symm) fun j h => hKd i j fun e => h (e ▸ rfl)
  have hoff : ∀ i : Fin (k + 1), Disjoint (withOuter c K s i) (surface c K s) := by
    refine Fin.cases (disjoint_left.2 fun z hz h' => ?_) fun i => disjoint_left.2 fun z hz h => h.2 (mem_iUnion.2 ⟨i, hz⟩)
    have h3 : green_function c z < s := h'.1
    rw [show green_function c z = s from hz] at h3; exact lt_irrefl _ h3
  obtain ⟨P₀, h⟩ := exists_holeSystem (K := withOuter c K s) (P := Fin.cons P₁ Pa) (isOpen_surface hK s) hconn (Fin.cases (isCompact_levelSet s) hK) (Fin.cases hlev fun i => (hKn i).nonempty) hoff hdisj (fun i => (hcov i).cov) hl 0
    ⟨(⟨0, by omega⟩ : Fin k).succ, (⟨1, by omega⟩ : Fin k).succ, Fin.succ_ne_zero _, Fin.succ_ne_zero _, fun e => by have := Fin.succ_injective _ e; simp at this⟩
  exact ⟨P₁, P₀, l, h⟩

end

end MLC.Waves
