import MlcUnconditional.FlatExtension
import MlcUnconditional.Straightening

/-!
# Quasiconformal maps of strips with given boundary values

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on the strip. No code of Kurik, no result of Jaswal.

* `isQCGeometric_glue_line`: gluing of two quasiconformal maps of the plane along a horizontal line that both map to one horizontal line.
* `shear`: the map between two horizontal lines that passes linearly from one function of the first coordinate to another.
* `exists_strip_qc`: two quasisymmetric functions at bounded distance are the boundary values of one quasiconformal map of the plane on the two sides of a strip.
* **`exists_periodic_strip_map`**: if they commute with translations, so does the map, and its constant depends on the constant of quasisymmetry, the bounds of the translations, the distance of the functions and the heights only.
-/

open Set Filter Topology MeasureTheory Complex NoWanderingDomains
open scoped ComplexConjugate

namespace MLC.Qc

noncomputable section

variable {u : ℝ → ℝ} {M ε l m p₁ p₂ : ℝ}

/-- A homeomorphism of the plane is proper. -/
lemma proper_of_isHomeomorph {f : ℂ → ℂ} (hf : IsHomeomorph f) (R : ℝ) : ∃ C : ℝ, ∀ z, ‖f z‖ ≤ R → ‖z‖ ≤ C := by
  have h1 : IsCompact (f ⁻¹' Metric.closedBall 0 R) := (hf.homeomorph f).isCompact_preimage.2 (isCompact_closedBall 0 R)
  obtain ⟨C, hC⟩ := h1.isBounded.subset_closedBall 0
  exact ⟨C, fun z hz => mem_closedBall_zero_iff.1 (hC (show f z ∈ Metric.closedBall 0 R from mem_closedBall_zero_iff.2 hz))⟩

/-- **Gluing along a horizontal line.** -/
theorem isQCGeometric_glue_line {f g : ℂ → ℂ} {Q a b : ℝ} (hf : IsQCGeometric f Q) (hg : IsQCGeometric g Q) (fl : ∀ z, (f z).im ≤ b ↔ z.im ≤ a) (gl : ∀ z, (g z).im ≤ b ↔ z.im ≤ a) (he : ∀ z : ℂ, z.im = a → f z = g z) : IsQCGeometric (fun z => if z.im ≤ a then f z else g z) Q := by
  set F : ℂ → ℂ := fun z => if z.im ≤ a then f z else g z with hF
  have F1 : ∀ {z : ℂ}, z.im ≤ a → F z = f z := fun hz => ite_eq_left hz
  have F2 : ∀ {z : ℂ}, ¬ z.im ≤ a → F z = g z := fun hz => ite_eq_right hz
  have hfh := hf.2.1.isHomeomorph
  have hgh := hg.2.1.isHomeomorph
  have hc : Continuous F := Continuous.if_le hfh.continuous hgh.continuous continuous_im continuous_const he
  have hl : ∀ z, (F z).im ≤ b ↔ z.im ≤ a := fun z => by
    by_cases hz : z.im ≤ a
    · rw [F1 hz]; exact fl z
    · rw [F2 hz]; exact gl z
  have hi : Function.Injective F := fun z w e => by
    by_cases hz : z.im ≤ a
    · have hw : w.im ≤ a := by rw [← hl, ← e, hl]; exact hz
      rw [F1 hz, F1 hw] at e; exact hfh.injective e
    · have hw : ¬ w.im ≤ a := by rw [← hl, ← e, hl]; exact hz
      rw [F2 hz, F2 hw] at e; exact hgh.injective e
  have hp : ∀ R : ℝ, ∃ C : ℝ, ∀ z, ‖F z‖ ≤ R → ‖z‖ ≤ C := fun R => by
    obtain ⟨C₁, h1⟩ := proper_of_isHomeomorph hfh R
    obtain ⟨C₂, h2⟩ := proper_of_isHomeomorph hgh R
    refine ⟨max C₁ C₂, fun z hz => ?_⟩
    by_cases h : z.im ≤ a
    · rw [F1 h] at hz; exact (h1 z hz).trans (le_max_left _ _)
    · rw [F2 h] at hz; exact (h2 z hz).trans (le_max_right _ _)
  exact isQCGeometric_glue (W := {z | z.im ≤ a}ᶜ) hg hf (isHomeomorph_of_proper hc hi hp) (isClosed_le continuous_im continuous_const).isOpen_compl (fun z hz => F2 hz) fun z hz => F1 (not_not.1 hz)

/-- The mean takes all values. -/
lemma surjective_mid (h : QuasiSym u M) (hε : 0 < ε) : Function.Surjective (mid u ε) := by
  have hc : Continuous (mid u ε) := continuous_iff_continuousAt.2 fun x => (hasDerivAt_mid h.cont x hε).continuousAt
  refine hc.surjective ?_ ?_
  · exact tendsto_atTop_mono (fun x => (mid_mem h hε x).1) (h.tendsto_atTop.comp (tendsto_atTop_add_const_right _ (-ε) tendsto_id))
  · exact tendsto_atBot_mono (fun x => (mid_mem h hε x).2) (h.tendsto_atBot.comp (tendsto_atBot_add_const_right _ ε tendsto_id))

/-- The straightened extension maps the line at the height `2 ε` to the line at the height `l`. -/
lemma flat_level (h : QuasiSym u M) (hε : 0 < ε) (hm : 0 < m) (hl : ∀ x, hgt u ε x < l) (z : ℂ) : (flat u ε l m z).im ≤ l ↔ z.im ≤ 2 * ε := by
  constructor
  · intro h1
    by_contra hno
    rw [not_le] at hno
    rw [flat_top hε hno.le] at h1
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero, zero_add] at h1
    nlinarith
  · intro h1
    rcases le_or_gt z.im ε with h2 | h2
    · rw [flat_low h2]
      by_cases h0 : 0 < z.im
      · obtain ⟨x, hx⟩ := surjective_mid h hε (baGlob u z).re
        have b1 : (baGlob u ⟨x, ε⟩).re = mid u ε x := by rw [baGlob_line hε]; simp
        have b2 : (baGlob u ⟨x, ε⟩).im = hgt u ε x := by rw [baGlob_line hε]; simp
        rcases h2.lt_or_eq with h3 | h3
        · have h4 := baExt_lt h (z := z) (z' := ⟨x, ε⟩) h0 h3 (by rw [← baGlob_pos h0, ← baGlob_pos (z := (⟨x, ε⟩ : ℂ)) hε, b1, hx])
          rw [← baGlob_pos h0, ← baGlob_pos (z := (⟨x, ε⟩ : ℂ)) hε, b2] at h4
          linarith [hl x]
        · have e1 : z = ⟨z.re, ε⟩ := Complex.ext rfl h3
          rw [e1, baGlob_line hε]; simpa using (hl z.re).le
      · have h4 : ¬ 0 < (baGlob u z).im := fun h' => h0 ((baGlob_im_pos h).1 h')
        have := hgt_pos h hε 0
        linarith [hl 0]
    · rw [(flat_re_im z h2).2]
      have h3 := lift'_top (u := u) (l := l) (m := m) hε (z := ⟨z.re, 2 * ε⟩) rfl
      rcases h1.lt_or_eq with h4 | h4
      · have h5 := lift'_lt (u := u) (l := l) (m := m) hε hm hl (x := z.re) h2.le h4
        have h6 : lift' u ε l m ⟨z.re, 2 * ε⟩ = l := by rw [lift', ite_eq_left (show (⟨z.re, 2 * ε⟩ : ℂ).im ≤ 2 * ε from le_rfl), h3]; simp
        rw [h6] at h5; exact h5.le
      · have e1 : z = ⟨z.re, 2 * ε⟩ := Complex.ext rfl h4
        rw [e1, lift', ite_eq_left (show (⟨z.re, 2 * ε⟩ : ℂ).im ≤ 2 * ε from le_rfl), h3]; simp

/-- The weight between the heights `a` and `b`. -/
def wgt (a b t : ℝ) : ℝ := max 0 (min 1 ((t - a) / (b - a)))

lemma wgt_mem (a b t : ℝ) : 0 ≤ wgt a b t ∧ wgt a b t ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma wgt_low {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : wgt a b t = 0 := max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))

lemma wgt_high {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : wgt a b t = 1 := by
  rw [wgt, min_eq_left (by rw [le_div_iff₀ (by linarith)]; linarith), max_eq_right zero_le_one]

lemma wgt_mid {a b t : ℝ} (hab : a < b) (h1 : a ≤ t) (h2 : t ≤ b) : wgt a b t = (t - a) / (b - a) := by
  rw [wgt, min_eq_right (by rw [div_le_iff₀ (by linarith)]; linarith), max_eq_right (div_nonneg (by linarith) (by linarith))]

/-- **The shear** between the heights `a` and `b`. -/
def shear (P₀ P₁ : ℝ → ℝ) (a b l m : ℝ) (z : ℂ) : ℂ := (((1 - wgt a b z.im) * P₀ z.re + wgt a b z.im * P₁ z.re : ℝ) : ℂ) + ((l + m * (z.im - a) : ℝ) : ℂ) * I

lemma shear_re_im (P₀ P₁ : ℝ → ℝ) (a b l m : ℝ) (z : ℂ) : (shear P₀ P₁ a b l m z).re = (1 - wgt a b z.im) * P₀ z.re + wgt a b z.im * P₁ z.re ∧ (shear P₀ P₁ a b l m z).im = l + m * (z.im - a) := by simp [shear]

lemma slope_le {P P' : ℝ → ℝ} {q : ℝ} (hP : ∀ x, HasDerivAt P (P' x) x) (hq : ∀ x, q ≤ P' x) {x y : ℝ} (hxy : x ≤ y) : q * (y - x) ≤ P y - P x :=
  Convex.mul_sub_le_image_sub_of_le_deriv convex_univ (fun x _ => (hP x).continuousAt.continuousWithinAt) (fun x _ => (hP x).differentiableAt.differentiableWithinAt) (fun x _ => by rw [(hP x).deriv]; exact hq x) x (mem_univ _) y (mem_univ _) hxy

lemma continuous_wgt (a b : ℝ) : Continuous (wgt a b) := by unfold wgt; fun_prop

/-- The derivative of the weight. -/
lemma hasDerivAt_wgt {a b t : ℝ} (hab : a < b) (h1 : t ≠ a) (h2 : t ≠ b) : ∃ s, HasDerivAt (wgt a b) s t ∧ |s| ≤ 1 / (b - a) := by
  have hba : 0 < b - a := by linarith
  rcases lt_or_gt_of_ne h1 with h3 | h3
  · refine ⟨0, (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_, by rw [abs_zero]; positivity⟩
    filter_upwards [Iio_mem_nhds h3] with x hx using wgt_low hab (le_of_lt hx)
  rcases lt_or_gt_of_ne h2 with h4 | h4
  · refine ⟨1 / (b - a), (((hasDerivAt_id t).sub_const a).div_const (b - a)).congr_of_eventuallyEq ?_, by rw [abs_of_pos (by positivity)]⟩
    filter_upwards [Ioi_mem_nhds h3, Iio_mem_nhds h4] with x hx hx' using wgt_mid hab (le_of_lt hx) (le_of_lt hx')
  · refine ⟨0, (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq ?_, by rw [abs_zero]; positivity⟩
    filter_upwards [Ioi_mem_nhds h4] with x hx using wgt_high hab (le_of_lt hx)

/-- **The shear is quasiconformal.** -/
theorem shear_qc (a b l m q₁ q₂ C : ℝ) (hab : a < b) (hm : 0 < m) (hq₁ : 0 < q₁) : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ P₀ P₁ P₀' P₁' : ℝ → ℝ, (∀ x, HasDerivAt P₀ (P₀' x) x ∧ HasDerivAt P₁ (P₁' x) x) → (∀ x, q₁ ≤ P₀' x ∧ P₀' x ≤ q₂ ∧ q₁ ≤ P₁' x ∧ P₁' x ≤ q₂) → (∀ x, |P₀ x - P₁ x| ≤ C) →
    ∃ β : BeltramiCoeff, IsQCAnalytic (shear P₀ P₁ a b l m) β ∧ β.normInf ≤ k := by
  have hba : 0 < b - a := by linarith
  set J : ℝ := q₁ * m with hJ
  have hJ0 : 0 < J := mul_pos hq₁ hm
  set S : ℝ := q₂ ^ 2 + (|C| / (b - a)) ^ 2 + m ^ 2 with hS
  set D : ℝ := max 1 (S / (2 * J)) with hD
  have hD1 : 1 ≤ D := le_max_left _ _
  have hD2 : S ≤ 2 * D * J := by
    have := le_max_right 1 (S / (2 * J))
    rw [div_le_iff₀ (by positivity)] at this; linarith
  refine ⟨√((D - 1) / (D + 1)), Real.sqrt_nonneg _, by rw [Real.sqrt_lt' one_pos, div_lt_iff₀ (by linarith)]; linarith, fun P₀ P₁ P₀' P₁' hd hq hC => ?_⟩
  have sl0 := fun {x y : ℝ} (h : x ≤ y) => slope_le (fun x => (hd x).1) (fun x => (hq x).1) h
  have sl1 := fun {x y : ℝ} (h : x ≤ y) => slope_le (fun x => (hd x).2) (fun x => (hq x).2.2.1) h
  -- the first component for a fixed weight
  have slw : ∀ (s : ℝ), 0 ≤ s → s ≤ 1 → ∀ {x y : ℝ}, x ≤ y → q₁ * (y - x) ≤ ((1 - s) * P₀ y + s * P₁ y) - ((1 - s) * P₀ x + s * P₁ x) := fun s h0 h1 {x y} hxy => by
    have a1 := mul_le_mul_of_nonneg_left (sl0 hxy) (by linarith : 0 ≤ 1 - s)
    have a2 := mul_le_mul_of_nonneg_left (sl1 hxy) h0
    linarith
  have c0 : Continuous P₀ := continuous_iff_continuousAt.2 fun x => (hd x).1.continuousAt
  have c1 : Continuous P₁ := continuous_iff_continuousAt.2 fun x => (hd x).2.continuousAt
  have hc : Continuous (shear P₀ P₁ a b l m) := by
    have := continuous_wgt a b
    unfold shear; fun_prop
  have hi : Function.Injective (shear P₀ P₁ a b l m) := fun z w e => by
    obtain ⟨z1, z2⟩ := shear_re_im P₀ P₁ a b l m z
    obtain ⟨w1, w2⟩ := shear_re_im P₀ P₁ a b l m w
    rw [e, w2] at z2
    have him : z.im = w.im := by
      have : m * (z.im - w.im) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hm.ne'
      · linarith
    rw [e, w1, him] at z1
    obtain ⟨s0, s1⟩ := wgt_mem a b w.im
    refine Complex.ext ?_ him
    rcases lt_trichotomy z.re w.re with h | h | h
    · have := slw _ s0 s1 h.le; nlinarith
    · exact h
    · have := slw _ s0 s1 h.le; nlinarith
  have hp : ∀ R : ℝ, ∃ C : ℝ, ∀ z, ‖shear P₀ P₁ a b l m z‖ ≤ R → ‖z‖ ≤ C := fun R => by
    refine ⟨(|R| + (|P₀ 0| + |P₁ 0|)) / q₁ + (|a| + (|R| + |l|) / m), fun z hz => ?_⟩
    obtain ⟨z1, z2⟩ := shear_re_im P₀ P₁ a b l m z
    have r1 := (abs_re_le_norm _).trans (hz.trans (le_abs_self R))
    have r2 := (abs_im_le_norm _).trans (hz.trans (le_abs_self R))
    rw [z1] at r1; rw [z2] at r2
    obtain ⟨s0, s1⟩ := wgt_mem a b z.im
    set s := wgt a b z.im
    have k0 : |(1 - s) * P₀ 0 + s * P₁ 0| ≤ |P₀ 0| + |P₁ 0| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - s)]; exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
      · rw [abs_mul, abs_of_nonneg s0]; exact mul_le_of_le_one_left (abs_nonneg _) s1
    have r1' := abs_le.1 r1
    have k0' := abs_le.1 k0
    have r2' := abs_le.1 r2
    have n1 : |z.re| ≤ (|R| + (|P₀ 0| + |P₁ 0|)) / q₁ := by
      rw [le_div_iff₀ hq₁]
      rcases le_total 0 z.re with h | h
      · rw [abs_of_nonneg h]; have := slw s s0 s1 h; nlinarith
      · rw [abs_of_nonpos h]; have := slw s s0 s1 h; nlinarith
    have n2 : |z.im| ≤ |a| + (|R| + |l|) / m := by
      have h3 : |z.im - a| ≤ (|R| + |l|) / m := by
        have e : |z.im - a| * m = |(z.im - a) * m| := by rw [abs_mul, abs_of_pos hm]
        rw [le_div_iff₀ hm, e, abs_le]
        constructor <;> linarith [le_abs_self l, neg_abs_le l]
      have h4 := abs_sub_abs_le_abs_sub z.im a
      linarith
    exact (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add n1 n2)
  refine isQCAnalytic_of_off_lines (isHomeomorph_of_proper hc hi hp) (F := {a, b}) (by simp) (Real.sqrt_nonneg _) (by rw [Real.sqrt_lt' one_pos, div_lt_iff₀ (by linarith)]; linarith) fun z hz => ?_
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hz
  obtain ⟨s', hs', hs'b⟩ := hasDerivAt_wgt hab hz.1 hz.2
  obtain ⟨s0, s1⟩ := wgt_mem a b z.im
  set s := wgt a b z.im with hs
  have d1 := hasFDerivAt_comp_im hs'
  have d2 := hasFDerivAt_comp_re (hd z.re).1
  have d3 := hasFDerivAt_comp_re (hd z.re).2
  have d4 : HasFDerivAt (fun w : ℂ => (1 - wgt a b w.im) * P₀ w.re + wgt a b w.im * P₁ w.re) (((1 - s) * P₀' z.re + s * P₁' z.re) • reCLM + (s' * (P₁ z.re - P₀ z.re)) • imCLM) z := ((((hasFDerivAt_const (1 : ℝ) z).sub d1).mul d2).add (d1.mul d3)).congr_fderiv (by
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [Pi.sub_apply, _root_.add_apply, _root_.sub_apply, _root_.smul_apply, _root_.zero_apply, reCLM_apply, imCLM_apply, smul_eq_mul, ← hs]
    ring)
  have d5 : HasFDerivAt (fun w : ℂ => l + m * (w.im - a)) ((0 : ℝ) • reCLM + m • imCLM) z := hasFDerivAt_comp_im (f := fun t => l + m * (t - a)) (((((hasDerivAt_id z.im).sub_const a).const_mul m).const_add l).congr_deriv (mul_one m))
  have d6 : HasFDerivAt (shear P₀ P₁ a b l m) _ z := hasFDerivAt_linC d4 d5
  obtain ⟨g1, g2, g3, g4⟩ := hq z.re
  set p := (1 - s) * P₀' z.re + s * P₁' z.re with hp'
  have p1 : q₁ ≤ p := by
    have a1 := mul_le_mul_of_nonneg_left g1 (by linarith : 0 ≤ 1 - s)
    have a2 := mul_le_mul_of_nonneg_left g3 s0
    linarith
  have p2 : p ≤ q₂ := by
    have a1 := mul_le_mul_of_nonneg_left g2 (by linarith : 0 ≤ 1 - s)
    have a2 := mul_le_mul_of_nonneg_left g4 s0
    linarith
  have t1 : J ≤ p * m := mul_le_mul_of_nonneg_right p1 hm.le
  have t2 : p ^ 2 ≤ q₂ ^ 2 := pow_le_pow_left₀ (hq₁.le.trans p1) p2 2
  have t3 : (s' * (P₁ z.re - P₀ z.re)) ^ 2 ≤ (|C| / (b - a)) ^ 2 := by
    rw [← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    rw [abs_mul, abs_sub_comm (P₁ z.re), div_eq_mul_one_div, mul_comm]
    exact mul_le_mul ((hC z.re).trans (le_abs_self C)) hs'b (abs_nonneg _) (abs_nonneg _)
  have t5 := mul_le_mul_of_nonneg_left t1 (by linarith : 0 ≤ 2 * D)
  obtain ⟨b1, b2⟩ := dilatation_le d6 (by rw [mul_zero, sub_zero]; exact hJ0.trans_le t1) hD1 (by rw [mul_zero, sub_zero]; linarith)
  exact ⟨d6.differentiableAt, b1, b2⟩

lemma mid_neg (hu : Continuous u) (hε : 0 < ε) (x : ℝ) : mid (fun x => -u (-x)) ε x = -mid u ε (-x) := by
  have h1 := mean_reflect hu (-x) hε.ne'
  have h2 := mean_reflect hu (-x) (neg_ne_zero.2 hε.ne')
  rw [neg_neg] at h1 h2
  rw [neg_neg] at h2
  unfold mid; rw [h1, h2]; ring

lemma abs_mean_sub_le {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {C : ℝ} (h : ∀ x, |u x - v x| ≤ C) (x : ℝ) {t : ℝ} (ht : t ≠ 0) : |mean u x t - mean v x t| ≤ C := by
  have i1 : IntervalIntegrable (fun s => u (x + t * s)) volume 0 1 := (hu.comp (by fun_prop)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun s => v (x + t * s)) volume 0 1 := (hv.comp (by fun_prop)).intervalIntegrable _ _
  rw [mean_eq hu x ht, mean_eq hv x ht, ← intervalIntegral.integral_sub i1 i2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (f := fun s => u (x + t * s) - v (x + t * s)) (C := C) fun s _ => h _
  simpa using this

lemma abs_mid_sub_le {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) {C : ℝ} (h : ∀ x, |u x - v x| ≤ C) (hε : 0 < ε) (x : ℝ) : |mid u ε x - mid v ε x| ≤ C := by
  have h1 := abs_le.1 (abs_mean_sub_le hu hv h x hε.ne')
  have h2 := abs_le.1 (abs_mean_sub_le hu hv h x (neg_ne_zero.2 hε.ne'))
  unfold mid; rw [abs_le]; constructor <;> linarith

/-- From a bound of the coefficient to the geometric definition. -/
lemma geometric_of_normInf {f : ℂ → ℂ} {β : BeltramiCoeff} {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hf : IsQCAnalytic f β) (hβ : β.normInf ≤ k) : IsQCGeometric f ((1 + k) / (1 - k)) := by
  have h1 : 0 < 1 - k := by linarith
  refine isQCGeometric_of_isQCAnalytic (by rw [le_div_iff₀ h1]; linarith) (hβ.trans (le_of_eq ?_)) hf
  field_simp; ring

/-! ### Translations -/

section Translations

variable {τ τ' : ℝ}

lemma mean_add (hu : Continuous u) (hτ : ∀ x, u (x + τ) = u x + τ') (x : ℝ) {t : ℝ} (ht : t ≠ 0) : mean u (x + τ) t = mean u x t + τ' := by
  have hi : IntervalIntegrable (fun s => u (x + t * s)) volume 0 1 := (hu.comp (by fun_prop)).intervalIntegrable _ _
  have e : (fun s : ℝ => u (x + τ + t * s)) = fun s => u (x + t * s) + τ' := funext fun s => by rw [add_right_comm, hτ]
  rw [mean_eq hu _ ht, mean_eq hu _ ht, e, intervalIntegral.integral_add hi intervalIntegrable_const]
  simp

lemma mid_add (hu : Continuous u) (hτ : ∀ x, u (x + τ) = u x + τ') (hε : 0 < ε) (x : ℝ) : mid u ε (x + τ) = mid u ε x + τ' := by
  unfold mid; rw [mean_add hu hτ x hε.ne', mean_add hu hτ x (neg_ne_zero.2 hε.ne')]; ring

lemma hgt_add (hu : Continuous u) (hτ : ∀ x, u (x + τ) = u x + τ') (hε : 0 < ε) (x : ℝ) : hgt u ε (x + τ) = hgt u ε x := by
  unfold hgt; rw [mean_add hu hτ x hε.ne', mean_add hu hτ x (neg_ne_zero.2 hε.ne')]; ring

lemma baGlob_add (hu : Continuous u) (hτ : ∀ x, u (x + τ) = u x + τ') (z : ℂ) : baGlob u (z + τ) = baGlob u z + τ' := by
  have him : (z + τ).im = z.im := by simp
  have hre : (z + τ).re = z.re + τ := by simp
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [baGlob_neg h, baGlob_neg (by rw [him]; exact h), map_add, conj_ofReal, baExt_add hu hτ (by rw [conj_im]; linarith), map_add, conj_ofReal]
  · rw [baGlob_zero h, baGlob_zero (by rw [him]; exact h), hre, hτ]; push_cast; ring
  · rw [baGlob_pos h, baGlob_pos (by rw [him]; exact h), baExt_add hu hτ h]

lemma flat_add (hu : Continuous u) (hτ : ∀ x, u (x + τ) = u x + τ') (hε : 0 < ε) (z : ℂ) : flat u ε l m (z + τ) = flat u ε l m z + τ' := by
  have him : (z + τ).im = z.im := by simp
  have hre : (z + τ).re = z.re + τ := by simp
  rcases le_or_gt z.im ε with h | h
  · rw [flat_low h, flat_low (by rw [him]; exact h), baGlob_add hu hτ]
  · have e : lift' u ε l m (z + τ) = lift' u ε l m z := by unfold lift'; rw [him, hre, hgt_add hu hτ hε]
    rw [flat_high h, flat_high (by rw [him]; exact h), e, hre, mid_add hu hτ hε]; push_cast; ring

lemma shear_add {P₀ P₁ : ℝ → ℝ} (h0 : ∀ x, P₀ (x + τ) = P₀ x + τ') (h1 : ∀ x, P₁ (x + τ) = P₁ x + τ') (a b l m : ℝ) (z : ℂ) : shear P₀ P₁ a b l m (z + τ) = shear P₀ P₁ a b l m z + τ' := by
  have him : (z + τ).im = z.im := by simp
  have hre : (z + τ).re = z.re + τ := by simp
  unfold shear; rw [him, hre, h0, h1]; push_cast; ring

end Translations

/-- **The strip.** Two quasisymmetric functions at a bounded distance are the boundary values on the two sides of a strip of one quasiconformal map of the plane, which maps the strip to a strip. -/
theorem exists_strip_qc (M ε l p₁ p₂ C h h' : ℝ) (hε : 0 < ε) (hp₁ : 0 < p₁) (hl : p₂ ≤ l) (hh : 4 * ε < h) (hh' : 2 * l < h') : ∃ Q : ℝ, ∀ u₀ u₁ : ℝ → ℝ, QuasiSym u₀ M → QuasiSym u₁ M → (∀ x, p₁ ≤ u₀ (x + ε) - u₀ (x - ε) ∧ u₀ (x + ε) - u₀ (x - ε) ≤ p₂) → (∀ x, p₁ ≤ u₁ (x + ε) - u₁ (x - ε) ∧ u₁ (x + ε) - u₁ (x - ε) ≤ p₂) → (∀ x, |u₀ x - u₁ x| ≤ C) →
    ∃ F : ℂ → ℂ, IsQCGeometric F Q ∧ (∀ x : ℝ, F x = u₀ x) ∧ (∀ x : ℝ, F (x + h * I) = u₁ x + h' * I) ∧ (∀ z, 0 < (F z).im ↔ 0 < z.im) ∧ (∀ z, (F z).im < h' ↔ z.im < h) ∧
      ∀ τ τ' : ℝ, (∀ x, u₀ (x + τ) = u₀ x + τ') → (∀ x, u₁ (x + τ) = u₁ x + τ') → ∀ z, F (z + τ) = F z + τ' := by
  have h4 : 0 < h - 4 * ε := by linarith
  set m : ℝ := (h' - 2 * l) / (h - 4 * ε) with hmdef
  have hm : 0 < m := div_pos (by linarith) h4
  have hmh : m * (h - 4 * ε) = h' - 2 * l := by rw [hmdef, div_mul_cancel₀ _ h4.ne']
  obtain ⟨k₁, a0, a1, H1⟩ := flat_qc M ε l m p₁ p₂ hε hm hp₁ hl
  obtain ⟨k₂, b0, b1, H2⟩ := shear_qc (2 * ε) (h - 2 * ε) l m (p₁ / (2 * ε)) (p₂ / (2 * ε)) C (by linarith) hm (by positivity)
  set k := max k₁ k₂ with hk
  have hk0 : 0 ≤ k := a0.trans (le_max_left _ _)
  have hk1 : k < 1 := max_lt a1 b1
  refine ⟨(1 + k) / (1 - k), fun u₀ u₁ q0 q1 c0 c1 hC => ?_⟩
  have e2 : 0 < 2 * ε := by linarith
  -- the three maps
  set v : ℝ → ℝ := fun x => -u₁ (-x) with hv
  have qv : QuasiSym v M := q1.reflect
  have cv : ∀ x, p₁ ≤ v (x + ε) - v (x - ε) ∧ v (x + ε) - v (x - ε) ≤ p₂ := fun x => by
    have := c1 (-x)
    have e1 : -(x + ε) = -x - ε := by ring
    have e3 : -(x - ε) = -x + ε := by ring
    simp only [hv, e1, e3]; constructor <;> linarith [this.1, this.2]
  obtain ⟨β₀, G0, n0⟩ := H1 u₀ q0 c0
  obtain ⟨β₁, G1, n1⟩ := H1 v qv cv
  obtain ⟨β₂, G2, n2⟩ := H2 (mid u₀ ε) (mid u₁ ε) (fun x => (u₀ (x + ε) - u₀ (x - ε)) / (2 * ε)) (fun x => (u₁ (x + ε) - u₁ (x - ε)) / (2 * ε)) (fun x => ⟨hasDerivAt_mid q0.cont x hε, hasDerivAt_mid q1.cont x hε⟩)
    (fun x => ⟨div_le_div_of_nonneg_right (c0 x).1 e2.le, div_le_div_of_nonneg_right (c0 x).2 e2.le, div_le_div_of_nonneg_right (c1 x).1 e2.le, div_le_div_of_nonneg_right (c1 x).2 e2.le⟩) (abs_mid_sub_le q0.cont q1.cont hC hε)
  have g0 := geometric_of_normInf hk0 hk1 G0 (n0.trans (le_max_left _ _))
  have g1 := geometric_of_normInf hk0 hk1 G1 (n1.trans (le_max_left _ _))
  have g2 := geometric_of_normInf hk0 hk1 G2 (n2.trans (le_max_right _ _))
  set N := flat u₀ ε l m with hN
  set S := shear (mid u₀ ε) (mid u₁ ε) (2 * ε) (h - 2 * ε) l m with hS
  set T : ℂ → ℂ := fun z => h' * I - flat v ε l m (h * I - z) with hT
  have gT : IsQCGeometric T ((1 + k) / (1 - k)) := by
    have t1 := isQCGeometric_comp_affine g1 (neg_ne_zero.2 one_ne_zero) (h * I)
    obtain ⟨β, hβ, t2⟩ := isQCAnalytic_of_isQCGeometric t1.1 t1
    have t3 := isQCGeometric_of_isQCAnalytic t1.1 hβ (isQCAnalytic_affine t2 (neg_ne_zero.2 one_ne_zero) (h' * I))
    have e : T = fun z => -1 * (flat v ε l m ∘ affineMap (-1) (h * I)) z + h' * I := funext fun z => by
      simp only [hT, Function.comp_apply, affineMap]
      rw [show (h : ℂ) * I - z = -1 * z + h * I by ring]; ring
    rw [e]; exact t3
  -- the heights
  have hg : ∀ {w : ℝ → ℝ}, QuasiSym w M → (∀ x, p₁ ≤ w (x + ε) - w (x - ε) ∧ w (x + ε) - w (x - ε) ≤ p₂) → ∀ x, hgt w ε x < l := fun qw cw x => by
    have := hgt_le qw hε x
    linarith [(cw x).1, (cw x).2]
  have lN : ∀ z, (N z).im ≤ l ↔ z.im ≤ 2 * ε := flat_level q0 hε hm (hg q0 c0)
  have iS : ∀ z, (S z).im = l + m * (z.im - 2 * ε) := fun z => (shear_re_im _ _ _ _ _ _ z).2
  have lS : ∀ z, (S z).im ≤ l ↔ z.im ≤ 2 * ε := fun z => by rw [iS]; constructor <;> intro <;> nlinarith
  have lb : l + m * (h - 2 * ε - 2 * ε) = h' - l := by rw [show h - 2 * ε - 2 * ε = h - 4 * ε by ring, hmh]; ring
  have lS' : ∀ z, (S z).im ≤ h' - l ↔ z.im ≤ h - 2 * ε := fun z => by rw [iS, ← lb]; constructor <;> intro <;> nlinarith
  have hsub : ∀ z : ℂ, (h * I - z).im = h - z.im := fun z => by simp
  have iT : ∀ z, (T z).im = h' - (flat v ε l m (h * I - z)).im := fun z => by simp [hT]
  -- the value at a point of the upper line
  have vT : ∀ z : ℂ, z.im = h - 2 * ε → T z = (mid u₁ ε z.re : ℂ) + ((h' - l : ℝ) : ℂ) * I := fun z hz => by
    have h5 : (h * I - z).im = 2 * ε := by rw [hsub, hz]; ring
    have h6 : (h * I - z).re = -z.re := by simp
    simp only [hT]
    rw [flat_top hε h5.ge, h5, h6, mid_neg q1.cont hε, neg_neg]
    push_cast; ring
  have vS : ∀ z : ℂ, z.im = h - 2 * ε → S z = (mid u₁ ε z.re : ℂ) + ((h' - l : ℝ) : ℂ) * I := fun z hz => by
    simp only [hS, shear]
    rw [hz, wgt_high (by linarith) le_rfl, lb]; simp
  have vNS : ∀ z : ℂ, z.im = 2 * ε → N z = S z := fun z hz => by
    simp only [hN, hS, shear]
    rw [flat_top hε hz.ge, hz, wgt_low (by linarith) le_rfl]; simp
  have lTl : ∀ z, (T z).im < h' - l ↔ z.im < h - 2 * ε := fun z => by
    have := (flat_level qv hε hm (hg qv cv) (h * I - z)).not
    rw [not_le, not_le, hsub] at this
    rw [iT]; constructor
    · intro h5; linarith [this.1 (by linarith)]
    · intro h5; linarith [this.2 (by linarith)]
  have lT : ∀ z, (T z).im ≤ h' - l ↔ z.im ≤ h - 2 * ε := fun z => by
    constructor
    · intro h5
      by_contra hno
      rw [not_le] at hno
      have h6 : (h * I - z).im < 2 * ε := by rw [hsub]; linarith
      -- strict on the other side
      rcases h5.lt_or_eq with h7 | h7
      · linarith [(lTl z).1 h7]
      · -- the line is taken once only
        obtain ⟨x, hx⟩ := surjective_mid q1 hε (T z).re
        have h8 : T z = T ⟨x, h - 2 * ε⟩ := by
          rw [vT ⟨x, h - 2 * ε⟩ rfl]
          apply Complex.ext
          · simp [hx]
          · simp [h7]
        have h9 := congrArg im (gT.2.1.isHomeomorph.injective h8)
        simp only at h9; linarith
    · intro h5
      rcases h5.lt_or_eq with h6 | h6
      · exact ((lTl z).2 h6).le
      · rw [vT z h6]; simp
  -- the gluing
  have A1 := isQCGeometric_glue_line g0 g2 lN lS vNS
  set F₁ : ℂ → ℂ := fun z => if z.im ≤ 2 * ε then N z else S z with hF₁
  have lF₁ : ∀ z, (F₁ z).im ≤ h' - l ↔ z.im ≤ h - 2 * ε := fun z => by
    by_cases hz : z.im ≤ 2 * ε
    · rw [show F₁ z = N z from ite_eq_left hz]
      exact ⟨fun _ => by linarith, fun _ => ((lN z).2 hz).trans (by linarith)⟩
    · rw [show F₁ z = S z from ite_eq_right hz]; exact lS' z
  have A2 := isQCGeometric_glue_line A1 gT lF₁ lT fun z hz => by
    rw [show F₁ z = S z from ite_eq_right (by linarith), vS z hz, vT z hz]
  set F : ℂ → ℂ := fun z => if z.im ≤ h - 2 * ε then F₁ z else T z with hF
  have F0 : ∀ z : ℂ, z.im ≤ ε → F z = baGlob u₀ z := fun z hz => by
    rw [show F z = F₁ z from ite_eq_left (by linarith), show F₁ z = N z from ite_eq_left (by linarith)]
    exact flat_low hz
  have FT : ∀ z : ℂ, h - ε ≤ z.im → F z = h' * I - baGlob v (h * I - z) := fun z hz => by
    rw [show F z = T z from ite_eq_right (by linarith)]
    simp only [hT]
    rw [flat_low (by rw [hsub]; linarith)]
  have lF : ∀ z, (F z).im ≤ h' - l ↔ z.im ≤ h - 2 * ε := fun z => by
    by_cases hz : z.im ≤ h - 2 * ε
    · rw [show F z = F₁ z from ite_eq_left hz]; exact lF₁ z
    · rw [show F z = T z from ite_eq_right hz]; exact lT z
  -- the heights off the lowest part
  have pos : ∀ {w : ℝ → ℝ}, QuasiSym w M → (∀ x, hgt w ε x < l) → ∀ z : ℂ, ε < z.im → 0 < (flat w ε l m z).im := fun {w} qw hw z hz => by
    rw [(flat_re_im z hz).2]
    have h5 := lift'_lt (u := w) (l := l) (m := m) hε hm hw (x := z.re) le_rfl hz
    rw [lift'_line hε rfl] at h5
    exact (hgt_pos qw hε z.re).trans h5
  have hl0 : 0 < l := (hgt_pos q0 hε 0).trans (hg q0 c0 0)
  refine ⟨F, A2, fun x => ?_, fun x => ?_, fun z => ?_, fun z => ?_, fun τ τ' h0 h1 z => ?_⟩
  · rw [F0 _ (by simpa using hε.le), baGlob_zero (by simp)]; simp
  · rw [FT _ (by simp; linarith), show (h : ℂ) * I - (x + h * I) = ((-x : ℝ) : ℂ) by push_cast; ring, baGlob_zero (by simp)]
    simp only [hv, ofReal_re, neg_neg]
    push_cast; ring
  · rcases le_or_gt z.im ε with h5 | h5
    · rw [F0 z h5]; exact baGlob_im_pos q0
    · refine ⟨fun _ => hε.trans h5, fun _ => ?_⟩
      rcases le_or_gt z.im (2 * ε) with h6 | h6
      · rw [show F z = F₁ z from ite_eq_left (by linarith), show F₁ z = N z from ite_eq_left h6]
        exact pos q0 (hg q0 c0) z h5
      · rcases le_or_gt z.im (h - 2 * ε) with h7 | h7
        · rw [show F z = F₁ z from ite_eq_left h7, show F₁ z = S z from ite_eq_right (not_le.2 h6), iS]
          have := mul_pos hm (sub_pos.2 h6); linarith
        · have := (lF z).not; rw [not_le, not_le] at this
          linarith [this.2 h7]
  · rcases le_or_gt (h - ε) z.im with h5 | h5
    · rw [FT z h5]
      have h6 : 0 < (baGlob v (h * I - z)).im ↔ 0 < (h * I - z).im := baGlob_im_pos qv
      rw [hsub] at h6
      have h7 : (h' * I - baGlob v (h * I - z)).im = h' - (baGlob v (h * I - z)).im := by simp
      rw [h7]; constructor
      · intro h8; linarith [h6.1 (by linarith)]
      · intro h8; linarith [h6.2 (by linarith)]
    · refine ⟨fun _ => by linarith, fun _ => ?_⟩
      rcases le_or_gt z.im (h - 2 * ε) with h7 | h7
      · linarith [(lF z).2 h7]
      · rw [show F z = T z from ite_eq_right (not_le.2 h7), iT]
        linarith [pos qv (hg qv cv) (h * I - z) (by rw [hsub]; linarith)]

  · -- translations
    have him : (z + τ).im = z.im := by simp
    have hv' : ∀ x, v (x + -τ) = v x + -τ' := fun x => by
      have := h1 (-x)
      simp only [hv]; rw [show -(x + -τ) = -x + τ by ring, this]; ring
    have t1 : N (z + τ) = N z + τ' := flat_add q0.cont h0 hε z
    have t2 : S (z + τ) = S z + τ' := shear_add (mid_add q0.cont h0 hε) (mid_add q1.cont h1 hε) _ _ _ _ z
    have t3 : T (z + τ) = T z + τ' := by
      simp only [hT]
      rw [show (h : ℂ) * I - (z + τ) = (h * I - z) + ((-τ : ℝ) : ℂ) by push_cast; ring, flat_add qv.cont hv' hε]
      push_cast; ring
    simp only [hF, hF₁, him, t1, t2, t3]
    split_ifs <;> rfl

/-- **The increments of periodic quasisymmetric functions** over short intervals are small, and not too small. -/
lemma exists_increments (M L δ η : ℝ) (hM : 0 < M) (hL : 0 < L) (hδ : 0 < δ) (hη : 0 < η) : ∃ ε p : ℝ, 0 < ε ∧ ε < η ∧ 0 < p ∧ ∀ (u : ℝ → ℝ) (τ τ' : ℝ), QuasiSym u M → 1 / L ≤ τ → τ ≤ L → 1 / L ≤ τ' → τ' ≤ L → (∀ x, u (x + τ) = u x + τ') → ∀ x, p ≤ u (x + ε) - u (x - ε) ∧ u (x + ε) - u (x - ε) ≤ δ := by
  set θ : ℝ := M / (1 + M) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by positivity)]; linarith
  obtain ⟨n₁, hn₁⟩ := exists_pow_lt_of_lt_one (show 0 < δ / L by positivity) hθ1
  obtain ⟨n₂, hn₂⟩ := exists_pow_lt_of_lt_one (show 0 < η * L by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  set n := max n₁ n₂ with hn
  set ε : ℝ := (1 / 2) ^ (n + 1) / L with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (L / (2 * ε)) (one_lt_two : (1 : ℝ) < 2)
  have hεη : ε < η := by
    rw [hε, div_lt_iff₀ hL]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : n₂ ≤ n + 1)).trans_lt hn₂
  refine ⟨ε, (1 / (1 + M)) ^ N * (1 / L), hε0, hεη, by positivity, fun u τ τ' h t1 t2 t3 t4 ht x => ?_⟩
  -- the growth from `y`
  set y := x - ε with hy
  have e0 : u (x + ε) - u (x - ε) = u (y + 2 * ε) - u y := by rw [hy]; congr 2; ring
  rw [e0]
  have step : ∀ s, 0 < s → u (y + 2 * s) - u y ≤ (1 + M) * (u (y + s) - u y) ∧ u (y + s) - u y ≤ θ * (u (y + 2 * s) - u y) := fun s hs => by
    have h1 := h.le (y + s) s hs
    have h2 := h.ge (y + s) s hs
    rw [add_sub_cancel_right, show y + s + s = y + 2 * s by ring] at h1 h2
    refine ⟨by linarith, ?_⟩
    rw [hθ, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  have up : ∀ k : ℕ, u (y + 2 ^ k * (2 * ε)) - u y ≤ (1 + M) ^ k * (u (y + 2 * ε) - u y) ∧ u (y + 2 * ε) - u y ≤ θ ^ k * (u (y + 2 ^ k * (2 * ε)) - u y) := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨g1, g2⟩ := step (2 ^ k * (2 * ε)) (by positivity)
      rw [show 2 * (2 ^ k * (2 * ε)) = 2 ^ (k + 1) * (2 * ε) by ring] at g1 g2
      constructor
      · calc _ ≤ _ := g1
          _ ≤ (1 + M) * ((1 + M) ^ k * (u (y + 2 * ε) - u y)) := mul_le_mul_of_nonneg_left ih.1 (by linarith)
          _ = _ := by ring
      · calc _ ≤ _ := ih.2
          _ ≤ θ ^ k * (θ * (u (y + 2 ^ (k + 1) * (2 * ε)) - u y)) := mul_le_mul_of_nonneg_left g2 (by positivity)
          _ = _ := by ring
  have hper : u (y + τ) - u y = τ' := by rw [ht]; ring
  constructor
  · -- not too small
    have h1 : τ ≤ 2 ^ N * (2 * ε) := by rw [div_lt_iff₀ (by positivity)] at hN; linarith
    have h2 := h.mono.monotone (show y + τ ≤ y + 2 ^ N * (2 * ε) by linarith)
    have h3 := (up N).1
    have h4 : 1 / L ≤ (1 + M) ^ N * (u (y + 2 * ε) - u y) := by linarith
    rw [one_div_pow, one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  · -- small
    have h1 : 2 ^ n * (2 * ε) = 1 / L := by
      rw [hε, pow_succ, one_div_pow]; field_simp
    have h2 := h.mono.monotone (show y + 2 ^ n * (2 * ε) ≤ y + τ by linarith)
    have h3 := (up n).2
    have h4 : θ ^ n ≤ δ / L := (pow_le_pow_of_le_one hθ0.le hθ1.le (le_max_left n₁ n₂)).trans hn₁.le
    calc _ ≤ _ := h3
      _ ≤ θ ^ n * L := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ δ / L * L := mul_le_mul_of_nonneg_right h4 hL.le
      _ = δ := by field_simp

/-- **The lemma on the strip.** The constant depends on the constant of quasisymmetry, the bounds of the translations, the distance of the two functions and the heights only. -/
theorem exists_periodic_strip_map (M L C h h' : ℝ) (hL : 0 < L) (hh : 0 < h) (hh' : 0 < h') : ∃ Q : ℝ, ∀ (u₀ u₁ : ℝ → ℝ) (τ τ' : ℝ), QuasiSym u₀ M → QuasiSym u₁ M → 1 / L ≤ τ → τ ≤ L → 1 / L ≤ τ' → τ' ≤ L → (∀ x, u₀ (x + τ) = u₀ x + τ') → (∀ x, u₁ (x + τ) = u₁ x + τ') → (∀ x, |u₀ x - u₁ x| ≤ C) →
    ∃ F : ℂ → ℂ, IsQCGeometric F Q ∧ (∀ x : ℝ, F x = u₀ x) ∧ (∀ x : ℝ, F (x + h * I) = u₁ x + h' * I) ∧ (∀ z, 0 < (F z).im ↔ 0 < z.im) ∧ (∀ z, (F z).im < h' ↔ z.im < h) ∧ ∀ z, F (z + τ) = F z + τ' := by
  by_cases hM : 0 < M
  swap
  · exact ⟨1, fun u₀ _ _ _ q => absurd q.pos hM⟩
  obtain ⟨ε, p, e0, e1, p0, H⟩ := exists_increments M L (h' / 4) (h / 4) hM hL (by positivity) (by positivity)
  obtain ⟨Q, hQ⟩ := exists_strip_qc M ε (h' / 4) p (h' / 4) C h h' e0 p0 le_rfl (by linarith) (by linarith)
  refine ⟨Q, fun u₀ u₁ τ τ' q0 q1 t1 t2 t3 t4 p0 p1 hC => ?_⟩
  obtain ⟨F, F1, F2, F3, F4, F5, F6⟩ := hQ u₀ u₁ q0 q1 (H u₀ τ τ' q0 t1 t2 t3 t4 p0) (H u₁ τ τ' q1 t1 t2 t3 t4 p1) hC
  exact ⟨F, F1, F2, F3, F4, F5, F6 τ τ' p0 p1⟩

end

end MLC.Qc
