import MlcUnconditional.RingCover
import Mlc.Foundations.FWindJordan
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.Normed.Module.Ball.Exterior

/-!
# The two ends of a ring in the coordinate of the strip

Stage 3 of `docs/plans/bounded_satellites.md`. Nothing of the external project is imported.

Let `ψ` be a conformal map of the cover of `𝔻 ∖ H` onto a strip `0 < im w < h` with `ψ (z + 1) = ψ z + 1` (`exists_strip`).

* `integral_im_sub`: for a holomorphic `F` with `F (z + 1) = F z + n` the mean of `im F` over a period at the height `y` grows with the slope `n`.
* **`exists_low`**: `im ψ` tends to `0` at the line, that is, at the unit circle; not to `h`, by the slope of the mean.
* **`exists_high`**: `im ψ` tends to `h` at `H`, because the level curves of `im ψ` go around `0` once.
-/

open Set Filter Topology Complex Metric MeasureTheory
open scoped Real

namespace MLC.Waves

open MLC.Foundations

noncomputable section

/-- **The slope of the mean height.** -/
theorem integral_im_sub {F : ℂ → ℂ} {η : ℝ} (hF : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < η}) {n : ℝ} (hn : ∀ z : ℂ, 0 < z.im → z.im < η → F (z + 1) = F z + n) {y₁ y₂ : ℝ} (h1 : 0 < y₁) (h12 : y₁ ≤ y₂) (h2 : y₂ < η) :
    (∫ x in (0 : ℝ)..1, (F (x + y₂ * I)).im) - ∫ x in (0 : ℝ)..1, (F (x + y₁ * I)).im = n * (y₂ - y₁) := by
  have hsub : ∀ x y : ℝ, y₁ ≤ y → y ≤ y₂ → 0 < ((x : ℂ) + y * I).im ∧ ((x : ℂ) + y * I).im < η := fun x y h3 h4 => by
    have : ((x : ℂ) + y * I).im = y := by simp
    rw [this]
    exact ⟨by linarith, by linarith⟩
  have hint := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ((y₁ : ℂ) * I) (1 + (y₂ : ℂ) * I) (hF.mono (by
    intro z hz
    have h3 : z.im ∈ uIcc y₁ y₂ := by simpa using hz.2
    rw [uIcc_of_le h12] at h3
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩))
  have hcont : ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ → Continuous fun x : ℝ => F (x + y * I) := fun y h3 h4 =>
    hF.continuousOn.comp_continuous (by fun_prop) fun x => hsub x y h3 h4
  simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_re, one_re, add_zero, mul_im, add_im, one_im, zero_add, smul_eq_mul, ofReal_zero, ofReal_one] at hint
  have hver : ∫ y in y₁..y₂, F (1 + y * I) = (∫ y in y₁..y₂, F (y * I)) + n * (y₂ - y₁) := by
    have hc : ContinuousOn (fun y : ℝ => F (y * I)) (uIcc y₁ y₂) := hF.continuousOn.comp (by fun_prop) fun y hy => by
      rw [uIcc_of_le h12] at hy
      simpa using hsub 0 y hy.1 hy.2
    have h3 : ∫ y in y₁..y₂, F (1 + y * I) = ∫ y in y₁..y₂, (F (y * I) + n) := intervalIntegral.integral_congr fun y hy => by
      rw [uIcc_of_le h12] at hy
      have := hsub 0 y hy.1 hy.2
      rw [ofReal_zero, zero_add] at this
      change F (1 + y * I) = F (y * I) + n
      rw [add_comm (1 : ℂ), hn _ this.1 this.2]
    rw [h3, intervalIntegral.integral_add hc.intervalIntegrable intervalIntegrable_const, intervalIntegral.integral_const, real_smul]
    push_cast
    ring
  rw [hver] at hint
  have him : ∀ y : ℝ, y₁ ≤ y → y ≤ y₂ → ∫ x in (0 : ℝ)..1, (F (x + y * I)).im = (∫ x in (0 : ℝ)..1, F (x + y * I)).im := fun y h3 h4 =>
    intervalIntegral.intervalIntegral_im ((hcont y h3 h4).intervalIntegrable _ _)
  rw [him y₂ h12 le_rfl, him y₁ le_rfl h12]
  have h5 := congrArg im hint
  simp only [sub_im, add_im, mul_im, mul_re, I_re, I_im, zero_im, zero_mul, one_mul, ofReal_re, ofReal_im, sub_re, add_re, zero_add, sub_self, mul_zero, sub_zero, add_zero] at h5
  linarith

section Ends

variable {r h : ℝ} {H : Set ℂ} (N : InnerSet r H) {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (cover H)) (hb : BijOn ψ (cover H) (strip h)) (h1 : ∀ z ∈ cover H, ψ (z + 1) = ψ z + 1)

lemma cover_add_int (z : ℂ) (m : ℤ) : z + m ∈ cover H ↔ z ∈ cover H := by
  have : exp (2 * π * I * (z + m)) = exp (2 * π * I * z) := by rw [mul_add, exp_add, mul_comm (2 * π * I : ℂ) (m : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  change exp (2 * π * I * (z + m)) ∈ ball (0 : ℂ) 1 \ H ↔ exp (2 * π * I * z) ∈ ball (0 : ℂ) 1 \ H
  rw [this]

include h1 in
/-- The coordinate commutes with all integer translations. -/
lemma strip_add_int {z : ℂ} (hz : z ∈ cover H) (m : ℤ) : ψ (z + m) = ψ z + m := by
  induction m using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have e : z + ((m + 1 : ℤ) : ℂ) = z + (m : ℤ) + 1 := by push_cast; ring
    rw [e, h1 _ ((cover_add_int z m).2 hz), ih]
    push_cast
    ring
  | pred m ih =>
    have e : z + ((-m - 1 : ℤ) : ℂ) + 1 = z + ((-m : ℤ) : ℂ) := by push_cast; ring
    have h2 := h1 (z + ((-m - 1 : ℤ) : ℂ)) ((cover_add_int z _).2 hz)
    rw [e, ih] at h2
    have h3 : ψ (z + ((-m - 1 : ℤ) : ℂ)) = ψ z + ((-m : ℤ) : ℂ) - 1 := by rw [h2]; ring
    rw [h3]
    push_cast
    ring

include N hψ hb h1

/-- **The end at the circle**: the height of the coordinate tends to `0` at the line. -/
theorem exists_low {δ : ℝ} (hδ : 0 < δ) : ∃ η : ℝ, 0 < η ∧ ∀ z : ℂ, 0 < z.im → z.im < η → z ∈ cover H ∧ (ψ z).im < δ := by
  obtain ⟨ε, hε, hlow⟩ := exists_low_strip N
  have hs : ∀ z ∈ cover H, 0 < (ψ z).im ∧ (ψ z).im < h := fun z hz => hb.mapsTo hz
  have hh : 0 < h := by
    have := hs _ (hlow ((ε : ℂ) * I) (by simpa using hε) (by simp))
    linarith [this.1, this.2]
  set χ : ℂ → ℂ := Function.invFunOn ψ (cover H) with hχ
  have hχd : ContinuousOn χ (strip h) := by
    have := (hψ.invFunOn (isOpen_cover N) hb.injOn).continuousOn
    rwa [hb.image_eq] at this
  have hχψ : ∀ z ∈ cover H, χ (ψ z) = z := fun z hz => hb.injOn.leftInvOn_invFunOn hz
  -- near the line the height avoids a compact part of `(0, h)`
  have havoid : ∀ d : ℝ, 0 < d → ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ∀ z : ℂ, 0 < z.im → z.im < η → (ψ z).im < d ∨ h - d < (ψ z).im := by
    intro d hd
    have hK : IsCompact (Icc (0 : ℝ) 1 ×ℂ Icc d (h - d)) := isCompact_Icc.reProdIm isCompact_Icc
    have hKs : Icc (0 : ℝ) 1 ×ℂ Icc d (h - d) ⊆ strip h := fun w hw => ⟨hd.trans_le hw.2.1, by linarith [hw.2.2]⟩
    rcases (Icc (0 : ℝ) 1 ×ℂ Icc d (h - d)).eq_empty_or_nonempty with he | hne
    · refine ⟨ε, hε, le_rfl, fun z _ _ => ?_⟩
      by_contra hcon
      push Not at hcon
      have : (⟨0, (ψ z).im⟩ : ℂ) ∈ Icc (0 : ℝ) 1 ×ℂ Icc d (h - d) := ⟨⟨le_rfl, zero_le_one⟩, hcon.1, hcon.2⟩
      rw [he] at this
      exact this
    obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne (Complex.continuous_im.comp_continuousOn (hχd.mono hKs))
    have hp : 0 < (χ w₀).im := cover_im_pos (Function.invFunOn_mem (hb.surjOn (hKs hw₀)))
    refine ⟨min ε (χ w₀).im, lt_min hε hp, min_le_left _ _, fun z hz0 hz => ?_⟩
    by_contra hcon
    push Not at hcon
    have hzc := hlow z hz0 (hz.le.trans (min_le_left _ _))
    have e1 := strip_add_int h1 hzc (-⌊(ψ z).re⌋)
    have e2 : ψ (z + ((-⌊(ψ z).re⌋ : ℤ) : ℂ)) ∈ Icc (0 : ℝ) 1 ×ℂ Icc d (h - d) := by
      rw [e1]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp only [add_re, intCast_re]; push_cast; linarith [Int.floor_le (ψ z).re]
      · simp only [add_re, intCast_re]; push_cast; linarith [Int.lt_floor_add_one (ψ z).re]
      · simpa using hcon
    have e3 := hmin e2
    simp only [Function.comp_apply, mem_ofPred_eq] at e3
    rw [hχψ _ ((cover_add_int z _).2 hzc)] at e3
    have e4 : (z + ((-⌊(ψ z).re⌋ : ℤ) : ℂ)).im = z.im := by simp
    rw [e4] at e3
    linarith [hz.trans_le (min_le_right ε (χ w₀).im)]
  -- one of the two alternatives holds for all points near the line
  have hdich : ∀ d : ℝ, 0 < d → d < h / 2 → ∃ η : ℝ, 0 < η ∧ η ≤ ε ∧ ((∀ z : ℂ, 0 < z.im → z.im < η → (ψ z).im < d) ∨ ∀ z : ℂ, 0 < z.im → z.im < η → h - d < (ψ z).im) := by
    intro d hd hd2
    obtain ⟨η, hη, hηε, hη2⟩ := havoid d hd
    refine ⟨η, hη, hηε, ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨z₁, a1, a2, a3⟩, z₂, b1, b2, b3⟩ := hcon
    have hconv : IsPreconnected {z : ℂ | 0 < z.im ∧ z.im < η} := ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt η)).isPreconnected
    have him : ContinuousOn (fun z => (ψ z).im) {z : ℂ | 0 < z.im ∧ z.im < η} := Complex.continuous_im.comp_continuousOn (hψ.continuousOn.mono fun z hz => hlow z hz.1 (hz.2.le.trans hηε))
    have c1 := (hη2 z₁ a1 a2).resolve_left (not_lt.2 a3)
    have c2 := (hη2 z₂ b1 b2).resolve_right (not_lt.2 b3)
    obtain ⟨z, hz, hzh⟩ := (hconv.image _ him).Icc_subset ⟨z₂, ⟨b1, b2⟩, rfl⟩ ⟨z₁, ⟨a1, a2⟩, rfl⟩ (show h / 2 ∈ Icc _ _ from ⟨by simp only; linarith, by simp only; linarith⟩)
    simp only at hzh
    rcases hη2 z hz.1 hz.2 with h3 | h3 <;> linarith
  obtain ⟨η, hη, hηε, halt⟩ := hdich (min δ (h / 3)) (lt_min hδ (by linarith)) ((min_le_right _ _).trans_lt (by linarith))
  rcases halt with halt | halt
  · exact ⟨η, hη, fun z h2 h3 => ⟨hlow z h2 (h3.le.trans hηε), (halt z h2 h3).trans_le (min_le_left _ _)⟩⟩
  -- the other alternative contradicts the slope of the mean
  exfalso
  have hψs : DifferentiableOn ℂ ψ {z | 0 < z.im ∧ z.im < η} := hψ.mono fun z hz => hlow z hz.1 (hz.2.le.trans hηε)
  have hmean := fun {y₁ y₂ : ℝ} (a1 : 0 < y₁) (a2 : y₁ ≤ y₂) (a3 : y₂ < η) => integral_im_sub hψs (n := 1) (fun z hz1 hz2 => by rw [h1 z (hlow z hz1 (hz2.le.trans hηε)), ofReal_one]) a1 a2 a3
  have hline : ∀ y : ℝ, 0 < y → y < η → Continuous fun x : ℝ => (ψ (x + y * I)).im := fun y a1 a2 =>
    Complex.continuous_im.comp (hψs.continuousOn.comp_continuous (by fun_prop) fun x => by simpa using ⟨a1, a2⟩)
  have hy : 0 < η / 2 ∧ η / 2 < η := ⟨by linarith, by linarith⟩
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn ⟨0, by simp⟩ (hline (η / 2) hy.1 hy.2).continuousOn
  set c : ℝ := h - (ψ (x₀ + (η / 2 : ℝ) * I)).im with hc
  have hc0 : 0 < c := by
    have : ((x₀ : ℂ) + (η / 2 : ℝ) * I) ∈ cover H := hlow _ (by simp [hη]) (by simp; linarith)
    linarith [(hs _ this).2]
  have hm2 : ∫ x in (0 : ℝ)..1, (ψ (x + (η / 2 : ℝ) * I)).im ≤ h - c := by
    have := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one ((hline _ hy.1 hy.2).intervalIntegrable _ _) (intervalIntegrable_const (c := h - c)) fun x hx => by
      have := hmax hx
      simp only [mem_ofPred_eq] at this
      linarith
    simpa using this
  -- the height is more than `h - d` near the line, for `d = min (c/2) (h/3)`
  obtain ⟨η', hη', -, halt'⟩ := hdich (min (c / 2) (h / 3)) (lt_min (by linarith) (by linarith)) ((min_le_right _ _).trans_lt (by linarith))
  set y : ℝ := min η' (η / 2) / 2 with hydef
  have hy0 : 0 < y := by have := lt_min hη' hy.1; positivity
  have hy1 : y < η' := by have := min_le_left η' (η / 2); have := lt_min hη' hy.1; linarith
  have hy2 : y < η / 2 := by have := min_le_right η' (η / 2); have := lt_min hη' hy.1; linarith
  have hhigh : ∀ z : ℂ, 0 < z.im → z.im < η' → h - min (c / 2) (h / 3) < (ψ z).im := by
    rcases halt' with h3 | h3
    · exfalso
      have a1 : 0 < ((y : ℂ) * I).im := by simpa using hy0
      have e : ((y : ℂ) * I).im = y := by simp
      have a2 := h3 ((y : ℂ) * I) a1 (by rw [e]; exact hy1)
      have a3 := halt ((y : ℂ) * I) a1 (by rw [e]; linarith)
      have := min_le_right (c / 2) (h / 3)
      have := min_le_right δ (h / 3)
      linarith
    · exact h3
  have hm1 : h - c / 2 ≤ ∫ x in (0 : ℝ)..1, (ψ (x + y * I)).im := by
    have := intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ)) (b := 1) zero_le_one (intervalIntegrable_const (c := h - c / 2)) ((hline y hy0 (by linarith)).intervalIntegrable _ _) fun x _ => by
      have e : ((x : ℂ) + y * I).im = y := by simp
      have := hhigh (x + y * I) (by rw [e]; exact hy0) (by rw [e]; exact hy1)
      have := min_le_left (c / 2) (h / 3)
      linarith
    simpa using this
  have := hmean hy0 hy2.le hy.2
  linarith

/-- **The end at `H`**: the height of the coordinate tends to `h` at `H`. A level curve goes around `0` once, so it separates `H` from the circle. -/
theorem exists_high {δ : ℝ} (hδ : 0 < δ) (hδh : δ < h) : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ cover H, infDist (exp (2 * π * I * z)) H < ρ → h - δ < (ψ z).im := by
  have hs : ∀ z ∈ cover H, 0 < (ψ z).im ∧ (ψ z).im < h := fun z hz => hb.mapsTo hz
  set y₀ : ℝ := h - δ with hy₀
  have hy0 : 0 < y₀ := by linarith
  have hyh : y₀ < h := by linarith
  set χ : ℂ → ℂ := Function.invFunOn ψ (cover H) with hχ
  have hχd : ContinuousOn χ (strip h) := by
    have := (hψ.invFunOn (isOpen_cover N) hb.injOn).continuousOn
    rwa [hb.image_eq] at this
  have hχm : ∀ w ∈ strip h, χ w ∈ cover H := fun w hw => Function.invFunOn_mem (hb.surjOn hw)
  have hψχ : ∀ w ∈ strip h, ψ (χ w) = w := fun w hw => Function.invFunOn_eq (hb.surjOn hw)
  have hχψ : ∀ z ∈ cover H, χ (ψ z) = z := fun z hz => hb.injOn.leftInvOn_invFunOn hz
  have hlev : ∀ x : ℝ, (x : ℂ) + y₀ * I ∈ strip h := fun x => by
    have : ((x : ℂ) + y₀ * I).im = y₀ := by simp
    exact ⟨by rw [this]; exact hy0, by rw [this]; exact hyh⟩
  -- the level curve
  have hLc : Continuous fun t : unitInterval => 2 * π * I * χ (((t : ℝ) : ℂ) + y₀ * I) := by
    have : Continuous fun t : unitInterval => χ (((t : ℝ) : ℂ) + y₀ * I) := hχd.comp_continuous (by fun_prop) fun t => hlev t
    exact continuous_const.mul this
  set γ : C(unitInterval, ℂ) := ⟨fun t => exp (2 * π * I * χ (((t : ℝ) : ℂ) + y₀ * I)), hLc.cexp⟩ with hγ
  have hγv : ∀ t, γ t = exp (2 * π * I * χ (((t : ℝ) : ℂ) + y₀ * I)) := fun t => rfl
  have hshift : ∀ w ∈ strip h, ∀ m : ℤ, χ (w + m) = χ w + m := fun w hw m => by
    have h2 := strip_add_int h1 (hχm w hw) m
    rw [hψχ w hw] at h2
    rw [← h2, hχψ _ ((cover_add_int _ m).2 (hχm w hw))]
  have hwind : Wind.windingNumber γ 0 = 1 := by
    have := Wind.windingNumber_eq_of_lift γ 0 hLc (fun t => by rw [sub_zero, hγv]) 1 (by
      have h2 := hshift _ (hlev 0) 1
      have e : ((0 : ℝ) : ℂ) + y₀ * I + ((1 : ℤ) : ℂ) = ((1 : ℝ) : ℂ) + y₀ * I := by push_cast; ring
      rw [e] at h2
      simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
      rw [h2]
      push_cast
      ring)
    simpa using this
  -- every point of the level is on the curve
  have hlevel : ∀ z ∈ cover H, (ψ z).im = y₀ → ∃ t, γ t = exp (2 * π * I * z) := fun z hz hzy => by
    refine ⟨⟨Int.fract (ψ z).re, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    rw [hγv]
    simp only
    have e : ((Int.fract (ψ z).re : ℝ) : ℂ) + y₀ * I = ψ z + ((-⌊(ψ z).re⌋ : ℤ) : ℂ) := by
      apply Complex.ext
      · simp [Int.fract, sub_eq_add_neg]
      · simp [hzy]
    rw [e, hshift _ (hb.mapsTo hz), hχψ z hz, mul_add, exp_add, mul_comm (2 * π * I : ℂ) (((-⌊(ψ z).re⌋ : ℤ)) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
  -- and only these
  have hlevel' : ∀ z ∈ cover H, ∀ t, γ t = exp (2 * π * I * z) → (ψ z).im = y₀ := fun z hz t ht => by
    rw [hγv] at ht
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 ht
    have h2 : χ (((t : ℝ) : ℂ) + y₀ * I) = z + m := by
      have : 2 * π * I * χ (((t : ℝ) : ℂ) + y₀ * I) = 2 * π * I * (z + m) := by rw [hm]; ring
      exact mul_left_cancel₀ two_pi_I_ne this
    have h3 := hψχ _ (hlev t)
    rw [h2, strip_add_int h1 hz] at h3
    have h4 := congrArg im h3
    simpa using h4
  have hγH : ∀ t, γ t ∈ ball (0 : ℂ) 1 \ H := fun t => hχm _ (hlev t)
  -- a neighbourhood of `H` off the curve
  obtain ⟨ρ, hρ, hdis⟩ := ((isCompact_range γ.continuous).exists_thickening_subset_open (N.closed.isOpen_compl) (by rintro _ ⟨t, rfl⟩; exact (hγH t).2))
  have hne : H.Nonempty := ⟨0, N.ball (mem_closedBall_self N.pos.le)⟩
  have hoff : ∀ w ∈ thickening ρ H, ∀ t, γ t ≠ w := fun w hw t h2 => by
    obtain ⟨x, hx, hxd⟩ := mem_thickening_iff.1 hw
    exact hdis (mem_thickening_iff.2 ⟨γ t, ⟨t, rfl⟩, by rw [dist_comm, h2]; exact hxd⟩) hx
  refine ⟨ρ, hρ, fun z hz hzρ => ?_⟩
  have hzT : exp (2 * π * I * z) ∈ thickening ρ H := (mem_thickening_iff_infDist_lt hne).2 hzρ
  by_contra hcon
  have hzy : (ψ z).im < y₀ := lt_of_le_of_ne (not_lt.1 hcon) fun h2 => by
    obtain ⟨t, ht⟩ := hlevel z hz h2
    exact hoff _ hzT t ht
  -- the lower part of the ring is connected and off the curve
  set R : Set ℂ := (fun w => exp (2 * π * I * χ w)) '' {w | 0 < w.im ∧ w.im < y₀} with hR
  have hRs : ∀ w : ℂ, 0 < w.im → w.im < y₀ → w ∈ strip h := fun w a1 a2 => ⟨a1, a2.trans hyh⟩
  have hRc : IsPreconnected R := by
    refine IsPreconnected.image ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt y₀)).isPreconnected _ ?_
    exact continuous_exp_two_pi.comp_continuousOn (hχd.mono fun w hw => hRs w hw.1 hw.2)
  have hRmem : ∀ x ∈ cover H, (ψ x).im < y₀ → exp (2 * π * I * x) ∈ R := fun x hx hxy => ⟨ψ x, ⟨(hs x hx).1, hxy⟩, by simp only; rw [hχψ x hx]⟩
  have hRoff : ∀ w ∈ R, ∀ t, γ t ≠ w := by
    rintro _ ⟨w, ⟨a1, a2⟩, rfl⟩ t h2
    have h3 := hlevel' _ (hχm w (hRs w a1 a2)) t h2
    rw [hψχ w (hRs w a1 a2)] at h3
    linarith
  -- the outer part of the plane
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_univ (X := unitInterval)).exists_isMaxOn univ_nonempty (f := fun t => ‖γ t‖) (by fun_prop)
  have hm1 : ‖γ t₀‖ < 1 := mem_ball_zero_iff.1 (hγH t₀).1
  set C : Set ℂ := (closedBall (0 : ℂ) ‖γ t₀‖)ᶜ with hC
  have hrank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  have hCc : IsPreconnected C := (TauCeti.isPathConnected_compl_closedBall hrank 0 _).isConnected.isPreconnected
  have hCoff : ∀ w ∈ C, ∀ t, γ t ≠ w := fun w hw t h2 => hw (mem_closedBall_zero_iff.2 (h2 ▸ ht₀ (mem_univ t)))
  -- a point of the lower part near the circle
  obtain ⟨η, hη, hlow⟩ := exists_low N hψ hb h1 hy0
  obtain ⟨y, hyp, hyη, hyC⟩ : ∃ y : ℝ, 0 < y ∧ y < η ∧ ‖γ t₀‖ < Real.exp (-(2 * π * y)) := by
    have hcont : Tendsto (fun y : ℝ => Real.exp (-(2 * π * y))) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun y : ℝ => Real.exp (-(2 * π * y)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨y, h2, h3⟩ := ((hcont.eventually (lt_mem_nhds hm1)).and (Ioo_mem_nhdsGT hη)).exists
    exact ⟨y, h3.1, h3.2, h2⟩
  have hyim : ((y : ℂ) * I).im = y := by simp
  obtain ⟨hyc, hylow⟩ := hlow ((y : ℂ) * I) (by rw [hyim]; exact hyp) (by rw [hyim]; exact hyη)
  have hpC : exp (2 * π * I * ((y : ℂ) * I)) ∈ C := fun h2 => by
    rw [mem_closedBall_zero_iff, norm_exp_two_pi, hyim] at h2
    linarith
  -- all together
  have hS : IsPreconnected (thickening ρ H ∪ R ∪ C) :=
    IsPreconnected.union _ (.inr (hRmem _ hyc hylow)) hpC (IsPreconnected.union _ hzT (hRmem z hz hzy) (isPreconnected_thickening N hρ) hRc) hCc
  have hSb : ¬ Bornology.IsBounded (thickening ρ H ∪ R ∪ C) := fun h2 => by
    have h3 : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self (closedBall (0 : ℂ) ‖γ t₀‖)]
      exact isBounded_closedBall.union (h2.subset subset_union_right)
    exact NormedSpace.unbounded_univ ℝ ℂ h3
  have hloop : γ 0 = γ 1 := by
    have h2 := hshift _ (hlev 0) 1
    have e : ((0 : ℝ) : ℂ) + y₀ * I + ((1 : ℤ) : ℂ) = ((1 : ℝ) : ℂ) + y₀ * I := by push_cast; ring
    rw [e] at h2
    rw [hγv, hγv]
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
    rw [h2, Int.cast_one, mul_add, exp_add, mul_one, exp_two_pi_mul_I, mul_one]
  have h0 := Wind.windingNumber_eq_zero_of_not_isBounded γ hloop hS hSb (by
    rintro w ((hw | hw) | hw)
    exacts [hoff w hw, hRoff w hw, hCoff w hw]) (z := 0) (.inl (.inl (self_subset_thickening hρ H (N.ball (mem_closedBall_self N.pos.le)))))
  rw [hwind] at h0
  exact one_ne_zero h0

/-- **Away from the ends** the height is away from `0` and `h`. -/
theorem exists_height_bounds {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η) : ∃ c : ℝ, 0 < c ∧ ∀ z ∈ cover H, ρ ≤ infDist (exp (2 * π * I * z)) H → η ≤ z.im → c ≤ (ψ z).im ∧ (ψ z).im ≤ h - c := by
  have h1' := h1
  have hb' := hb
  have hpi := Real.two_pi_pos
  have hne : H.Nonempty := ⟨0, N.ball (mem_closedBall_self N.pos.le)⟩
  set y₀ : ℝ := -(Real.log r / (2 * π)) with hy₀
  have hbd : ∀ z ∈ cover H, z.im ≤ y₀ := fun z hz => by
    by_contra h1
    refine hz.2 (N.ball (mem_closedBall_zero_iff.2 ?_))
    rw [norm_exp_two_pi, ← Real.le_log_iff_exp_le N.pos]
    have h2 : y₀ * (2 * π) ≤ z.im * (2 * π) := mul_le_mul_of_nonneg_right (not_le.1 h1).le hpi.le
    have h3 : y₀ * (2 * π) = -Real.log r := by rw [hy₀]; field_simp
    linarith
  set A : Set ℂ := (Icc (0 : ℝ) 1 ×ℂ Icc η y₀) ∩ {z | ρ ≤ infDist (exp (2 * π * I * z)) H} with hA
  have hAc : IsCompact A := (isCompact_Icc.reProdIm isCompact_Icc).inter_right (isClosed_le continuous_const ((continuous_infDist_pt H).comp continuous_exp_two_pi))
  have hAs : A ⊆ cover H := fun z hz => ⟨mem_ball_zero_iff.2 (norm_exp_lt_one (hη.trans_le hz.1.2.1)), fun h1 => by
    have h2 : ρ ≤ infDist (exp (2 * π * I * z)) H := hz.2
    rw [infDist_zero_of_mem h1] at h2
    linarith⟩
  -- every point moves into `A`
  have hmove : ∀ z ∈ cover H, ρ ≤ infDist (exp (2 * π * I * z)) H → η ≤ z.im → ∃ x ∈ A, (ψ x).im = (ψ z).im := fun z hz h1 h2 => by
    refine ⟨z + ((-⌊z.re⌋ : ℤ) : ℂ), ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · simp only [add_re, intCast_re]; push_cast; linarith [Int.floor_le z.re]
    · simp only [add_re, intCast_re]; push_cast; linarith [Int.lt_floor_add_one z.re]
    · simpa using ⟨h2, hbd z hz⟩
    · rw [mem_ofPred_eq, mul_add, exp_add, mul_comm (2 * π * I : ℂ) ((-⌊z.re⌋ : ℤ) : ℂ), exp_int_mul_two_pi_mul_I, mul_one]
      exact h1
    · rw [strip_add_int h1' hz]
      simp
  rcases A.eq_empty_or_nonempty with he | hAne
  · refine ⟨1, one_pos, fun z hz h1 h2 => ?_⟩
    obtain ⟨x, hx, -⟩ := hmove z hz h1 h2
    rw [he] at hx
    exact hx.elim
  have hcont : ContinuousOn (fun z => (ψ z).im) A := Complex.continuous_im.comp_continuousOn (hψ.continuousOn.mono hAs)
  obtain ⟨x₁, hx₁, hmin⟩ := hAc.exists_isMinOn hAne hcont
  obtain ⟨x₂, hx₂, hmax⟩ := hAc.exists_isMaxOn hAne hcont
  have h1 := (hb'.mapsTo (hAs hx₁)).1
  have h2 := (hb'.mapsTo (hAs hx₂)).2
  refine ⟨min (ψ x₁).im (h - (ψ x₂).im), lt_min h1 (by linarith), fun z hz h3 h4 => ?_⟩
  obtain ⟨x, hx, e⟩ := hmove z hz h3 h4
  have a1 : (ψ x₁).im ≤ (ψ x).im := hmin hx
  have a2 : (ψ x).im ≤ (ψ x₂).im := hmax hx
  rw [← e]
  exact ⟨(min_le_left _ _).trans a1, by linarith [min_le_right (ψ x₁).im (h - (ψ x₂).im)]⟩

end Ends

end

end MLC.Waves
