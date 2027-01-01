import MlcUnconditional.WaveStrip
import Mlc.Foundations.FHypAut

/-!
# Automorphisms of the disc without fixed points are translations of a strip or of the half plane

A classical normal form, stated so that it gives round coordinates of rings (`docs/plans/bounded_satellites.md`, stage 3). Not in Mathlib, Tau Ceti or `Mlc` in this form (searched on 2026-12-27). Nothing of the external project is imported.

* **`exists_translation`**: let `g` be an automorphism of the unit disc without fixed points in it. Then there is a conformal map `Φ` of the disc onto a strip `0 < im w < h` with `Φ (g z) = Φ z + 1` (two fixed points on the circle), or onto the upper half plane with `Φ (g z) = Φ z ± 1` (one fixed point on the circle).
-/

open Set Complex Metric
open scoped Real ComplexConjugate

namespace MLC.Waves

open MLC.Foundations MLC.Foundations.Hyp

noncomputable section

/-- The two fixed points on the circle, from the quadratic equation. -/
lemma exists_fixed {c a : ℂ} (hc : ‖c‖ = 1) (ha : ‖a‖ < 1) (hfix : ∀ z, ‖z‖ < 1 → c * mobius a z ≠ z) :
    ∃ ζ₁ ζ₂ : ℂ, ‖ζ₁‖ = 1 ∧ ‖ζ₂‖ = 1 ∧ conj a * (ζ₁ + ζ₂) = 1 - c ∧ conj a * (ζ₁ * ζ₂) = -(c * a) := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hfix 0 (by simp) (by simp [mobius])
  have hā : conj a ≠ 0 := (map_ne_zero _).2 ha0
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ ^ 2 = (c - 1) ^ 2 + 4 * conj a * (c * a) := by
    obtain ⟨δ, hδ⟩ := IsAlgClosed.exists_pow_nat_eq ((c - 1) ^ 2 + 4 * conj a * (c * a)) (n := 2) (by norm_num)
    exact ⟨δ, hδ⟩
  set ζ₁ := (1 - c + δ) / (2 * conj a) with h1
  set ζ₂ := (1 - c - δ) / (2 * conj a) with h2
  have hs : conj a * (ζ₁ + ζ₂) = 1 - c := by rw [h1, h2]; field_simp; ring
  have hp : conj a * (ζ₁ * ζ₂) = -(c * a) := by
    rw [h1, h2]
    field_simp
    linear_combination -hδ
  -- a root in the disc would be a fixed point
  have hroot : ∀ z, ‖z‖ < 1 → conj a * z ^ 2 + (c - 1) * z - c * a ≠ 0 := by
    intro z hz h
    have hden : 1 - conj a * z ≠ 0 := fun h0 => by
      have h3 : ‖conj a * z‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
      rw [norm_mul, norm_conj] at h3
      nlinarith [norm_nonneg a, norm_nonneg z]
    refine hfix z hz ?_
    rw [mobius, ← mul_div_assoc, div_eq_iff hden]
    linear_combination h
  have hr1 : conj a * ζ₁ ^ 2 + (c - 1) * ζ₁ - c * a = 0 := by linear_combination ζ₁ * hs - hp
  have hr2 : conj a * ζ₂ ^ 2 + (c - 1) * ζ₂ - c * a = 0 := by linear_combination ζ₂ * hs - hp
  have hn1 : 1 ≤ ‖ζ₁‖ := not_lt.1 fun h => hroot _ h hr1
  have hn2 : 1 ≤ ‖ζ₂‖ := not_lt.1 fun h => hroot _ h hr2
  have hprod : ‖ζ₁‖ * ‖ζ₂‖ = 1 := by
    have h3 := congrArg norm hp
    rw [norm_mul, norm_mul, norm_neg, norm_mul, hc, norm_conj, one_mul] at h3
    exact mul_left_cancel₀ (norm_ne_zero_iff.2 ha0) (by rw [h3, mul_one])
  exact ⟨ζ₁, ζ₂, by nlinarith, by nlinarith, hs, hp⟩

/-- The height of the quotient `ν (z - ζ₁) / (z - ζ₂)`, for `ζ₂ = ν² ζ₁` on the circle. -/
lemma im_quotient {ν ζ : ℂ} (hν : ‖ν‖ = 1) (hζ : ‖ζ‖ = 1) (z : ℂ) : (ν * ((z - ζ) / (z - ν ^ 2 * ζ))).im = ν.im * (‖z‖ ^ 2 - 1) / ‖z - ν ^ 2 * ζ‖ ^ 2 := by
  have hν' : ν * conj ν = 1 := by rw [mul_conj, normSq_eq_norm_sq, hν]; norm_num
  have hζ' : ζ * conj ζ = 1 := by rw [mul_conj, normSq_eq_norm_sq, hζ]; norm_num
  have hz : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_conj, normSq_eq_norm_sq]
  have key : ν * (z - ζ) * conj (z - ν ^ 2 * ζ) = ν * ((‖z‖ ^ 2 : ℝ) : ℂ) - (conj ν * conj ζ * z + conj (conj ν * conj ζ * z)) + conj ν := by
    simp only [map_sub, map_mul, map_pow, conj_conj]
    linear_combination ν * hz - conj ν * conj ζ * z * hν' + conj ν * ν * conj ν * hζ' + conj ν * hν'
  have him : (ν * (z - ζ) * conj (z - ν ^ 2 * ζ)).im = ν.im * (‖z‖ ^ 2 - 1) := by
    rw [key, add_conj]
    simp only [sub_im, add_im, mul_im, ofReal_re, ofReal_im, conj_im, mul_zero, zero_add]
    ring
  rw [← mul_div_assoc, div_im, ← him, ← normSq_eq_norm_sq, mul_im _ (conj _), conj_re, conj_im]
  ring

/-- The quotient that sends the point `ζ` of the circle to infinity and the disc to the half plane. -/
def cayley (ζ z : ℂ) : ℂ := -I * (ζ / (z - ζ) + 1 / 2)

/-- Its height. -/
lemma im_cayley {ζ₁ : ℂ} (h1 : ‖ζ₁‖ = 1) (z : ℂ) (hz : z - ζ₁ ≠ 0) : (cayley ζ₁ z).im = (1 - ‖z‖ ^ 2) / (2 * ‖z - ζ₁‖ ^ 2) := by
  have hq : ζ₁ * conj ζ₁ = 1 := by rw [mul_conj, normSq_eq_norm_sq, h1]; norm_num
  have hn : ‖z - ζ₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
  have e1 : (cayley ζ₁ z).im = -((ζ₁ / (z - ζ₁)).re + 1 / 2) := by simp [cayley]
  have e2 : ‖z - ζ₁‖ ^ 2 = ‖z‖ ^ 2 - 2 * (ζ₁ * conj z).re + 1 := by
    rw [← normSq_eq_norm_sq, normSq_sub, normSq_eq_norm_sq, normSq_eq_norm_sq, h1, ← conj_re (z * conj ζ₁)]
    simp only [map_mul, conj_conj]
    rw [mul_comm (conj z)]
    ring
  have e3 : (ζ₁ / (z - ζ₁)).re = ((ζ₁ * conj z).re - 1) / ‖z - ζ₁‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, ← mul_assoc, re_mul_ofReal, normSq_eq_norm_sq, map_sub, mul_sub, hq, sub_re, one_re, div_eq_mul_inv]
  rw [e1, e3]
  field_simp
  rw [e2]
  ring

/-- It maps the disc onto the half plane. -/
lemma bijOn_cayley {ζ₁ : ℂ} (h1 : ‖ζ₁‖ = 1) : BijOn (cayley ζ₁) (ball 0 1) upper := by
  have hζ₁0 : ζ₁ ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  have hoff : ∀ z ∈ ball (0 : ℂ) 1, z - ζ₁ ≠ 0 := fun z hz h0 => by
    rw [sub_eq_zero.1 h0, mem_ball_zero_iff, h1] at hz
    exact lt_irrefl _ hz
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩
  · change 0 < (cayley ζ₁ z).im
    rw [im_cayley h1 z (hoff z hz)]
    have e1 : 0 < ‖z - ζ₁‖ := norm_pos_iff.2 (hoff z hz)
    have e2 := mem_ball_zero_iff.1 hz
    have e3 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    positivity
  · have e3 := add_right_cancel (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) h)
    rw [div_eq_div_iff (hoff z hz) (hoff w hw)] at e3
    have := mul_left_cancel₀ hζ₁0 e3
    linear_combination -this
  · have hw0 : 0 < w.im := hw
    have hu0 : I * w - 1 / 2 ≠ 0 := fun h0 => by
      have h3 := congrArg re h0
      rw [sub_re, I_mul_re] at h3
      norm_num at h3
      linarith
    have e1 : ζ₁ + ζ₁ / (I * w - 1 / 2) - ζ₁ = ζ₁ / (I * w - 1 / 2) := by ring
    have e2 : ζ₁ + ζ₁ / (I * w - 1 / 2) - ζ₁ ≠ 0 := by rw [e1]; exact div_ne_zero hζ₁0 hu0
    have e3 : cayley ζ₁ (ζ₁ + ζ₁ / (I * w - 1 / 2)) = w := by
      rw [cayley, e1, div_div_cancel₀ hζ₁0]
      linear_combination -w * I_mul_I
    refine ⟨_, ?_, e3⟩
    have e4 := im_cayley h1 _ e2
    have e5 := norm_pos_iff.2 e2
    rw [e3, eq_div_iff (by positivity)] at e4
    have e6 : 0 < 1 - ‖ζ₁ + ζ₁ / (I * w - 1 / 2)‖ ^ 2 := by rw [← e4]; positivity
    exact mem_ball_zero_iff.2 (by nlinarith [norm_nonneg (ζ₁ + ζ₁ / (I * w - 1 / 2))])

lemma differentiableOn_cayley {ζ₁ : ℂ} (h1 : ‖ζ₁‖ = 1) : DifferentiableOn ℂ (cayley ζ₁) (ball 0 1) := fun z hz => by
  have h2 : z - ζ₁ ≠ 0 := fun h0 => by
    rw [sub_eq_zero.1 h0, mem_ball_zero_iff, h1] at hz
    exact lt_irrefl _ hz
  have h3 : DifferentiableAt ℂ (fun z => -I * (ζ₁ / (z - ζ₁) + 1 / 2)) z := by fun_prop (disch := exact h2)
  exact h3.differentiableWithinAt

/-- The translation in these coordinates is by a real number. -/
lemma im_shift {c x : ℂ} (hc : ‖c‖ = 1) (hx0 : c + x ≠ 0) (hs : 2 * x = 1 - c) : (I * x / (c + x)).im = 0 := by
  have hcc : c * conj c = 1 := by rw [mul_conj, normSq_eq_norm_sq, hc]; norm_num
  have hx : x = (1 - c) / 2 := by linear_combination hs / 2
  have hx2 : c + x = (1 + c) / 2 := by linear_combination hs / 2
  have hc2 : 1 + c ≠ 0 := fun h0 => hx0 (by rw [hx2, h0, zero_div])
  have hc3 : 1 + conj c ≠ 0 := fun h0 => hc2 (by have := congrArg conj h0; simpa using this)
  refine conj_eq_iff_im.1 ?_
  rw [hx2, hx]
  simp only [map_div₀, map_mul, conj_I, map_sub, map_add, map_one, map_ofNat]
  field_simp
  linear_combination 2 * hcc

/-- One fixed point on the circle: `cayley ζ` conjugates the map to a translation. -/
lemma translation_of_one {g : ℂ → ℂ} {c a ζ₁ : ℂ} (hfix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z) (hc : ‖c‖ = 1) (hgf : ∀ z, ‖z‖ < 1 → g z = c * mobius a z) (h1 : ‖ζ₁‖ = 1) (hs : conj a * (ζ₁ + ζ₁) = 1 - c)
    (hne : c + conj a * ζ₁ ≠ 0) (hoff : ∀ z ∈ ball (0 : ℂ) 1, z - ζ₁ ≠ 0)
    (hg1 : ∀ z ∈ ball (0 : ℂ) 1, g z - ζ₁ = (c + conj a * ζ₁) * (z - ζ₁) / (1 - conj a * z)) :
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 1) ∧ BijOn Φ (ball 0 1) upper ∧ ((∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z + 1) ∨ ∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z - 1) := by
  have hζ₁0 : ζ₁ ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  have ha0 : conj a * ζ₁ ≠ 0 := fun h0 => by
    have h3 : conj a = 0 := (mul_eq_zero.1 h0).resolve_right hζ₁0
    have hc1 : c = 1 := by linear_combination hs - 2 * h0
    have ha' : a = 0 := (map_eq_zero _).1 h3
    exact hfix 0 (mem_ball_self one_pos) (by rw [hgf 0 (by simp), hc1, ha']; simp [mobius])
  obtain ⟨t, ht⟩ : ∃ t : ℝ, I * (conj a * ζ₁) / (c + conj a * ζ₁) = (t : ℂ) :=
    ⟨_, Complex.ext rfl (by rw [im_shift hc hne (by linear_combination hs), ofReal_im])⟩
  have hact : ∀ z ∈ ball (0 : ℂ) 1, cayley ζ₁ (g z) = cayley ζ₁ z + t := fun z hz => by
    have key : ζ₁ / ((c + conj a * ζ₁) * (z - ζ₁) / (1 - conj a * z)) = ζ₁ / (z - ζ₁) - conj a * ζ₁ / (c + conj a * ζ₁) := by
      rw [div_div_eq_mul_div, div_sub_div _ _ (hoff z hz) hne, div_eq_div_iff (mul_ne_zero hne (hoff z hz)) (mul_ne_zero (hoff z hz) hne)]
      linear_combination (-(ζ₁ * (z - ζ₁) * (c + conj a * ζ₁))) * hs
    rw [cayley, cayley, hg1 z hz, key, ← ht]
    ring
  have ht0 : t ≠ 0 := fun h0 => by
    rw [h0, ofReal_zero] at ht
    exact div_ne_zero (mul_ne_zero I_ne_zero ha0) hne ht
  have htp : 0 < |t| := abs_pos.2 ht0
  have htc : ((|t| : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 htp.ne'
  obtain ⟨b1, b2, b3⟩ := bijOn_cayley h1
  refine ⟨fun z => cayley ζ₁ z / |t|, (differentiableOn_cayley h1).div_const _, ⟨fun z hz => ?_, fun z hz w hw h => b2 hz hw ((div_left_inj₀ htc).1 h), fun w hw => ?_⟩, ?_⟩
  · change 0 < (cayley ζ₁ z / ((|t| : ℝ) : ℂ)).im
    rw [div_ofReal_im]
    exact div_pos (b1 hz) htp
  · obtain ⟨z, hz, hzw⟩ := b3 (show ((|t| : ℝ) : ℂ) * w ∈ upper by change 0 < (((|t| : ℝ) : ℂ) * w).im; rw [im_ofReal_mul]; exact mul_pos htp hw)
    exact ⟨z, hz, by simp only [hzw]; rw [mul_div_cancel_left₀ _ htc]⟩
  · rcases lt_or_gt_of_ne ht0 with h | h
    · right
      intro z hz
      simp only
      rw [hact z hz, abs_of_neg h, add_div, ofReal_neg, div_neg (t : ℂ), div_self (ofReal_ne_zero.2 ht0), sub_eq_add_neg]
    · left
      intro z hz
      simp only
      rw [hact z hz, abs_of_pos h, add_div, div_self (ofReal_ne_zero.2 ht0)]

/-- The quotient that sends two points of the circle to `0` and infinity. -/
def quot (ν ζ₁ ζ₂ z : ℂ) : ℂ := ν * ((z - ζ₁) / (z - ζ₂))

/-- With the right factor `ν` it maps the disc onto the half plane. -/
lemma exists_bijOn_quot {ζ₁ ζ₂ : ℂ} (h1 : ‖ζ₁‖ = 1) (h2 : ‖ζ₂‖ = 1) (hζ : ζ₁ ≠ ζ₂) : ∃ ν : ℂ, BijOn (quot ν ζ₁ ζ₂) (ball 0 1) upper := by
  have hζ₁0 : ζ₁ ≠ 0 := norm_ne_zero_iff.1 (by rw [h1]; exact one_ne_zero)
  have hoff : ∀ z ∈ ball (0 : ℂ) 1, z - ζ₂ ≠ 0 := fun z hz h0 => by
    rw [sub_eq_zero.1 h0, mem_ball_zero_iff, h2] at hz
    exact lt_irrefl _ hz
  obtain ⟨ν, hν2, hνim⟩ : ∃ ν : ℂ, ν ^ 2 = ζ₂ / ζ₁ ∧ ν.im < 0 := by
    obtain ⟨ν, hν⟩ := IsAlgClosed.exists_pow_nat_eq (ζ₂ / ζ₁) (n := 2) (by norm_num)
    have hn : ‖ν‖ = 1 := by
      have h3 := congrArg norm hν
      rw [norm_pow, norm_div, h1, h2, div_one] at h3
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ν) (by norm_num)).1 h3
    rcases lt_trichotomy ν.im 0 with h | h | h
    · exact ⟨ν, hν, h⟩
    · exfalso
      have h3 : ν ^ 2 = 1 := by
        have e1 : ν = (ν.re : ℂ) := Complex.ext rfl (by rw [h, ofReal_im])
        rw [e1, norm_real, Real.norm_eq_abs] at hn
        rw [e1, ← ofReal_pow, ← sq_abs, hn]
        norm_num
      rw [h3, eq_div_iff hζ₁0, one_mul] at hν
      exact hζ hν
    · exact ⟨-ν, by rw [neg_sq, hν], by rw [neg_im]; linarith⟩
  have hν1 : ‖ν‖ = 1 := by
    have h3 := congrArg norm hν2
    rw [norm_pow, norm_div, h1, h2, div_one] at h3
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ν) (by norm_num)).1 h3
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.1 (by rw [hν1]; exact one_ne_zero)
  have hζν : ζ₂ = ν ^ 2 * ζ₁ := by rw [hν2, div_mul_cancel₀ _ hζ₁0]
  have hQim : ∀ z, (quot ν ζ₁ ζ₂ z).im = ν.im * (‖z‖ ^ 2 - 1) / ‖z - ζ₂‖ ^ 2 := fun z => by rw [quot, hζν]; exact im_quotient hν1 h1 z
  have hd : ζ₁ - ζ₂ ≠ 0 := sub_ne_zero.2 hζ
  refine ⟨ν, fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩
  · change 0 < (quot ν ζ₁ ζ₂ z).im
    rw [hQim]
    have e1 : 0 < ‖z - ζ₂‖ := norm_pos_iff.2 (hoff z hz)
    have e2 := mem_ball_zero_iff.1 hz
    have e3 : ‖z‖ ^ 2 - 1 < 0 := by nlinarith [norm_nonneg z]
    exact div_pos (mul_pos_of_neg_of_neg hνim e3) (by positivity)
  · have e3 := mul_left_cancel₀ hν0 h
    rw [div_eq_div_iff (hoff z hz) (hoff w hw)] at e3
    have e4 : (ζ₁ - ζ₂) * (z - w) = 0 := by linear_combination e3
    exact sub_eq_zero.1 ((mul_eq_zero.1 e4).resolve_left hd)
  · have hw0 : 0 < w.im := hw
    have hp1 : 1 - w / ν ≠ 0 := fun h0 => by
      have : w = ν := by rw [← div_mul_cancel₀ w hν0, ← sub_eq_zero.1 h0, one_mul]
      rw [this] at hw0
      linarith
    obtain ⟨z, hz⟩ : ∃ z, z = (ζ₁ - w / ν * ζ₂) / (1 - w / ν) := ⟨_, rfl⟩
    have e1 : z - ζ₂ = (ζ₁ - ζ₂) / (1 - w / ν) := by rw [hz, eq_div_iff hp1, sub_mul, div_mul_cancel₀ _ hp1]; ring
    have e2 : z - ζ₁ = w / ν * (ζ₁ - ζ₂) / (1 - w / ν) := by rw [hz, eq_div_iff hp1, sub_mul, div_mul_cancel₀ _ hp1]; ring
    have e3 : quot ν ζ₁ ζ₂ z = w := by rw [quot, e1, e2, div_div_div_cancel_right₀ hp1, mul_div_cancel_right₀ _ hd, mul_div_cancel₀ _ hν0]
    have e4 : 0 < ‖z - ζ₂‖ := norm_pos_iff.2 (by rw [e1]; exact div_ne_zero hd hp1)
    have e5 := hQim z
    rw [e3, eq_div_iff (by positivity)] at e5
    have e6 : 0 < ν.im * (‖z‖ ^ 2 - 1) := by rw [← e5]; positivity
    have e7 : ‖z‖ ^ 2 - 1 < 0 := by by_contra h; nlinarith [not_lt.1 h]
    exact ⟨z, mem_ball_zero_iff.2 (by nlinarith [norm_nonneg z]), e3⟩

/-- A number whose multiplication preserves the half plane is real and positive. -/
lemma exists_pos_of_mapsTo {μ : ℂ} (hμ : ∀ w ∈ upper, 0 < (μ * w).im) : ∃ m : ℝ, 0 < m ∧ μ = (m : ℂ) := by
  have hμim : μ.im = 0 := by
    by_contra h0
    have := hμ ⟨-μ.re / μ.im, 1⟩ (by simp [upper])
    rw [mul_im] at this
    simp only at this
    rw [mul_div_cancel₀ _ h0] at this
    linarith
  have hμm : μ = (μ.re : ℂ) := Complex.ext rfl (by rw [hμim, ofReal_im])
  refine ⟨μ.re, ?_, hμm⟩
  have := hμ I (by simp [upper])
  rw [hμm] at this
  simpa using this

/-- A holomorphic bijection onto the half plane that conjugates `g` to a multiplication by `m ≠ 1` gives one onto a strip that conjugates it to a translation, by the logarithm. -/
lemma translation_of_dilation {g Q : ℂ → ℂ} {m : ℝ} (hm0 : 0 < m) (hm1 : m ≠ 1) (hQd : DifferentiableOn ℂ Q (ball 0 1)) (hQ : BijOn Q (ball 0 1) upper) (hQg : ∀ z ∈ ball (0 : ℂ) 1, Q (g z) = m * Q z) :
    ∃ h : ℝ, 0 < h ∧ ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 1) ∧ BijOn Φ (ball 0 1) (strip h) ∧ ∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z + 1 := by
  obtain ⟨hQpos', hQinj, hQsurj⟩ := hQ
  have hQpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (Q z).im := fun z hz => hQpos' hz
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l = Real.log m := ⟨_, rfl⟩
  have hl0 : l ≠ 0 := hl ▸ Real.log_ne_zero_of_pos_of_ne_one hm0 hm1
  have hlc : (l : ℂ) ≠ 0 := ofReal_ne_zero.2 hl0
  have hQ0 : ∀ z ∈ ball (0 : ℂ) 1, Q z ≠ 0 := fun z hz h0 => by have := hQpos z hz; rw [h0] at this; exact lt_irrefl _ this
  have hslit : ∀ z ∈ ball (0 : ℂ) 1, Q z ∈ slitPlane := fun z hz => .inr (hQpos z hz).ne'
  have hLd : DifferentiableOn ℂ (fun z => Complex.log (Q z)) (ball 0 1) := hQd.clog hslit
  have hLg : ∀ z ∈ ball (0 : ℂ) 1, Complex.log (Q (g z)) = l + Complex.log (Q z) := fun z hz => by
    rw [hQg z hz, hl, Complex.log_ofReal_mul hm0 (hQ0 z hz)]
  have hLi : InjOn (fun z => Complex.log (Q z)) (ball 0 1) := fun z hz w hw h => hQinj hz hw (by
    rw [← exp_log (hQ0 z hz), ← exp_log (hQ0 w hw)]
    exact congrArg exp h)
  have hLim : ∀ z ∈ ball (0 : ℂ) 1, 0 < (Complex.log (Q z)).im ∧ (Complex.log (Q z)).im < π := fun z hz => by
    rw [log_im]
    exact ⟨lt_of_le_of_ne (arg_nonneg_iff.2 (hQpos z hz).le) fun h0 => (hQpos z hz).ne' (arg_eq_zero_iff.1 h0.symm).2, arg_lt_pi_iff.2 (.inr (hQpos z hz).ne')⟩
  have hLs : ∀ w : ℂ, 0 < w.im → w.im < π → ∃ z ∈ ball (0 : ℂ) 1, Complex.log (Q z) = w := fun w h3 h4 => by
    obtain ⟨z, hz, hzw⟩ := hQsurj (show exp w ∈ upper by
      change 0 < (exp w).im
      rw [exp_im]
      exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h3 h4))
    exact ⟨z, hz, by rw [hzw, log_exp (by linarith [Real.pi_pos]) h4.le]⟩
  rcases lt_or_gt_of_ne hl0 with hneg | hpos
  · refine ⟨π / -l, div_pos Real.pi_pos (neg_pos.2 hneg), fun z => (Complex.log (Q z) - π * I) / l, (hLd.sub_const _).div_const _, ⟨fun z hz => ?_, fun z hz w hw h => hLi hz hw (sub_left_injective ((div_left_inj₀ hlc).1 h)), fun w hw => ?_⟩, fun z hz => ?_⟩
    · obtain ⟨h3, h4⟩ := hLim z hz
      have e1 : ((Complex.log (Q z) - π * I) / (l : ℂ)).im = (π - (Complex.log (Q z)).im) / -l := by
        rw [div_ofReal_im, div_neg, ← neg_div]
        congr 1
        simp
      refine ⟨?_, ?_⟩
      · rw [e1]; exact div_pos (by linarith) (neg_pos.2 hneg)
      · rw [e1]; exact div_lt_div_of_pos_right (by linarith) (neg_pos.2 hneg)
    · have h3 := (lt_div_iff₀ (neg_pos.2 hneg)).1 hw.2
      have h4 := hw.1
      obtain ⟨z, hz, hzw⟩ := hLs (l * w + π * I) (by simp; nlinarith) (by simp; nlinarith)
      refine ⟨z, hz, ?_⟩
      simp only [hzw]
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hlc]
    · simp only
      rw [hLg z hz]
      field_simp
      ring
  · refine ⟨π / l, div_pos Real.pi_pos hpos, fun z => Complex.log (Q z) / l, hLd.div_const _, ⟨fun z hz => ?_, fun z hz w hw h => hLi hz hw ((div_left_inj₀ hlc).1 h), fun w hw => ?_⟩, fun z hz => ?_⟩
    · obtain ⟨h3, h4⟩ := hLim z hz
      refine ⟨?_, ?_⟩
      · rw [div_ofReal_im]; exact div_pos h3 hpos
      · rw [div_ofReal_im]; exact div_lt_div_of_pos_right h4 hpos
    · have h3 := (lt_div_iff₀ hpos).1 hw.2
      have h4 := hw.1
      obtain ⟨z, hz, hzw⟩ := hLs (l * w) (by simp; positivity) (by simp; nlinarith)
      refine ⟨z, hz, ?_⟩
      simp only [hzw]
      rw [mul_div_cancel_left₀ _ hlc]
    · simp only
      rw [hLg z hz]
      field_simp
      ring

/-- Two fixed points on the circle. -/
lemma translation_of_two {g : ℂ → ℂ} {c a ζ₁ ζ₂ : ℂ} (hg : MapsTo g (ball 0 1) (ball 0 1)) (hfix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z) (h1 : ‖ζ₁‖ = 1) (h2 : ‖ζ₂‖ = 1) (hζ : ζ₁ ≠ ζ₂)
    (hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - conj a * z ≠ 0) (hoff : ∀ z ∈ ball (0 : ℂ) 1, z - ζ₂ ≠ 0)
    (hg1 : ∀ z ∈ ball (0 : ℂ) 1, g z - ζ₁ = (c + conj a * ζ₁) * (z - ζ₁) / (1 - conj a * z)) (hg2 : ∀ z ∈ ball (0 : ℂ) 1, g z - ζ₂ = (c + conj a * ζ₂) * (z - ζ₂) / (1 - conj a * z)) :
    ∃ h : ℝ, 0 < h ∧ ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 1) ∧ BijOn Φ (ball 0 1) (strip h) ∧ ∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z + 1 := by
  obtain ⟨ν, hν⟩ := exists_bijOn_quot h1 h2 hζ
  have hQd : DifferentiableOn ℂ (quot ν ζ₁ ζ₂) (ball 0 1) := fun z hz => by
    have h2 := hoff z hz
    have h3 : DifferentiableAt ℂ (fun z => ν * ((z - ζ₁) / (z - ζ₂))) z := by fun_prop (disch := exact h2)
    exact h3.differentiableWithinAt
  have hQg : ∀ z ∈ ball (0 : ℂ) 1, quot ν ζ₁ ζ₂ (g z) = (c + conj a * ζ₁) / (c + conj a * ζ₂) * quot ν ζ₁ ζ₂ z := fun z hz => by
    rw [quot, quot, hg1 z hz, hg2 z hz, div_div_div_cancel_right₀ (hden z hz), mul_div_mul_comm]
    ring
  obtain ⟨m, hm0, hm⟩ := exists_pos_of_mapsTo (μ := (c + conj a * ζ₁) / (c + conj a * ζ₂)) fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hν.surjOn hw
    rw [← hQg z hz]
    exact hν.mapsTo (hg hz)
  rw [hm] at hQg
  refine translation_of_dilation hm0 (fun h0 => ?_) hQd hν hQg
  have h3 := mem_ball_self (x := (0 : ℂ)) one_pos
  exact hfix 0 h3 (hν.injOn (hg h3) h3 (by rw [hQg 0 h3, h0, ofReal_one, one_mul]))

/-- **The normal form.** -/
theorem exists_translation {g : ℂ → ℂ} (hg : IsDiscAut g) (hfix : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ z) :
    (∃ h : ℝ, 0 < h ∧ ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 1) ∧ BijOn Φ (ball 0 1) (strip h) ∧ ∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z + 1) ∨
    ∃ Φ : ℂ → ℂ, DifferentiableOn ℂ Φ (ball 0 1) ∧ BijOn Φ (ball 0 1) upper ∧ ((∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z + 1) ∨ ∀ z ∈ ball (0 : ℂ) 1, Φ (g z) = Φ z - 1) := by
  obtain ⟨c, a, hc, ha, hgf⟩ := isDiscAut_iff.1 hg
  obtain ⟨ζ₁, ζ₂, h1, h2, hs, hp⟩ := exists_fixed hc ha fun z hz h => hfix z (mem_ball_zero_iff.2 hz) (by rw [hgf z hz, h])
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - conj a * z ≠ 0 := fun z hz h0 => by
    have h3 : ‖conj a * z‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
    rw [norm_mul, norm_conj] at h3
    nlinarith [norm_nonneg a, norm_nonneg z, mem_ball_zero_iff.1 hz]
  have hne : ∀ ζ : ℂ, ‖ζ‖ = 1 → c + conj a * ζ ≠ 0 := fun ζ hζ h0 => by
    have h3 : ‖conj a * ζ‖ = 1 := by rw [show conj a * ζ = -c by linear_combination h0, norm_neg, hc]
    rw [norm_mul, norm_conj, hζ, mul_one] at h3
    linarith
  have hoff : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∀ z ∈ ball (0 : ℂ) 1, z - ζ ≠ 0 := fun ζ hζ z hz h0 => by
    rw [sub_eq_zero.1 h0, mem_ball_zero_iff, hζ] at hz
    exact lt_irrefl _ hz
  -- how `g` acts on the differences
  have hg1 : ∀ z ∈ ball (0 : ℂ) 1, g z - ζ₁ = (c + conj a * ζ₁) * (z - ζ₁) / (1 - conj a * z) := fun z hz => by
    rw [hgf z (mem_ball_zero_iff.1 hz), mobius, ← mul_div_assoc, eq_div_iff (hden z hz), sub_mul, div_mul_cancel₀ _ (hden z hz)]
    linear_combination ζ₁ * hs - hp
  have hg2 : ∀ z ∈ ball (0 : ℂ) 1, g z - ζ₂ = (c + conj a * ζ₂) * (z - ζ₂) / (1 - conj a * z) := fun z hz => by
    rw [hgf z (mem_ball_zero_iff.1 hz), mobius, ← mul_div_assoc, eq_div_iff (hden z hz), sub_mul, div_mul_cancel₀ _ (hden z hz)]
    linear_combination ζ₂ * hs - hp
  by_cases hζ : ζ₁ = ζ₂
  · subst hζ
    exact .inr (translation_of_one hfix hc hgf h1 hs (hne ζ₁ h1) (hoff ζ₁ h1) hg1)
  · exact .inl (translation_of_two hg.mapsTo hfix h1 h2 hζ hden (hoff ζ₂ h2) hg1 hg2)

end

end MLC.Waves
