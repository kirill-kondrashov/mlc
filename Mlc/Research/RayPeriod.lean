import Mlc.Research.IndifferentCycle
import Mlc.Foundations.FDynSnailCross

/-!
# The period of the rays at a repelling cycle

Let `z` be a repelling point of period `n` of `f_c`, `c ∈ M`, and let `x` be the root of unity of the rays at `z` (`CycleRoot`).
**If `x^q = 1`, a ray that lands at `z` is fixed by `nq` doublings** (`CycleRoot.exists_ray`): the exact period of the ray is `nq` for the exact order `q`
of `x`, not a multiple of it.

Proof. In the logarithm of Koenigs' coordinate the ray `θ` is a curve `C` that is invariant under the translation by its turn `w`, and the ray `2^{nq}θ` is
the translate of `C` by `(q/m)w`, because `x^q = 1`. Such a curve meets all its translates in the direction of `w` (`exists_chord`), so both rays have a
common point, and they are equal.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c z x : ℂ} {n : ℕ}

/-- **The chord lemma**: a curve on a half line that is invariant under the translation by `1` meets every horizontal translate of itself. -/
theorem exists_chord {C : ℝ → ℂ} (hC : ContinuousOn C (Iic 0)) {T : ℝ} (hT : 0 < T) (hinv : ∀ s ≤ 0, C (s - T) = C s - 1) (r : ℝ) :
    ∃ s ≤ 0, ∃ t ≤ 0, C s = C t + r := by
  have hk : ∀ (k : ℕ), ∀ s ≤ 0, C (s - k * T) = C s - k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      intro s hs
      have h1 : s - k * T ≤ 0 := by have : 0 ≤ (k : ℝ) * T := by positivity
                                    linarith
      rw [show s - ((k + 1 : ℕ) : ℝ) * T = s - k * T - T by push_cast; ring, hinv _ h1, ih s hs]; push_cast; ring
  have hsub : Icc (-T) 0 ⊆ Iic 0 := fun s hs => hs.2
  have hcim : ContinuousOn (fun s => (C s).im) (Icc (-T) 0) := Complex.continuous_im.comp_continuousOn (hC.mono hsub)
  have hne : (Icc (-T) 0).Nonempty := nonempty_Icc.2 (by linarith)
  obtain ⟨a, ha0, ha⟩ := isCompact_Icc.exists_isMinOn hne hcim
  obtain ⟨b, hb0, hb⟩ := isCompact_Icc.exists_isMaxOn hne hcim
  have hred : ∀ s ≤ 0, ∃ y ∈ Icc (-T) 0, (C s).im = (C y).im := fun s hs => by
    have h1 := Nat.floor_le (div_nonneg (neg_nonneg.2 hs) hT.le)
    have h2 := Nat.lt_floor_add_one (-s / T)
    rw [le_div_iff₀ hT] at h1
    rw [div_lt_iff₀ hT] at h2
    have h3 : s + ⌊-s / T⌋₊ * T ≤ 0 := by linarith
    refine ⟨s + ⌊-s / T⌋₊ * T, ⟨by linarith, h3⟩, ?_⟩
    have h4 := hk ⌊-s / T⌋₊ _ h3
    rw [add_sub_cancel_right] at h4
    rw [h4]; simp
  have hmin : ∀ s ≤ 0, (C a).im ≤ (C s).im := fun s hs => by obtain ⟨y, hy, e⟩ := hred s hs; exact (ha hy).trans_eq e.symm
  have hmax : ∀ s ≤ 0, (C s).im ≤ (C b).im := fun s hs => by obtain ⟨y, hy, e⟩ := hred s hs; exact e.trans_le (hb hy)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (b - a) ≤ 0 := fun t ht => by nlinarith [ha0.2, hb0.2, ht.1, ht.2]
  have hAc : ContinuousOn (fun t => C (a + t * (b - a)) + r) (Icc 0 1) := (hC.comp (by fun_prop) hseg).add continuousOn_const
  obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn hAc).isBounded.exists_norm_le
  obtain ⟨k, hk1⟩ := exists_nat_gt (B + ‖C 0‖)
  have hkT : 0 ≤ (k : ℝ) * T := by positivity
  have hAB : ∀ t ∈ Icc (0 : ℝ) 1, |(C (a + t * (b - a)) + r).re| ≤ B := fun t ht =>
    (Complex.abs_re_le_norm _).trans (hB _ (mem_image_of_mem (fun t => C (a + t * (b - a)) + r) ht))
  have h0 := abs_le.1 (Complex.abs_re_le_norm (C 0))
  have e0 : C (-(((2 * k : ℕ) : ℝ) * T)) = C 0 - (2 * k : ℕ) := by have := hk (2 * k) 0 le_rfl; rwa [zero_sub] at this
  have hσ : ∀ s ∈ Icc (0 : ℝ) 1, -(((2 * k : ℕ) : ℝ) * T) + s * (((2 * k : ℕ) : ℝ) * T) ≤ 0 := fun s hs => by
    have : 0 ≤ ((2 * k : ℕ) : ℝ) * T := by positivity
    nlinarith [hs.2]
  obtain ⟨s, hs, t, ht, h⟩ := crossing_paths (σ := fun s => C (-(((2 * k : ℕ) : ℝ) * T) + s * (((2 * k : ℕ) : ℝ) * T)))
    (A := fun t => C (a + t * (b - a)) + r - k) (hC.comp (by fun_prop) hσ) (hAc.sub continuousOn_const)
    (fun t ht => by
      have h2 := abs_le.1 (hAB t ht)
      constructor
      · simp only [zero_mul, add_zero, e0, sub_re, natCast_re]; push_cast; linarith
      · simp only [one_mul, neg_add_cancel, sub_re, natCast_re]; linarith)
    (fun s hs => by
      have h1 := hmin _ (hσ s hs)
      have h2 := hmax _ (hσ s hs)
      have e : ∀ u : ℝ, (C u + r - k).im = (C u).im := fun u => by simp
      exact ⟨by rw [e, zero_mul, add_zero]; exact h1, by rw [e, one_mul, add_sub_cancel]; exact h2⟩)
  refine ⟨_, hσ s hs, a + t * (b - a) - k * T, by linarith [hseg t ht], ?_⟩
  rw [hk k _ (hseg t ht)]
  exact h.trans (by ring)

/-- Rays with a common point are equal. -/
lemma angle_eq_of_rayF_eq (hc : c ∈ MandelbrotSet) {θ₁ θ₂ s t : ℝ} (h : rayF c θ₁ s = rayF c θ₂ t) : ∃ k : ℤ, θ₂ = θ₁ + k := by
  have hre : ∀ (θ s : ℝ), 1 < ‖exp (((2 * π * θ : ℝ) : ℂ) * I + exp (s : ℂ))‖ := fun θ s => by
    rw [Complex.norm_exp, ray_arg_re]; exact Real.one_lt_exp_iff.2 (exp_ofReal_re_pos s)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((isInvBottcher_psiU hc).inj (hre _ _) (hre _ _) h)
  refine ⟨-k, ?_⟩
  have h4 := congrArg Complex.im hk
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at h4
  simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, intCast_re, intCast_im, re_ofNat, im_ofNat] at h4
  have h5 : 2 * π * θ₁ = 2 * π * (θ₂ + k) := by linarith
  have := mul_left_cancel₀ (by positivity) h5
  push_cast; linarith

/-- `f^Q` maps the ray `θ` to the ray `2^Q θ`. -/
lemma iterate_rayF_add (hc : c ∈ MandelbrotSet) (θ s : ℝ) (Q : ℕ) :
    (fc c)^[Q] (rayF c θ s) = rayF c (2 ^ Q * θ) ((s + Q * Real.log 2 : ℝ) : ℂ) := by
  have h : exp ((Q * Real.log 2 : ℝ) : ℂ) = 2 ^ Q := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log two_pos]; norm_num
  rw [iterate_rayF hc (exp_ofReal_re_pos s), rayF, Complex.ofReal_add, Complex.exp_add (s : ℂ), h]
  congr 2; push_cast; ring

/-- The period of a ray from its root of unity, for a given ray `θ`: if `(λ e^{-w/m})^q = 1`, the ray is fixed by `nq` doublings. -/
theorem ray_period_of_pow_eq_one (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) {θ : ℝ} {m : ℕ} {w : ℂ}
    (hm : 1 ≤ m) (hper : ∃ j : ℤ, (2 : ℝ) ^ (n * m) * θ = θ + j) (hmin : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n * m ∣ i)
    (hl : Lands c θ z) (hw : RayTurn c z θ (((n * m : ℕ) : ℝ) * Real.log 2) w) {q : ℕ}
    (hq : (deriv ((fc c)^[n]) z * exp (-(w / m))) ^ q = 1) : ∃ j : ℤ, (2 : ℝ) ^ (n * q) * θ = θ + j := by
  have hr1 := (rayTurn_spec hc hz hrep hm hper hmin hl hw).1
  set lam := deriv ((fc c)^[n]) z with hlam
  have hl0 : lam ≠ 0 := norm_pos_iff.1 (by linarith)
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hpow : ∀ k : ℕ, (lam * exp (-(w / m))) ^ k = 1 → lam ^ k = exp (k * (w / m)) := fun k h => by
    rw [mul_pow, ← Complex.exp_nat_mul] at h
    calc lam ^ k = lam ^ k * exp (k * -(w / m)) * exp (k * (w / m)) := by
          rw [mul_assoc, ← Complex.exp_add, show (k : ℂ) * -(w / m) + k * (w / m) = 0 by ring, Complex.exp_zero, mul_one]
      _ = _ := by rw [h, one_mul]
  have hw0 : w ≠ 0 := by
    rintro rfl
    have h1 := hpow m hr1
    rw [zero_div, mul_zero, Complex.exp_zero] at h1
    have h2 := one_lt_pow₀ hrep (by omega : m ≠ 0)
    rw [← norm_pow, h1, norm_one] at h2
    exact lt_irrefl _ h2
  have hn := one_le_of_repelling hrep
  set T := ((n * m : ℕ) : ℝ) * Real.log 2 with hT
  have hT0 : 0 < T := by
    have : (1 : ℝ) ≤ ((n * m : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hn hm
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  obtain ⟨φ, r, hr, hφd, hφi, hφz, hφ⟩ := exists_koenigs hz hrep
  have hV : ∀ᶠ y in 𝓝 z, ∀ i ∈ Finset.range (q + 1), ((fc c)^[n])^[i] y ∈ ball z r := by
    refine (Filter.eventually_all_finset _).2 fun i _ => (((continuous_iterate_fc c n).iterate i).continuousAt).preimage_mem_nhds ?_
    rw [Function.iterate_fixed hz]; exact ball_mem_nhds z hr
  obtain ⟨X₁, hX₁⟩ := eventually_atBot.1 ((tendsto_rayF hl).eventually hV)
  obtain ⟨X, ⟨ζ, hζc, hζe, hζi, hζb, hζw⟩, hX⟩ := ((hw.eventually_log hc hper hz hl hl0 hr hφd hφi hφz hφ).and (eventually_le_atBot X₁)).exists
  -- the turn over one period is `w` everywhere
  have hturn : ∀ s ≤ 0, ζ s - ζ (s - T) = w := fun s hs => by
    rw [← hζw, ← zero_sub T]
    exact MLC.Foundations.Wind.eq_of_exp_eq_const (w := lam ^ m) (f := fun s => ζ s - ζ (s - T)) isPreconnected_Iic
      (hζc.sub (hζc.comp (by fun_prop) fun s (hs : s ≤ 0) => by show s - T ≤ 0; linarith))
      (fun s (hs : s ≤ 0) => by
        have h0 : exp (ζ s) ≠ 0 := Complex.exp_ne_zero _
        rw [Complex.exp_sub, hζe (s - T) (by linarith), hζi s hs, ← hζe s hs]
        field_simp) hs (le_refl (0 : ℝ))
  obtain ⟨s, hs, t, ht, hst⟩ := exists_chord (C := fun s => ζ s / w) (hζc.div_const w) hT0
    (fun s hs => by rw [show ζ (s - T) = ζ s - w by linear_combination -hturn s hs]; field_simp) ((q : ℝ) / m)
  have h1 : ζ s = ζ t + q * (w / m) := by
    push_cast at hst; field_simp at hst ⊢; linear_combination hst
  have h2 := hX₁ (t + X) (by linarith)
  have h3 : φ (rayF c θ (s + X : ℝ)) = φ (((fc c)^[n])^[q] (rayF c θ (t + X : ℝ))) := by
    have h4 := hφ q _ fun i hi => h2 i (Finset.mem_range.2 (by omega))
    rw [← hlam] at h4
    rw [← hζe s hs, h1, Complex.exp_add, ← hpow q hq, hζe t ht, h4]
    have : lam ^ q ≠ 0 := pow_ne_zero q hl0
    field_simp
  have h5 := hφi (hζb s hs) (h2 q (Finset.mem_range.2 (by omega))) h3
  rw [← Function.iterate_mul, iterate_rayF_add hc] at h5
  exact angle_eq_of_rayF_eq hc h5

/-- **The period of a ray from its root of unity**: if `x^q = 1`, a ray at `z` is fixed by `nq` doublings. -/
theorem CycleRoot.exists_ray (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) (hx : CycleRoot c z n x)
    {q : ℕ} (hq : x ^ q = 1) : ∃ θ : ℝ, (∃ j : ℤ, (2 : ℝ) ^ (n * q) * θ = θ + j) ∧ Lands c θ z := by
  obtain ⟨θ, m, w, hm, hper, hmin, hl, hw, rfl⟩ := hx
  exact ⟨θ, ray_period_of_pow_eq_one hc hz hrep hm hper hmin hl hw hq, hl⟩

end

end MLC.Quadratic
