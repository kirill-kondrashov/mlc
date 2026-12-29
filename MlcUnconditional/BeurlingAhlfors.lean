import MlcUnconditional.QcDiffeo

/-!
# The extension of Beurling and Ahlfors

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the lemma on the strip. The theorem is that of Beurling and Ahlfors (1956). No code of Kurik, no result of Jaswal. Searched for in Mathlib, Tau Ceti and `NoWanderingDomains`: not there.

* `QuasiSym u M`: `u` is an increasing continuous function on the line with the condition of `M`-quasisymmetry.
* `baExt u`: the extension to the upper half plane by means over intervals.
* **`baExt_dilatation`**: it is `C¹` with a dilatation that is bounded by a constant that depends on `M` only.
* `tendsto_baExt`, `baExt_im_pos`, `baExt_add`: its boundary values are `u`, it maps the half plane to itself and commutes with the translations with which `u` commutes.
-/

open Set Filter Topology MeasureTheory intervalIntegral Complex NoWanderingDomains
open scoped ComplexConjugate

namespace MLC.Qc

noncomputable section

/-- **Quasisymmetric functions** on the line. -/
structure QuasiSym (u : ℝ → ℝ) (M : ℝ) : Prop where
  cont : Continuous u
  mono : StrictMono u
  le : ∀ x t, 0 < t → u (x + t) - u x ≤ M * (u x - u (x - t))
  ge : ∀ x t, 0 < t → u x - u (x - t) ≤ M * (u (x + t) - u x)

/-- The antiderivative. -/
def prim (u : ℝ → ℝ) (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, u s

/-- The mean over `[x, x + t]`, for `t ≠ 0` of any sign. -/
def mean (u : ℝ → ℝ) (x t : ℝ) : ℝ := (prim u (x + t) - prim u x) / t

variable {u : ℝ → ℝ} {M : ℝ}

lemma hasDerivAt_prim (hu : Continuous u) (x : ℝ) : HasDerivAt (prim u) (u x) x := integral_hasDerivAt_right (hu.intervalIntegrable _ _) (hu.stronglyMeasurableAtFilter _ _) hu.continuousAt

lemma mean_eq (hu : Continuous u) (x : ℝ) {t : ℝ} (ht : t ≠ 0) : mean u x t = ∫ s in (0 : ℝ)..1, u (x + t * s) := by
  have h1 := integral_comp_add_mul (a := 0) (b := 1) u ht x
  rw [mul_zero, mul_one, add_zero] at h1
  rw [h1, mean, prim, prim, integral_interval_sub_left (hu.intervalIntegrable _ _) (hu.intervalIntegrable _ _), smul_eq_mul, div_eq_inv_mul]

/-- The mean of the growth on the right is a definite part of the growth, and not all of it. -/
lemma QuasiSym.mean_right (h : QuasiSym u M) (x : ℝ) {t : ℝ} (ht : 0 < t) : 1 / (2 * (1 + M)) * (u (x + t) - u x) ≤ mean u x t - u x ∧ mean u x t - u x ≤ (1 - 1 / (2 * (1 + M))) * (u (x + t) - u x) := by
  have hm := h.mono.monotone
  set a := u (x + t) - u x with ha
  set d := u (x + t / 2) - u x with hd
  have ha0 : 0 < a := sub_pos.2 (h.mono (by linarith))
  have hd0 : 0 < d := sub_pos.2 (h.mono (by linarith))
  have h1 := h.le (x + t / 2) (t / 2) (by linarith)
  have h2 := h.ge (x + t / 2) (t / 2) (by linarith)
  rw [add_assoc, add_halves, add_sub_cancel_right] at h1 h2
  have hM : 0 < 1 + M := by
    by_contra hno
    have h3 : M ≤ -1 := by linarith
    nlinarith
  have e1 : a = d + (u (x + t) - u (x + t / 2)) := by rw [ha, hd]; ring
  have hda : a ≤ (1 + M) * d := by rw [e1]; linarith
  have hda' : a - d ≥ a / (1 + M) := by
    rw [ge_iff_le, div_le_iff₀ hM]
    have : d ≤ M * (a - d) := by rw [e1, add_sub_cancel_left]; exact h2
    linarith
  have hc : Continuous fun s => u (x + t * s) := h.cont.comp (by fun_prop)
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s => u (x + t * s)) volume a b := fun a b => hc.intervalIntegrable a b
  have hsplit : mean u x t = (∫ s in (0 : ℝ)..(1 / 2), u (x + t * s)) + ∫ s in (1 / 2 : ℝ)..1, u (x + t * s) := by
    rw [mean_eq h.cont x ht.ne', integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have bound : ∀ {a b m n : ℝ}, a ≤ b → (∀ s ∈ Icc a b, m ≤ u (x + t * s) ∧ u (x + t * s) ≤ n) → (b - a) * m ≤ ∫ s in a..b, u (x + t * s) ∧ ∫ s in a..b, u (x + t * s) ≤ (b - a) * n := fun {a b m n} hab hb => by
    have e2 := integral_mono_on hab intervalIntegrable_const (hi a b) fun s hs => (hb s hs).1
    have e3 := integral_mono_on hab (hi a b) intervalIntegrable_const fun s hs => (hb s hs).2
    rw [intervalIntegral.integral_const, smul_eq_mul] at e2 e3
    exact ⟨e2, e3⟩
  obtain ⟨b1, b2⟩ := bound (a := 0) (b := 1 / 2) (m := u x) (n := u (x + t / 2)) (by norm_num) fun s hs => ⟨hm (by nlinarith [hs.1]), hm (by nlinarith [hs.2])⟩
  obtain ⟨b3, b4⟩ := bound (a := 1 / 2) (b := 1) (m := u (x + t / 2)) (n := u (x + t)) (by norm_num) fun s hs => ⟨hm (by nlinarith [hs.1]), hm (by nlinarith [hs.2])⟩
  have e4 : 1 / (2 * (1 + M)) * a = a / (1 + M) / 2 := by field_simp
  have h5 : a / (1 + M) ≤ d := by rw [div_le_iff₀ hM]; linarith
  constructor
  · rw [e4, hsplit]; linarith
  · rw [sub_mul, one_mul, e4, hsplit]; linarith

/-- The function seen from the other side. -/
lemma QuasiSym.reflect (h : QuasiSym u M) : QuasiSym (fun x => -u (-x)) M where
  cont := (h.cont.comp continuous_neg).neg
  mono := fun a b hab => neg_lt_neg (h.mono (neg_lt_neg hab))
  le := fun x t ht => by
    have := h.ge (-x) t ht
    rw [show -(x + t) = -x - t by ring, show -(x - t) = -x + t by ring]; linarith
  ge := fun x t ht => by
    have := h.le (-x) t ht
    rw [show -(x + t) = -x - t by ring, show -(x - t) = -x + t by ring]; linarith

lemma mean_reflect (hu : Continuous u) (x : ℝ) {t : ℝ} (ht : t ≠ 0) : mean (fun x => -u (-x)) (-x) t = -mean u x (-t) := by
  have hc : Continuous fun x => -u (-x) := (hu.comp continuous_neg).neg
  rw [mean_eq hc _ ht, mean_eq hu x (neg_ne_zero.2 ht), ← intervalIntegral.integral_neg]
  refine integral_congr fun s _ => ?_
  show -u (-(-x + t * s)) = -u (x + -t * s)
  congr 2; ring

/-- The same on the left. -/
lemma QuasiSym.mean_left (h : QuasiSym u M) (x : ℝ) {t : ℝ} (ht : 0 < t) : 1 / (2 * (1 + M)) * (u x - u (x - t)) ≤ u x - mean u x (-t) ∧ u x - mean u x (-t) ≤ (1 - 1 / (2 * (1 + M))) * (u x - u (x - t)) := by
  have h1 := h.reflect.mean_right (-x) ht
  rw [mean_reflect h.cont x ht.ne'] at h1
  simp only [neg_neg, show -(-x + t) = x - t by ring] at h1
  constructor <;> linarith [h1.1, h1.2]

attribute [irreducible] prim

/-- The derivatives of the mean. -/
lemma hasFDerivAt_mean (hu : Continuous u) (x : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ => mean u p.1 p.2) (((u (x + t) - u x) / t) • ContinuousLinearMap.fst ℝ ℝ ℝ + ((u (x + t) - mean u x t) / t) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => prim u (p.1 + p.2)) (u (x + t) • (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, t) := by
    have h0 : HasFDerivAt (fun p : ℝ × ℝ => p.1 + p.2) (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := hasFDerivAt_fst.add hasFDerivAt_snd
    exact HasDerivAt.comp_hasFDerivAt (h₂ := prim u) (f := fun p : ℝ × ℝ => p.1 + p.2) (x, t) (hasDerivAt_prim hu (x + t)) h0
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => prim u p.1) (u x • ContinuousLinearMap.fst ℝ ℝ ℝ) (x, t) := (hasDerivAt_prim hu x).comp_hasFDerivAt (x, t) hasFDerivAt_fst
  have h3 : HasFDerivAt (fun p : ℝ × ℝ => p.2⁻¹) (-(t ^ 2)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, t) := (hasDerivAt_inv ht).comp_hasFDerivAt (x, t) hasFDerivAt_snd
  have h4 := (h1.sub h2).mul h3
  refine (h4.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun p => by simp [mean, div_eq_mul_inv])
  ext <;> simp [mean] <;> field_simp <;> ring

/-- **The extension of Beurling and Ahlfors.** -/
def baExt (u : ℝ → ℝ) (z : ℂ) : ℂ := ((mean u z.re z.im + mean u z.re (-z.im)) / 2 : ℝ) + ((mean u z.re z.im - mean u z.re (-z.im)) / 2 : ℝ) * I

/-- A real linear map of the plane by its real parts. -/
def linC (p q r s : ℝ) : ℂ →L[ℝ] ℂ := (ofRealCLM.comp (p • reCLM + q • imCLM)) + I • ofRealCLM.comp (r • reCLM + s • imCLM)

lemma linC_apply (p q r s : ℝ) (v : ℂ) : linC p q r s v = ((p * v.re + q * v.im : ℝ) : ℂ) + I * ((r * v.re + s * v.im : ℝ) : ℂ) := by simp [linC]; ring

/-- The Wirtinger derivatives of a map with the partial derivatives `p, q, r, s`. -/
lemma dz_linC {F : ℂ → ℂ} {z : ℂ} {p q r s : ℝ} (h : HasFDerivAt F (linC p q r s) z) : dz F z = ((p + s) / 2 : ℝ) + ((r - q) / 2 : ℝ) * I ∧ dzbar F z = ((p - s) / 2 : ℝ) + ((r + q) / 2 : ℝ) * I := by
  refine dz_of_hasFDerivAt h fun v => ?_
  rw [linC_apply]
  apply Complex.ext <;> simp <;> ring

/-- The bound of the dilatation from the partial derivatives. -/
lemma dilatation_le {F : ℂ → ℂ} {z : ℂ} {p q r s C : ℝ} (h : HasFDerivAt F (linC p q r s) z) (hJ : 0 < p * s - q * r) (hC1 : 1 ≤ C) (hC : p ^ 2 + q ^ 2 + r ^ 2 + s ^ 2 ≤ 2 * C * (p * s - q * r)) : dz F z ≠ 0 ∧ ‖dzbar F z‖ ≤ √((C - 1) / (C + 1)) * ‖dz F z‖ := by
  obtain ⟨h1, h2⟩ := dz_linC h
  have n1 : ‖dz F z‖ ^ 2 = ((p + s) / 2) ^ 2 + ((r - q) / 2) ^ 2 := by rw [h1, ← normSq_eq_norm_sq, normSq_add_mul_I]
  have n2 : ‖dzbar F z‖ ^ 2 = ((p - s) / 2) ^ 2 + ((r + q) / 2) ^ 2 := by rw [h2, ← normSq_eq_norm_sq, normSq_add_mul_I]
  have hpos : 0 < ‖dz F z‖ ^ 2 := by rw [n1]; nlinarith [sq_nonneg (p - s), sq_nonneg (r + q)]
  refine ⟨fun h0 => by rw [h0, norm_zero] at hpos; norm_num at hpos, ?_⟩
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) (by linarith)), n1, n2, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  nlinarith

attribute [irreducible] mean

/-- The partial derivatives of the extension. -/
lemma hasFDerivAt_baExt (hu : Continuous u) {z : ℂ} (hz : 0 < z.im) :
    HasFDerivAt (baExt u) (linC (((u (z.re + z.im) - u z.re) / z.im + (u z.re - u (z.re - z.im)) / z.im) / 2) (((u (z.re + z.im) - mean u z.re z.im) / z.im + (u (z.re - z.im) - mean u z.re (-z.im)) / z.im) / 2)
      (((u (z.re + z.im) - u z.re) / z.im - (u z.re - u (z.re - z.im)) / z.im) / 2) (((u (z.re + z.im) - mean u z.re z.im) / z.im - (u (z.re - z.im) - mean u z.re (-z.im)) / z.im) / 2)) z := by
  have i1 : HasFDerivAt (fun w : ℂ => (w.re, w.im)) (reCLM.prod imCLM) z := (reCLM.hasFDerivAt (x := z)).prodMk (imCLM.hasFDerivAt (x := z))
  have i2 : HasFDerivAt (fun w : ℂ => (w.re, -w.im)) (reCLM.prod (-imCLM)) z := (reCLM.hasFDerivAt (x := z)).prodMk (imCLM.hasFDerivAt (x := z)).neg
  have h1 := HasFDerivAt.comp (g := fun p : ℝ × ℝ => mean u p.1 p.2) (f := fun w : ℂ => (w.re, w.im)) z (hasFDerivAt_mean hu z.re hz.ne') i1
  have h2 := HasFDerivAt.comp (g := fun p : ℝ × ℝ => mean u p.1 p.2) (f := fun w : ℂ => (w.re, -w.im)) z (hasFDerivAt_mean hu z.re (neg_ne_zero.2 hz.ne')) i2
  have k1 : HasFDerivAt (fun w : ℂ => mean u w.re w.im) (((u (z.re + z.im) - u z.re) / z.im) • reCLM + ((u (z.re + z.im) - mean u z.re z.im) / z.im) • imCLM) z := h1.congr_fderiv (by ext v; simp)
  have k2 : HasFDerivAt (fun w : ℂ => mean u w.re (-w.im)) (((u z.re - u (z.re - z.im)) / z.im) • reCLM + ((u (z.re - z.im) - mean u z.re (-z.im)) / z.im) • imCLM) z := h2.congr_fderiv (by
    refine ContinuousLinearMap.ext fun v => ?_
    show (u (z.re + -z.im) - u z.re) / -z.im * v.re + (u (z.re + -z.im) - mean u z.re (-z.im)) / -z.im * (-v.im) = (u z.re - u (z.re - z.im)) / z.im * v.re + (u (z.re - z.im) - mean u z.re (-z.im)) / z.im * v.im
    rw [← sub_eq_add_neg]
    have hz' := hz.ne'
    field_simp; ring)
  have k3 : HasFDerivAt (fun w : ℂ => (mean u w.re w.im + mean u w.re (-w.im)) / 2) _ z := (k1.add k2).mul_const (2⁻¹ : ℝ)
  have k4 : HasFDerivAt (fun w : ℂ => (mean u w.re w.im - mean u w.re (-w.im)) / 2) _ z := (k1.sub k2).mul_const (2⁻¹ : ℝ)
  have k5 : HasFDerivAt (fun w : ℂ => (((mean u w.re w.im + mean u w.re (-w.im)) / 2 : ℝ) : ℂ)) _ z := (ofRealCLM.hasFDerivAt (x := (mean u z.re z.im + mean u z.re (-z.im)) / 2)).comp z k3
  have k6 : HasFDerivAt (fun w : ℂ => (((mean u w.re w.im - mean u w.re (-w.im)) / 2 : ℝ) : ℂ)) _ z := (ofRealCLM.hasFDerivAt (x := (mean u z.re z.im - mean u z.re (-z.im)) / 2)).comp z k4
  refine (k5.add (k6.mul_const I)).congr_fderiv ?_
  set a := (u (z.re + z.im) - u z.re) / z.im
  set b := (u z.re - u (z.re - z.im)) / z.im
  set a' := (u (z.re + z.im) - mean u z.re z.im) / z.im
  set b' := (u (z.re - z.im) - mean u z.re (-z.im)) / z.im
  refine ContinuousLinearMap.ext fun v => ?_
  rw [linC_apply]
  apply Complex.ext <;> simp <;> ring

/-- **The dilatation of the extension** depends on the constant of quasisymmetry only. -/
theorem baExt_dilatation (M : ℝ) : ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ u : ℝ → ℝ, QuasiSym u M → ∀ z : ℂ, 0 < z.im → DifferentiableAt ℝ (baExt u) z ∧ dz (baExt u) z ≠ 0 ∧ ‖dzbar (baExt u) z‖ ≤ k * ‖dz (baExt u) z‖ := by
  set η : ℝ := 1 / (2 * (1 + |M|)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := by rw [hη, div_le_one (by positivity)]; linarith [abs_nonneg M]
  set C : ℝ := 2 * (1 + |M|) ^ 2 / η with hC
  have hC1 : 1 ≤ C := by rw [hC, le_div_iff₀ hη0]; nlinarith [abs_nonneg M]
  refine ⟨√((C - 1) / (C + 1)), Real.sqrt_nonneg _, ?_, fun u h z hz => ?_⟩
  · rw [Real.sqrt_lt' one_pos, div_lt_iff₀ (by linarith)]; linarith
  have hd := hasFDerivAt_baExt h.cont hz
  refine ⟨hd.differentiableAt, ?_⟩
  set t := z.im with ht
  set A := (u (z.re + t) - u z.re) / t with hA
  set B := (u z.re - u (z.re - t)) / t with hB
  have ha : 0 < u (z.re + t) - u z.re := sub_pos.2 (h.mono (by linarith))
  have hb : 0 < u z.re - u (z.re - t) := sub_pos.2 (h.mono (by linarith))
  have hA0 : 0 < A := div_pos ha hz
  have hB0 : 0 < B := div_pos hb hz
  have hAB : A ≤ |M| * B := by
    rw [hA, hB, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((h.le _ _ hz).trans (mul_le_mul_of_nonneg_right (le_abs_self M) hb.le)) hz.le
  have hBA : B ≤ |M| * A := by
    rw [hA, hB, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((h.ge _ _ hz).trans (mul_le_mul_of_nonneg_right (le_abs_self M) ha.le)) hz.le
  have hM : 0 < 1 + M := by
    have h1 := h.le z.re t hz
    by_contra hno; nlinarith
  have hM' : 1 / (2 * (1 + |M|)) ≤ 1 / (2 * (1 + M)) := one_div_le_one_div_of_le (by linarith) (by linarith [le_abs_self M])
  -- the two means
  obtain ⟨r1, r2⟩ := h.mean_right z.re hz
  obtain ⟨l1, l2⟩ := h.mean_left z.re hz
  set A' := (u (z.re + t) - mean u z.re t) / t with hA'
  set B' := (u (z.re - t) - mean u z.re (-t)) / t with hB'
  have a1 : η * A ≤ A' := by
    rw [hA, hA', ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hz.le
    have := mul_le_mul_of_nonneg_right hM' ha.le
    linarith
  have a2 : A' ≤ A := by
    rw [hA, hA']
    refine div_le_div_of_nonneg_right ?_ hz.le
    have : 0 ≤ 1 / (2 * (1 + M)) * (u (z.re + t) - u z.re) := by positivity
    linarith
  have b1 : η * B ≤ -B' := by
    rw [hB, hB', ← mul_div_assoc, ← neg_div]
    refine div_le_div_of_nonneg_right ?_ hz.le
    have := mul_le_mul_of_nonneg_right hM' hb.le
    linarith
  have b2 : -B' ≤ B := by
    rw [hB, hB', ← neg_div]
    refine div_le_div_of_nonneg_right ?_ hz.le
    have : 0 ≤ 1 / (2 * (1 + M)) * (u z.re - u (z.re - t)) := by positivity
    linarith
  have hJ : (A + B) / 2 * ((A' - B') / 2) - (A' + B') / 2 * ((A - B) / 2) = (A * -B' + A' * B) / 2 := by ring
  have hJ1 : η * (A * B) ≤ (A * -B' + A' * B) / 2 := by nlinarith
  have hAB0 : 0 < A * B := by positivity
  refine dilatation_le hd (by rw [hJ]; have := mul_pos hη0 hAB0; linarith) hC1 ?_
  rw [hJ]
  have h1 : (A + B) ^ 2 ≤ (1 + |M|) ^ 2 * (A * B) := by
    have e1 : A + B ≤ (1 + |M|) * B := by linarith
    have e2 : A + B ≤ (1 + |M|) * A := by linarith
    calc (A + B) ^ 2 = (A + B) * (A + B) := sq _
      _ ≤ ((1 + |M|) * B) * ((1 + |M|) * A) := mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = _ := by ring
  have h2 : ((A + B) / 2) ^ 2 + ((A' + B') / 2) ^ 2 + ((A - B) / 2) ^ 2 + ((A' - B') / 2) ^ 2 ≤ 4 * (A + B) ^ 2 := by
    have hA'0 : 0 ≤ A' := (mul_nonneg hη0.le hA0.le).trans a1
    have hB'0 : 0 ≤ -B' := (mul_nonneg hη0.le hB0.le).trans b1
    nlinarith
  have h3 : 2 * C * (η * (A * B)) = 4 * ((1 + |M|) ^ 2 * (A * B)) := by rw [hC]; field_simp; ring
  have h4 := mul_le_mul_of_nonneg_left hJ1 (by linarith : 0 ≤ 2 * C)
  linarith

/-- The two means are between the values at the ends of the interval. -/
lemma mean_mem (hu : Continuous u) (hm : Monotone u) (x : ℝ) {t : ℝ} (ht : 0 < t) : u x ≤ mean u x t ∧ mean u x t ≤ u (x + t) ∧ u (x - t) ≤ mean u x (-t) ∧ mean u x (-t) ≤ u x := by
  have key : ∀ {τ m n : ℝ}, τ ≠ 0 → (∀ s ∈ Icc (0 : ℝ) 1, m ≤ u (x + τ * s) ∧ u (x + τ * s) ≤ n) → m ≤ mean u x τ ∧ mean u x τ ≤ n := fun {τ m n} hτ hb => by
    have hi : IntervalIntegrable (fun s => u (x + τ * s)) volume 0 1 := (hu.comp (by fun_prop)).intervalIntegrable _ _
    have e2 := integral_mono_on zero_le_one intervalIntegrable_const hi fun s hs => (hb s hs).1
    have e3 := integral_mono_on zero_le_one hi intervalIntegrable_const fun s hs => (hb s hs).2
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at e2 e3
    rw [mean_eq hu x hτ]; exact ⟨e2, e3⟩
  obtain ⟨a1, a2⟩ := key ht.ne' (m := u x) (n := u (x + t)) fun s hs => ⟨hm (by nlinarith [hs.1]), hm (by nlinarith [hs.2])⟩
  obtain ⟨b1, b2⟩ := key (neg_ne_zero.2 ht.ne') (m := u (x - t)) (n := u x) fun s hs => ⟨hm (by nlinarith [hs.2]), hm (by nlinarith [hs.1])⟩
  exact ⟨a1, a2, b1, b2⟩

/-- **The boundary values** of the extension. -/
theorem tendsto_baExt (h : QuasiSym u M) (x : ℝ) : Tendsto (baExt u) (𝓝[{z | 0 < z.im}] (x : ℂ)) (𝓝 (u x)) := by
  have l0 : Tendsto (fun z : ℂ => u z.re) (𝓝[{z | 0 < z.im}] (x : ℂ)) (𝓝 (u x)) := (h.cont.comp continuous_re).continuousAt.continuousWithinAt.tendsto.trans (by simp)
  have l1 : Tendsto (fun z : ℂ => u (z.re + z.im)) (𝓝[{z | 0 < z.im}] (x : ℂ)) (𝓝 (u x)) := (h.cont.comp (continuous_re.add continuous_im)).continuousAt.continuousWithinAt.tendsto.trans (by simp)
  have l2 : Tendsto (fun z : ℂ => u (z.re - z.im)) (𝓝[{z | 0 < z.im}] (x : ℂ)) (𝓝 (u x)) := (h.cont.comp (continuous_re.sub continuous_im)).continuousAt.continuousWithinAt.tendsto.trans (by simp)
  have hmem : ∀ᶠ z : ℂ in 𝓝[{z | 0 < z.im}] (x : ℂ), 0 < z.im := self_mem_nhdsWithin
  have m1 : Tendsto (fun z : ℂ => mean u z.re z.im) (𝓝[{z | 0 < z.im}] (x : ℂ)) (𝓝 (u x)) := tendsto_of_tendsto_of_tendsto_of_le_of_le' l0 l1 (hmem.mono fun z hz => (mean_mem h.cont h.mono.monotone _ hz).1) (hmem.mono fun z hz => (mean_mem h.cont h.mono.monotone _ hz).2.1)
  have m2 : Tendsto (fun z : ℂ => mean u z.re (-z.im)) (𝓝[{z | 0 < z.im}] (x : ℂ)) (𝓝 (u x)) := tendsto_of_tendsto_of_tendsto_of_le_of_le' l2 l0 (hmem.mono fun z hz => (mean_mem h.cont h.mono.monotone _ hz).2.2.1) (hmem.mono fun z hz => (mean_mem h.cont h.mono.monotone _ hz).2.2.2)
  have h1 := (continuous_ofReal.tendsto _).comp ((m1.add m2).div_const 2)
  have h2 := ((continuous_ofReal.tendsto _).comp ((m1.sub m2).div_const 2)).mul_const I
  have h3 := h1.add h2
  rw [add_self_div_two, sub_self, zero_div, ofReal_zero, zero_mul, add_zero] at h3
  exact h3

/-- The extension maps the upper half plane to itself. -/
lemma baExt_im_pos (h : QuasiSym u M) {z : ℂ} (hz : 0 < z.im) : 0 < (baExt u z).im := by
  have hM : 0 < 1 + M := by
    have h1 := h.le z.re _ hz
    have h2 := h.mono (show z.re - z.im < z.re by linarith)
    have h3 := h.mono (show z.re < z.re + z.im by linarith)
    by_contra hno; nlinarith
  have h1 := (h.mean_right z.re hz).1
  have h2 := (mean_mem h.cont h.mono.monotone z.re hz).2.2.2
  have h3 : 0 < 1 / (2 * (1 + M)) * (u (z.re + z.im) - u z.re) := mul_pos (by positivity) (sub_pos.2 (h.mono (by linarith)))
  have e : (baExt u z).im = (mean u z.re z.im - mean u z.re (-z.im)) / 2 := by simp [baExt]
  rw [e]; linarith

/-- The extension of a function that commutes with translations commutes with them. -/
lemma baExt_add (hu : Continuous u) {l l' : ℝ} (hl : ∀ x, u (x + l) = u x + l') {z : ℂ} (hz : 0 < z.im) : baExt u (z + l) = baExt u z + l' := by
  have key : ∀ {t : ℝ}, t ≠ 0 → mean u (z.re + l) t = mean u z.re t + l' := fun {t} ht => by
    have hi : IntervalIntegrable (fun s => u (z.re + t * s)) volume 0 1 := (hu.comp (by fun_prop)).intervalIntegrable _ _
    have e : (fun s : ℝ => u (z.re + l + t * s)) = fun s => u (z.re + t * s) + l' := funext fun s => by rw [add_right_comm, hl]
    rw [mean_eq hu _ ht, mean_eq hu _ ht, e, intervalIntegral.integral_add hi intervalIntegrable_const]
    simp
  have e1 : (z + (l : ℂ)).re = z.re + l := by simp
  have e2 : (z + (l : ℂ)).im = z.im := by simp
  rw [baExt, baExt, e1, e2, key hz.ne', key (neg_ne_zero.2 hz.ne')]
  push_cast; ring

end

end MLC.Qc
