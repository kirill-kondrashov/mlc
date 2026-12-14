import Mathlib
import Mlc.Foundations.FDynSnailLemma
import Mlc.Foundations.FDynRayLanding

/-!
# Invariant paths into a fixed point: the multiplier is `1`

**`deriv_eq_one_of_invariant_path`.** Let `F` be entire, `F z = z`, `‖F'(z)‖ = 1`. If a continuous
path `q : [t₀, ∞) → ℂ ∖ {z}` tends to `z` with `F (q (t+1)) = q t`, then `F'(z) = 1`.
Indeed `g(w) = L(z+w) − z`, with `L` the local inverse of `F` at `z`, is holomorphic near `0` with
multiplier `F'(z)⁻¹` and `g (q t − z) = q (t+1) − z`; apply `snail_lemma` to a logarithm of `q − z`
(which exists by the lifting property of `exp`, `exists_continuous_log_Ici`).
-/

open Complex Set Topology Filter Metric

namespace MLC.Quadratic

noncomputable section

/-- A continuous zero-free function on `[t₀, ∞)` has a continuous logarithm. -/
theorem exists_continuous_log_Ici {p : ℝ → ℂ} {t0 : ℝ} (hp : ContinuousOn p (Ici t0))
    (hne : ∀ t ≥ t0, p t ≠ 0) :
    ∃ P : ℝ → ℂ, ContinuousOn P (Ici t0) ∧ ∀ t ≥ t0, Complex.exp (P t) = p t := by
  have hc : Continuous fun t : ℝ => p (max t t0) :=
    hp.comp_continuous (continuous_id.max continuous_const) (fun t => mem_Ici.2 (le_max_right _ _))
  let f : C(ℝ, {z : ℂ // z ≠ 0}) :=
    ⟨fun t => ⟨p (max t t0), hne _ (le_max_right _ _)⟩, hc.subtype_mk _⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts f t0
    (Complex.log (p t0)) (Subtype.ext (by simp [f, Complex.exp_log (hne t0 le_rfl)]))
  refine ⟨fun t => F t, F.continuous.continuousOn, fun t ht => ?_⟩
  have h2 := congrArg Subtype.val (congrFun hF t)
  simpa [f, max_eq_left ht] using h2

theorem deriv_eq_one_of_invariant_path {F : ℂ → ℂ} (hF : Differentiable ℂ F) {z : ℂ}
    (hz : F z = z) (hnorm : ‖deriv F z‖ = 1) {q : ℝ → ℂ} {t0 : ℝ} (hq : ContinuousOn q (Ici t0))
    (hne : ∀ t ≥ t0, q t ≠ z) (hlim : Tendsto q atTop (𝓝 z))
    (hstep : ∀ t ≥ t0, F (q (t + 1)) = q t) : deriv F z = 1 := by
  by_contra hne1
  have ha0 : deriv F z ≠ 0 := by intro h; simp [h] at hnorm
  have han : AnalyticAt ℂ F z := hF.analyticAt z
  have hs : HasStrictDerivAt F (deriv F z) z := han.hasStrictDerivAt
  set L := hs.localInverse F (deriv F z) z ha0 with hL
  have hLan : AnalyticAt ℂ L z := by
    have := han.analyticAt_localInverse ha0
    rwa [hz] at this
  have hLd : HasStrictDerivAt L (deriv F z)⁻¹ z := by
    have := hs.to_localInverse ha0
    rwa [hz] at this
  have hleft : ∀ᶠ y in 𝓝 z, L (F y) = y := hs.eventually_left_inverse ha0
  have hLz : L z = z := by
    have := hleft.self_of_nhds
    rwa [hz] at this
  -- the shifted inverse
  set g : ℂ → ℂ := fun w => L (z + w) - z with hg
  have hgan : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ g w := by
    have h1 : ∀ᶠ y in 𝓝 z, AnalyticAt ℂ L y := hLan.eventually_analyticAt
    have h2 : Tendsto (fun w : ℂ => z + w) (𝓝 0) (𝓝 z) := by
      have hc : Continuous fun w : ℂ => z + w := by fun_prop
      simpa only [add_zero] using hc.tendsto (0 : ℂ)
    filter_upwards [h2.eventually h1] with w hw
    exact (hw.comp (analyticAt_const.add analyticAt_id)).sub analyticAt_const
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgan
  have hgd : HasDerivAt g (deriv F z)⁻¹ 0 := by
    have h1 : HasDerivAt (fun w : ℂ => z + w) 1 0 := (hasDerivAt_id 0).const_add z
    have h2 : HasDerivAt L (deriv F z)⁻¹ (z + 0) := by simpa using hLd.hasDerivAt
    have := (h2.comp 0 h1).sub_const z
    simpa [hg, Function.comp_def] using this
  have hg0 : g 0 = 0 := by simp [hg, hLz]
  -- the path
  have hpc : ContinuousOn (fun t => q t - z) (Ici t0) := hq.sub continuousOn_const
  obtain ⟨P, hP, hexp⟩ := exists_continuous_log_Ici hpc (fun t ht => sub_ne_zero.2 (hne t ht))
  have hlim' : Tendsto (fun t => q t - z) atTop (𝓝 0) := by
    simpa using hlim.sub_const z
  have hev : ∀ᶠ t in atTop, L (F (q (t + 1))) = q (t + 1) := by
    have : Tendsto (fun t : ℝ => q (t + 1)) atTop (𝓝 z) :=
      hlim.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    exact this.eventually hleft
  obtain ⟨T, hT⟩ := eventually_atTop.1 hev
  refine snail_lemma (g := g) (μ := (deriv F z)⁻¹) (by rw [norm_inv, hnorm]; simp)
    (fun h => hne1 (inv_eq_one.1 h)) hρ
    (fun w hw => (hball w hw).differentiableAt.differentiableWithinAt) hg0 hgd
    (p := fun t => q t - z) (P := P) (t0 := max t0 T) (hP.mono (Ici_subset_Ici.2 (le_max_left _ _)))
    (fun t ht => hexp t (le_trans (le_max_left _ _) ht)) ?_ hlim'
  intro t ht
  have ht0 : t0 ≤ t := le_trans (le_max_left _ _) ht
  have hT' := hT t (le_trans (le_max_right _ _) ht)
  simp only [hg]
  rw [add_sub_cancel, ← hstep t ht0, hT']

section Ray

variable {c : ℂ}

lemma paraRayPt_pow (ϑ r : ℝ) {m : ℤ} (n : ℕ) (hm : (2 : ℝ) ^ n * ϑ = ϑ + m) :
    (paraRayPt ϑ r) ^ (2 ^ n) = paraRayPt ϑ (r ^ (2 ^ n)) := by
  unfold paraRayPt
  rw [mul_pow, ← Complex.exp_nat_mul, Complex.ofReal_pow]
  congr 1
  have : ((2 ^ n : ℕ) : ℂ) * (((2 * Real.pi * ϑ : ℝ) : ℂ) * Complex.I)
      = (((2 * Real.pi * ϑ : ℝ) : ℂ) * Complex.I) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    have h := congrArg (fun x : ℝ => (x : ℂ)) hm
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_intCast,
      Complex.ofReal_ofNat] at h ⊢
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * Complex.I) * h
  rw [this, Complex.exp_add]
  have : Complex.exp ((m : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [this, mul_one]

lemma psiU_iter (hc : c ∈ MandelbrotSet) (n : ℕ) {w : ℂ} (hwc : w ∈ Omc c) :
    psiU c (w ^ (2 ^ n)) = (fc c)^[n] (psiU c w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : w ^ (2 ^ n) ∈ Omc c := by
      rw [Omc_eq_of_mem hc] at hwc ⊢
      have h1 : 1 < ‖w‖ := hwc
      show 1 < ‖w ^ (2 ^ n)‖
      rw [norm_pow]
      exact one_lt_pow₀ h1 (by positivity)
    rw [Function.iterate_succ_apply', ← ih, ← psiU_sq hmem, ← pow_mul, ← pow_succ]

/-- **A periodic dynamical ray landing at an indifferent point forces multiplier `1`.** The ray
`γ_c(ϑ, ·)` of period `p` lands at `z` with `|(f_c^p)'(z)| = 1`. Along the ray parametrised by
`s(t) = exp (2^{-pt})` one has `f_c^p (γ(s(t+1))) = γ(s(t))`, so the Snail Lemma gives
`(f_c^p)'(z) = 1`: the landing point is parabolic with multiplier exactly `1`. -/
theorem dynRay_deriv_eq_one (hc : c ∈ MandelbrotSet) {ϑ : ℝ} {p : ℕ} {m : ℤ}
    (hp : 1 ≤ p) (hm : (2 : ℝ) ^ p * ϑ = ϑ + m) {z : ℂ}
    (hland : Tendsto (fun s : ℝ => dynRay c ϑ s) (𝓝[>] 1) (𝓝 z)) (hfix : (fc c)^[p] z = z)
    (hnorm : ‖deriv ((fc c)^[p]) z‖ = 1) : deriv ((fc c)^[p]) z = 1 := by
  have h0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).mpr (zero_mem_K hc)
  set a : ℝ → ℝ := fun t => Real.exp (-(p * t * Real.log 2)) with ha
  have ha0 : ∀ t, 0 < a t := fun t => Real.exp_pos _
  set s : ℝ → ℝ := fun t => Real.exp (a t) with hs
  have hs1 : ∀ t, 1 < s t := fun t => by
    have := Real.exp_lt_exp.2 (ha0 t)
    rwa [Real.exp_zero] at this
  have h2p : Real.exp (-(p * Real.log 2)) = ((2 : ℝ) ^ p)⁻¹ := by
    rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  have hsstep : ∀ t, (s (t + 1)) ^ (2 ^ p) = s t := by
    intro t
    simp only [hs]
    rw [← Real.exp_nat_mul]
    congr 1
    have : a (t + 1) = a t * ((2 : ℝ) ^ p)⁻¹ := by
      simp only [ha]
      rw [← h2p, ← Real.exp_add]
      congr 1
      ring
    rw [this]
    push_cast
    field_simp
  have hmem : ∀ t, paraRayPt ϑ (s t) ∈ Omc c := fun t => by
    rw [Omc_eq_of_mem hc]; exact one_lt_norm_paraRayPt (hs1 t)
  set q : ℝ → ℂ := fun t => dynRay c ϑ (s t) with hq
  have hcs : Continuous s := by
    simp only [hs, ha]; fun_prop
  have hqc : Continuous q := by
    have := continuousOn_dynRay.comp_continuous (f := fun t => (c, ϑ, s t)) (by fun_prop)
      (fun t => by
        show Real.exp (green_function c 0) < s t
        rw [h0, Real.exp_zero]; exact hs1 t)
    exact this
  have hF : Differentiable ℂ ((fc c)^[p]) := by
    have : Differentiable ℂ (fc c) := by unfold fc; fun_prop
    exact this.iterate p
  have hF' : ∀ t, (fc c)^[p] (q (t + 1)) = q t := by
    intro t
    show (fc c)^[p] (psiU c (paraRayPt ϑ (s (t + 1)))) = psiU c (paraRayPt ϑ (s t))
    rw [← psiU_iter hc p (hmem (t + 1)), paraRayPt_pow ϑ _ p hm, hsstep]
  have hne : ∀ t, q t ≠ z := by
    intro t hqt
    have hw := hmem t
    have hw2 : (paraRayPt ϑ (s t)) ^ (2 ^ p) ∈ Omc c := by
      rw [Omc_eq_of_mem hc] at hw ⊢
      show 1 < ‖(paraRayPt ϑ (s t)) ^ (2 ^ p)‖
      rw [norm_pow]; exact one_lt_pow₀ hw (by positivity)
    have heq : psiU c ((paraRayPt ϑ (s t)) ^ (2 ^ p)) = psiU c (paraRayPt ϑ (s t)) := by
      rw [psiU_iter hc p hw]
      have : psiU c (paraRayPt ϑ (s t)) = z := hqt
      rw [this]
      exact hfix
    have hinj := psiU_injOn hw2 hw heq
    have h1 : 1 < ‖paraRayPt ϑ (s t)‖ := one_lt_norm_paraRayPt (hs1 t)
    have h2 : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
    have := lt_self_pow₀ h1 h2
    rw [← norm_pow, hinj] at this
    exact lt_irrefl _ this
  have hlim : Tendsto q atTop (𝓝 z) := by
    have hpos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
    have ha_lim : Tendsto a atTop (𝓝 0) := by
      simp only [ha]
      apply Real.tendsto_exp_atBot.comp
      have h1 : Tendsto (fun t : ℝ => (p : ℝ) * t * Real.log 2) atTop atTop :=
        (tendsto_id.const_mul_atTop hp0).atTop_mul_const hpos
      exact tendsto_neg_atTop_atBot.comp h1
    have hs_lim : Tendsto s atTop (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hs1⟩
      have := (Real.continuous_exp.tendsto 0).comp ha_lim
      show Tendsto (fun t => Real.exp (a t)) atTop (𝓝 1)
      simpa [Function.comp_def] using this
    exact hland.comp hs_lim
  exact deriv_eq_one_of_invariant_path hF hfix hnorm (t0 := 0) hqc.continuousOn
    (fun t _ => hne t) hlim (fun t _ => hF' t)

/-- **Dichotomy for preperiodic parameter rays, parabolic form.** If `c₀` is an accumulation point of
the parameter ray `R_θ`, `2^{k+p}θ ≡ 2^kθ`, then either `c₀` is a Misiurewicz parameter, or the
periodic ray of angle `2^kθ` of `f_{c₀}` lands at a fixed point `z` of `f_{c₀}^p` with multiplier
exactly `1` (a parabolic point); the irrationally indifferent case is excluded by the Snail Lemma. -/
theorem iterate_eq_or_parabolic {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ (k + p) * θ = 2 ^ k * θ + m) {c0 : ℂ} (hc0 : c0 ∈ rayAccum θ) :
    (fc c0)^[k + p] c0 = (fc c0)^[k] c0 ∨
      ∃ z, Tendsto (fun s : ℝ => dynRay c0 (2 ^ k * θ) s) (𝓝[>] 1) (𝓝 z) ∧
        (fc c0)^[p] z = z ∧ deriv ((fc c0)^[p]) z = 1 := by
  rcases iterate_eq_or_indifferent hp hm hc0 with h | ⟨z, hland, hfix, hnorm⟩
  · exact Or.inl h
  · refine Or.inr ⟨z, hland, hfix, ?_⟩
    have hm' : (2 : ℝ) ^ p * (2 ^ k * θ) = 2 ^ k * θ + m := by rw [← hm]; ring
    exact dynRay_deriv_eq_one (rayAccum_subset_mandelbrot θ hc0) hp hm' hland hfix hnorm

end Ray

end

end MLC.Quadratic
