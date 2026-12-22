import Mathlib
/-!
# The Snail Lemma, first topological step: the logarithmic lift of the path

Let `g` be holomorphic at its fixed point `0` with multiplier `μ`, `|μ| = 1`, and let `p(t)`,
`t ≥ t₀`, be a path with `p(t+1) = g (p t)`, `p(t) → 0`, `p ≠ 0`, with continuous logarithm `P`.

* `tendsto_div_mul_of_hasDerivAt`: `g(w)/(μ w) → 1`.
* `tendsto_lift_increment`: **the increments `P(t+1) - P(t)` of the lift converge to `iΔ`, `e^{iΔ} = μ`,
  for every real `t → ∞`.** (`exp` of the increment is `g(p)/(μ p) → 1`; the increment is continuous in
  `t` and lies near a single point of `2πiℤ`, by connectedness of `[t₂, ∞)`.)
* `tendsto_im_atTop_of_increment`, `tendsto_im_atBot_of_increment`: if `Δ ≠ 0` then `Im P(t) → ±∞`
  (properness of the lift: no control of the shape of the arcs between integer times is needed,
  because the increment is taken at every real `t`);
* `tendsto_re_atBot`: `Re P(t) = log ‖p(t)‖ → -∞`.

This removes the wiggling of the arcs `p([n, n+1])` that a naive reading of Milnor's proof of the
Snail Lemma (*Dynamics in one complex variable*, 13.2) leaves open.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic
noncomputable section

/-- `g(w)/(μ w) → 1` as `w → 0` for a map with derivative `μ ≠ 0` at the fixed point `0`. -/
lemma tendsto_div_mul_of_hasDerivAt {g : ℂ → ℂ} {μ : ℂ} (hμ : μ ≠ 0) (hg : HasDerivAt g μ 0)
    (h0 : g 0 = 0) : Tendsto (fun w => g w / (μ * w)) (𝓝[≠] 0) (𝓝 1) := by
  have h := hasDerivAt_iff_tendsto_slope.1 hg
  have h2 : Tendsto (fun w => (g w - g 0) / (w - 0)) (𝓝[≠] 0) (𝓝 μ) :=
    h.congr (fun w => by simp [slope_def_field])
  have h3 := h2.div_const μ
  rw [div_self hμ] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hw' : w ≠ 0 := hw
  simp only [h0, sub_zero]
  field_simp

/-- **Increments of the logarithmic lift of a path converge.** If `p(t+1) = g(p t)`, `p → 0`, `p ≠ 0`
and `P` is a continuous logarithm of `p`, then `P(t+1) - P(t) → iΔ` where `e^{iΔ} = μ = g'(0)`. -/
theorem tendsto_lift_increment {g : ℂ → ℂ} {μ : ℂ} (hμ : ‖μ‖ = 1) (hg : HasDerivAt g μ 0)
    (h0 : g 0 = 0) {p P : ℝ → ℂ} {t0 : ℝ} (hP : ContinuousOn P (Ici t0))
    (hexp : ∀ t ≥ t0, Complex.exp (P t) = p t) (hstep : ∀ t ≥ t0, p (t + 1) = g (p t))
    (hlim : Tendsto p atTop (𝓝 0)) :
    ∃ Δ : ℝ, Complex.exp (Δ * I) = μ ∧
      Tendsto (fun t => P (t + 1) - P t) atTop (𝓝 (Δ * I)) := by
  have hμ0 : μ ≠ 0 := by intro h; simp [h] at hμ
  obtain ⟨α, hα⟩ : ∃ α : ℝ, Complex.exp (α * I) = μ := by
    refine ⟨μ.arg, ?_⟩
    have := Complex.norm_mul_exp_arg_mul_I μ
    rw [hμ] at this
    simpa using this
  have hpne : ∀ t ≥ t0, p t ≠ 0 := fun t ht => by rw [← hexp t ht]; exact Complex.exp_ne_zero _
  have hpl : Tendsto p atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, by
      filter_upwards [eventually_ge_atTop t0] with t ht using hpne t ht⟩
  have hq : Tendsto (fun t => g (p t) / (μ * p t)) atTop (𝓝 1) :=
    (tendsto_div_mul_of_hasDerivAt hμ0 hg h0).comp hpl
  -- E(t) = P(t+1) - P(t) - iα
  set E : ℝ → ℂ := fun t => P (t + 1) - P t - α * I with hE
  have hEcont : ContinuousOn E (Ici t0) := by
    have h1 : ContinuousOn (fun t => P (t + 1)) (Ici t0) :=
      hP.comp (continuous_id.add continuous_const).continuousOn (fun t ht => by
        simp only [mem_Ici] at ht ⊢; linarith)
    exact (h1.sub hP).sub continuousOn_const
  have hEexp : ∀ t ≥ t0, Complex.exp (E t) = g (p t) / (μ * p t) := by
    intro t ht
    have ht1 : t + 1 ≥ t0 := by linarith
    simp only [hE]
    rw [Complex.exp_sub, Complex.exp_sub, hexp (t + 1) ht1, hexp t ht, hα, hstep t ht]
    field_simp [hpne t ht]
  have hEl : Tendsto (fun t => Complex.exp (E t)) atTop (𝓝 1) :=
    hq.congr' (by filter_upwards [eventually_ge_atTop t0] with t ht using (hEexp t ht).symm)
  -- principal logarithm of exp (E t) tends to 0
  have hlog : Tendsto (fun t => Complex.log (Complex.exp (E t))) atTop (𝓝 0) := by
    have := (continuousAt_clog (x := 1) (by simp)).tendsto.comp hEl
    simpa [Function.comp_def] using this
  have hslit : ∀ᶠ t in atTop, Complex.exp (E t) ∈ slitPlane := by
    have : ∀ᶠ t in atTop, Complex.exp (E t) ∈ ball (1 : ℂ) 1 :=
      hEl (ball_mem_nhds _ one_pos)
    filter_upwards [this] with t ht
    have h1 : ‖Complex.exp (E t) - 1‖ < 1 := by simpa [dist_eq_norm] using ht
    simpa using Complex.mem_slitPlane_of_norm_lt_one h1
  obtain ⟨t2, ht2⟩ := eventually_atTop.1 (hslit.and (eventually_ge_atTop t0))
  have hcont2 : ContinuousOn (fun t => (E t - Complex.log (Complex.exp (E t))) / (2 * π * I))
      (Ici t2) := by
    have hE2 : ContinuousOn E (Ici t2) := hEcont.mono (fun t ht => by
      have := (ht2 t2 le_rfl).2; simp only [mem_Ici] at ht ⊢; linarith)
    have hex : ContinuousOn (fun t => Complex.exp (E t)) (Ici t2) :=
      Complex.continuous_exp.comp_continuousOn hE2
    exact (hE2.sub (hex.clog (fun t ht => (ht2 t ht).1))).div_const _
  have hint : ∀ t ≥ t2, ∃ k : ℤ, (E t - Complex.log (Complex.exp (E t))) / (2 * π * I) = k := by
    intro t ht
    have hexp' : Complex.exp (E t) = Complex.exp (Complex.log (Complex.exp (E t))) :=
      (Complex.exp_log (Complex.exp_ne_zero _)).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp'
    refine ⟨k, ?_⟩
    have h2 : E t - Complex.log (Complex.exp (E t)) = k * (2 * π * I) := by linear_combination hk
    rw [h2]
    have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp
  have hdisc : IsDiscrete (Set.range ((↑) : ℤ → ℂ)) :=
    (Complex.isClosedEmbedding_intCast.isInducing).isDiscrete_range
  obtain ⟨k0, hk0⟩ := hint t2 le_rfl
  have hconst : ∀ t ≥ t2, (E t - Complex.log (Complex.exp (E t))) / (2 * π * I) = k0 := by
    intro t ht
    rw [← hk0]
    exact isPreconnected_Ici.constant_of_mapsTo hdisc hcont2
      (fun t ht => by obtain ⟨k, hk⟩ := hint t ht; exact ⟨k, hk.symm⟩) (mem_Ici.2 ht)
      (mem_Ici.2 le_rfl)
  have hEeq : ∀ t ≥ t2, E t = Complex.log (Complex.exp (E t)) + k0 * (2 * π * I) := by
    intro t ht
    have := hconst t ht
    field_simp at this
    linear_combination this
  refine ⟨α + 2 * π * k0, ?_, ?_⟩
  · push_cast
    rw [add_mul, Complex.exp_add]
    have : Complex.exp (2 * π * k0 * I) = 1 := by
      rw [show (2 * π * k0 * I : ℂ) = k0 * (2 * π * I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I k0
    rw [this, mul_one]; exact hα
  · have h1 : Tendsto (fun t => E t) atTop (𝓝 (0 + k0 * (2 * π * I))) := by
      refine (hlog.add_const (k0 * (2 * π * I))).congr' ?_
      filter_upwards [eventually_ge_atTop t2] with t ht using (hEeq t ht).symm
    have h2 := h1.add_const (α * I)
    refine h2.congr' ?_ |>.trans_eq ?_ 
    · filter_upwards with t; simp [hE]
    · push_cast; ring_nf

/-- **Properness of the lifted path.** If the continuous lift `P` has increments `P(t+1) - P(t) → iΔ`
with `Δ > 0`, then `Im P(t) → +∞`. -/
theorem tendsto_im_atTop_of_increment {P : ℝ → ℂ} {t0 : ℝ} (hP : ContinuousOn P (Ici t0)) {Δ : ℝ}
    (hΔ : 0 < Δ) (hinc : Tendsto (fun t => P (t + 1) - P t) atTop (𝓝 (Δ * I))) :
    Tendsto (fun t => (P t).im) atTop atTop := by
  have him : Tendsto (fun t => (P (t + 1) - P t).im) atTop (𝓝 Δ) := by
    have := (Complex.continuous_im.tendsto _).comp hinc
    simpa [Function.comp_def] using this
  obtain ⟨t2, ht2⟩ := eventually_atTop.1
    ((him.eventually (lt_mem_nhds (half_lt_self hΔ))).and (eventually_ge_atTop t0))
  have hstep : ∀ t ≥ t2, (P t).im + Δ / 2 ≤ (P (t + 1)).im := by
    intro t ht
    have := (ht2 t ht).1
    simp only [Complex.sub_im] at this
    linarith
  have hiter : ∀ (n : ℕ) (t : ℝ), t2 ≤ t → (P t).im + n * (Δ / 2) ≤ (P (t + n)).im := by
    intro n
    induction n with
    | zero => intro t ht; simp
    | succ n ih =>
      intro t ht
      have h1 := ih t ht
      have h2 := hstep (t + n) (by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith)
      push_cast
      rw [← add_assoc]
      linarith
  have hcpt : IsCompact (Icc t2 (t2 + 1)) := isCompact_Icc
  have hcont : ContinuousOn (fun t => (P t).im) (Icc t2 (t2 + 1)) :=
    Complex.continuous_im.comp_continuousOn
      (hP.mono (fun t ht => le_trans (ht2 t2 le_rfl).2 ht.1))
  obtain ⟨m, hm⟩ := hcpt.bddBelow_image hcont
  rw [Filter.tendsto_atTop]
  intro B
  set K : ℝ := 2 * (max (B - m) 0) / Δ with hK
  have hK0 : 0 ≤ K := div_nonneg (mul_nonneg two_pos.le (le_max_right _ _)) hΔ.le
  refine eventually_atTop.2 ⟨t2 + 1 + K + 1, fun t ht => ?_⟩
  set n : ℕ := ⌊t - t2⌋₊ with hn
  have hnle : (n : ℝ) ≤ t - t2 := Nat.floor_le (by linarith)
  have hnge : t - t2 < n + 1 := Nat.lt_floor_add_one (t - t2)
  have hs : t2 ≤ t - n := by linarith
  have hs1 : t - n ≤ t2 + 1 := by linarith
  have h1 := hiter n (t - n) hs
  have h2 : m ≤ (P (t - n)).im := hm ⟨t - n, ⟨hs, hs1⟩, rfl⟩
  have h3 : (t - n) + n = t := by ring
  rw [h3] at h1
  have h4 : K ≤ n := by linarith
  have h5 : K * (Δ / 2) = max (B - m) 0 := by rw [hK]; field_simp
  have h6 : K * (Δ / 2) ≤ n * (Δ / 2) := mul_le_mul_of_nonneg_right h4 (by positivity)
  have h8 : B - m ≤ max (B - m) 0 := le_max_left _ _
  linarith

/-- `Re P(t) = log ‖p(t)‖ → -∞` for a logarithm `P` of a path tending to `0`. -/
theorem tendsto_re_atBot {p P : ℝ → ℂ} {t0 : ℝ} (hexp : ∀ t ≥ t0, Complex.exp (P t) = p t)
    (hlim : Tendsto p atTop (𝓝 0)) : Tendsto (fun t => (P t).re) atTop atBot := by
  have hn : Tendsto (fun t => ‖p t‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using hlim.norm, ?_⟩
    filter_upwards [eventually_ge_atTop t0] with t ht
    rw [← hexp t ht]; exact norm_pos_iff.2 (Complex.exp_ne_zero _)
  refine (Real.tendsto_log_nhdsGT_zero.comp hn).congr' ?_
  filter_upwards [eventually_ge_atTop t0] with t ht
  simp only [Function.comp_apply]
  rw [← hexp t ht, Complex.norm_exp, Real.log_exp]

/-- The case `Δ < 0` of `tendsto_im_atTop_of_increment`: `Im P(t) → -∞`. -/
theorem tendsto_im_atBot_of_increment {P : ℝ → ℂ} {t0 : ℝ} (hP : ContinuousOn P (Ici t0)) {Δ : ℝ}
    (hΔ : Δ < 0) (hinc : Tendsto (fun t => P (t + 1) - P t) atTop (𝓝 (Δ * I))) :
    Tendsto (fun t => (P t).im) atTop atBot := by
  have h := tendsto_im_atTop_of_increment (P := fun t => -P t) (t0 := t0) hP.neg (Δ := -Δ)
    (by linarith) (by
      have := hinc.neg
      refine this.congr' (Eventually.of_forall fun t => ?_) |>.trans_eq ?_ <;> [(simp; ring); simp])
  simpa using tendsto_neg_atTop_iff.1 (by simpa using h)

end
end MLC.Quadratic
