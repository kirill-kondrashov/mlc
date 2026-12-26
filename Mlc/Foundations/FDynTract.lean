import Mathlib

/-!
# The tract inequality

Let `W` be open, `Φ` holomorphic on `W` with `|Φ| = e^G`, `G ≥ 0` continuous, and `G = 0` at the frontier points of `W` in the disc. Then
`G(x)`, `x ∈ W`, is at most the mean of `1_W G` on each circle about `x` (`le_circleAverage`). Integration over the radius gives the
**tract inequality** (`tract_le`): if `G ≤ S` on `W ∩ B(x, r)`, then `G(x) ≤ (area (W ∩ B(x, r)) / π r²) S`.

The proof uses the maximum principle for `Φ e^{-P}`, `P` a polynomial with `Re P` close to `1_W G` on the circle: no subharmonic functions.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- Trigonometric polynomials are dense: a continuous real function on the circle is close to the real part of a polynomial. -/
theorem exists_poly_near (u : C(AddCircle (2 * π), ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ, ∀ t : ℝ, |(P.eval (exp (t * I))).re - u (t : AddCircle (2 * π))| < ε := by
  have : Fact (0 < 2 * π) := ⟨by positivity⟩
  let U : C(AddCircle (2 * π), ℂ) := ⟨fun x => (u x : ℂ), by fun_prop⟩
  have hU : U ∈ (Submodule.span ℂ (range (@fourier (2 * π)))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨T, hT, hd⟩ := Metric.mem_closure_iff.1 hU ε hε
  have key : ∀ a : ℂ, ∃ P : Polynomial ℂ, ∀ t : ℝ, (P.eval (exp (t * I))).re = (a * T (t : AddCircle (2 * π))).re := by
    clear hd
    induction hT using Submodule.span_induction with
    | mem x hx =>
      intro a
      obtain ⟨n, rfl⟩ := hx
      have e : ∀ t : ℝ, fourier n (t : AddCircle (2 * π)) = exp (n * (t * I)) := fun t => by
        rw [fourier_coe_apply]; congr 1; push_cast; field_simp
      rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
      · refine ⟨Polynomial.C a * Polynomial.X ^ k, fun t => ?_⟩
        rw [e, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← exp_nat_mul]; norm_num
      · refine ⟨Polynomial.C ((starRingEnd ℂ) a) * Polynomial.X ^ k, fun t => ?_⟩
        rw [e, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← exp_nat_mul,
          ← conj_re (a * _), map_mul, ← exp_conj]
        congr 3; simp
    | zero => exact fun a => ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      intro a
      obtain ⟨P, hP⟩ := hx a; obtain ⟨Q, hQ⟩ := hy a
      exact ⟨P + Q, fun t => by simp only [Polynomial.eval_add, add_re, hP, hQ, ContinuousMap.add_apply, mul_add]⟩
    | smul b x _ hx =>
      intro a
      obtain ⟨P, hP⟩ := hx (a * b)
      exact ⟨P, fun t => by rw [hP, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]⟩
  obtain ⟨P, hP⟩ := key 1
  simp only [one_mul] at hP
  refine ⟨P, fun t => ?_⟩
  rw [hP]
  have h1 := (ContinuousMap.norm_coe_le_norm (U - T) (t : AddCircle (2 * π)))
  have h2 : ‖U - T‖ < ε := by rwa [← dist_eq_norm]
  have h3 := abs_re_le_norm ((U - T) (t : AddCircle (2 * π)))
  have h4 : ((U - T) (t : AddCircle (2 * π))).re = u t - (T (t : AddCircle (2 * π))).re := by simp [U]
  rw [h4, abs_sub_comm] at h3; linarith

/-- R2 on a circle: `G` at a point of a component `W` is at most the circle mean of `G` on `W`. -/
theorem le_circleAverage {Φ : ℂ → ℂ} {G : ℂ → ℝ} {W : Set ℂ} {x : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hW : IsOpen W) (hx : x ∈ W)
    (hG : Continuous G) (h0 : ∀ y, 0 ≤ G y) (hΦ : DifferentiableOn ℂ Φ W) (hlog : ∀ y ∈ W, ‖Φ y‖ = Real.exp (G y))
    (hfr : ∀ y ∈ closure W, y ∈ closedBall x ρ → y ∉ W → G y = 0) (hv : ContinuousOn (W.indicator G) (sphere x ρ)) :
    G x ≤ Real.circleAverage (W.indicator G) x ρ := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε = δ := ⟨δ / 2, by positivity, by ring⟩
  have hε3 : 0 < ε / 3 := by positivity
  -- the boundary values on the circle
  let γ : C(AddCircle (2 * π), ℂ) := ⟨fun s => x + ρ * (AddCircle.toCircle s : ℂ), by fun_prop⟩
  have hγt : ∀ t : ℝ, γ (t : AddCircle (2 * π)) = circleMap x ρ t := fun t => by
    show x + ρ * (AddCircle.toCircle (t : AddCircle (2 * π)) : ℂ) = _
    rw [AddCircle.toCircle_apply_mk, circleMap]; congr 2; simp
  have hγs : ∀ s, γ s ∈ sphere x ρ := fun s => by simp [γ, abs_of_pos hρ]
  let u : C(AddCircle (2 * π), ℝ) := ⟨fun s => W.indicator G (γ s) + ε / 3, (hv.comp_continuous γ.continuous hγs).add continuous_const⟩
  obtain ⟨P, hP⟩ := exists_poly_near u hε3
  let Q : ℂ → ℂ := fun y => P.eval ((y - x) / ρ)
  have hQd : Differentiable ℂ Q := by unfold Q; fun_prop
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hQc : ∀ t : ℝ, |(Q (circleMap x ρ t)).re - (W.indicator G (circleMap x ρ t) + ε / 3)| < ε / 3 := fun t => by
    have := hP t
    have e : (circleMap x ρ t - x) / ρ = exp (t * I) := by rw [circleMap]; field_simp; ring
    simp only [Q, e]
    have e2 : u (t : AddCircle (2 * π)) = W.indicator G (circleMap x ρ t) + ε / 3 := by show W.indicator G (γ _) + _ = _; rw [hγt]
    rwa [e2] at this
  have hsph : ∀ y ∈ sphere x ρ, W.indicator G y < (Q y).re ∧ (Q y).re < W.indicator G y + ε := fun y hy => by
    obtain ⟨t, -, rfl⟩ : y ∈ circleMap x ρ '' Set.Ioc 0 (2 * π) := by rw [image_circleMap_Ioc, abs_of_pos hρ]; exact hy
    have := abs_lt.1 (hQc t); constructor <;> linarith [this.1, this.2]
  have hind : ∀ y, 0 ≤ W.indicator G y := fun y => indicator_nonneg (fun y _ => h0 y) y
  have hQ0 : ∀ y ∈ closedBall x ρ, 0 ≤ (Q y).re := fun y hy => by
    have h1 : ‖Complex.exp (-Q y)‖ ≤ 1 := norm_le_of_forall_mem_frontier_norm_le (U := ball x ρ) (f := fun y => Complex.exp (-Q y)) isBounded_ball
      (by fun_prop : Differentiable ℂ fun y => Complex.exp (-Q y)).diffContOnCl (fun z hz => by
        rw [frontier_ball x hρ.ne'] at hz
        rw [Complex.norm_exp]; exact Real.exp_le_one_iff.2 (by simp only [neg_re]; linarith [(hsph z hz).1, hind z]))
      (by rwa [closure_ball x hρ.ne'])
    rw [Complex.norm_exp, Real.exp_le_one_iff, neg_re] at h1; linarith
  -- the maximum principle
  have hmax : G x ≤ (Q x).re + ε := by
    by_contra hcon
    push Not at hcon
    set V := W ∩ ball x ρ ∩ {y | ε < G y} with hVd
    have hxV : x ∈ V := ⟨⟨hx, mem_ball_self hρ⟩, by show ε < G x; linarith [hQ0 x (mem_closedBall_self hρ.le)]⟩
    have hVo : IsOpen V := (hW.inter isOpen_ball).inter (isOpen_lt continuous_const hG)
    have hcl : closure V ⊆ {y | y ∈ W ∧ y ∈ closedBall x ρ ∧ ε ≤ G y} := fun y hy => by
      have h1 : y ∈ closedBall x ρ := closure_ball_subset_closedBall (closure_mono (fun z (h : z ∈ V) => h.1.2) hy)
      have h2 : ε ≤ G y := closure_minimal (t := {y | ε ≤ G y}) (fun z (h : z ∈ V) => le_of_lt (show ε < G z from h.2)) (isClosed_le continuous_const hG) hy
      refine ⟨?_, h1, h2⟩
      by_contra h3
      linarith [hfr y (closure_mono (fun z (h : z ∈ V) => h.1.1) hy) h1 h3]
    have hd : DifferentiableOn ℂ (fun y => Φ y * Complex.exp (-Q y)) W := hΦ.mul (by fun_prop : Differentiable ℂ fun y => Complex.exp (-Q y)).differentiableOn
    have hn : ∀ y ∈ W, ‖Φ y * Complex.exp (-Q y)‖ = Real.exp (G y - (Q y).re) := fun y hy => by
      rw [norm_mul, hlog y hy, Complex.norm_exp, neg_re, ← Real.exp_add]; rfl
    have h1 := norm_le_of_forall_mem_frontier_norm_le (U := V) (C := Real.exp ε) (isBounded_ball.subset fun _ h => h.1.2)
      ⟨hd.mono fun _ h => h.1.1, hd.continuousOn.mono fun _ h => (hcl h).1⟩ (fun y hy => by
        rw [hVo.frontier_eq] at hy
        obtain ⟨g1, g2, g3⟩ := hcl hy.1
        rw [hn y g1, Real.exp_le_exp]
        by_cases hb : y ∈ ball x ρ
        · have : G y ≤ ε := by by_contra h; push Not at h; exact hy.2 ⟨⟨g1, hb⟩, h⟩
          linarith [hQ0 y g2]
        · have hs : y ∈ sphere x ρ := by rw [← closedBall_sdiff_ball]; exact ⟨g2, hb⟩
          have := (hsph y hs).1
          rw [indicator_of_mem g1] at this; linarith) (subset_closure hxV)
    rw [hn x hx, Real.exp_le_exp] at h1
    linarith
  -- the mean of `Re Q`
  have hci : CircleIntegrable (W.indicator G) x ρ := (by rwa [abs_of_pos hρ] : ContinuousOn (W.indicator G) (sphere x |ρ|)).circleIntegrable'
  have hQi : CircleIntegrable Q x ρ := hQd.continuous.continuousOn.circleIntegrable hρ.le
  have hre : Real.circleAverage (fun y => (Q y).re) x ρ = (Q x).re := by
    have h1 := (hQd.diffContOnCl (s := ball x |ρ|)).circleAverage
    rw [← h1]
    simp only [Real.circleAverage_def, Complex.smul_re, smul_eq_mul]
    congr 1
    exact (Complex.reCLM.intervalIntegral_comp_comm hQi)
  have hmean : (Q x).re ≤ Real.circleAverage (W.indicator G) x ρ + ε := by
    rw [← hre, ← Real.circleAverage_const ε x ρ, ← Real.circleAverage_add hci (circleIntegrable_const ε x ρ)]
    refine Real.circleAverage_mono ((Complex.continuous_re.comp hQd.continuous).continuousOn.circleIntegrable hρ.le)
      (hci.add (circleIntegrable_const ε x ρ)) fun y hy => ?_
    rw [abs_of_pos hρ] at hy
    exact (hsph y hy).2.le
  linarith

/-- The indicator of `G` on `W` is continuous where `G` vanishes on the frontier. -/
lemma continuousOn_indicator_of_frontier {G : ℂ → ℝ} {W s : Set ℂ} (hW : IsOpen W) (hG : Continuous G)
    (hfr : ∀ y ∈ closure W, y ∈ s → y ∉ W → G y = 0) : ContinuousOn (W.indicator G) s := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  by_cases h1 : y ∈ W
  · exact hG.continuousAt.congr (by filter_upwards [hW.mem_nhds h1] with z hz; rw [indicator_of_mem hz])
  by_cases h2 : y ∈ closure W
  · have h3 := hfr y h2 hy h1
    rw [ContinuousAt, indicator_of_notMem h1]
    refine squeeze_zero_norm (a := fun z => ‖G z‖) (fun z => norm_indicator_le_norm_self G z) ?_
    have := hG.norm.tendsto y
    rwa [h3, norm_zero] at this
  · exact continuousAt_const.congr (f := fun _ => (0 : ℝ)) (by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h2] with z hz
      rw [indicator_of_notMem fun h => hz (subset_closure h)])

/-- Comparison of two integrals over a disc from the circles about its centre. -/
lemma lintegral_ball_mono_of_circles {f g : ℂ → ENNReal} (hf : Measurable f) (hg : Measurable g) (x : ℂ) (r : ℝ)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < r → ∫⁻ t in Ioo (-π) π, f (circleMap x ρ t) ≤ ∫⁻ t in Ioo (-π) π, g (circleMap x ρ t)) :
    ∫⁻ y in ball x r, f y ≤ ∫⁻ y in ball x r, g y := by
  have key : ∀ F : ℂ → ENNReal, Measurable F → ∫⁻ y in ball x r, F y =
      ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ * ∫⁻ t in Ioo (-π) π, (ball x r).indicator F (circleMap x ρ t) := by
    intro F hF
    have hF' : Measurable ((ball x r).indicator F) := hF.indicator measurableSet_ball
    have e : ∀ p : ℝ × ℝ, x + Complex.polarCoord.symm p = circleMap x p.1 p.2 := fun p => by
      rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; push_cast; ring
    have hcm : Measurable fun p : ℝ × ℝ => circleMap x p.1 p.2 := by unfold circleMap; fun_prop
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self _ x, ← Complex.lintegral_comp_polarCoord_symm]
    simp only [e, smul_eq_mul]
    rw [show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-π) π from polarCoord_target, Measure.volume_eq_prod,
      setLIntegral_prod _ (by fun_prop)]
    refine lintegral_congr fun ρ => ?_
    have hm : Measurable fun t => (ball x r).indicator F (circleMap x ρ t) := hF'.comp (continuous_circleMap x ρ).measurable
    exact lintegral_const_mul (ENNReal.ofReal ρ) hm
  rw [key f hf, key g hg]
  refine setLIntegral_mono' measurableSet_Ioi fun ρ hρ => mul_le_mul_right ?_ _
  have hρ : 0 < ρ := hρ
  have hd : ∀ t, dist (circleMap x ρ t) x = ρ := fun t => by
    have := circleMap_mem_sphere x hρ.le t; exact this
  by_cases hr : ρ < r
  · have : ∀ (F : ℂ → ENNReal) (t : ℝ), (ball x r).indicator F (circleMap x ρ t) = F (circleMap x ρ t) := fun F t =>
      indicator_of_mem (by rw [mem_ball, hd]; exact hr) F
    simp only [this]; exact h ρ hρ hr
  · have : ∀ (F : ℂ → ENNReal) (t : ℝ), (ball x r).indicator F (circleMap x ρ t) = 0 := fun F t =>
      indicator_of_notMem (by rw [mem_ball, hd]; exact hr) F
    simp only [this]; exact le_rfl

/-- **The tract inequality**: `G(x) ≤ (area (W ∩ B(x, r)) / π r²) · S` if `G ≤ S` on `W ∩ B(x, r)`. -/
theorem tract_le {Φ : ℂ → ℂ} {G : ℂ → ℝ} {W : Set ℂ} {x : ℂ} {r S : ℝ} (hr : 0 < r) (hW : IsOpen W) (hx : x ∈ W)
    (hG : Continuous G) (h0 : ∀ y, 0 ≤ G y) (hΦ : DifferentiableOn ℂ Φ W) (hlog : ∀ y ∈ W, ‖Φ y‖ = Real.exp (G y))
    (hfr : ∀ y ∈ closure W, y ∈ closedBall x r → y ∉ W → G y = 0) (hS : ∀ y ∈ W, y ∈ ball x r → G y ≤ S) :
    G x ≤ volume.real (W ∩ ball x r) / (π * r ^ 2) * S := by
  have hS0 : 0 ≤ S := (h0 x).trans (hS x hx (mem_ball_self hr))
  have hv0 : ∀ y, 0 ≤ W.indicator G y := indicator_nonneg fun y _ => h0 y
  have hvm : Measurable (W.indicator G) := hG.measurable.indicator hW.measurableSet
  have h1 : ∫⁻ _ in ball x r, ENNReal.ofReal (G x) ≤ ∫⁻ y in ball x r, ENNReal.ofReal (W.indicator G y) := by
    refine lintegral_ball_mono_of_circles measurable_const (by fun_prop) x r fun ρ hρ hρr => ?_
    have hfr' : ∀ y ∈ closure W, y ∈ closedBall x ρ → y ∉ W → G y = 0 := fun y h1 h2 =>
      hfr y h1 (closedBall_subset_closedBall hρr.le h2)
    have hv : ContinuousOn (W.indicator G) (sphere x ρ) :=
      continuousOn_indicator_of_frontier hW hG fun y h1 h2 => hfr' y h1 (sphere_subset_closedBall h2)
    have hvc : Continuous fun t => W.indicator G (circleMap x ρ t) :=
      hv.comp_continuous (continuous_circleMap x ρ) (circleMap_mem_sphere x hρ.le)
    have hav := le_circleAverage hρ hW hx hG h0 hΦ hlog hfr' hv
    have hpi := Real.pi_pos
    rw [Real.circleAverage_eq_integral_add (-π)] at hav
    have hav' : 2 * π * G x ≤ ∫ t in (-π)..π, W.indicator G (circleMap x ρ t) := by
      have e : ∫ t in (0 : ℝ)..2 * π, W.indicator G (circleMap x ρ (t + -π)) = ∫ t in (-π)..π, W.indicator G (circleMap x ρ t) := by
        rw [intervalIntegral.integral_comp_add_right (fun t => W.indicator G (circleMap x ρ t)) (-π)]; congr 1 <;> ring
      rw [e, smul_eq_mul, inv_mul_eq_div, le_div_iff₀ (by positivity)] at hav
      linarith
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo] at hav'
    rw [← ofReal_integral_eq_lintegral_ofReal ((hvc.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self)
      (Eventually.of_forall fun t => hv0 _), setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (h0 x)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h2 : ∫⁻ y in ball x r, ENNReal.ofReal (W.indicator G y) ≤ ENNReal.ofReal S * volume (W ∩ ball x r) := by
    calc ∫⁻ y in ball x r, ENNReal.ofReal (W.indicator G y) ≤ ∫⁻ y in ball x r, W.indicator (fun _ => ENNReal.ofReal S) y := by
          refine setLIntegral_mono' measurableSet_ball fun y hy => ?_
          by_cases h : y ∈ W
          · rw [indicator_of_mem h, indicator_of_mem h]; exact ENNReal.ofReal_le_ofReal (hS y h hy)
          · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
      _ = _ := by rw [lintegral_indicator_const hW.measurableSet, Measure.restrict_apply hW.measurableSet]
  have h3 := h1.trans h2
  have hfin : volume (W ∩ ball x r) ≠ ⊤ := ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) h3
  have h5 : volume.real (ball x r) = π * r ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]; simp; ring
  rw [setLIntegral_const, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 x), ENNReal.toReal_ofReal hS0] at h4
  change G x * volume.real (ball x r) ≤ S * volume.real (W ∩ ball x r) at h4
  rw [h5] at h4
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

end

end MLC.Quadratic
