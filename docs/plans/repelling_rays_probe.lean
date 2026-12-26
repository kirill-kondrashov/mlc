import Mathlib
open Complex Filter Topology Set Metric
open scoped Real
/-!
Probe for step R2 of `repelling_rays.md`; not a part of the build. Check: `lake env lean docs/plans/repelling_rays_probe.lean`.
Start `Mlc/Foundations/FDynTract.lean` from it.
-/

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
