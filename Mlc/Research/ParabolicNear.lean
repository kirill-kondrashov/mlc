import Mlc.Research.PostCritical
import Mlc.Research.PrimitivePoints
import Mlc.Research.SatelliteRoot
import Mlc.Foundations.FDynRayParam

/-!
# Parameters near a primitive root

Let `z₀` have the exact period `n` and the multiplier `1` for `f_{c₀}`.

* `exists_root_near`: arbitrarily near `c₀` there are `c` such that `f_c` has a point of the period `n` near `z₀` whose multiplier is a primitive `q`-th root of
  unity, `q ≥ 2`. The parameters with a fixed point of `f_c^n` of the multiplier `w` are the zeros of a polynomial that depends continuously on `w`.
* **`exists_all_repelling`**: arbitrarily near `c₀` there are `c ∈ M` such that all fixed points of `f_c^n` are repelling. Near a parameter of
  `exists_root_near` the new cycle of the period `nq` is attracting for some `c`, and the other cycles are repelling (`repelling_of_inBasin`).
* **`mem_closure_compl_of_parabolic`**: `c₀` is a limit of `c ∉ M`. Otherwise the landing point of a ray at a point near `z₀` is holomorphic in a disc around
  `c₀`, and its multiplier has modulus `≥ 1` and is `1` at `c₀`.

By hand: classical facts; no source was used. No improvement on the literature.
-/

open Complex Filter Topology Set Metric Polynomial
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c₀ z₀ : ℂ} {n : ℕ}

/-- The polynomial `paraR n w` depends continuously on `(w, c)`. -/
lemma continuous_eval_paraR (n : ℕ) : Continuous fun q : ℂ × ℂ => (paraR n q.1).eval q.2 := by
  have h1 : ∀ i, Continuous fun q : ℂ × ℂ => (parGc n q.2).coeff i := fun i => by
    simp only [parGc, coeff_map, coe_evalRingHom]
    exact ((parG n).coeff i).continuous.comp continuous_snd
  have h2 : ∀ i, Continuous fun q : ℂ × ℂ => (derivative (parGc n q.2) + C (1 - q.1)).coeff i := fun i => by
    simp only [coeff_add, coeff_derivative, coeff_C]
    refine ((h1 _).mul continuous_const).add ?_
    split_ifs
    · exact continuous_const.sub continuous_fst
    · exact continuous_const
  simp only [eval_paraR, resultant]
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  simp only [sylvester, Matrix.of_apply]
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp only [Fin.addCases_left]; split_ifs; exacts [h2 _, continuous_const]
  · simp only [Fin.addCases_right]; split_ifs; exacts [h1 _, continuous_const]

/-- The multipliers near `1` are taken near `c₀`. -/
lemma exists_param_of_multiplier (hn : 1 ≤ n) (hz : (fc c₀)^[n] z₀ = z₀) (hd : deriv ((fc c₀)^[n]) z₀ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 (1 : ℂ), ∃ c, ‖c - c₀‖ < ε ∧ ∃ z, (fc c)^[n] z = z ∧ deriv ((fc c)^[n]) z = w := by
  have hf := ((finite_parabolic hn).subset (sdiff_subset (t := {c₀}))).isClosed.isOpen_compl.mem_nhds (x := c₀) fun h => h.2 rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hf
  set R := min δ ε / 2 with hR
  have hR0 : 0 < R := half_pos (lt_min hδ hε)
  have hRδ : R < δ := by have := min_le_left δ ε; linarith
  have hRε : R < ε := by have := min_le_right δ ε; linarith
  have hne : ∀ c ∈ sphere c₀ R, (paraR n 1).eval c ≠ 0 := fun c hc h => by
    have h1 : c ≠ c₀ := fun e => by rw [e, mem_sphere, dist_self] at hc; exact hR0.ne hc
    exact hball (mem_ball.2 ((mem_sphere.1 hc).trans_lt hRδ)) ⟨(eval_paraR_eq_zero_iff hn 1 c).1 h, h1⟩
  have hcont := continuous_eval_paraR n
  have hev : ∀ᶠ w in 𝓝 (1 : ℂ), ∀ c ∈ sphere c₀ R, ‖(paraR n 1).eval c - (paraR n w).eval c‖ < ‖(paraR n 1).eval c‖ := by
    refine (isCompact_sphere c₀ R).eventually_forall_of_forall_eventually fun c hc => ?_
    have h1 : Continuous fun q : ℂ × ℂ => ‖(paraR n 1).eval q.2 - (paraR n q.1).eval q.2‖ :=
      (((paraR n 1).continuous.comp continuous_snd).sub hcont).norm
    have h2 : Continuous fun q : ℂ × ℂ => ‖(paraR n 1).eval q.2‖ := ((paraR n 1).continuous.comp continuous_snd).norm
    exact h1.continuousAt.eventually_lt h2.continuousAt (by simpa using hne c hc)
  filter_upwards [hev] with w hw
  obtain ⟨c, hc, h⟩ := exists_eq_of_perturbation hR0 (g := fun c => (paraR n 1).eval c) (ε := fun c => (paraR n 1).eval c - (paraR n w).eval c)
    (fun x _ => (Polynomial.differentiable _).analyticAt x) hne ((eval_paraR_eq_zero_iff hn 1 c₀).2 ⟨z₀, hz, hd⟩)
    ((paraR n 1).continuous.sub (paraR n w).continuous).continuousOn hw
  refine ⟨c, ?_, (eval_paraR_eq_zero_iff hn w c).1 (by linear_combination h)⟩
  rw [← dist_eq_norm]; exact (mem_closedBall.1 hc).trans_lt hRε

/-- Fixed points of `f_c^n` with a multiplier near `1` are near the cycle of `z₀`. -/
lemma eventually_near_parabolic_cycle (hn : 1 ≤ n) (hz : (fc c₀)^[n] z₀ = z₀) (hd : deriv ((fc c₀)^[n]) z₀ = 1) {O : Set ℂ} (hO : IsOpen O)
    (hcyc : ∀ i, (fc c₀)^[i] z₀ ∈ O) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, 1), ∀ z, (fc q.1)^[n] z = z → deriv ((fc q.1)^[n]) z = q.2 → z ∈ O := by
  set B : ℝ := max (48 * (1 + (‖c₀‖ + 1))) (Real.exp 0 + 1) with hB
  have hev : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, 1), ∀ z ∈ closedBall (0 : ℂ) B \ O, ¬ ((fc q.1)^[n] z = z ∧ deriv ((fc q.1)^[n]) z = q.2) := by
    refine ((isCompact_closedBall _ _).diff hO).eventually_forall_of_forall_eventually fun z hzO => ?_
    have h1 : Continuous fun x : (ℂ × ℂ) × ℂ => (fc x.1.1)^[n] x.2 := (continuous_iterate_joint n).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
    have h2 : Continuous fun x : (ℂ × ℂ) × ℂ => deriv ((fc x.1.1)^[n]) x.2 := by
      have := (continuous_iterDeriv n).comp (f := fun x : (ℂ × ℂ) × ℂ => (x.1.1, x.2)) ((continuous_fst.comp continuous_fst).prodMk continuous_snd)
      refine this.congr fun x => ?_
      simp only [Function.comp_apply, iterDeriv]
      exact (MLC.Foundations.Form.deriv_iterate_fc _ _ _).symm
    have hcl : IsClosed {x : (ℂ × ℂ) × ℂ | (fc x.1.1)^[n] x.2 = x.2 ∧ deriv ((fc x.1.1)^[n]) x.2 = x.1.2} :=
      (isClosed_eq h1 continuous_snd).inter (isClosed_eq h2 (continuous_snd.comp continuous_fst))
    refine hcl.isOpen_compl.mem_nhds fun h => hzO.2 ?_
    obtain ⟨i, hi⟩ := parabolic_same_cycle hn hz hd h.1 h.2
    have h1 := hcyc i
    rwa [hi] at h1
  have hc : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, 1), ‖q.1‖ < ‖c₀‖ + 1 := (continuous_fst.norm.tendsto _).eventually_lt_const (by simp)
  filter_upwards [hev, hc] with q h1 h2 z h3 h4
  by_contra h5
  refine h1 z ⟨mem_closedBall_zero_iff.2 ?_, h5⟩ ⟨h3, h4⟩
  have h6 : green_function q.1 z ≤ 0 := by
    have h7 := green_iterate q.1 n z
    rw [h3] at h7
    have h8 : (2 : ℝ) ≤ 2 ^ n := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    nlinarith [green_function_nonneg q.1 z]
  refine (norm_le_of_green_le q.1 h6).trans (max_le_max ?_ le_rfl)
  gcongr

/-- **Points of the period `n` near `z₀` whose multiplier is a root of unity.** -/
theorem exists_root_near (hn : 1 ≤ n) (hz : (fc c₀)^[n] z₀ = z₀) (hd : deriv ((fc c₀)^[n]) z₀ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c y q, ‖c - c₀‖ < ε ∧ ‖y - z₀‖ < ε ∧ 2 ≤ q ∧ (fc c)^[n] y = y ∧ IsPrimitiveRoot (deriv ((fc c)^[n]) y) q := by
  -- a neighbourhood of the cycle with an image near `z₀`
  have hW : ∀ i, ∃ j, (fc c₀)^[j] ((fc c₀)^[i] z₀) = z₀ := fun i => by
    refine ⟨n * i - i, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hn), Function.iterate_mul]
    exact Function.iterate_fixed hz i
  have key : ∀ i, ∃ δ > 0, ∃ O : Set ℂ, IsOpen O ∧ (fc c₀)^[i] z₀ ∈ O ∧ ∃ j, ∀ c, ‖c - c₀‖ < δ → ∀ x ∈ O, ‖(fc c)^[j] x - z₀‖ < ε := by
    intro i
    obtain ⟨j, hj⟩ := hW i
    have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, (fc c₀)^[i] z₀), ‖(fc q.1)^[j] q.2 - z₀‖ < ε := by
      refine (((continuous_iterate_joint j).sub continuous_const).norm.tendsto _).eventually_lt_const ?_
      show ‖(fc c₀)^[j] ((fc c₀)^[i] z₀) - z₀‖ < ε
      rwa [hj, sub_self, norm_zero]
    obtain ⟨s, hs, t, ht, hst⟩ := Filter.eventually_prod_iff.1 (by rwa [nhds_prod_eq] at h1)
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 hs
    obtain ⟨O, hO, h3, h4⟩ := _root_.eventually_nhds_iff.1 ht
    exact ⟨δ, hδ, O, h3, h4, j, fun c hc x hx => hst (h2 (by rwa [dist_eq_norm])) (hO x hx)⟩
  choose δ hδ O hO hmem j hj using key
  obtain ⟨δ₀, hδ₀, hδi⟩ : ∃ δ₀ > 0, ∀ i < n, δ₀ ≤ δ i := by
    have : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.2 hn⟩
    exact ⟨(Finset.range n).inf' this δ, (Finset.lt_inf'_iff _).2 fun i _ => hδ i, fun i hi => Finset.inf'_le _ (Finset.mem_range.2 hi)⟩
  have hnear := eventually_near_parabolic_cycle hn hz hd (O := ⋃ i ∈ Finset.range n, O i) (isOpen_biUnion fun i _ => hO i) fun i => by
    have h1 : (fc c₀)^[i] z₀ = (fc c₀)^[i % n] z₀ := by
      conv_lhs => rw [← Nat.mod_add_div i n, Function.iterate_add_apply, Function.iterate_mul, Function.iterate_fixed hz]
    rw [h1]
    exact mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt i hn))) (hmem _)
  obtain ⟨p, hp, p', hp', hpp⟩ := Filter.eventually_prod_iff.1 (by rwa [nhds_prod_eq] at hnear)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 hp
  have hroot : Tendsto (fun q : ℕ => exp (2 * π * I / q)) atTop (𝓝 1) := by
    have h3 : Tendsto (fun q : ℕ => (2 * π * I / q : ℂ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto 0).comp h3
  obtain ⟨q, ⟨h4, h5⟩, hq⟩ := ((hroot.eventually ((exists_param_of_multiplier hn hz hd (lt_min (lt_min hη hε) hδ₀)).and hp')).and (eventually_ge_atTop 2)).exists
  obtain ⟨c, hc, z, hz1, hz2⟩ := h4
  have hc1 := hc.trans_le (min_le_left _ _)
  have hzO := hpp (h2 (by rw [dist_eq_norm]; exact hc1.trans_le (min_le_left _ _))) h5 z hz1 hz2
  simp only [mem_iUnion, Finset.mem_range] at hzO
  obtain ⟨i, hi, hzi⟩ := hzO
  have hpr : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q := by rw [hz2]; exact Complex.isPrimitiveRoot_exp q (by omega)
  refine ⟨c, (fc c)^[j i] z, q, hc1.trans_le (min_le_right _ _), hj i c (hc.trans_le ((min_le_right _ _).trans (hδi i hi))) z hzi, hq, iterate_cycle hz1 _, ?_⟩
  rwa [deriv_iterate_cycle hn hz1 (hpr.ne_zero (by omega))]

/-- **All fixed points of `f_c^n` are repelling for some `c ∈ M` near `c₀`.** -/
theorem exists_all_repelling (hn : 1 ≤ n) (hmin : Function.minimalPeriod (fc c₀) z₀ = n) (hd : deriv ((fc c₀)^[n]) z₀ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ MandelbrotSet, ‖c - c₀‖ < ε ∧ ∀ p, (fc c)^[n] p = p → 1 < ‖deriv ((fc c)^[n]) p‖ := by
  have hz : (fc c₀)^[n] z₀ = z₀ := by rw [← hmin]; exact Function.iterate_minimalPeriod
  obtain ⟨R, hR, r, T, -⟩ := exists_twoPts hn hmin hd
  obtain ⟨c', y, q, hc', hy, hq, hyf, hroot⟩ := exists_root_near hn hz hd (lt_min (lt_min hR T.r_pos) (half_pos hε))
  have hymin := T.period hn (by rw [mem_ball, dist_eq_norm]; exact hc'.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    (hy.trans_le ((min_le_left _ _).trans (min_le_left _ _))) hyf
  obtain ⟨ζ, μ, r', R', S⟩ := exists_satellite hn hq hymin hroot
  have hopen : ∀ᶠ w in 𝓝 (1 : ℂ), ∃ c ∈ ball c' (min r' (ε / 2)), μ c = w := by
    have hO : ball c' (min r' (ε / 2)) ∈ 𝓝 c' := ball_mem_nhds _ (lt_min S.r_pos (half_pos hε))
    rcases (S.mu_analytic c' (mem_ball_self S.r_pos)).eventually_constant_or_nhds_le_map_nhds with h | h
    · exfalso
      have h1 : ∀ᶠ c in 𝓝[≠] c', c ∈ ball c' r' ∧ c ≠ c' ∧ μ c = μ c' :=
        (Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds c' S.r_pos)).and (eventually_mem_nhdsWithin.and (h.filter_mono nhdsWithin_le_nhds))
      obtain ⟨c, h2, h3, h4⟩ := h1.exists
      exact S.mu_ne c h2 h3 (h4.trans S.mu_self)
    · rw [S.mu_self] at h
      exact h (image_mem_map hO)
  have hlim : Tendsto (fun t : ℝ => ((1 - t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun t : ℝ => ((1 - t : ℝ) : ℂ) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨t, ⟨⟨c, hc, hcμ⟩, ht1⟩, ht0⟩ := ((hlim.eventually hopen).and
    ((eventually_lt_nhds (zero_lt_one' ℝ)).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin |>.exists
  have ht0 : 0 < t := ht0
  have hcr : c ∈ ball c' r' := ball_subset_ball (min_le_left _ _) hc
  have hne : c ≠ c' := fun e => by
    rw [e, S.mu_self] at hcμ
    have : (1 : ℝ) = 1 - t := by exact_mod_cast hcμ
    linarith
  obtain ⟨x, hx⟩ := S.exists_pt c hcr hne
  have hxm := S.period c hcr hne x hx
  have hxd := S.multiplier c hcr hne x hx
  have hN : 1 ≤ n * q := Nat.mul_pos hn (by omega)
  have hlt : ‖deriv ((fc c)^[n * q]) x‖ < 1 := by
    rw [hxd, hcμ, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
  refine ⟨c, mem_mandelbrot_of_attracting hN hx.2.1 hlt, ?_, fun p hp => repelling_of_inBasin hN (inBasin_of_attracting hx.2.1 hlt) hn hp fun i hi => ?_⟩
  · have h1 := (mem_ball.1 hc).trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_le_norm_sub_add_norm_sub c c' c₀
    have h3 := hc'.trans_le (min_le_right _ _)
    linarith
  · have h1 : (fc c)^[n] x = x := by
      have h2 : (fc c)^[n * q * i - i] ((fc c)^[i] x) = x := by
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hN), Function.iterate_mul]
        exact Function.iterate_fixed hx.2.1 i
      rw [hi] at h2
      rw [← h2]; exact iterate_cycle hp _
    have h2 := Function.IsPeriodicPt.minimalPeriod_dvd (f := fc c) h1
    rw [hxm] at h2
    have := Nat.le_of_dvd hn h2
    nlinarith

/-- **A primitive root is a limit of parameters off `M`.** -/
theorem mem_closure_compl_of_parabolic (hn : 1 ≤ n) (hmin : Function.minimalPeriod (fc c₀) z₀ = n) (hd : deriv ((fc c₀)^[n]) z₀ = 1) :
    c₀ ∈ closure (MandelbrotSet : Set ℂ)ᶜ := by
  by_contra hcl
  have hint : (MandelbrotSet : Set ℂ) ∈ 𝓝 c₀ := by
    rw [closure_compl, mem_compl_iff, not_not] at hcl; exact mem_interior_iff_mem_nhds.1 hcl
  obtain ⟨R, hR, r, T, hnear⟩ := exists_twoPts hn hmin hd
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 ((show ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet from hint).and
    ((show ∀ᶠ c in 𝓝 c₀, c ∈ ball c₀ r from ball_mem_nhds c₀ T.r_pos).and (hnear (R / 2) (half_pos hR))))
  obtain ⟨c₁, hc₁, hc₁ρ, hrep⟩ := exists_all_repelling hn hmin hd hρ
  have hz : (fc c₀)^[n] z₀ = z₀ := by rw [← hmin]; exact Function.iterate_minimalPeriod
  have hne : c₁ ≠ c₀ := fun e => by
    have := hrep z₀ (e ▸ hz); rw [e, hd, norm_one] at this; exact lt_irrefl _ this
  have hc₁b : c₁ ∈ ball c₀ ρ := by rwa [mem_ball, dist_eq_norm]
  obtain ⟨y, y', -, hy⟩ := T.two c₁ (hball c₁ hc₁b).2.1 hne
  obtain ⟨hyR, hyf⟩ := (hy y).2 (Or.inl rfl)
  have hyr := hrep y hyf
  obtain ⟨θ, m, hm, ⟨j, hj⟩, hl⟩ := exists_ray_lands_of_repelling hc₁ hyf hyr
  obtain ⟨g, hgA, hgM⟩ := exists_landing_family (θ := θ) hρ fun j s hs h => paraRay_mem hs (hball _ h).1
  -- `g` is a fixed point of `f_c^n`
  obtain ⟨ξ, hξ0, hξa, hξf⟩ := exists_cycle_continuation hyf fun h => by rw [h, norm_one] at hyr; exact lt_irrefl _ hyr
  have hN : 1 ≤ n * m := Nat.mul_pos hn hm
  obtain ⟨l, hl'⟩ := exists_period_mul (θ := θ) ⟨j, hj⟩ n
  have hNθ : ∃ l : ℤ, (2 : ℝ) ^ (n * m) * θ = θ + l := ⟨l, by rw [mul_comm n m]; exact hl'⟩
  have hev : ∀ᶠ c in 𝓝 c₁, (fc c)^[n] (g c) = g c := by
    have h1 := lands_eventually hc₁ hξa.continuousAt hN hNθ
      (by rw [hξ0, norm_deriv_iterate_mul hyf, norm_pow]; exact one_lt_pow₀ hyr (by omega))
      (hξf.mono fun c hc => by rw [Function.iterate_mul]; exact Function.iterate_fixed hc m) (hξ0 ▸ hl)
    filter_upwards [h1, hξf, isOpen_ball.mem_nhds hc₁b] with c h2 h3 h4
    rw [hgM c h4 (hball c h4).1 _ (h2 (hball c h4).1), h3]
  have hfix : ∀ c ∈ ball c₀ ρ, (fc c)^[n] (g c) = g c := by
    have hA : AnalyticOnNhd ℂ (fun c => (fc c)^[n] (g c)) (ball c₀ ρ) := fun c hc =>
      ((contDiff_iterate_joint n).contDiffAt.analyticAt (x := (c, g c))).comp₂ analyticAt_id (hgA c hc)
    exact hA.eqOn_of_preconnected_of_eventuallyEq hgA (convex_ball _ _).isPreconnected hc₁b hev
  -- it stays near `z₀`
  have hsub : ball c₀ ρ ⊆ {c | ‖g c - z₀‖ < R} := by
    have hcont : ContinuousOn (fun c => ‖g c - z₀‖) (ball c₀ ρ) := (hgA.continuousOn.sub continuousOn_const).norm
    have hu := hcont.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := R / 2))
    have hv := hcont.isOpen_inter_preimage isOpen_ball (isOpen_Ioi (a := R / 2))
    have hkey : ∀ c ∈ ball c₀ ρ, ‖g c - z₀‖ < R → ‖g c - z₀‖ < R / 2 := fun c hc h => (hball c hc).2.2 _ h (hfix c hc)
    have hg1 : g c₁ = y := hgM c₁ hc₁b hc₁ y hl
    have := (convex_ball c₀ ρ).isPreconnected.subset_left_of_subset_union hu hv
      (disjoint_left.2 fun c h1 h2 => lt_asymm (show ‖g c - z₀‖ < R / 2 from h1.2) h2.2) (fun c hc => by
        by_cases h : ‖g c - z₀‖ < R
        · exact Or.inl ⟨hc, hkey c hc h⟩
        · exact Or.inr ⟨hc, show R / 2 < ‖g c - z₀‖ by linarith [not_lt.1 h]⟩) ⟨c₁, hc₁b, hc₁b, hkey c₁ hc₁b (hg1 ▸ hyR)⟩
    exact fun c hc => (show ‖g c - z₀‖ < R / 2 from (this hc).2).trans (half_lt_self hR)
  have h0 : c₀ ∈ ball c₀ ρ := mem_ball_self hρ
  have hg0 : g c₀ = z₀ := by
    by_contra h
    have := (hnear _ (norm_pos_iff.2 (sub_ne_zero.2 h))).self_of_nhds (g c₀) (hsub h0) (hfix c₀ h0)
    exact lt_irrefl _ this
  refine false_of_one_le_multiplier hρ hn hgA hfix (fun c hc => ?_) (by rw [hg0, hd])
  obtain ⟨l₀, hl₀⟩ := hNθ
  obtain ⟨w, hw, -, hw1⟩ := dynRay_lands_periodic (hball c hc).1 hN hl₀
  rw [← hgM c hc (hball c hc).1 w hw, norm_deriv_iterate_mul (hfix c hc), norm_pow] at hw1
  by_contra h
  exact absurd hw1 (not_le.2 (pow_lt_one₀ (norm_nonneg _) (not_le.1 h) (by omega)))

end

end MLC.Quadratic
