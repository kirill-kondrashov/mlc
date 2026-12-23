import Mathlib

/-!
# Linearization at an attracting fixed point

Let `g` be holomorphic near its fixed point `z`, with the multiplier `a`, `0 < |a| < 1`. On arbitrarily small discs about `z` there is an injective
holomorphic `φ` with `φ(z) = 0` and `φ(g(x)) = a φ(x)` (Koenigs; `exists_linearization`). It is the limit of `a^{-n}(g^n - z)`, which converges
uniformly on a disc on which `|g(x) - z| ≤ κ|x - z|` with `κ² < |a|`.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

/-- The estimates at the fixed point: a disc with a contraction by `κ`, `κ² < |a|`, and an error of the second order. -/
lemma exists_quadratic_estimate {g : ℂ → ℂ} {z a : ℂ} (hg : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ g x) (hz : g z = z) (ha : deriv g z = a)
    (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) : ∃ κ C R : ℝ, 0 < R ∧ 0 ≤ κ ∧ κ < 1 ∧ κ ^ 2 < ‖a‖ ∧ 0 ≤ C ∧ DifferentiableOn ℂ g (ball z R) ∧
      ∀ x ∈ ball z R, ‖g x - z‖ ≤ κ * ‖x - z‖ ∧ ‖g x - z - a * (x - z)‖ ≤ C * ‖x - z‖ ^ 2 := by
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  set s := Real.sqrt ‖a‖ with hs
  have hs2 : s ^ 2 = ‖a‖ := Real.sq_sqrt hapos.le
  have hs0 : 0 < s := Real.sqrt_pos.2 hapos
  have hs1 : s < 1 := by nlinarith
  obtain ⟨R₀, hR₀, hgR⟩ := Metric.eventually_nhds_iff_ball.1 hg
  have hgd : DifferentiableOn ℂ g (ball z R₀) := fun x hx => (hgR x hx).differentiableWithinAt
  have hd : DifferentiableAt ℂ (dslope g z) z :=
    ((differentiableOn_dslope (ball_mem_nhds z hR₀)).2 hgd).differentiableAt (ball_mem_nhds z hR₀)
  have hval : dslope g z z = a := by rw [dslope_same, ha]
  have hmul : ∀ x, g x - z = (x - z) * dslope g z x := fun x => by
    have := sub_smul_dslope g z x; rw [hz, smul_eq_mul] at this; exact this.symm
  obtain ⟨C, hC0, hC⟩ := hd.hasDerivAt.isBigO_sub.exists_pos
  have h1 : ∀ᶠ x in 𝓝 z, ‖dslope g z x‖ < (‖a‖ + s) / 2 := by
    refine hd.continuousAt.norm.eventually_lt continuousAt_const ?_
    rw [hval]; nlinarith
  obtain ⟨R₁, hR₁, H⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hC.bound)
  refine ⟨(‖a‖ + s) / 2, C, min R₀ R₁, lt_min hR₀ hR₁, by positivity, by linarith, by nlinarith, hC0.le,
    hgd.mono (ball_subset_ball (min_le_left _ _)), fun x hx => ?_⟩
  obtain ⟨h2, h3⟩ := H x (ball_subset_ball (min_le_right _ _) hx)
  rw [hval] at h3
  refine ⟨?_, ?_⟩
  · rw [hmul, norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)
  · rw [hmul, show (x - z) * dslope g z x - a * (x - z) = (dslope g z x - a) * (x - z) by ring, norm_mul]
    calc _ ≤ C * ‖x - z‖ * ‖x - z‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ = _ := by ring

/-- **Koenigs' linearization** at an attracting fixed point, on a disc of radius at most `ρ`. -/
theorem exists_linearization {g : ℂ → ℂ} {z a : ℂ} (hg : ∀ᶠ x in 𝓝 z, DifferentiableAt ℂ g x) (hz : g z = z) (ha : deriv g z = a)
    (ha0 : a ≠ 0) (ha1 : ‖a‖ < 1) {ρ : ℝ} (hρ : 0 < ρ) : ∃ (φ : ℂ → ℂ) (r : ℝ), 0 < r ∧ r ≤ ρ ∧ DifferentiableOn ℂ φ (ball z r) ∧
      InjOn φ (ball z r) ∧ φ z = 0 ∧ ∀ x ∈ ball z r, g x ∈ ball z r ∧ φ (g x) = a * φ x := by
  obtain ⟨κ, C, R, hR, hκ0, hκ1, hκ2, hC0, hgd, H⟩ := exists_quadratic_estimate hg hz ha ha0 ha1
  have hapos : 0 < ‖a‖ := norm_pos_iff.2 ha0
  have hsmall : ∀ {s : ℝ}, s ≤ R → ∀ x ∈ ball z s, g x ∈ ball z s := fun {s} hs x hx => by
    rw [mem_ball, dist_eq_norm] at hx ⊢
    have := (H x (by rw [mem_ball, dist_eq_norm]; linarith)).1
    nlinarith [norm_nonneg (x - z)]
  have hit : ∀ n, ∀ x ∈ ball z R, g^[n] x ∈ ball z R ∧ ‖g^[n] x - z‖ ≤ κ ^ n * R := by
    intro n x hx
    induction n with
    | zero => refine ⟨hx, ?_⟩; simpa [dist_eq_norm] using (mem_ball.1 hx).le
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨hsmall le_rfl _ ih.1, (H _ ih.1).1.trans ?_⟩
      rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left ih.2 hκ0
  set Φ : ℕ → ℂ → ℂ := fun n x => a⁻¹ ^ n * (g^[n] x - z) with hΦ
  have hΦd : ∀ n, DifferentiableOn ℂ (Φ n) (ball z R) := fun n => by
    have : DifferentiableOn ℂ g^[n] (ball z R) := by
      induction n with
      | zero => exact differentiableOn_id
      | succ n ih => rw [Function.iterate_succ']; exact hgd.comp ih fun x hx => (hit n x hx).1
    exact (this.sub_const z).const_mul _
  set q := κ ^ 2 / ‖a‖ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := (div_lt_one hapos).2 hκ2
  have hdiff : ∀ n, ∀ x ∈ ball z R, ‖Φ (n + 1) x - Φ n x‖ ≤ ‖a‖⁻¹ * C * R ^ 2 * q ^ n := by
    intro n x hx
    obtain ⟨h1, h2⟩ := hit n x hx
    have e : Φ (n + 1) x - Φ n x = a⁻¹ ^ (n + 1) * (g (g^[n] x) - z - a * (g^[n] x - z)) := by
      simp only [hΦ, Function.iterate_succ_apply', pow_succ]
      linear_combination (a⁻¹ ^ n * (g^[n] x - z)) * inv_mul_cancel₀ ha0
    rw [e, norm_mul, norm_pow, norm_inv]
    calc _ ≤ ‖a‖⁻¹ ^ (n + 1) * (C * (κ ^ n * R) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ((H _ h1).2.trans ?_) (by positivity)
          gcongr
      _ = _ := by rw [hq, div_eq_mul_inv, mul_pow, pow_succ]; ring
  have hsum : Summable fun n => ‖a‖⁻¹ * C * R ^ 2 * q ^ n := (summable_geometric_of_lt_one hq0 hq1).mul_left _
  set φ : ℂ → ℂ := fun x => (x - z) + ∑' n, (Φ (n + 1) x - Φ n x) with hφ
  have hconv : TendstoLocallyUniformlyOn Φ φ atTop (ball z R) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn ?_
    have h1 := tendstoUniformlyOn_tsum_nat hsum hdiff
    rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
    intro ε hε
    filter_upwards [h1 ε hε] with N hN x hx
    have := hN x hx
    rw [Finset.sum_range_sub (fun n => Φ n x)] at this
    rw [dist_eq_norm] at this ⊢
    convert this using 2
    simp only [hφ, hΦ, pow_zero, one_mul, Function.iterate_zero, id]; ring
  have hφd : DifferentiableOn ℂ φ (ball z R) := hconv.differentiableOn (Eventually.of_forall hΦd) isOpen_ball
  have hzR : z ∈ ball z R := mem_ball_self hR
  have hfix : ∀ n, g^[n] z = z := fun n => Function.iterate_fixed hz n
  have hφz : φ z = 0 := by simp only [hφ, hΦ, hfix]; simp
  have hφfun : ∀ x ∈ ball z R, φ (g x) = a * φ x := fun x hx => by
    refine tendsto_nhds_unique (hconv.tendsto_at (hsmall le_rfl x hx))
      ((((hconv.tendsto_at hx).comp (tendsto_add_atTop_nat 1)).const_mul a).congr fun n => ?_)
    simp only [hΦ, Function.comp, Function.iterate_succ_apply, pow_succ]
    linear_combination (a⁻¹ ^ n * (g^[n] (g x) - z)) * inv_mul_cancel₀ ha0
  have hφ' : deriv φ z = 1 := by
    have h1 := (hconv.deriv (Eventually.of_forall hΦd) isOpen_ball).tendsto_at hzR
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n => ?_)
    have h2 : HasDerivAt g a z := ha ▸ hg.self_of_nhds.hasDerivAt
    have h3 : HasDerivAt g^[n] (a ^ n) z := HasDerivAt.iterate z h2 hz n
    have h4 : HasDerivAt (Φ n) (a⁻¹ ^ n * a ^ n) z := (h3.sub_const z).const_mul _
    show 1 = deriv (Φ n) z
    rw [h4.deriv, ← mul_pow, inv_mul_cancel₀ ha0, one_pow]
  have hstr : HasStrictDerivAt φ 1 z := by
    have := (hφd.analyticAt (ball_mem_nhds z hR)).hasStrictDerivAt
    rwa [hφ'] at this
  obtain ⟨V, hV, hVi⟩ : ∃ V ∈ 𝓝 z, InjOn φ V := by
    have h1 := hstr.hasStrictFDerivAt_equiv one_ne_zero
    let e := h1.toOpenPartialHomeomorph φ
    exact ⟨e.source, e.open_source.mem_nhds h1.mem_toOpenPartialHomeomorph_source, e.injOn⟩
  obtain ⟨r₀, hr₀, hrV⟩ := Metric.mem_nhds_iff.1 hV
  have hrR : min (min r₀ R) ρ ≤ R := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨φ, min (min r₀ R) ρ, lt_min (lt_min hr₀ hR) hρ, min_le_right _ _, hφd.mono (ball_subset_ball hrR),
    hVi.mono ((ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hrV), hφz, fun x hx => ?_⟩
  exact ⟨hsmall hrR x hx, hφfun x (ball_subset_ball hrR hx)⟩

end MLC.Quadratic
