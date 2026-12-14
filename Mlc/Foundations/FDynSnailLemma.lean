import Mathlib
import Mlc.Foundations.FDynSnailAnalytic
import Mlc.Foundations.FDynSnailLift
import Mlc.Foundations.FDynSnailInvariant
/-!
# The Snail Lemma

**Theorem `snail_lemma`.**  Let `g` be holomorphic near `0` with `g 0 = 0`, `g' 0 = μ`,
`‖μ‖ = 1`, `μ ≠ 1`.  There is no continuous path `p → 0` in `ℂ ∖ {0}` with `g (p t) = p (t + 1)`
(given with a continuous logarithm `P`, `exp (P t) = p t`).

Combination of `FDynSnailLift` (the lifted increments tend to `iΔ`), `FDynSnailInvariant`
(an `F`-invariant region in the logarithmic plane) and `FDynSnailAnalytic` (Schwarz–Cauchy: an
invariant bounded domain with all orbits tending to `0` forces `‖g' 0‖ < 1`).
-/

open Complex Set Topology Filter Metric
open scoped Real

noncomputable section

namespace MLC.Quadratic

/-- A holomorphic germ with nonzero derivative at `0` is injective near `0`. -/
theorem exists_injOn_ball {g : ℂ → ℂ} {μ : ℂ} (hμ : μ ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hgd : deriv g 0 = μ) :
    ∃ δ > 0, δ ≤ ρ ∧ InjOn g (ball 0 δ) := by
  have han : AnalyticOnNhd ℂ g (ball 0 ρ) := hg.analyticOnNhd isOpen_ball
  have hd : AnalyticOnNhd ℂ (deriv g) (ball 0 ρ) := han.deriv
  have hc : ContinuousAt (deriv g) 0 :=
    (hd 0 (mem_ball_self hρ)).continuousAt
  have hμpos : 0 < ‖μ‖ := norm_pos_iff.2 hμ
  obtain ⟨δ1, hδ1, hδ1'⟩ := Metric.continuousAt_iff.1 hc (‖μ‖ / 2) (by positivity)
  refine ⟨min δ1 ρ, lt_min hδ1 hρ, min_le_right _ _, ?_⟩
  have hsub : ball (0 : ℂ) (min δ1 ρ) ⊆ ball 0 ρ := ball_subset_ball (min_le_right _ _)
  intro a ha b hb hab
  by_contra hne
  have hu : ∀ x ∈ ball (0 : ℂ) (min δ1 ρ),
      HasDerivWithinAt (fun w => g w - μ * w) (deriv g x - μ) (ball 0 (min δ1 ρ)) x := by
    intro x hx
    have h1 : HasDerivAt g (deriv g x) x :=
      ((hg x (hsub hx)).differentiableAt (isOpen_ball.mem_nhds (hsub hx))).hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => μ * w) μ x := by
      simpa using (hasDerivAt_id x).const_mul μ
    exact (h1.sub h2).hasDerivWithinAt
  have hb' : ∀ x ∈ ball (0 : ℂ) (min δ1 ρ), ‖deriv g x - μ‖ ≤ ‖μ‖ / 2 := by
    intro x hx
    have := hδ1' (lt_of_lt_of_le (by simpa using hx) (min_le_left _ _) : dist x 0 < δ1)
    rw [dist_eq_norm, hgd] at this
    exact this.le
  have hMVT := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hu hb' (convex_ball _ _) ha hb
  have h3 : g b - g a = 0 := by rw [hab]; ring
  have h4 : ‖(g b - μ * b) - (g a - μ * a)‖ = ‖μ‖ * ‖b - a‖ := by
    have : (g b - μ * b) - (g a - μ * a) = -(μ * (b - a)) := by
      have : g b - g a = 0 := h3
      linear_combination this
    rw [this, norm_neg, norm_mul]
  rw [h4] at hMVT
  have hba : 0 < ‖b - a‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne))
  nlinarith

/-- The lift of the germ `g` to the logarithmic plane: `exp (liftF ζ) = g (exp ζ)` and
`liftF ζ = ζ + ic + log (g (e^ζ) / (μ e^ζ))`. -/
def liftF (g : ℂ → ℂ) (μ : ℂ) (c : ℝ) (ζ : ℂ) : ℂ :=
  ζ + c * I + Complex.log (g (Complex.exp ζ) / (μ * Complex.exp ζ))

theorem exists_liftF {g : ℂ → ℂ} {μ : ℂ} (hμ : ‖μ‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hg0 : g 0 = 0) (hgd : HasDerivAt g μ 0)
    {c : ℝ} (hc : Complex.exp (c * I) = μ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ X0 : ℝ, (∀ ζ : ℂ, ζ.re < X0 → ‖Complex.exp ζ‖ < ρ) ∧
      ContinuousOn (liftF g μ c) {ζ | ζ.re < X0} ∧ InjOn (liftF g μ c) {ζ | ζ.re < X0} ∧
      (∀ ζ : ℂ, ζ.re < X0 → ‖liftF g μ c ζ - (ζ + c * I)‖ ≤ κ) ∧
      (∀ ζ : ℂ, ζ.re < X0 → Complex.exp (liftF g μ c ζ) = g (Complex.exp ζ)) := by
  have hμ0 : μ ≠ 0 := by intro h; simp [h] at hμ
  obtain ⟨δ0, hδ0, hδ0ρ, hinj⟩ := exists_injOn_ball hμ0 hρ hg hgd.deriv
  have htend := tendsto_div_mul_of_hasDerivAt hμ0 hgd hg0
  have htlog : Tendsto (fun w => Complex.log (g w / (μ * w))) (𝓝[≠] 0) (𝓝 0) := by
    have := ((continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto).comp htend
    simpa [Function.comp_def] using this
  have hE : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖g w / (μ * w) - 1‖ < 1 / 2 ∧
      ‖Complex.log (g w / (μ * w))‖ < κ := by
    refine (htend.eventually (Metric.ball_mem_nhds _ (by norm_num : (0 : ℝ) < 1 / 2)) |>.mono
      fun w hw => by simpa [dist_eq_norm] using hw).and
      (htlog.eventually (Metric.ball_mem_nhds _ hκ) |>.mono fun w hw => by simpa using hw)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hE
  obtain ⟨δ1, hδ1, hδ1'⟩ := hE
  set δ : ℝ := min δ0 δ1 with hδ
  have hδpos : 0 < δ := lt_min hδ0 hδ1
  refine ⟨Real.log δ, ?_⟩
  have hnorm : ∀ ζ : ℂ, ζ.re < Real.log δ → ‖Complex.exp ζ‖ < δ := fun ζ hζ => by
    rw [Complex.norm_exp]
    calc Real.exp ζ.re < Real.exp (Real.log δ) := Real.exp_lt_exp.2 hζ
      _ = δ := Real.exp_log hδpos
  have hball : ∀ ζ : ℂ, ζ.re < Real.log δ → Complex.exp ζ ∈ ball (0 : ℂ) δ0 := fun ζ hζ => by
    rw [mem_ball_zero_iff]; exact lt_of_lt_of_le (hnorm ζ hζ) (min_le_left _ _)
  have hE' : ∀ ζ : ℂ, ζ.re < Real.log δ →
      ‖g (Complex.exp ζ) / (μ * Complex.exp ζ) - 1‖ < 1 / 2 ∧
      ‖Complex.log (g (Complex.exp ζ) / (μ * Complex.exp ζ))‖ < κ := fun ζ hζ => by
    refine hδ1' ?_ (Complex.exp_ne_zero ζ)
    rw [dist_zero_right]
    exact lt_of_lt_of_le (hnorm ζ hζ) (min_le_right _ _)
  have hne : ∀ ζ : ℂ, ζ.re < Real.log δ → g (Complex.exp ζ) / (μ * Complex.exp ζ) ≠ 0 :=
    fun ζ hζ h0 => by
      have := (hE' ζ hζ).1
      rw [h0] at this
      norm_num at this
  have hslit : ∀ ζ : ℂ, ζ.re < Real.log δ →
      g (Complex.exp ζ) / (μ * Complex.exp ζ) ∈ slitPlane := fun ζ hζ => by
    refine mem_slitPlane_iff.2 (Or.inl ?_)
    have := (hE' ζ hζ).1
    have h2 := (Complex.abs_re_le_norm _).trans this.le
    have := (abs_le.1 (((Complex.abs_re_le_norm _).trans this.le))).1
    simp at this
    linarith
  have hexp : ∀ ζ : ℂ, ζ.re < Real.log δ →
      Complex.exp (liftF g μ c ζ) = g (Complex.exp ζ) := fun ζ hζ => by
    unfold liftF
    rw [Complex.exp_add, Complex.exp_add, hc, Complex.exp_log (hne ζ hζ)]
    field_simp [hμ0, Complex.exp_ne_zero ζ]
  refine ⟨fun ζ hζ => lt_of_lt_of_le (hnorm ζ hζ) ((min_le_left _ _).trans hδ0ρ),
    ?_, ?_, ?_, hexp⟩
  · -- continuity
    have hmp : MapsTo Complex.exp {ζ : ℂ | ζ.re < Real.log δ} (ball (0 : ℂ) ρ) := fun ζ hζ => by
      rw [mem_ball_zero_iff]
      exact lt_of_lt_of_le (hnorm ζ hζ) ((min_le_left _ _).trans hδ0ρ)
    have hc1 : ContinuousOn (fun ζ : ℂ => g (Complex.exp ζ)) {ζ : ℂ | ζ.re < Real.log δ} :=
      hg.continuousOn.comp Complex.continuous_exp.continuousOn hmp
    have hc2 : ContinuousOn (fun ζ : ℂ => μ * Complex.exp ζ) {ζ : ℂ | ζ.re < Real.log δ} :=
      (continuous_const.mul Complex.continuous_exp).continuousOn
    have h1 : ContinuousOn (fun ζ : ℂ => g (Complex.exp ζ) / (μ * Complex.exp ζ))
        {ζ | ζ.re < Real.log δ} :=
      hc1.div hc2 (fun ζ _ => mul_ne_zero hμ0 (Complex.exp_ne_zero ζ))
    exact (continuousOn_id.add continuousOn_const).add (h1.clog hslit)
  · -- injectivity
    intro a ha b hb hab
    have h1 : g (Complex.exp a) = g (Complex.exp b) := by
      rw [← hexp a ha, ← hexp b hb, hab]
    have h2 : Complex.exp a = Complex.exp b := hinj (hball a ha) (hball b hb) h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have h3 : liftF g μ c a = liftF g μ c b + n * (2 * π * I) := by
      unfold liftF
      rw [hn, show Complex.exp (b + n * (2 * π * I)) = Complex.exp b from
        (Complex.exp_eq_exp_iff_exists_int.2 ⟨n, rfl⟩)]
      ring
    rw [hab] at h3
    have h4 : (n : ℂ) * (2 * π * I) = 0 := by linear_combination -h3
    have h5 : (n : ℂ) = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · exact absurd h (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    rw [hn]
    simp [Int.cast_eq_zero.1 h5]
  · intro ζ hζ
    have : liftF g μ c ζ - (ζ + c * I) = Complex.log (g (Complex.exp ζ) / (μ * Complex.exp ζ)) := by
      unfold liftF; ring
    rw [this]
    exact (hE' ζ hζ).2.le

/-- Every nonzero `w` is `exp ζ` with `ζ` in the window `y0 < Im ζ < y0 + 7`, `Re ζ = log ‖w‖`. -/
theorem exists_exp_in_window {w : ℂ} (hw : w ≠ 0) (y0 : ℝ) :
    ∃ ζ : ℂ, Complex.exp ζ = w ∧ ζ.re = Real.log ‖w‖ ∧ y0 < ζ.im ∧ ζ.im < y0 + 7 := by
  set y : ℝ := toIocMod Real.two_pi_pos y0 w.arg with hy
  have hmem := toIocMod_mem_Ioc Real.two_pi_pos y0 w.arg
  have hsum := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos y0 w.arg
  set n : ℤ := toIocDiv Real.two_pi_pos y0 w.arg with hn
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  refine ⟨⟨Real.log ‖w‖, y⟩, ?_, rfl, hmem.1, by simp; linarith [hmem.2]⟩
  have hwn : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hw
  have e1 : (⟨Real.log ‖w‖, y⟩ : ℂ) = ((Real.log ‖w‖ : ℝ) : ℂ) + (y : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [e1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw)]
  have e2 : (w.arg : ℂ) = y + n * (2 * Real.pi) := by
    have := hsum
    rw [zsmul_eq_mul] at this
    exact_mod_cast this.symm
  calc (‖w‖ : ℂ) * Complex.exp (y * I) = ‖w‖ * (Complex.exp (y * I) *
        Complex.exp (n * (2 * Real.pi * I))) := by
        rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
    _ = ‖w‖ * Complex.exp (w.arg * I) := by
        rw [← Complex.exp_add, e2]; congr 2; ring
    _ = w := Complex.norm_mul_exp_arg_mul_I w

/-- **From an invariant region in the logarithmic plane to a contradiction**: the exponential
image of `V0`, with `0` added, is an invariant bounded domain around `0` all of whose orbits tend
to `0`, so `‖g' 0‖ < 1` by `norm_deriv_lt_one_of_orbits_tendsto`. -/
theorem false_of_region {g : ℂ → ℂ} {μ : ℂ} (hμ : ‖μ‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hg0 : g 0 = 0) (hgd : HasDerivAt g μ 0)
    {F : ℂ → ℂ} {X0 : ℝ} (hX : ∀ ζ : ℂ, ζ.re < X0 → ‖Complex.exp ζ‖ < ρ)
    (hexpF : ∀ ζ : ℂ, ζ.re < X0 → Complex.exp (F ζ) = g (Complex.exp ζ))
    {V0 : Set ℂ} (hV0o : IsOpen V0) (hV0H : ∀ ζ ∈ V0, ζ.re < X0) (hV0F : ∀ ζ ∈ V0, F ζ ∈ V0)
    {R y0 : ℝ} (hw : {ζ : ℂ | ζ.re < -R ∧ y0 < ζ.im ∧ ζ.im < y0 + 7} ⊆ V0)
    (hconv : ∀ ζ ∈ V0, Tendsto (fun n : ℕ => (F^[n] ζ).re) atTop atBot) : False := by
  set V : Set ℂ := Complex.exp '' V0 ∪ {0} with hV
  have hpos : 0 < Real.exp (-R) := Real.exp_pos _
  -- small nonzero points are exponentials of points of `V0`
  have hpre : ∀ w : ℂ, w ≠ 0 → ‖w‖ < Real.exp (-R) → ∃ ζ ∈ V0, Complex.exp ζ = w := by
    intro w hw0 hwn
    obtain ⟨ζ, hζ, hre, hi1, hi2⟩ := exists_exp_in_window hw0 y0
    refine ⟨ζ, hw ⟨?_, hi1, hi2⟩, hζ⟩
    rw [hre]
    have := (Real.log_lt_iff_lt_exp (norm_pos_iff.2 hw0)).2 hwn
    exact this
  have hballV : ∀ w : ℂ, ‖w‖ < Real.exp (-R) → w ∈ V := by
    intro w hwn
    by_cases hw0 : w = 0
    · exact Or.inr hw0
    · obtain ⟨ζ, hζ, rfl⟩ := hpre w hw0 hwn
      exact Or.inl ⟨ζ, hζ, rfl⟩
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hz with ⟨ζ, hζ, rfl⟩ | hz0
    · exact Filter.mem_of_superset ((Complex.isOpenMap_exp V0 hV0o).mem_nhds ⟨ζ, hζ, rfl⟩)
        subset_union_left
    · rw [Set.mem_singleton_iff] at hz0
      subst hz0
      refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 hpos) (fun w hw => hballV w ?_)
      simpa using hw
  have hVball : V ⊆ ball 0 ρ := by
    rintro z (⟨ζ, hζ, rfl⟩ | hz0)
    · rw [mem_ball_zero_iff]; exact hX ζ (hV0H ζ hζ)
    · rw [Set.mem_singleton_iff] at hz0; subst hz0; exact mem_ball_self hρ
  have hmaps : MapsTo g V V := by
    rintro z (⟨ζ, hζ, rfl⟩ | hz0)
    · rw [← hexpF ζ (hV0H ζ hζ)]; exact Or.inl ⟨F ζ, hV0F ζ hζ, rfl⟩
    · rw [Set.mem_singleton_iff] at hz0; subst hz0; rw [hg0]; exact Or.inr rfl
  set r : ℝ := Real.exp (-R) / 2 with hr
  have hrpos : 0 < r := by positivity
  have hball : closedBall (0 : ℂ) r ⊆ V := fun w hw => by
    refine hballV w ?_
    rw [mem_closedBall_zero_iff] at hw
    linarith
  have hconv' : ∀ w ∈ closedBall (0 : ℂ) r, Tendsto (fun n => g^[n] w) atTop (𝓝 0) := by
    intro w hw
    by_cases hw0 : w = 0
    · subst hw0
      simp [Function.iterate_fixed hg0]
    · rw [mem_closedBall_zero_iff] at hw
      obtain ⟨ζ, hζ, rfl⟩ := hpre w hw0 (by linarith)
      have hiter : ∀ n : ℕ, F^[n] ζ ∈ V0 ∧ g^[n] (Complex.exp ζ) = Complex.exp (F^[n] ζ) := by
        intro n
        induction n with
        | zero => exact ⟨by simpa using hζ, by simp⟩
        | succ n ih =>
          refine ⟨?_, ?_⟩
          · rw [Function.iterate_succ_apply']; exact hV0F _ ih.1
          · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2,
              hexpF _ (hV0H _ ih.1)]
      refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
      have : (fun n : ℕ => ‖g^[n] (Complex.exp ζ)‖) = fun n => Real.exp (F^[n] ζ).re := by
        funext n; rw [(hiter n).2, Complex.norm_exp]
      rw [this]
      exact Real.tendsto_exp_atBot.comp (hconv ζ hζ)
  have key := norm_deriv_lt_one_of_orbits_tendsto hVo (hg.mono hVball) hmaps hrpos
    (R := ρ) (fun w hw => (mem_ball_zero_iff.1 (hVball hw)).le) hball hg0 hconv'
  rw [hgd.deriv, hμ] at key
  exact lt_irrefl _ key

theorem tendsto_log_ratio {g : ℂ → ℂ} {μ : ℂ} (hμ0 : μ ≠ 0) (hgd : HasDerivAt g μ 0)
    (hg0 : g 0 = 0) :
    Tendsto (fun w => Complex.log (g w / (μ * w))) (𝓝[≠] 0) (𝓝 0) := by
  have htend := tendsto_div_mul_of_hasDerivAt hμ0 hgd hg0
  have := ((continuousAt_clog (by simp : (1 : ℂ) ∈ slitPlane)).tendsto).comp htend
  simpa [Function.comp_def] using this

/-- **Snail Lemma** (Douady–Sullivan; Milnor, *Dynamics in one complex variable*, 13.2).
A holomorphic germ `g` with `g 0 = 0` and multiplier `μ`, `‖μ‖ = 1`, `μ ≠ 1`, admits no path
`p t → 0` in `ℂ ∖ {0}` (with continuous logarithm `P`) satisfying `p (t+1) = g (p t)`. -/
theorem snail_lemma {g : ℂ → ℂ} {μ : ℂ} (hμ : ‖μ‖ = 1) (hμ1 : μ ≠ 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hg : DifferentiableOn ℂ g (ball 0 ρ)) (hg0 : g 0 = 0) (hgd : HasDerivAt g μ 0)
    {p P : ℝ → ℂ} {t0 : ℝ} (hP : ContinuousOn P (Ici t0))
    (hexp : ∀ t ≥ t0, Complex.exp (P t) = p t) (hstep : ∀ t ≥ t0, p (t + 1) = g (p t))
    (hlim : Tendsto p atTop (𝓝 0)) : False := by
  have hμ0 : μ ≠ 0 := by intro h; simp [h] at hμ
  obtain ⟨Δ, hΔ, hinc⟩ := tendsto_lift_increment hμ hgd hg0 hP hexp hstep hlim
  have hΔ0 : Δ ≠ 0 := by
    rintro rfl
    simp at hΔ
    exact hμ1 hΔ.symm
  have hRe := tendsto_re_atBot hexp hlim
  have hκ : 0 < min (|Δ| / 2) 1 := lt_min (by positivity) one_pos
  obtain ⟨X0, hX, hFc, hFinj, hFt, hexpF⟩ := exists_liftF hμ hρ hg hg0 hgd hΔ hκ
  -- `P (t+1) = liftF (P t)` for large `t`
  obtain ⟨t1, ht1⟩ := eventually_atTop.1 (hRe.eventually_lt_atBot (X0 - 2))
  have hpne : ∀ t ≥ t0, p t ≠ 0 := fun t ht => by rw [← hexp t ht]; exact Complex.exp_ne_zero _
  have hp0 : Tendsto p atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, by
      filter_upwards [eventually_ge_atTop t0] with t ht using hpne t ht⟩
  have hlog := (tendsto_log_ratio hμ0 hgd hg0).comp hp0
  have hD : Tendsto (fun t => P (t + 1) - liftF g μ Δ (P t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => P (t + 1) - P t - Δ * I) atTop (𝓝 0) := by
      have := hinc.sub_const (Δ * I)
      simpa using this
    have h2 := h1.sub hlog
    simp only [sub_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop t0] with t ht
    simp only [Function.comp_apply, liftF, hexp t ht]
    ring
  obtain ⟨t2, ht2⟩ := eventually_atTop.1 (hD.eventually (Metric.ball_mem_nhds (0 : ℂ) one_pos))
  set ta : ℝ := max t0 (max t1 t2) with hta
  have hta0 : t0 ≤ ta := le_max_left _ _
  have hta1 : ∀ t ≥ ta, t1 ≤ t := fun t ht => (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hta2 : ∀ t ≥ ta, t2 ≤ t := fun t ht => (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have hPH : ∀ t, ta ≤ t → (P t).re < X0 - 2 := fun t ht => ht1 t (hta1 t ht)
  have hPF : ∀ t, ta ≤ t → P (t + 1) = liftF g μ Δ (P t) := by
    intro t ht
    have hre : (P t).re < X0 := by linarith [hPH t ht]
    have hD1 : ‖P (t + 1) - liftF g μ Δ (P t)‖ < 1 := by
      have := ht2 t (hta2 t ht)
      simpa using this
    have hexp1 : Complex.exp (P (t + 1) - liftF g μ Δ (P t)) = 1 := by
      rw [Complex.exp_sub, hexpF _ hre, hexp t (hta0.trans ht), hexp (t + 1) (by linarith),
        hstep t (hta0.trans ht)]
      exact div_self (by
        have := hpne (t + 1) (by linarith)
        rwa [hstep t (hta0.trans ht)] at this)
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hexp1
    have hn0 : n = 0 := by
      by_contra hne
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs hne
        exact_mod_cast this
      have h2 : ‖P (t + 1) - liftF g μ Δ (P t)‖ = |(n : ℝ)| * (2 * Real.pi) := by
        rw [hn, norm_mul, norm_mul, norm_mul]
        simp [Complex.norm_I, abs_of_pos Real.pi_pos]
      rw [h2] at hD1
      nlinarith [Real.pi_gt_three]
    rw [hn0] at hn
    simpa [sub_eq_zero] using hn
  have hPc : ContinuousOn P (Ici ta) := hP.mono (Ici_subset_Ici.2 hta0)
  rcases lt_or_gt_of_ne hΔ0 with hneg | hpos
  · -- `Δ < 0`
    have hFt' : ∀ ζ : ℂ, ζ.re < X0 → ‖liftF g μ Δ ζ - (ζ + Δ * I)‖ ≤ min (-Δ / 2) 1 := by
      intro ζ hζ
      have := hFt ζ hζ
      rwa [abs_of_neg hneg] at this
    obtain ⟨V0, hVo, hVH, hVF, ⟨R, y0, hw⟩, hVt⟩ := snail_log_neg hneg hFc hFinj hFt' hPc hPH hPF
      (tendsto_im_atBot_of_increment hP hneg hinc) hRe
    exact false_of_region hμ hρ hg hg0 hgd hX hexpF hVo hVH hVF hw hVt
  · have hFt' : ∀ ζ : ℂ, ζ.re < X0 → ‖liftF g μ Δ ζ - (ζ + Δ * I)‖ ≤ min (Δ / 2) 1 := by
      intro ζ hζ
      have := hFt ζ hζ
      rwa [abs_of_pos hpos] at this
    obtain ⟨V0, hVo, hVH, hVF, ⟨R, y0, hw⟩, hVt⟩ := snail_log hpos hFc hFinj hFt' hPc hPH hPF
      (tendsto_im_atTop_of_increment hP hpos hinc) hRe
    exact false_of_region hμ hρ hg hg0 hgd hX hexpF hVo hVH hVF hw hVt

end MLC.Quadratic
