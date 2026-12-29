import MlcUnconditional.EnclosedPaths
import MlcUnconditional.AverageMetric

/-!
# The half circles of the annular covering

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Width of the annular cover". No code of Kurik, no result of Jaswal.

* `exists_closed_curve`: an open curve with an integrable speed has limits at both ends.
* `rayPath`, `raySpeed`: the image of a half circle around `0` under the annular covering, and its speed.
-/

open Set Filter Topology Metric Complex MeasureTheory intervalIntegral
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles

noncomputable section

/-- **An open curve of finite length has limits at its ends.** -/
theorem exists_closed_curve {η : ℝ → ℂ} {w : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hη : ContinuousOn η (Ioo 0 T)) (hw : IntervalIntegrable w volume 0 T) (hw0 : ∀ t, 0 ≤ w t) (hd : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, a ≤ b → dist (η a) (η b) ≤ ∫ t in a..b, w t) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 T) ∧ EqOn γ η (Ioo 0 T) ∧ ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (γ a) (γ b) ≤ ∫ t in a..b, w t := by
  set F : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..t, w r with hF
  have hFc : ContinuousOn F (Icc 0 T) := by
    have := continuousOn_primitive_interval' hw (a := 0) (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
    rwa [uIcc_of_le hT.le] at this
  have hsub : ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, ∫ t in a..b, w t = F b - F a := fun a ha b hb => by
    have h1 : ∀ c ∈ Icc 0 T, IntervalIntegrable w volume 0 c := fun c hc => hw.mono_set (by rw [uIcc_of_le hc.1, uIcc_of_le hT.le]; exact Icc_subset_Icc le_rfl hc.2)
    exact (integral_interval_sub_left (h1 b hb) (h1 a ha)).symm
  have hdF : ∀ a ∈ Ioo 0 T, ∀ b ∈ Ioo 0 T, dist (η a) (η b) ≤ |F a - F b| := fun a ha b hb => by
    rcases le_total a b with hab | hab
    · refine (hd a ha b hb hab).trans ?_
      rw [hsub a (Ioo_subset_Icc_self ha) b (Ioo_subset_Icc_self hb), abs_sub_comm]; exact le_abs_self _
    · rw [dist_comm]; refine (hd b hb a ha hab).trans ?_
      rw [hsub b (Ioo_subset_Icc_self hb) a (Ioo_subset_Icc_self ha)]; exact le_abs_self _
  have hlim : ∀ c ∈ Icc 0 T, (𝓝[Ioo 0 T] c).NeBot → ∃ y, Tendsto η (𝓝[Ioo 0 T] c) (𝓝 y) := fun c hc hne => by
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨hne.map η, fun ε hε => ?_⟩)
    have h1 : Tendsto F (𝓝[Ioo 0 T] c) (𝓝 (F c)) := (hFc c hc).mono_left (nhdsWithin_mono c Ioo_subset_Icc_self)
    refine ⟨η '' {t | t ∈ Ioo 0 T ∧ |F t - F c| < ε / 2}, image_mem_map ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, h1 (ball_mem_nhds _ (half_pos hε))] with t ht ht'
      exact ⟨ht, by rw [← Real.dist_eq]; exact ht'⟩
    · rintro _ ⟨a, ⟨ha, ha'⟩, rfl⟩ _ ⟨b, ⟨hb, hb'⟩, rfl⟩
      refine (hdF a ha b hb).trans_lt ?_
      calc |F a - F b| = |(F a - F c) - (F b - F c)| := by congr 1; ring
        _ ≤ |F a - F c| + |F b - F c| := abs_sub _ _
        _ < ε := by linarith
  have h0 : (𝓝[Ioo 0 T] (0 : ℝ)).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsGT hT]; infer_instance
  have hTn : (𝓝[Ioo 0 T] T).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT hT]; infer_instance
  obtain ⟨y₀, hy₀⟩ := hlim 0 ⟨le_rfl, hT.le⟩ h0
  obtain ⟨y₁, hy₁⟩ := hlim T ⟨hT.le, le_rfl⟩ hTn
  rw [nhdsWithin_Ioo_eq_nhdsGT hT] at hy₀
  rw [nhdsWithin_Ioo_eq_nhdsLT hT] at hy₁
  have hγc : ContinuousOn (extendFrom (Ioo 0 T) η) (Icc 0 T) := continuousOn_Icc_extendFrom_Ioo hη hy₀ hy₁
  have hγe : EqOn (extendFrom (Ioo 0 T) η) η (Ioo 0 T) := fun t ht => extendFrom_eq (subset_closure ht) (hη t ht)
  refine ⟨extendFrom (Ioo 0 T) η, hγc, hγe, fun a ha b hb hab => ?_⟩
  rw [hsub a ha b hb]
  -- by continuity
  have hcl : ∀ p ∈ Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T, dist (extendFrom (Ioo 0 T) η p.1) (extendFrom (Ioo 0 T) η p.2) ≤ |F p.1 - F p.2| := by
    have m1 : MapsTo Prod.fst (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) (Icc 0 T) := fun p hp => hp.1
    have m2 : MapsTo Prod.snd (Icc (0 : ℝ) T ×ˢ Icc (0 : ℝ) T) (Icc 0 T) := fun p hp => hp.2
    have h1 : ContinuousOn (fun p : ℝ × ℝ => dist (extendFrom (Ioo 0 T) η p.1) (extendFrom (Ioo 0 T) η p.2)) (Icc 0 T ×ˢ Icc 0 T) := continuous_dist.comp_continuousOn ((hγc.comp continuousOn_fst m1).prodMk (hγc.comp continuousOn_snd m2))
    have h2 : ContinuousOn (fun p : ℝ × ℝ => |F p.1 - F p.2|) (Icc 0 T ×ˢ Icc 0 T) := ((hFc.comp continuousOn_fst m1).sub (hFc.comp continuousOn_snd m2)).abs
    have h3 : closure (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T) = Icc 0 T ×ˢ Icc 0 T := by rw [closure_prod_eq, closure_Ioo hT.ne]
    intro p hp
    have hp' : p ∈ closure (Ioo (0 : ℝ) T ×ˢ Ioo (0 : ℝ) T) := by rw [h3]; exact hp
    refine ContinuousWithinAt.closure_le hp' ((h1 p hp).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) ((h2 p hp).mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)) fun q hq => ?_
    rw [hγe hq.1, hγe hq.2]; exact hdF _ hq.1 _ hq.2
  have hmono : F a ≤ F b := by
    have h5 := hsub a ha b hb
    have h6 : 0 ≤ ∫ t in a..b, w t := integral_nonneg hab fun t _ => hw0 t
    linarith
  have h4 := hcl (a, b) ⟨ha, hb⟩
  rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hmono)] at h4

/-! ### The half circles -/

/-- The point of the half circle of radius `x` with the argument `θ`. -/
def rayPt (x θ : ℝ) : ℂ := (x : ℂ) * exp (θ * I)

lemma rayPt_im (x θ : ℝ) : (rayPt x θ).im = x * Real.sin θ := by rw [rayPt, im_ofReal_mul, exp_ofReal_mul_I_im]

lemma rayPt_mem {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo 0 Real.pi) : rayPt x θ ∈ upper := by
  show 0 < (rayPt x θ).im
  rw [rayPt_im]; exact mul_pos hx (Real.sin_pos_of_mem_Ioo hθ)

lemma arg_rayPt {x θ : ℝ} (hx : 0 < x) (hθ : θ ∈ Ioo 0 Real.pi) : arg (rayPt x θ) = θ := by
  rw [rayPt, exp_mul_I]
  exact arg_mul_cos_add_sin_mul_I hx ⟨by linarith [hθ.1, Real.pi_pos], hθ.2.le⟩

lemma continuous_rayPt (x : ℝ) : Continuous (rayPt x) := by unfold rayPt; fun_prop

lemma hasDerivAt_rayPt (x θ : ℝ) : HasDerivAt (rayPt x) (rayPt x θ * I) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by simpa using (hasDerivAt_id θ).ofReal_comp.mul_const I
  have h2 := (h1.cexp).const_mul (x : ℂ)
  refine h2.congr_deriv ?_
  show (x : ℂ) * (exp (θ * I) * I) = (x : ℂ) * exp (θ * I) * I
  ring

/-- The speed of the image of a half circle. -/
def raySpeed (R : ℂ → ℂ) (x θ : ℝ) : ℝ := x * ‖deriv R (rayPt x θ)‖

variable {R : ℂ → ℂ} {x : ℝ}

lemma raySpeed_nonneg (hx : 0 < x) (θ : ℝ) : 0 ≤ raySpeed R x θ := mul_nonneg hx.le (norm_nonneg _)

lemma continuousOn_raySpeed (hR : DifferentiableOn ℂ R upper) (hx : 0 < x) : ContinuousOn (raySpeed R x) (Ioo 0 Real.pi) :=
  continuousOn_const.mul (((hR.deriv isOpen_upper).continuousOn.comp (continuous_rayPt x).continuousOn fun _ hθ => rayPt_mem hx hθ).norm)

lemma continuousOn_halfCircle (hR : DifferentiableOn ℂ R upper) (hx : 0 < x) : ContinuousOn (fun θ => R (rayPt x θ)) (Ioo 0 Real.pi) :=
  hR.continuousOn.comp (continuous_rayPt x).continuousOn fun _ hθ => rayPt_mem hx hθ

/-- The speed bounds the distances. -/
lemma ray_dist (hR : DifferentiableOn ℂ R upper) (hx : 0 < x) {a b : ℝ} (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) (hab : a ≤ b) : dist (R (rayPt x a)) (R (rayPt x b)) ≤ ∫ t in a..b, raySpeed R x t := by
  have hsub : Icc a b ⊆ Ioo 0 Real.pi := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
  have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun θ => R (rayPt x θ)) (deriv R (rayPt x t) * (rayPt x t * I)) t := fun t ht => by
    rw [uIcc_of_le hab] at ht
    have h1 := (hR.differentiableAt (isOpen_upper.mem_nhds (rayPt_mem hx (hsub ht)))).hasDerivAt
    exact h1.comp t (hasDerivAt_rayPt x t)
  have hc : ContinuousOn (fun t => deriv R (rayPt x t) * (rayPt x t * I)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact ((hR.deriv isOpen_upper).continuousOn.comp (continuous_rayPt x).continuousOn fun t ht => rayPt_mem hx (hsub ht)).mul ((continuous_rayPt x).continuousOn.mul continuousOn_const)
  rw [dist_comm, dist_eq_norm, ← integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
  refine (intervalIntegral.norm_integral_le_integral_norm hab).trans (le_of_eq (integral_congr fun t _ => ?_))
  show ‖deriv R (rayPt x t) * (rayPt x t * I)‖ = _
  rw [norm_mul, norm_mul, norm_I, mul_one, rayPt, norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hx.le, raySpeed, rayPt, mul_comm]

/-! ### The end of a half circle -/

lemma rayPt_pi (x : ℝ) : rayPt x Real.pi = -(x : ℂ) := by rw [rayPt, exp_pi_mul_I]; ring

lemma pi_mul_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : Real.pi * t ∈ Ioo 0 Real.pi := ⟨mul_pos Real.pi_pos ht.1, by nlinarith [Real.pi_pos, ht.2]⟩

/-- **A half circle does not end at a point of the domain.** -/
theorem not_tendsto_ray {P₁ : ℂ → ℂ} {Y : Set ℂ} (hP : IsDiscCov P₁ (ball 0 1) Y) (hY : IsOpen Y) (hx : 0 < x) {y : ℂ} (hy : y ∈ Y) : ¬ Tendsto (fun θ => (P₁ ∘ uncayley) (rayPt x θ)) (𝓝[<] Real.pi) (𝓝 y) := by
  intro h
  classical
  have hpi := Real.pi_pos
  have hRd := hP.halfPlane.1
  have hRm := hP.halfPlane.2.1
  have h2 : ∀ {t : ℝ}, 0 < t → t < 1 / 2 → 2 * Real.pi * t ∈ Ioo 0 Real.pi := fun h1 h2 => ⟨by positivity, by nlinarith⟩
  set c : ℝ → ℂ := fun t => if t < 1 / 2 then (P₁ ∘ uncayley) (rayPt x (2 * Real.pi * t)) else y with hc
  have hcc : ContinuousOn c (Ioo 0 1) := by
    intro t ht
    refine ContinuousAt.continuousWithinAt ?_
    rcases lt_trichotomy t (1 / 2) with h1 | h1 | h1
    · have h3 : ContinuousAt (fun t : ℝ => (P₁ ∘ uncayley) (rayPt x (2 * Real.pi * t))) t := by
        have h4 := (continuousOn_halfCircle hRd hx).continuousAt (Ioo_mem_nhds (h2 ht.1 h1).1 (h2 ht.1 h1).2)
        exact ContinuousAt.comp (f := fun t : ℝ => 2 * Real.pi * t) h4 (by fun_prop)
      refine h3.congr ?_
      filter_upwards [Iio_mem_nhds h1] with s hs
      simp only [hc]; rw [ite_eq_left (show s < 1 / 2 from hs)]
    · subst h1
      have hval : c (1 / 2) = y := by simp only [hc]; rw [ite_eq_right (lt_irrefl _)]
      rw [ContinuousAt, hval, ← nhdsLT_sup_nhdsGE]
      refine Tendsto.sup ?_ ?_
      · have h3 : Tendsto (fun t : ℝ => 2 * Real.pi * t) (𝓝[<] (1 / 2 : ℝ)) (𝓝[<] Real.pi) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h4 : Tendsto (fun t : ℝ => 2 * Real.pi * t) (𝓝 (1 / 2)) (𝓝 (2 * Real.pi * (1 / 2))) := (by fun_prop : Continuous fun t : ℝ => 2 * Real.pi * t).tendsto _
            rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring] at h4
            exact h4.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht'
            have : t < 1 / 2 := ht'
            show 2 * Real.pi * t < Real.pi; nlinarith
        refine (h.comp h3).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht'
        simp only [hc]; rw [ite_eq_left (show t < 1 / 2 from ht')]; rfl
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t ht'
        simp only [hc]; rw [ite_eq_right (not_lt.2 (show 1 / 2 ≤ t from ht'))]
    · refine continuousAt_const.congr (f := fun _ => y) ?_
      filter_upwards [Ioi_mem_nhds h1] with s hs
      simp only [hc]; rw [ite_eq_right (not_lt.2 (le_of_lt hs))]
  have hcm : MapsTo c (Ioo 0 1) Y := fun t ht => by
    simp only [hc]
    split_ifs with h1
    exacts [hRm (rayPt_mem hx (h2 ht.1 h1)), hy]
  have hq : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨σ, s1, s2, s3, s4⟩ := exists_path_lift hP hY hcc hcm hq (rayPt_mem hx (h2 (t := 1 / 4) (by norm_num) (by norm_num))) (by simp only [hc]; rw [ite_eq_left (by norm_num)])
  -- the lift is the half circle
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have ht2 : ∀ t ∈ Ioo (0 : ℝ) 1, t / 2 ∈ Ioo (0 : ℝ) 1 ∧ t / 2 < 1 / 2 := fun t ht => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, by linarith [ht.2]⟩
  have l1 : IsLift P₁ (fun t => (P₁ ∘ uncayley) (rayPt x (Real.pi * t))) (fun t => σ (t / 2)) := ⟨s1.comp (by fun_prop) fun t ht => (ht2 t ht).1, fun t ht => s2 (ht2 t ht).1, fun t ht => by
    rw [s3 _ (ht2 t ht).1]; simp only [hc]; rw [ite_eq_left (ht2 t ht).2, show 2 * Real.pi * (t / 2) = Real.pi * t by ring]⟩
  have l2 : IsLift P₁ (fun t => (P₁ ∘ uncayley) (rayPt x (Real.pi * t))) (fun t => rayPt x (Real.pi * t)) := ⟨((continuous_rayPt x).comp (by fun_prop)).continuousOn, fun t ht => rayPt_mem hx (pi_mul_mem ht), fun t _ => rfl⟩
  have he := l1.eqOn hP l2 hhalf (by
    show σ (1 / 2 / 2) = rayPt x (Real.pi * (1 / 2))
    rw [show (1 / 2 / 2 : ℝ) = 1 / 4 by norm_num, s4]; congr 1; ring)
  have hlim : Tendsto (fun t : ℝ => (σ (t / 2)).im) (𝓝[<] 1) (𝓝 (σ (1 / 2)).im) := by
    have h3 : ContinuousAt σ (1 / 2) := s1.continuousAt (Ioo_mem_nhds hhalf.1 hhalf.2)
    have h4 : ContinuousAt (fun t : ℝ => (σ (t / 2)).im) 1 := continuous_im.continuousAt.comp (ContinuousAt.comp (f := fun t : ℝ => t / 2) (by simpa using h3) (by fun_prop))
    simpa using h4.tendsto.mono_left nhdsWithin_le_nhds
  have hlim' : Tendsto (fun t : ℝ => (rayPt x (Real.pi * t)).im) (𝓝[<] 1) (𝓝 0) := by
    have h3 : Continuous fun t : ℝ => (rayPt x (Real.pi * t)).im := continuous_im.comp ((continuous_rayPt x).comp (by fun_prop))
    have h4 := h3.tendsto 1
    rw [mul_one, rayPt_pi, neg_im, ofReal_im, neg_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have h5 : (σ (1 / 2)).im = 0 := tendsto_nhds_unique hlim (hlim'.congr' (by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact congrArg im (he ht).symm))
  have h6 : 0 < (σ (1 / 2)).im := s2 hhalf
  exact h6.ne' h5

/-- **A half circle is not a trivial path.** -/
theorem not_trivial_ray {P P₁ : ℂ → ℂ} {Y K : Set ℂ} (hP : Dom Y P) (hR : RingCov Y K P₁) (hx : 0 < x) (hσ : IsPath Y K K fun t => (P₁ ∘ uncayley) (rayPt x (Real.pi * t))) : ¬ Trivial Y K fun t => (P₁ ∘ uncayley) (rayPt x (Real.pi * t)) := by
  intro htr
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  have hpi := Real.pi_pos
  obtain ⟨m, -, -, -, hm, -, -, -⟩ := exists_hasMarks hP hR hR hσ
  set τ : ℝ → ℂ := fun t => m.onPlane (rayPt x (Real.pi * t)) with hτ
  have hm1 : ∀ t ∈ Ioo (0 : ℝ) 1, rayPt x (Real.pi * t) ∈ upper := fun t ht => rayPt_mem hx (pi_mul_mem ht)
  have l : IsLift P (fun t => (P₁ ∘ uncayley) (rayPt x (Real.pi * t))) τ := ⟨(Branch.onPlane_diff m).continuousOn.comp ((continuous_rayPt x).comp (by fun_prop)).continuousOn hm1, fun t ht => Moebius.onPlane_im (hm1 t ht), fun t ht => hm _ (hm1 t ht)⟩
  have b0 : Begins τ m := fun θ hθ => by
    filter_upwards [hI, Ioo_mem_nhdsGT (div_pos hθ hpi)] with t ht ht'
    refine ⟨_, ⟨hm1 t ht, ?_⟩, rfl⟩
    rw [arg_rayPt hx (pi_mul_mem ht)]
    have := (lt_div_iff₀ hpi).1 ht'.2; linarith
  obtain ⟨m', n', hm', hn', b1, b2⟩ := l.exists_marks hP hR hR hσ
  have h1 := (trivial_iff hP hR ⟨τ, l, hm', hn', b1, b2⟩).1 htr
  have h2 : Begins (rev τ) m := (begins_iff hR hm hm' b0 b1 _).2 ((h1 _).2 b2)
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := (((h2 (Real.pi / 2) (by positivity)).and hI).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))).exists
  obtain ⟨w, ⟨hw, hwa⟩, hwe⟩ := t1
  have h3 : w = rayPt x (Real.pi * (1 - t)) := injOn_onPlane m hw (hm1 _ (mem_rev t2)) hwe
  rw [h3, arg_rayPt hx (pi_mul_mem (mem_rev t2))] at hwa
  nlinarith [t3.2]

/-! ### The length of a half circle -/

/-- The length element along a half circle for the averaged metric and a constant. -/
def rayLen (ρ : ℂ → ℝ≥0∞) (Y : Set ℂ) (lam : ℝ) (R : ℂ → ℂ) (x θ : ℝ) : ℝ≥0∞ := (avg ρ Y (R (rayPt x θ)) + ENNReal.ofReal lam) * ENNReal.ofReal (raySpeed R x θ)

/-- **Every half circle is long.** `ρ` is admissible for the curves from the bush `K i` to the other bushes and to the outer piece, and the loops of `K i` around the others are not small. -/
theorem ray_long {k : ℕ} {Y E₀ : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ} {P : ℂ → ℂ} (H : HoledDomain Y E₀ K z₀ Pa) (hE₀ : IsClosed E₀) (hP : Dom Y P) {i : Fin k} (hnt : (K i).Nontrivial)
    (hloop : ∀ (T : Set ℂ) (j : Fin k), IsCompact T → Disjoint (K j) (K i ∪ T) → Disjoint (K j) (Tiles.outer (K i ∪ T)) → diam (K i) ≤ k * diam T) {ρ : ℂ → ℝ≥0∞} (hρ : Measurable ρ) {lam : ℝ} (hlam : 0 < lam) (hlam' : (k : ℝ) < 4 * lam * diam (K i))
    (hadm : ∀ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) → γ 0 ∈ K i → MapsTo γ (Ioo 0 1) Y → (γ 1 ∈ E₀ ∨ ∃ j ≠ i, γ 1 ∈ K j) → IsArc (γ '' Icc 0 1) → 1 ≤ ∫⁻ z in γ '' Icc 0 1, ρ z ∂μH[1]) (hx : 0 < x) :
    ENNReal.ofReal (1 / 4) ≤ ∫⁻ θ in Ioo 0 Real.pi, rayLen ρ Y lam (Pa i ∘ uncayley) x θ := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hpi := Real.pi_pos
  set R := Pa i ∘ uncayley with hRdef
  have hcov := (H.ringCov i).cov
  have hRd : DifferentiableOn ℂ R upper := hcov.halfPlane.1
  have hRm : MapsTo R upper Y := hcov.halfPlane.2.1
  obtain ⟨l, hl⟩ := (H.ringCov i).ring
  have hYn : Yᶜ.Nonempty := by
    obtain ⟨y, hy⟩ := H.nonempty i
    exact ⟨y, fun h => disjoint_left.1 (H.off i) hy h⟩
  set w := raySpeed R x with hw
  have hw0 : ∀ θ, 0 ≤ w θ := raySpeed_nonneg hx
  have hwc : ContinuousOn w (Ioo 0 Real.pi) := continuousOn_raySpeed hRd hx
  -- the two parts of the length
  have hpart : ENNReal.ofReal lam * ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (w θ) ≤ ∫⁻ θ in Ioo 0 Real.pi, rayLen ρ Y lam R x θ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun θ => mul_le_mul_left (le_add_left le_rfl) _
  have hpart' : ∫⁻ θ in Ioo 0 Real.pi, avg ρ Y (R (rayPt x θ)) * ENNReal.ofReal (w θ) ≤ ∫⁻ θ in Ioo 0 Real.pi, rayLen ρ Y lam R x θ := lintegral_mono fun θ => mul_le_mul_left le_self_add _
  have hWlt : ∫⁻ θ in Ioo 0 Real.pi, ENNReal.ofReal (w θ) < ENNReal.ofReal (1 / (4 * lam)) := by
    have h1 := hpart.trans_lt hlt
    have h2 : ENNReal.ofReal (1 / 4) = ENNReal.ofReal lam * ENNReal.ofReal (1 / (4 * lam)) := by rw [← ENNReal.ofReal_mul hlam.le]; congr 1; field_simp
    rw [h2] at h1
    exact lt_of_mul_lt_mul_left' h1
  have hwm : AEStronglyMeasurable w (volume.restrict (Ioo 0 Real.pi)) := hwc.aestronglyMeasurable measurableSet_Ioo
  have hwi' : IntegrableOn w (Ioo 0 Real.pi) := ⟨hwm, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hw0)]; exact hWlt.trans ENNReal.ofReal_lt_top⟩
  have hwi : IntervalIntegrable w volume 0 Real.pi := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le, integrableOn_Ioc_iff_integrableOn_Ioo]; exact hwi'
  have hW : ∫ θ in (0 : ℝ)..Real.pi, w θ < 1 / (4 * lam) := by
    rw [integral_of_le hpi.le, integral_Ioc_eq_integral_Ioo, integral_eq_lintegral_of_nonneg_ae (.of_forall hw0) hwm]
    have := (ENNReal.toReal_lt_toReal (hWlt.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).2 hWlt
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  -- the closed curve
  obtain ⟨γ, g1, g2, g3⟩ := exists_closed_curve hpi (continuousOn_halfCircle hRd hx) hwi hw0 fun a ha b hb hab => ray_dist hRd hx ha hb hab
  have hγY : MapsTo γ (Ioo 0 Real.pi) Y := fun θ hθ => by rw [g2 hθ]; exact hRm (rayPt_mem hx hθ)
  have h0I : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, hpi.le⟩
  have hπI : Real.pi ∈ Icc 0 Real.pi := ⟨hpi.le, le_rfl⟩
  have hKn := H.nonempty i
  have hstart : ∀ ε > 0, ∀ᶠ θ in 𝓝[>] (0 : ℝ), infDist (R (rayPt x θ)) (K i) < ε := fun ε hε => by
    obtain ⟨θ₀, hθ₀, h1⟩ := exists_low_near hl hε
    filter_upwards [Ioo_mem_nhdsGT (lt_min hθ₀ hpi)] with θ hθ
    have hθ' : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
    exact h1 _ (rayPt_mem hx hθ') (by rw [arg_rayPt hx hθ']; exact hθ.2.trans_le (min_le_left _ _))
  have hlim0 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsGT hpi]; exact (g1 0 h0I).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hlim1 : Tendsto γ (𝓝[<] Real.pi) (𝓝 (γ Real.pi)) := by
    rw [← nhdsWithin_Ioo_eq_nhdsLT hpi]; exact (g1 _ hπI).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have hγ0 : γ 0 ∈ K i := by
    refine ((H.compact i).isClosed.mem_iff_infDist_zero hKn).2 (tendsto_nhds_unique (((continuous_infDist_pt (K i)).tendsto _).comp hlim0) ?_)
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hstart ε hε, Ioo_mem_nhdsGT hpi] with θ h1 h2
    rw [Function.comp_apply, g2 h2, Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]; exact h1
  have hγ0Y : γ 0 ∉ Y := fun h => disjoint_left.1 (H.off i) hγ0 h
  by_cases hend : γ Real.pi ∈ Y
  · refine not_tendsto_ray hcov H.isOpen hx hend (hlim1.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT hpi] with θ hθ using g2 hθ
  by_cases hback : γ Real.pi ∈ K i
  · -- the curve returns to the bush
    have hσe : ∀ t ∈ Ioo (0 : ℝ) 1, R (rayPt x (Real.pi * t)) = γ (Real.pi * t) := fun t ht => (g2 (pi_mul_mem ht)).symm
    have hσ : IsPath Y (K i) (K i) fun t => (Pa i ∘ uncayley) (rayPt x (Real.pi * t)) := by
      refine ⟨(continuousOn_halfCircle hRd hx).comp (by fun_prop) fun t ht => pi_mul_mem ht, fun t ht => hRm (rayPt_mem hx (pi_mul_mem ht)), ?_, ?_⟩
      · rw [Metric.tendsto_nhds]
        intro ε hε
        have h1 : Tendsto (fun t : ℝ => Real.pi * t) (𝓝[>] 0) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h2 := (by fun_prop : Continuous fun t : ℝ => Real.pi * t).tendsto 0
            rw [mul_zero] at h2; exact h2.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos hpi ht
        filter_upwards [h1.eventually (hstart ε hε)] with t ht
        rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]; exact ht
      · have h1 : Tendsto (fun t : ℝ => Real.pi * (1 - t)) (𝓝[>] 0) (𝓝[<] Real.pi) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h2 := (by fun_prop : Continuous fun t : ℝ => Real.pi * (1 - t)).tendsto 0
            rw [sub_zero, mul_one] at h2; exact h2.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with t ht
            have ht' : 0 < t := ht
            show Real.pi * (1 - t) < Real.pi; nlinarith
        have h3 := ((continuous_infDist_pt (K i)).tendsto _).comp (hlim1.comp h1)
        rw [infDist_zero_of_mem hback] at h3
        refine h3.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht
        show infDist (γ (Real.pi * (1 - t))) (K i) = infDist (R (rayPt x (Real.pi * (1 - t)))) (K i)
        rw [hσe _ (mem_rev ht)]
    refine not_trivial_ray hP (H.ringCov i) hx hσ (trivial_of_small H hE₀ hP hnt hloop hσ ?_)
    have h1 : diam ((fun t => (Pa i ∘ uncayley) (rayPt x (Real.pi * t))) '' Ioo 0 1) ≤ 1 / (4 * lam) := by
      refine diam_le_of_forall_dist_le (by positivity) ?_
      have h2 : ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, a ≤ b → dist (R (rayPt x (Real.pi * a))) (R (rayPt x (Real.pi * b))) ≤ 1 / (4 * lam) := fun a ha b hb hab => by
        have hab' := mul_le_mul_of_nonneg_left hab hpi.le
        refine (ray_dist hRd hx (pi_mul_mem ha) (pi_mul_mem hb) hab').trans (le_trans ?_ hW.le)
        exact integral_mono_interval (pi_mul_mem ha).1.le hab' (pi_mul_mem hb).2.le (.of_forall hw0) hwi
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rcases le_total a b with hab | hab
      · exact h2 a ha b hb hab
      · rw [dist_comm]; exact h2 b hb a ha hab
    calc (k : ℝ) * diam _ ≤ k * (1 / (4 * lam)) := by gcongr
      _ < diam (K i) := by rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
  · -- the curve goes to another bush or to the outer piece
    have hgoal : γ Real.pi ∈ E₀ ∨ ∃ j ≠ i, γ Real.pi ∈ K j := by
      rcases H.pieces.cover _ hend with h | ⟨j, h⟩
      · exact .inl h
      · exact .inr ⟨j, fun hj => hback (hj ▸ h), h⟩
    obtain ⟨γ', s1, s2, s3, s4, s5, s6⟩ := exists_shifted_curve H.isOpen hYn hρ hpi.le g1 hwi g3 hγY
    have s4 := s4 hγ0Y
    have s5 := s5 hend
    have hv0 : ∀ t, 0 ≤ 5 / 4 * w t := fun t => mul_nonneg (by norm_num) (hw0 t)
    have hvi : IntervalIntegrable (fun t => 5 / 4 * w t) volume 0 Real.pi := hwi.const_mul _
    have himg : (fun t => γ' (Real.pi * t)) '' Icc 0 1 = γ' '' Icc 0 Real.pi := by
      have h1 : (fun t : ℝ => Real.pi * t) '' Icc 0 1 = Icc 0 Real.pi := by rw [image_mul_left_Icc hpi.le zero_le_one, mul_zero, mul_one]
      rw [← h1, image_image]
    have hlen : ∀ {ρ' : ℂ → ℝ≥0∞}, Measurable ρ' → ∫⁻ z in γ' '' Icc 0 Real.pi, ρ' z ∂μH[1] ≤ ∫⁻ t in Ioc 0 Real.pi, ρ' (γ' t) * ENNReal.ofReal (5 / 4 * w t) := fun h => lintegral_curve_le hpi.le s1 hvi hv0 s2 h
    have hfin : μH[1] (γ' '' Icc 0 Real.pi) ≠ ⊤ := by
      have h1 := hlen (ρ' := fun _ => 1) measurable_const
      rw [setLIntegral_const, one_mul] at h1
      refine (h1.trans_lt ?_).ne
      simp only [one_mul]
      have h2 := hvi.1
      exact (hasFiniteIntegral_iff_ofReal (.of_forall hv0)).1 h2.2
    have harc : IsArc (γ' '' Icc 0 Real.pi) := .of_isCompact (isCompact_Icc.image_of_continuousOn s1) (isPreconnected_Icc.image _ s1) hfin
    have h1 := hadm (fun t => γ' (Real.pi * t)) (s1.comp (by fun_prop) fun t ht => ⟨mul_nonneg hpi.le ht.1, by nlinarith [ht.2]⟩) (by rw [mul_zero, s4]; exact hγ0) (fun t ht => s3 (pi_mul_mem ht)) (by rw [mul_one, s5]; exact hgoal) (by rw [himg]; exact harc)
    rw [himg] at h1
    have h2 : ∫⁻ t in Ioc 0 Real.pi, avg ρ Y (γ t) * ENNReal.ofReal (w t) = ∫⁻ θ in Ioo 0 Real.pi, avg ρ Y (R (rayPt x θ)) * ENNReal.ofReal (w θ) := by
      rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm]
      exact setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => by rw [g2 hθ]
    have h3 := h1.trans ((hlen hρ).trans (s6.trans (by rw [h2])))
    have h4 : ENNReal.ofReal (5 / 4) * ∫⁻ θ in Ioo 0 Real.pi, avg ρ Y (R (rayPt x θ)) * ENNReal.ofReal (w θ) ≤ ENNReal.ofReal (5 / 4) * ENNReal.ofReal (1 / 4) := mul_le_mul_right (hpart'.trans hlt.le) _
    rw [← ENNReal.ofReal_mul (by norm_num)] at h4
    have h5 := h3.trans h4
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h5
    norm_num at h5

end

end MLC.Waves
