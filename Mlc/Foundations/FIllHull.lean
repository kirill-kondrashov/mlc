import Mlc.Research.AnnulusModulus
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A larger hull has the larger degeneration (register entry R220, node `V.3.1.4.3.1`)

The node `V.3.1.4.3.1` claims that for a finite-depth hull `T_N ⊇ T_∞` of the Cantor hull,
`𝒲(U ∖ T_∞) ≥ 𝒲(U ∖ T_N)`, where `𝒲(U ∖ T)` is the extremal width of the curves that join the
hull `T` to `∂U` in `U ∖ T` (the degeneration of `U ∖ T`, the reciprocal of its modulus). The register
entry R220 says that the inequality is reversed. This module proves the entry.

* **`pathMeasure γ a b`**: the arc-length measure of the `C¹` path `γ|[a,b]`, transported to the
  plane; **`joinFamily U T`**: the length measures of the `C¹` paths `γ : [a,b] → ℂ` with
  `γ a ∈ T`, `γ b ∉ U` and `γ (a,b) ⊆ U ∖ T`; **`hullWidth U T`**: its extremal width `𝒲(U ∖ T)`.
* **Theorem `hullWidth_mono`** (the correct direction): if `T ⊆ T'`, `T'` is closed and `T' ⊆ U`,
  then `𝒲(U ∖ T) ≤ 𝒲(U ∖ T')`: each curve from `T` to `∂U` contains, after its last visit to `T'`,
  a curve from `T'` to `∂U`.
* **`log_norm_le_integral`**: `log |γ b| − log |γ a| ≤ ∫_a^b |γ'| / |γ|` for a `C¹` path avoiding
  `0`, and **`ofReal_le_extLength_joinFamily_disc`**: `mod(𝔻 ∖ B̄(0,r)) ≥ log(1/r)/2π` for the
  joining curves (lengths for the metric `|dz|/|z|`).
* **Theorem `not_hullMonotonicityClaim`** (the refutation): for `U = 𝔻`, `T = B̄(0, 1/4)`,
  `T' = B̄(0, 1/2)`, the claimed `𝒲(U ∖ T) ≥ 𝒲(U ∖ T')` fails: `𝒲(U ∖ T) < 𝒲(U ∖ T')`.

So the Wave Lemma for `T_N` gives nothing for `T_∞`; the correct reduction needs a comparability
`𝒲(U ∖ T_∞) ≤ C 𝒲(U ∖ T′)` for a finite sub-hull `T′ ⊆ T_∞`, which is not proved here.
-/

namespace MLC.Foundations.Ill

open MeasureTheory ENNReal Set Metric Real MLC.Research

noncomputable section

/-- The arc-length measure of the path `γ` on `(a, b]`, transported to the plane. -/
def pathMeasure (γ : ℝ → ℂ) (a b : ℝ) : Measure ℂ :=
  (((volume : Measure ℝ).withDensity fun t => ENNReal.ofReal ‖deriv γ t‖).restrict (Ioc a b)).map γ

/-- **The curves joining the hull `T` to `∂U` in `U ∖ T`**: the length measures of the `C¹` paths
`γ : [a, b] → ℂ` with `γ a ∈ T`, `γ b ∉ U` and `γ t ∈ U ∖ T` for `a < t < b`. -/
def joinFamily (U T : Set ℂ) : Set (Measure ℂ) :=
  {μ | ∃ (γ : ℝ → ℂ) (a b : ℝ), a < b ∧ ContDiff ℝ 1 γ ∧ γ a ∈ T ∧ γ b ∉ U ∧
    (∀ t ∈ Ioo a b, γ t ∈ U \ T) ∧ μ = pathMeasure γ a b}

/-- **The degeneration `𝒲(U ∖ T)`**: the extremal width of the curves joining `T` to `∂U`. -/
def hullWidth (U T : Set ℂ) : ℝ≥0∞ := extWidth volume (joinFamily U T)

lemma pathMeasure_mono {γ : ℝ → ℂ} {a b c : ℝ} (hγ : Continuous γ) (h : a ≤ c) :
    pathMeasure γ c b ≤ pathMeasure γ a b :=
  Measure.map_mono (Measure.restrict_mono (Ioc_subset_Ioc_left h) le_rfl) hγ.measurable

/-- **A larger hull has the larger degeneration**: `T ⊆ T'` closed, `T' ⊆ U` give
`𝒲(U ∖ T) ≤ 𝒲(U ∖ T')`. -/
theorem hullWidth_mono {U T T' : Set ℂ} (hTT' : T ⊆ T') (hT' : IsClosed T') (hT'U : T' ⊆ U) :
    hullWidth U T ≤ hullWidth U T' := by
  unfold hullWidth extWidth
  refine ENNReal.inv_le_inv.2 (extLength_mono fun μ hμ => ?_)
  obtain ⟨γ, a, b, hab, hγ, ha, hb, hmid, rfl⟩ := hμ
  have hc : Continuous γ := hγ.continuous
  set F : Set ℝ := Icc a b ∩ γ ⁻¹' T' with hF
  have hFc : IsClosed F := isClosed_Icc.inter (hT'.preimage hc)
  have haF : a ∈ F := ⟨⟨le_rfl, hab.le⟩, hTT' ha⟩
  have hFb : BddAbove F := ⟨b, fun t ht => ht.1.2⟩
  set σ := sSup F with hσ
  have hσF : σ ∈ F := hFc.csSup_mem ⟨a, haF⟩ hFb
  have haσ : a ≤ σ := le_csSup hFb haF
  have hσb : σ < b := by
    refine lt_of_le_of_ne hσF.1.2 fun h => hb ?_
    rw [← h]
    exact hT'U hσF.2
  refine ⟨pathMeasure γ σ b, ⟨γ, σ, b, hσb, hγ, hσF.2, hb, fun t ht => ?_, rfl⟩,
    pathMeasure_mono hc haσ⟩
  have htab : t ∈ Ioo a b := ⟨haσ.trans_lt ht.1, ht.2⟩
  refine ⟨(hmid t htab).1, fun htT' => ?_⟩
  have : t ≤ σ := le_csSup hFb ⟨⟨htab.1.le, htab.2.le⟩, htT'⟩
  linarith [ht.1]

/-! ### The length of a joining curve for the metric `|dz|/|z|` -/

/-- **The logarithmic length bound**: for a `C¹` path that avoids `0` on `[a, b]`,
`log |γ b| − log |γ a| ≤ ∫_a^b |γ'| / |γ|`. -/
theorem log_norm_le_integral {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) (hγ : ContDiff ℝ 1 γ)
    (hpos : ∀ t ∈ Icc a b, γ t ≠ 0) :
    Real.log ‖γ b‖ - Real.log ‖γ a‖ ≤ ∫ t in a..b, ‖deriv γ t‖ / ‖γ t‖ := by
  have hc : Continuous γ := hγ.continuous
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hder : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.differentiable one_ne_zero t).hasDerivAt
  set F : ℝ → ℝ := fun t => Real.log (‖γ t‖ ^ 2)
  set F' : ℝ → ℝ := fun t => 2 * inner ℝ (γ t) (deriv γ t) / ‖γ t‖ ^ 2
  have hnz : ∀ t ∈ Icc a b, ‖γ t‖ ^ 2 ≠ 0 := fun t ht =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hpos t ht))
  have hFc : ContinuousOn F (Icc a b) :=
    ContinuousOn.log ((hc.norm.pow 2).continuousOn) hnz
  have hFd : ∀ t ∈ Ioo a b, HasDerivAt F (F' t) t := fun t ht =>
    ((hder t).norm_sq).log (hnz t (Ioo_subset_Icc_self ht))
  have hF'c : ContinuousOn F' (Icc a b) := by
    refine ContinuousOn.div ?_ ((hc.norm.pow 2).continuousOn) hnz
    exact (continuous_const.mul (continuous_inner.comp (hc.prodMk hd))).continuousOn
  have hgc : ContinuousOn (fun t => 2 * (‖deriv γ t‖ / ‖γ t‖)) (Icc a b) :=
    continuousOn_const.mul (ContinuousOn.div hd.norm.continuousOn hc.norm.continuousOn
      fun t ht => norm_ne_zero_iff.2 (hpos t ht))
  have hint : IntervalIntegrable F' volume a b :=
    (hF'c.mono (uIcc_of_le hab).subset).intervalIntegrable
  have hint2 : IntervalIntegrable (fun t => 2 * (‖deriv γ t‖ / ‖γ t‖)) volume a b :=
    (hgc.mono (uIcc_of_le hab).subset).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hFc hFd hint
  have hmono : ∫ t in a..b, F' t ≤ ∫ t in a..b, 2 * (‖deriv γ t‖ / ‖γ t‖) := by
    refine intervalIntegral.integral_mono_on hab hint hint2 fun t ht => ?_
    have hn : 0 < ‖γ t‖ := norm_pos_iff.2 (hpos t ht)
    have hi := real_inner_le_norm (γ t) (deriv γ t)
    simp only [F']
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (‖deriv γ t‖ / ‖γ t‖) * ‖γ t‖ ^ 2 = 2 * (‖γ t‖ * ‖deriv γ t‖) := by
      field_simp
    rw [this]
    linarith
  rw [intervalIntegral.integral_const_mul] at hmono
  simp only [F, Real.log_pow] at hFTC
  push_cast at hFTC
  linarith

/-- The length of a curve joining `B̄(0, r)` to `∂𝔻` for the metric `|dz|/|z|` on
`{r < |z| ≤ 1}` is at least `log (1/r)`. -/
theorem ofReal_log_le_rhoLength {r : ℝ} (hr : 0 < r) (_hr1 : r < 1) {μ : Measure ℂ}
    (hμ : μ ∈ joinFamily (ball (0 : ℂ) 1) (closedBall 0 r)) :
    ENNReal.ofReal (Real.log (1 / r)) ≤ rhoLength (annulusMetric r 1) μ := by
  obtain ⟨γ, a, b, hab, hγ, ha, hb, hmid, rfl⟩ := hμ
  have hc : Continuous γ := hγ.continuous
  have hd : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  have hmid' : ∀ t ∈ Ioo a b, r < ‖γ t‖ ∧ ‖γ t‖ < 1 := fun t ht => by
    obtain ⟨h1, h2⟩ := hmid t ht
    rw [mem_ball_zero_iff] at h1
    rw [mem_closedBall_zero_iff, not_le] at h2
    exact ⟨h2, h1⟩
  have hlow : ∀ t ∈ Icc a b, r ≤ ‖γ t‖ := by
    have hcl : IsClosed {t : ℝ | r ≤ ‖γ t‖} := isClosed_le continuous_const hc.norm
    have hsub : Ioo a b ⊆ {t : ℝ | r ≤ ‖γ t‖} := fun t ht => (hmid' t ht).1.le
    have := hcl.closure_subset_iff.2 hsub
    rwa [closure_Ioo hab.ne] at this
  have hpos : ∀ t ∈ Icc a b, γ t ≠ 0 := fun t ht =>
    norm_ne_zero_iff.1 (lt_of_lt_of_le hr (hlow t ht)).ne'
  have hlog := log_norm_le_integral hab.le hγ hpos
  have ha' : ‖γ a‖ ≤ r := mem_closedBall_zero_iff.1 ha
  have hb' : 1 ≤ ‖γ b‖ := by rwa [mem_ball_zero_iff, not_lt] at hb
  have hlog2 : Real.log (1 / r) ≤ ∫ t in a..b, ‖deriv γ t‖ / ‖γ t‖ := by
    have h1 : Real.log 1 ≤ Real.log ‖γ b‖ := Real.log_le_log one_pos hb'
    have h2 : Real.log ‖γ a‖ ≤ Real.log r :=
      Real.log_le_log (norm_pos_iff.2 (hpos a ⟨le_rfl, hab.le⟩)) ha'
    rw [one_div, Real.log_inv]
    rw [Real.log_one] at h1
    linarith
  -- the integral as a lower integral
  have hgc : ContinuousOn (fun t => ‖deriv γ t‖ / ‖γ t‖) (Icc a b) :=
    ContinuousOn.div hd.norm.continuousOn hc.norm.continuousOn
      fun t ht => norm_ne_zero_iff.2 (hpos t ht)
  have hgi : IntegrableOn (fun t => ‖deriv γ t‖ / ‖γ t‖) (Ioo a b) :=
    (hgc.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have heq : ∫ t in a..b, ‖deriv γ t‖ / ‖γ t‖ = ∫ t in Ioo a b, ‖deriv γ t‖ / ‖γ t‖ := by
    rw [intervalIntegral.integral_of_le hab.le, integral_Ioc_eq_integral_Ioo]
  rw [heq] at hlog2
  have hlint : ENNReal.ofReal (∫ t in Ioo a b, ‖deriv γ t‖ / ‖γ t‖) =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (‖deriv γ t‖ / ‖γ t‖) :=
    ofReal_integral_eq_lintegral_ofReal hgi
      (Filter.Eventually.of_forall fun t => div_nonneg (norm_nonneg _) (norm_nonneg _))
  have hρm := measurable_annulusMetric r 1
  have hfm : Measurable fun t => ENNReal.ofReal ‖deriv γ t‖ :=
    hd.norm.measurable.ennreal_ofReal
  unfold rhoLength pathMeasure
  rw [lintegral_map hρm hc.measurable,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hfm (g := fun t => annulusMetric r 1 (γ t))
      (hρm.comp hc.measurable) measurableSet_Ioc]
  calc ENNReal.ofReal (Real.log (1 / r))
      ≤ ENNReal.ofReal (∫ t in Ioo a b, ‖deriv γ t‖ / ‖γ t‖) := ENNReal.ofReal_le_ofReal hlog2
    _ = ∫⁻ t in Ioo a b, ENNReal.ofReal (‖deriv γ t‖ / ‖γ t‖) := hlint
    _ = ∫⁻ t in Ioo a b, ((fun t => ENNReal.ofReal ‖deriv γ t‖) * fun t => annulusMetric r 1 (γ t)) t := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        obtain ⟨h1, h2⟩ := hmid' t ht
        simp only [Pi.mul_apply, annulusMetric, ite_eq_left (And.intro h1 h2.le)]
        rw [← ENNReal.ofReal_mul (norm_nonneg _), div_eq_mul_inv]
    _ ≤ ∫⁻ t in Ioc a b, ((fun t => ENNReal.ofReal ‖deriv γ t‖) * fun t => annulusMetric r 1 (γ t)) t :=
        lintegral_mono_set Ioo_subset_Ioc_self

/-- **The modulus of `𝔻 ∖ B̄(0, r)` for the joining curves is at least `log(1/r)/2π`**. -/
theorem ofReal_le_extLength_joinFamily_disc {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal (Real.log (1 / r) / (2 * π)) ≤
      extLength volume (joinFamily (ball (0 : ℂ) 1) (closedBall 0 r)) := by
  have hL : 0 < Real.log (1 / r) := Real.log_pos (by rw [lt_div_iff₀ hr]; linarith)
  have harea := rhoArea_annulusMetric hr hr1.le
  have hfin : ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (1 / r)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have h1 := ratio_le_extLength (m := volume)
    (Γ := joinFamily (ball (0 : ℂ) 1) (closedBall 0 r))
    (measurable_annulusMetric r 1) (harea.trans_lt hfin.lt_top)
  have hmin : ENNReal.ofReal (Real.log (1 / r)) ≤
      minLength (annulusMetric r 1) (joinFamily (ball (0 : ℂ) 1) (closedBall 0 r)) :=
    le_minLength fun μ hμ => ofReal_log_le_rhoLength hr hr1 hμ
  refine le_trans (le_of_eq ?_) ((ENNReal.div_le_div_right (pow_le_pow_left' hmin 2) _).trans
    (harea ▸ h1))
  rw [← ENNReal.ofReal_pow hL.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  field_simp

/-! ### The radial segments join the hull to the boundary -/

lemma radialCurve_mem_joinFamily {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (θ : ℝ) :
    radialCurve r 1 θ ∈ joinFamily (ball (0 : ℂ) 1) (closedBall 0 r) := by
  set e : ℂ := Real.cos θ + Real.sin θ * Complex.I
  have hγ : (fun s : ℝ => pol (s, θ)) = fun s : ℝ => (s : ℂ) * e := rfl
  have he : ‖e‖ = 1 := by
    have := norm_pol zero_le_one θ
    rwa [pol, Complex.ofReal_one, one_mul] at this
  have hder : ∀ s : ℝ, deriv (fun s : ℝ => (s : ℂ) * e) s = e := fun s => by
    have := ((hasDerivAt_id s).ofReal_comp.mul_const e)
    simpa using this.deriv
  refine ⟨fun s => (s : ℂ) * e, r, 1, hr1, ?_, ?_, ?_, fun t ht => ?_, ?_⟩
  · exact Complex.ofRealCLM.contDiff.mul contDiff_const
  · rw [mem_closedBall_zero_iff, norm_mul, he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, mul_one]
  · rw [mem_ball_zero_iff, norm_mul, he, Complex.norm_real]; simp
  · have hn : ‖(t : ℂ) * e‖ = t := by
      rw [norm_mul, he, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr.trans ht.1), mul_one]
    refine ⟨mem_ball_zero_iff.2 (by rw [hn]; exact ht.2), fun h => ?_⟩
    rw [mem_closedBall_zero_iff, hn] at h
    linarith [ht.1]
  · unfold radialCurve pathMeasure
    rw [hγ]
    congr 1
    have : (fun t => ENNReal.ofReal ‖deriv (fun s : ℝ => (s : ℂ) * e) t‖) = 1 := by
      funext t; rw [hder, he]; simp
    rw [this, withDensity_one]

/-! ### The claim of the node is false -/

/-- **The monotonicity claimed at `V.3.1.4.3.1`**: a larger closed hull `T' ⊇ T` inside `U` has the
smaller degeneration, `𝒲(U ∖ T) ≥ 𝒲(U ∖ T')`. -/
def HullMonotonicityClaim : Prop :=
  ∀ U T T' : Set ℂ, IsOpen U → IsCompact T → IsCompact T' → T.Nonempty → T ⊆ T' → T' ⊆ U →
    hullWidth U T' ≤ hullWidth U T

/-- **The claim is false**: for `U = 𝔻`, `T = B̄(0, 1/4) ⊆ T' = B̄(0, 1/2)`,
`𝒲(U ∖ T) < 𝒲(U ∖ T')`. -/
theorem hullWidth_lt_disc : hullWidth (ball (0 : ℂ) 1) (closedBall 0 (1 / 4)) <
    hullWidth (ball (0 : ℂ) 1) (closedBall 0 (1 / 2)) := by
  unfold hullWidth extWidth
  rw [ENNReal.inv_lt_inv]
  have h1 : extLength volume (joinFamily (ball (0 : ℂ) 1) (closedBall 0 (1 / 2))) ≤
      ENNReal.ofReal (Real.log (1 / (1 / 2)) / (2 * π)) := by
    rw [← extLength_radialFamily (r := 1 / 2) (R := 1) (by norm_num) (by norm_num)]
    refine extLength_mono fun μ hμ => ⟨μ, ?_, le_rfl⟩
    obtain ⟨θ, rfl⟩ := hμ
    exact radialCurve_mem_joinFamily (by norm_num) (by norm_num) θ
  have h2 := ofReal_le_extLength_joinFamily_disc (r := 1 / 4) (by norm_num) (by norm_num)
  refine lt_of_le_of_lt h1 (lt_of_lt_of_le ?_ h2)
  have hpi : 0 < 2 * π := by positivity
  rw [ENNReal.ofReal_lt_ofReal_iff (div_pos (Real.log_pos (by norm_num)) hpi),
    div_lt_div_iff_of_pos_right hpi]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem not_hullMonotonicityClaim : ¬ HullMonotonicityClaim := by
  intro h
  have := h (ball (0 : ℂ) 1) (closedBall 0 (1 / 4)) (closedBall 0 (1 / 2)) isOpen_ball
    (isCompact_closedBall _ _) (isCompact_closedBall _ _) ⟨0, mem_closedBall_self (by norm_num)⟩
    (closedBall_subset_closedBall (by norm_num)) (closedBall_subset_ball (by norm_num))
  exact absurd this (not_le.2 hullWidth_lt_disc)

end

end MLC.Foundations.Ill
