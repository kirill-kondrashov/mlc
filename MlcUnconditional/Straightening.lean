import MlcUnconditional.QcDiffeo

/-!
# The straightening theorem, with a bound of the dilatation by the modulus

For stage 9 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal. The theorem is that of Douady and Hubbard; the measurable Riemann mapping theorem is that of `NoWanderingDomains` (Li and Luo). Two ideas are from the notes of the external project (**[K]**, `Straightening-proof.md`, 3.2 and 3.4): the model `Q = L²`, not holomorphic at most once on every orbit, and the affine involution. The proofs are ours.

* `isQCAnalytic_affine`: an affine map after a quasiconformal map.
* `quadratic_of_fold`: an entire function that folds the plane like a square is a quadratic polynomial.
* `exists_model`, `model_growth`: the map `Q z = (s ω z)²` and its invariant coefficient.
* **`exists_straightening`**: a quadratic-like map, given by the univalent map `m = φ⁻¹ ∘ ψ` of the unit disc into `|z| < ρ`, is conjugate to `z² + c` by a quasiconformal map of the plane. The coefficient is `0` on the filled Julia set, this set goes to the points with bounded orbits, and the bound of the coefficient depends only on `ρ`.
-/

open MeasureTheory Set Filter Topology NoWanderingDomains
open scoped ComplexConjugate

namespace MLC.Qc

/-- An affine map after a quasiconformal map does not change the coefficient. -/
theorem isQCAnalytic_affine {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) {α : ℂ} (hα : α ≠ 0) (β : ℂ) : IsQCAnalytic (fun z => α * f z + β) b := by
  have hc := hf.1.1.continuous
  have hd : ∀ z, DifferentiableAt ℝ f z → dz (fun z => α * f z + β) z = α * dz f z ∧ dzbar (fun z => α * f z + β) z = α * dzbar f z := fun z hz => by
    have h : HasFDerivAt (fun z => α * f z + β) (α • fderiv ℝ f z) z := (hz.hasFDerivAt.const_mul α).add_const β
    exact dz_of_hasFDerivAt h fun v => by rw [smul_apply, fderiv_apply_eq f, smul_eq_mul]; ring
  have hae : ∀ᵐ z, 0 < (fderiv ℝ (fun z => α * f z + β) z).det ∧ dzbar (fun z => α * f z + β) z = b.μ z * dz (fun z => α * f z + β) z := by
    filter_upwards [IsQCAnalytic.ae_differentiableAt hf, hf.1.2, hf.2.2] with z h1 h2 h3
    obtain ⟨e1, e2⟩ := hd z h1
    rw [det_fderiv_eq_wirtinger] at h2
    rw [det_fderiv_eq_wirtinger, e1, e2, h3, norm_mul, norm_mul]
    rw [h3] at h2
    refine ⟨?_, by ring⟩
    have : 0 < ‖α‖ ^ 2 * (‖dz f z‖ ^ 2 - ‖b.μ z * dz f z‖ ^ 2) := mul_pos (by positivity) h2
    linarith
  have hhom : IsHomeomorph fun z => α * f z + β :=
    ((Homeomorph.mulLeft₀ α hα).trans (Homeomorph.addRight β)).isHomeomorph.comp hf.1.1
  obtain ⟨-, gx, gy, ⟨hwx, hwy⟩, hmx, hmy⟩ := hf.2.1
  have key : ∀ {v : ℂ} {g : ℂ → ℂ}, HasWeakDirDeriv v g f univ → HasWeakDirDeriv v (fun z => α * g z) (fun z => α * f z + β) univ := by
    intro v g hg φ hφ hs hsub
    have h2 := HasWeakDirDeriv.of_contDiffOn (v := v) isOpen_univ (contDiffOn_const (c := β) (n := 1) (𝕜 := ℝ) (s := univ)) φ hφ hs hsub
    have c1 : Continuous fun z => fderiv ℝ φ z v := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have s1 : HasCompactSupport fun z => fderiv ℝ φ z v := hs.fderiv_apply ℝ v
    have i1 : Integrable fun z => fderiv ℝ φ z v • (α * f z) := (c1.smul (continuous_const.mul hc)).integrable_of_hasCompactSupport s1.smul_right
    have i2 : Integrable fun z => fderiv ℝ φ z v • β := (c1.smul continuous_const).integrable_of_hasCompactSupport s1.smul_right
    simp only [smul_add]
    rw [integral_add i1 i2, h2, show ∫ z, fderiv ℝ φ z v • (α * f z) = -∫ z, φ z • (α * g z) from (hg.const_smul α) φ hφ hs hsub]
    simp
  refine ⟨⟨hhom, hae.mono fun z h => h.1⟩, ⟨memLpLocOn_of_continuous (by fun_prop), _, _, ⟨key hwx, key hwy⟩, ?_, ?_⟩, hae.mono fun z h => h.2⟩
  · exact fun K hK hKc => (hmx K hK hKc).const_mul α
  · exact fun K hK hKc => (hmy K hK hKc).const_mul α

/-- A continuous map `τ` with `P ∘ τ` holomorphic is holomorphic where `P` is not critical. -/
theorem differentiableAt_of_comp {P τ F : ℂ → ℂ} {x : ℂ} (hP : Differentiable ℂ P) (hτ : ContinuousAt τ x) (hF : DifferentiableAt ℂ F x) (he : ∀ y, P (τ y) = F y) (h0 : deriv P (τ x) ≠ 0) : DifferentiableAt ℂ τ x := by
  have hs : HasStrictDerivAt P (deriv P (τ x)) (τ x) := (hP.analyticAt _).hasStrictDerivAt
  set e := hs.localInverse P (deriv P (τ x)) (τ x) h0 with hedef
  have he1 : ∀ᶠ y in 𝓝 (τ x), e (P y) = y := (hs.hasStrictFDerivAt_equiv h0).eventually_left_inverse
  have he2 : HasDerivAt e (deriv P (τ x))⁻¹ (F x) := by rw [← he]; exact (hs.to_localInverse h0).hasDerivAt
  refine ((he2.differentiableAt).comp x hF).congr_of_eventuallyEq ?_
  filter_upwards [hτ.eventually he1] with y hy
  rw [Function.comp_apply, ← he, hy]

/-- **An entire function that folds the plane like a square is a quadratic polynomial** (**[K]**, `quad_of_fold`; own proof). -/
theorem quadratic_of_fold {P v w : ℂ → ℂ} (hP : Differentiable ℂ P) (hv : Continuous v) (hw : Continuous w) (hvw : ∀ z, v (w z) = z) (hwv : ∀ z, w (v z) = z) (h : ∀ x y, P x = P y ↔ v x = v y ∨ v x = -v y) :
    ∃ α β : ℂ, α ≠ 0 ∧ ∀ x, P (w 0 + x) = α * x ^ 2 + β := by
  have hvi : Function.Injective v := fun a b e => by rw [← hwv a, e, hwv]
  have hwi : Function.Injective w := fun a b e => by rw [← hvw a, e, hvw]
  set z₀ := w 0 with hz₀
  have hv0 : v z₀ = 0 := hvw 0
  -- off the centre `P` is locally injective
  have hd : ∀ x, x ≠ z₀ → deriv P x ≠ 0 := by
    intro x hx
    have hvx : 0 < ‖v x‖ := norm_pos_iff.mpr fun e => hx (hvi (e.trans hv0.symm))
    have hU : IsOpen (v ⁻¹' Metric.ball (v x) ‖v x‖) := Metric.isOpen_ball.preimage hv
    refine TauCeti.deriv_ne_zero_of_injOn hP.differentiableOn hU (fun a ha b hb e => ?_) (show v x ∈ Metric.ball (v x) ‖v x‖ from Metric.mem_ball_self hvx)
    rcases (h a b).mp e with e | e
    · exact hvi e
    · exfalso
      rw [mem_preimage, mem_ball_iff_norm] at ha hb
      have e2 : (v a - v x) + (v b - v x) = -(2 * v x) := by rw [e]; ring
      have := norm_add_le (v a - v x) (v b - v x)
      rw [e2, norm_neg, norm_mul, Complex.norm_ofNat] at this
      linarith
  -- the involution
  set τ : ℂ → ℂ := fun x => w (-v x) with hτ
  have hτc : Continuous τ := hw.comp hv.neg
  have hPτ : ∀ x, P (τ x) = P x := fun x => (h _ _).mpr (Or.inr (hvw _))
  have hτi : Function.Injective τ := fun a b e => hvi (neg_injective (hwi e))
  have hτ0 : τ z₀ = z₀ := by change w (-v z₀) = z₀; rw [hv0, neg_zero]
  have hττ : ∀ x, τ (τ x) = x := fun x => by simp only [hτ, hvw, neg_neg, hwv]
  have hτd : Differentiable ℂ τ := by
    have h1 : ∀ x, x ≠ z₀ → DifferentiableAt ℂ τ x := fun x hx =>
      differentiableAt_of_comp hP hτc.continuousAt (hP x) hPτ (hd _ fun e => hx (hτi (e.trans hτ0.symm)))
    intro x
    by_cases hx : x = z₀
    · rw [hx]
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (univ_mem : univ ∈ 𝓝 z₀)).mp ⟨fun y hy => (h1 y hy.2).differentiableWithinAt, hτc.continuousAt⟩).differentiableAt univ_mem
    · exact h1 x hx
  obtain ⟨a, c, ha, e⟩ := eq_affine_of_differentiable_of_injective hτd hτi
  have e1 : ∀ x, τ x = a * x + c := fun x => congrFun e x
  have ha1 : a = -1 := by
    have h1 : τ (τ 1) - τ (τ 0) = 1 := by rw [hττ, hττ]; ring
    rw [e1, e1, e1, e1] at h1
    have h2 : (a - 1) * (a + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso
      have ha' : a = 1 := by linear_combination h3
      have hc : c = 0 := by have := hτ0; rw [e1, ha'] at this; linear_combination this
      have h4 : τ (w 1) = w 1 := by rw [e1, ha', hc]; ring
      have h5 := hwi (show w (-v (w 1)) = w 1 from h4)
      rw [hvw] at h5
      norm_num at h5
    · linear_combination h3
  have hτx : ∀ x, τ (z₀ + x) = z₀ - x := fun x => by
    have := hτ0
    rw [e1, ha1] at this
    rw [e1, ha1]; linear_combination this
  -- `P` in the variable `x²`
  have hsq : ∀ y : ℂ, ∃ x : ℂ, x ^ 2 = y := fun y => IsAlgClosed.exists_pow_nat_eq y two_pos
  choose σ hσ using hsq
  set r : ℂ → ℂ := fun y => P (z₀ + σ y) with hr
  have hrx : ∀ x, r (x ^ 2) = P (z₀ + x) := fun x => by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hσ (x ^ 2)) with e | e
    · simp only [hr, e]
    · simp only [hr, e]
      rw [← sub_eq_add_neg, ← hτx, hPτ]
  have hri : Function.Injective r := by
    intro y y' e
    rcases (h _ _).mp e with e | e
    · rw [← hσ y, ← hσ y', add_left_cancel (hvi e)]
    · have h1 : z₀ + σ y = τ (z₀ + σ y') := hvi (by rw [e]; exact (hvw _).symm)
      rw [hτx] at h1
      have h2 : σ y = -σ y' := by linear_combination h1
      rw [← hσ y, ← hσ y', h2]; ring
  have hrd0 : ∀ y, y ≠ 0 → DifferentiableAt ℂ r y := by
    intro y hy
    have hσ0 : σ y ≠ 0 := fun e => hy (by rw [← hσ y, e]; ring)
    have hs : HasStrictDerivAt (fun x : ℂ => x ^ 2) (2 * σ y) (σ y) := by simpa using hasStrictDerivAt_pow 2 (σ y)
    have h2 : 2 * σ y ≠ 0 := mul_ne_zero two_ne_zero hσ0
    have he1 := (hs.hasStrictFDerivAt_equiv h2).eventually_right_inverse
    have he2 := (hs.to_localInverse h2).hasDerivAt.differentiableAt
    rw [hσ] at he1 he2
    refine ((hP.comp (differentiable_id.const_add z₀)).differentiableAt.comp y he2).congr_of_eventuallyEq ?_
    filter_upwards [he1] with y' hy'
    simp only [Function.comp_apply, id]
    rw [← hrx]
    exact congrArg r hy'.symm
  have hrc : ContinuousAt r 0 := by
    have h1 : ContinuousAt (fun x => P (z₀ + x)) 0 := by have := hP.continuous; fun_prop
    have h2 : Tendsto σ (𝓝 0) (𝓝 0) := by
      rw [Metric.tendsto_nhds_nhds]
      intro ε hε
      refine ⟨ε ^ 2, by positivity, fun {y} hy => ?_⟩
      rw [dist_zero_right] at hy ⊢
      rw [← hσ y, norm_pow] at hy
      exact lt_of_pow_lt_pow_left₀ 2 hε.le hy
    have h3 : σ 0 = 0 := pow_eq_zero_iff two_ne_zero |>.mp (hσ 0)
    have h4 : Tendsto (fun x => P (z₀ + x)) (𝓝 0) (𝓝 (P (z₀ + 0))) := h1
    change Tendsto r (𝓝 0) (𝓝 (r 0))
    simp only [hr, h3]
    exact h4.comp h2
  have hrd : Differentiable ℂ r := fun y => by
    by_cases hy : y = 0
    · rw [hy]
      exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff (univ_mem : univ ∈ 𝓝 (0 : ℂ))).mp ⟨fun y hy => (hrd0 y hy.2).differentiableWithinAt, hrc⟩).differentiableAt univ_mem
    · exact hrd0 y hy
  obtain ⟨α, β, hα, er⟩ := eq_affine_of_differentiable_of_injective hrd hri
  exact ⟨α, β, hα, fun x => by rw [← hrx, er]⟩

/-- The map `Q` of the model: `Q z = (s ω z)²`, with `ω` the inverse of the extension of `t ↦ m (s t)`. -/
theorem exists_model {ρ s k : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hρs : ρ < s ^ 2) {m Ω ω : ℂ → ℂ} {a : ℂ} (hm : DifferentiableOn ℂ m (Metric.ball 0 1)) (hmi : InjOn m (Metric.ball 0 1)) (hmr : MapsTo m (Metric.ball 0 1) (Metric.ball 0 ρ))
    (hΩ : IsDiffeo Ω k) (hω : ∀ w, Ω (ω w) = w) (hΩ1 : ∀ z, ‖z‖ ≤ 1 → Ω z = m (s * z)) (hΩ2 : ∀ w, ρ ≤ ‖w‖ → Ω ((w - m 0) / a) = w) :
    ∃ b : BeltramiCoeff, (∀ z, Preserves (fun z => (s * ω z) ^ 2) b.μ z) ∧ (∀ z, ‖b.μ z‖ ^ 2 ≤ 1 - (1 - k ^ 2) / 4) ∧ (∀ z, (∀ i, ‖ω ((fun z => (s * ω z) ^ 2)^[i] z)‖ < 1) → b.μ z = 0) ∧
      (∀ z, z ≠ m 0 → ContDiffAt ℝ 1 (fun z => (s * ω z) ^ 2) z ∧ 0 < (fderiv ℝ (fun z => (s * ω z) ^ 2) z).det) := by
  classical
  have hωD : IsDiffeo ω k := hΩ.inverse hω
  have hωΩ : ∀ z, ω (Ω z) = z := fun z => hΩ.homeo.injective (hω (Ω z))
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  set Q : ℂ → ℂ := fun z => (s * ω z) ^ 2 with hQ
  have hQc : ContDiff ℝ 1 Q := (contDiff_const.mul hωD.contDiff).pow 2
  have hdQ : ∀ z, dz Q z = 2 * s ^ 2 * ω z * dz ω z ∧ dzbar Q z = 2 * s ^ 2 * ω z * dzbar ω z := fun z => by
    have h1 := (hωD.contDiff.differentiable one_ne_zero z).hasFDerivAt
    have h2 : HasDerivAt (fun x : ℂ => (s * x) ^ 2) (2 * s ^ 2 * ω z) (ω z) := by
      refine (((hasDerivAt_id' (ω z)).const_mul (s : ℂ)).fun_pow 2).congr_deriv ?_
      push_cast; ring
    exact dz_of_hasFDerivAt ((h2.hasFDerivAt.restrictScalars ℝ).comp z h1) fun v => by
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      rw [fderiv_apply_eq ω]; ring
  have hsb : ∀ z : ℂ, ‖z‖ ≤ 1 → (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]; nlinarith [norm_nonneg z]
  -- points where `ω` is not in the unit disc
  have hin : ∀ z, ‖ω z‖ ≤ 1 → ‖z‖ < ρ := fun z hz => by
    have := hmr (hsb _ hz)
    rwa [← hΩ1 _ hz, hω, mem_ball_zero_iff] at this
  have hout : ∀ z, 1 ≤ ‖ω z‖ → ρ < ‖Q z‖ := fun z hz => by
    simp only [hQ, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    nlinarith [mul_le_mul_of_nonneg_left hz hs0.le]
  set M : Set ℂ := {z | 1 ≤ ‖ω z‖ ∧ ‖z‖ ≤ ρ} with hM
  -- `ω` is holomorphic off `M`
  have hol : ∀ z ∉ M, dzbar ω z = 0 := by
    intro z hz
    by_cases h : ‖ω z‖ < 1
    · have hO : IsOpen {w | ‖ω w‖ < 1} := isOpen_lt hωD.contDiff.continuous.norm continuous_const
      set n := Function.invFunOn m (Metric.ball 0 1) with hn
      have hnh : DifferentiableOn ℂ n (m '' Metric.ball 0 1) := hm.invFunOn Metric.isOpen_ball hmi
      have e : ω =ᶠ[𝓝 z] fun w => (s : ℂ)⁻¹ * n w := by
        filter_upwards [hO.mem_nhds h] with w hw
        have h1 : w = m (s * ω w) := by rw [← hΩ1 _ (le_of_lt hw), hω]
        have h2 : n w = s * ω w := by
          conv_lhs => rw [h1]
          exact hmi.leftInvOn_invFunOn (hsb _ (le_of_lt hw))
        rw [h2, inv_mul_cancel_left₀ hs']
      refine dzbar_eq_zero_of_differentiableAt (DifferentiableAt.congr_of_eventuallyEq ?_ e)
      refine DifferentiableAt.const_mul (hnh.differentiableAt ?_) _
      refine (TauCeti.isOpen_image_of_differentiableOn_of_injOn Metric.isOpen_ball hm hmi).mem_nhds ⟨s * ω z, hsb _ h.le, ?_⟩
      rw [← hΩ1 _ h.le, hω]
    · have h1 : ρ < ‖z‖ := by
        by_contra h'
        exact hz ⟨not_lt.mp h, not_lt.mp h'⟩
      have e : ω =ᶠ[𝓝 z] fun w => (w - m 0) / a := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with w hw
        conv_lhs => rw [← hΩ2 w (le_of_lt hw)]
        exact hωΩ _
      exact dzbar_eq_zero_of_differentiableAt (DifferentiableAt.congr_of_eventuallyEq (by fun_prop) e)
  have hf := hQc.continuous_fderiv one_ne_zero
  have m1 : Measurable (dz Q) := by
    have : Continuous (dz Q) := by unfold dz; fun_prop
    exact this.measurable
  have m2 : Measurable (dzbar Q) := by
    have : Continuous (dzbar Q) := by unfold dzbar; fun_prop
    exact this.measurable
  have hω0 : ∀ z, 1 ≤ ‖ω z‖ → 2 * (s : ℂ) ^ 2 * ω z ≠ 0 := fun z hz =>
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs')) (norm_pos_iff.mp (by linarith))
  obtain ⟨b, hb1, hb2, hb3⟩ := exists_invariant (G := Q) (M := M) (N := 1) (k := k) hQc.continuous.measurable m1 m2 hωD.nonneg hωD.lt_one
    (fun z hz => by
      rw [(hdQ z).1, (hdQ z).2]
      refine ⟨mul_ne_zero (hω0 z hz.1) (hωD.ne z), ?_⟩
      rw [norm_mul, norm_mul _ (dz ω z), mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hωD.le z) (norm_nonneg _))
    (fun z hz => by rw [(hdQ z).2, hol z hz, mul_zero])
    (fun z n => by
      -- after a visit the orbit stays in `|z| > ρ`
      have hstay : ∀ w, ρ < ‖w‖ → ρ < ‖Q w‖ := fun w hw => hout w (by by_contra h; exact absurd (hin w (not_le.mp h).le) (not_lt.mpr hw.le))
      have key : ∀ i j, i < j → Q^[i] z ∈ M → ρ < ‖Q^[j] z‖ := by
        intro i j hij hi
        induction j, hij using Nat.le_induction with
        | base => rw [Function.iterate_succ_apply']; exact hout _ hi.1
        | succ j _ ih => rw [Function.iterate_succ_apply']; exact hstay _ ih
      rw [Finset.card_le_one]
      intro i hi j hj
      simp only [Finset.mem_filter] at hi hj
      replace hi := hi.2
      replace hj := hj.2
      rcases lt_trichotomy i j with h | h | h
      · exact absurd hj.2 (not_le.mpr (key i j h hi))
      · exact h
      · exact absurd hi.2 (not_le.mpr (key j i h hj)))
  refine ⟨b, hb1, fun z => by simpa using hb2 z, fun z hz => hb3 z fun i hi => absurd (hz i) (not_lt.mpr hi.1), fun z hz => ⟨hQc.contDiffAt, ?_⟩⟩
  have h0 : ω z ≠ 0 := fun e => hz (by rw [← hω z, e, hΩ1 0 (by simp), mul_zero])
  refine det_pos_of_le hωD.lt_one ?_ ?_
  · rw [(hdQ z).1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hs')) h0) (hωD.ne z)
  · rw [(hdQ z).1, (hdQ z).2, norm_mul, norm_mul _ (dz ω z), mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hωD.le z) (norm_nonneg _)

/-- Outside `|z| < ρ` the model grows. -/
theorem model_growth {ρ s : ℝ} (hρ : 0 < ρ) (hs0 : 0 < s) {p a : ℂ} (ha : a ≠ 0) (hp : ‖p‖ < ρ) (h1 : ∀ w, ρ ≤ ‖w‖ → 1 ≤ ‖(w - p) / a‖) {w : ℂ} (hw : ρ ≤ ‖w‖) : s ^ 2 / ρ * ‖w‖ ≤ ‖(s * ((w - p) / a)) ^ 2‖ := by
  have ha' : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have h2 : ‖a‖ ≤ ρ - ‖p‖ := by
    obtain ⟨u, hu, hup⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ p = ‖p‖ * u := by
      by_cases h : p = 0
      · exact ⟨1, by simp, by simp [h]⟩
      · have : (‖p‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
        exact ⟨p / ‖p‖, by rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr h)], by field_simp⟩
    have h3 := h1 (ρ * u) (by rw [norm_mul, hu, Complex.norm_real, Real.norm_of_nonneg hρ.le, mul_one])
    have e : ρ * u - p = ((ρ - ‖p‖ : ℝ) : ℂ) * u := by conv_lhs => rw [hup]
                                                       push_cast; ring
    rw [norm_div, le_div_iff₀ ha', one_mul, e, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h3
    exact h3
  have h4 : ‖w‖ / ρ ≤ ‖(w - p) / a‖ := by
    rw [norm_div, div_le_div_iff₀ hρ ha']
    have h5 := norm_sub_norm_le w p
    have h6 : ‖w‖ * ‖a‖ ≤ ‖w‖ * (ρ - ‖p‖) := by gcongr
    nlinarith [norm_nonneg p]
  have h7 : 1 ≤ ‖w‖ / ρ := (one_le_div hρ).mpr hw
  rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, mul_pow]
  calc s ^ 2 / ρ * ‖w‖ = s ^ 2 * (‖w‖ / ρ) := by ring
    _ ≤ s ^ 2 * (‖w‖ / ρ) ^ 2 := by gcongr; nlinarith
    _ ≤ _ := by gcongr

/-- **The straightening theorem**, in the coordinate of the range. A quadratic-like map `g : U → V` with Riemann maps `ψ` of `U` and `φ` of `V` and `g (ψ t) = φ (t²)` is given by the univalent map `m = φ⁻¹ ∘ ψ` of the unit disc into `|z| < ρ`; in the coordinate `φ` it is `m t ↦ t²`. There is a quasiconformal map `W` of the plane that conjugates it to `z² + c`.
The bound of the coefficient depends only on `ρ`. The map `Q` continues it to the plane, and points outside the domain escape at a rate that depends only on `ρ`. -/
theorem exists_straightening {ρ s : ℝ} (hρ : 0 < ρ) (hs0 : 0 < s) (hs1 : s < 1) (hρs : ρ < s ^ 2) : ∃ k : ℝ, k < 1 ∧ ∀ m : ℂ → ℂ, DifferentiableOn ℂ m (Metric.ball 0 1) → InjOn m (Metric.ball 0 1) → MapsTo m (Metric.ball 0 1) (Metric.ball 0 ρ) →
    ∃ (W : ℂ → ℂ) (b : BeltramiCoeff) (c : ℂ), IsQCAnalytic W b ∧ (∀ z, ‖b.μ z‖ ≤ k) ∧ W (m 0) = 0 ∧ (∀ t, ‖t‖ ≤ s → W (t ^ 2) = W (m t) ^ 2 + c) ∧
      (∀ z, (∃ t : ℕ → ℂ, m (t 0) = z ∧ ∀ n, ‖t n‖ < 1 ∧ m (t (n + 1)) = t n ^ 2) → b.μ z = 0) ∧
      (∃ Q : ℂ → ℂ, (∀ z, W (Q z) = W z ^ 2 + c) ∧ ∀ z ∉ m '' Metric.ball 0 s, ∀ j, (s ^ 2 / ρ) ^ j * ρ ≤ ‖Q^[j + 1] z‖) ∧
      ∀ z, (∃ t : ℕ → ℂ, m (t 0) = z ∧ ∀ n, ‖t n‖ < 1 ∧ m (t (n + 1)) = t n ^ 2) ↔ ∃ B, ∀ n, ‖(fun w => w ^ 2 + c)^[n] (W z)‖ ≤ B := by
  have hR : 1 < 1 / s := (one_lt_div hs0).mpr hs1
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  obtain ⟨k, hk0, hk1, hext⟩ := exists_extension hR
  refine ⟨√(1 - (1 - k ^ 2) / 4), by rw [Real.sqrt_lt' one_pos]; nlinarith, fun m hm hmi hmr => ?_⟩
  have hsb : MapsTo (fun z : ℂ => (s : ℂ) * z) (Metric.ball 0 (1 / s)) (Metric.ball 0 1) := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    rwa [lt_div_iff₀ hs0, mul_comm] at hz
  obtain ⟨Ω, hΩ, hΩ1, a, ha, hΩ2⟩ := hext (fun z => m (s * z)) (hm.comp (by fun_prop) hsb) (fun x hx y hy e => mul_left_cancel₀ hs' (hmi (hsb hx) (hsb hy) e))
  have hΩ2 := hΩ2 ρ (hmr.comp hsb)
  simp only [mul_zero] at hΩ2
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ → ℂ, ∀ w, Ω (ω w) = w := ⟨_, fun w => (hΩ.homeo.surjective w).choose_spec⟩
  have hωΩ : ∀ z, ω (Ω z) = z := fun z => hΩ.homeo.injective (hω (Ω z))
  have hωc : Continuous ω := (hΩ.inverse hω).contDiff.continuous
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_model hs0 hs1 hρs hm hmi hmr hΩ hω hΩ1 hΩ2
  set Q : ℂ → ℂ := fun z => (s * ω z) ^ 2 with hQ
  have hQc : Continuous Q := by fun_prop
  obtain ⟨φ, P, hφ, -, -, hP, hconj⟩ := exists_conjugacy (G := Q) (b := b) (F := {m 0}) hQc (finite_singleton _) (fun z hz => hb4 z hz) (Eventually.of_forall hb1)
  -- `P` folds like a square
  set g : ℂ → ℂ := ⇑(hφ.1.1.homeomorph φ).symm with hg
  have hφg : ∀ w, φ (g w) = w := fun w => (hφ.1.1.homeomorph φ).apply_symm_apply w
  have hgφ : ∀ z, g (φ z) = z := fun z => hφ.1.1.injective (hφg (φ z))
  have hgc : Continuous g := (hφ.1.1.homeomorph φ).continuous_symm
  have hφc := hφ.1.1.continuous
  have hΩc := hΩ.contDiff.continuous
  obtain ⟨α, β, hα, hPq⟩ := quadratic_of_fold (P := P) (v := fun x => s * ω (g x)) (w := fun y => φ (Ω ((s : ℂ)⁻¹ * y))) hP (by fun_prop) (by fun_prop)
    (fun z => by simp only [hgφ, hωΩ, mul_inv_cancel_left₀ hs']) (fun z => by simp only [inv_mul_cancel_left₀ hs', hω, hφg])
    (fun x y => by
      rw [← sq_eq_sq_iff_eq_or_eq_neg]
      constructor
      · intro e
        rw [← hφg x, ← hφg y, ← hconj, ← hconj] at e
        exact hφ.1.1.injective e
      · intro e
        rw [← hφg x, ← hφg y, ← hconj, ← hconj]
        exact congrArg φ e)
  have hΩ0 : Ω 0 = m 0 := by rw [hΩ1 0 (by simp), mul_zero]
  simp only [mul_zero, hΩ0] at hPq
  set W : ℂ → ℂ := fun z => α * φ z + -(α * φ (m 0)) with hW
  have hWqc : IsQCAnalytic W b := isQCAnalytic_affine hφ hα _
  set c : ℂ := α * β - α * φ (m 0) with hc
  have hWQ : ∀ z, W (Q z) = W z ^ 2 + c := fun z => by
    have h1 := hPq (φ z - φ (m 0))
    rw [add_sub_cancel, ← hconj] at h1
    simp only [hW, hc, h1]; ring
  have hωm : ∀ t, ‖t‖ ≤ s → ω (m t) = (s : ℂ)⁻¹ * t := fun t ht => by
    have h1 : ‖(s : ℂ)⁻¹ * t‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0.le, inv_mul_le_iff₀ hs0, mul_one]; exact ht
    have := hΩ1 _ h1
    rw [mul_inv_cancel_left₀ hs'] at this
    rw [← this, hωΩ]
  have hQm : ∀ t, ‖t‖ ≤ s → Q (m t) = t ^ 2 := fun t ht => by simp only [hQ, hωm t ht, mul_inv_cancel_left₀ hs']
  -- the points that stay
  have hstay : ∀ z, (∃ t : ℕ → ℂ, m (t 0) = z ∧ ∀ n, ‖t n‖ < 1 ∧ m (t (n + 1)) = t n ^ 2) ↔ ∀ n, ‖ω (Q^[n] z)‖ < 1 := by
    intro z
    constructor
    · rintro ⟨t, h0, ht⟩
      have hts : ∀ n, ‖t n‖ < s := fun n => by
        have h1 := hmr (mem_ball_zero_iff.mpr (ht (n + 1)).1)
        rw [(ht n).2, mem_ball_zero_iff, norm_pow] at h1
        exact lt_of_pow_lt_pow_left₀ 2 hs0.le (h1.trans hρs)
      have hn : ∀ n, Q^[n] z = m (t n) := by
        intro n
        induction n with
        | zero => exact h0.symm
        | succ n ih => rw [Function.iterate_succ_apply', ih, hQm _ (hts n).le, (ht n).2]
      intro n
      rw [hn, hωm _ (hts n).le, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs0.le, inv_mul_lt_iff₀ hs0, mul_one]
      exact hts n
    · intro h
      have h1 : ∀ n, m (s * ω (Q^[n] z)) = Q^[n] z := fun n => by rw [← hΩ1 _ (h n).le, hω]
      refine ⟨fun n => s * ω (Q^[n] z), h1 0, fun n => ⟨?_, ?_⟩⟩
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
        nlinarith [h n, norm_nonneg (ω (Q^[n] z))]
      · rw [h1, Function.iterate_succ_apply']
  have hin : ∀ z, ‖ω z‖ < 1 → ‖z‖ < ρ := fun z hz => by
    have h1 : ω z ∈ Metric.ball (0 : ℂ) (1 / s) := by rw [mem_ball_zero_iff]; linarith
    have := hmr (hsb h1)
    rwa [← hΩ1 _ hz.le, hω, mem_ball_zero_iff] at this
  have hωo : ∀ w, ρ ≤ ‖w‖ → ω w = (w - m 0) / a := fun w hw => by
    conv_lhs => rw [← hΩ2 w hw]
    exact hωΩ _
  have hgrow : ∀ w, ρ ≤ ‖w‖ → s ^ 2 / ρ * ‖w‖ ≤ ‖Q w‖ := fun w hw => by
    simp only [hQ, hωo w hw]
    refine model_growth hρ hs0 ha (mem_ball_zero_iff.mp (hmr (Metric.mem_ball_self one_pos))) (fun u hu => ?_) hw
    rw [← hωo u hu]
    by_contra h
    linarith [hin u (not_le.mp h)]
  have hsemi : ∀ n z, (fun w => w ^ 2 + c)^[n] (W z) = W (Q^[n] z) := fun n z =>
    ((show Function.Semiconj W Q (fun w => w ^ 2 + c) from hWQ).iterate_right n z).symm
  have hone : 1 < s ^ 2 / ρ := (one_lt_div hρ).mpr hρs
  have hesc : ∀ z, 1 ≤ ‖ω z‖ → ∀ j, (s ^ 2 / ρ) ^ j * ρ ≤ ‖Q^[j + 1] z‖ := by
    intro z hn j
    induction j with
    | zero =>
      simp only [pow_zero, one_mul, zero_add, Function.iterate_one, hQ, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      nlinarith [mul_le_mul_of_nonneg_left hn hs0.le]
    | succ j ih =>
      have h2 := hgrow _ (le_trans (le_mul_of_one_le_left hρ.le (one_le_pow₀ hone.le)) ih)
      rw [← Function.iterate_succ_apply' Q] at h2
      calc _ = s ^ 2 / ρ * ((s ^ 2 / ρ) ^ j * ρ) := by ring
        _ ≤ s ^ 2 / ρ * ‖Q^[j + 1] z‖ := by gcongr
        _ ≤ _ := h2
  refine ⟨W, b, c, hWqc, fun z => Real.le_sqrt_of_sq_le (hb2 z), by simp only [hW]; ring, fun t ht => by rw [← hQm t ht, hWQ], fun z hz => hb3 z ((hstay z).mp hz), ⟨Q, hWQ, fun z hz => hesc z ?_⟩, fun z => ?_⟩
  · by_contra h
    push Not at h
    refine hz ⟨s * ω z, ?_, by rw [← hΩ1 _ h.le, hω]⟩
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    nlinarith [norm_nonneg (ω z)]
  rw [hstay]
  constructor
  · intro h
    obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) ρ).image hWqc.1.1.continuous).isBounded.exists_norm_le
    exact ⟨B, fun n => by rw [hsemi]; exact hB _ ⟨_, mem_closedBall_zero_iff.mpr (hin _ (h n)).le, rfl⟩⟩
  · rintro ⟨B, hB⟩
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := h
    have h1 := hesc _ hn
    -- but the orbit stays in a compact set
    have hcomp : IsCompact (W ⁻¹' Metric.closedBall 0 B) := (hWqc.1.1.homeomorph W).isCompact_preimage.mpr (isCompact_closedBall _ _)
    obtain ⟨T, hT⟩ := hcomp.isBounded.exists_norm_le
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (T / ρ) hone
    have e : Q^[j + 1] (Q^[n] z) = Q^[j + 1 + n] z := (Function.iterate_add_apply Q (j + 1) n z).symm
    have h4 := hT (Q^[j + 1 + n] z) (by rw [mem_preimage, mem_closedBall_zero_iff, ← hsemi]; exact hB _)
    have h5 := h1 j
    rw [e] at h5
    rw [div_lt_iff₀ hρ] at hj
    linarith

end MLC.Qc
