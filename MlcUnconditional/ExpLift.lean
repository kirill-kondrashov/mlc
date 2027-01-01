import MlcUnconditional.QcLocal
import MlcUnconditional.QcFamily
import Mlc.Foundations.FWindSep

/-!
# Lifts of quasiconformal maps under the exponential function

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the joining of two conjugacies. No code of Kurik, no result of Jaswal.

* `exists_exp_lift`: a continuous map `f` of the plane that vanishes only at `0` has a lift `L`, `exp ∘ L = f ∘ exp`.
* `winding_one`: a homeomorphism that keeps the orientation has winding number `1` on the unit circle around the image of the centre, by a homotopy from small circles around a good point.
* **`exp_lift_qc`**: the lift of a quasiconformal map with `f 0 = 0` is quasiconformal with the same bound, and it commutes with the translation by `2πi`.
* **`exists_exp_push`**: a quasiconformal map that commutes with this translation is the lift of a quasiconformal map with the same bound.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Qc

open MLC.Foundations.Wind

noncomputable section

/-- **The lift.** -/
lemma exists_exp_lift {f : ℂ → ℂ} (hf : Continuous f) (h0 : ∀ z, z ≠ 0 → f z ≠ 0) : ∃ L : ℂ → ℂ, Continuous L ∧ ∀ w, Complex.exp (L w) = f (Complex.exp w) := by
  have h1 : f 1 ≠ 0 := h0 1 one_ne_zero
  let H : C(𝕀 × ℂ, ℂ) := ⟨fun p => f (Complex.exp ((p.1 : ℝ) * p.2)) / f 1, by fun_prop⟩
  obtain ⟨Λ, hΛ⟩ := exists_log_of_homotopy_one H (fun p => div_ne_zero (h0 _ (Complex.exp_ne_zero _)) h1) fun a => by simp [H, h1]
  refine ⟨fun w => Λ (1, w) + Complex.log (f 1), by fun_prop, fun w => ?_⟩
  rw [Complex.exp_add, hΛ, Complex.exp_log h1]
  simp [H, h1]

/-- **The winding number of a homeomorphism that keeps the orientation.** -/
theorem winding_one {f : ℂ → ℂ} (hf : SensePreserving f) (h0 : f 0 = 0) {L : ℂ → ℂ} (hL : Continuous L) (hLf : ∀ w, Complex.exp (L w) = f (Complex.exp w)) : L (2 * π * Complex.I) = L 0 + 2 * π * Complex.I := by
  have hc := hf.1.continuous
  have hi := hf.1.injective
  -- a good circle
  obtain ⟨z₀, hz₀⟩ := hf.2.exists
  obtain ⟨r, ⟨L₀, c0, e0, i0⟩, hr⟩ := (hz₀.and self_mem_nhdsWithin).exists
  have hr0 : 0 < r := hr
  -- the homotopy
  set ρ : ℝ → ℝ := fun s => (1 - s) * r + s with hρ
  have hρ0 : ∀ s : 𝕀, 0 < ρ s := fun s => by
    have h1 := s.2.1; have h2 := s.2.2
    rcases h1.lt_or_eq with h | h
    · have : 0 ≤ (1 - (s : ℝ)) * r := mul_nonneg (by linarith) hr0.le
      simp only [hρ]; linarith
    · simp only [hρ, ← h]; linarith
  obtain ⟨H, hHf⟩ : ∃ H : C(𝕀 × 𝕀, ℂ), ∀ s t : 𝕀, H (s, t) = f ((1 - (s : ℝ)) * z₀ + ρ s * Complex.exp (((2 * π * (t : ℝ) : ℝ) : ℂ) * Complex.I)) - f ((1 - (s : ℝ)) * z₀) :=
    ⟨⟨fun p => f ((1 - (p.1 : ℝ)) * z₀ + ρ p.1 * Complex.exp (((2 * π * (p.2 : ℝ) : ℝ) : ℂ) * Complex.I)) - f ((1 - (p.1 : ℝ)) * z₀), by simp only [hρ]; fun_prop⟩, fun _ _ => rfl⟩
  have hH : ∀ p, H p ≠ 0 := fun ⟨s, t⟩ h => by
    rw [hHf] at h
    have h1 := hi (sub_eq_zero.1 h)
    have h2 : (ρ s : ℂ) * Complex.exp (((2 * π * (t : ℝ) : ℝ) : ℂ) * Complex.I) = 0 := by simpa using h1
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact (hρ0 s).ne' (by exact_mod_cast h3)
    · exact Complex.exp_ne_zero _ h3
  obtain ⟨Λ, hΛ⟩ := exists_continuous_log_square H hH
  have E1 : Complex.exp (((2 * π * ((1 : 𝕀) : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by rw [Set.Icc.coe_one, mul_one]; push_cast; exact Complex.exp_two_pi_mul_I
  have E0 : Complex.exp (((2 * π * ((0 : 𝕀) : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by rw [Set.Icc.coe_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  -- the increment does not depend on the circle
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ s : 𝕀, Λ (s, 1) - Λ (s, 0) = 0 + n * (2 * π * Complex.I) := by
    refine continuous_log_unique (L₁ := fun s : 𝕀 => Λ (s, 1) - Λ (s, 0)) (L₂ := fun _ => 0) (by fun_prop) continuous_const fun s => ?_
    have e1 : H (s, 1) = H (s, 0) := by rw [hHf, hHf, E1, E0]
    rw [Complex.exp_sub, hΛ, hΛ, e1, div_self (hH _), Complex.exp_zero]
  -- the first circle
  have h1 : Λ (0, 1) - Λ (0, 0) = 2 * π * Complex.I := by
    obtain ⟨m, hm⟩ := continuous_log_unique (L₁ := fun t : 𝕀 => Λ (0, t)) (L₂ := fun t : 𝕀 => L₀ (2 * π * (t : ℝ))) (by fun_prop) (c0.comp (by fun_prop)) fun t => by
      have hρz : ρ ((0 : 𝕀) : ℝ) = r := by simp [hρ]
      rw [hΛ, e0, hHf, hρz, Set.Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul]
    have a1 := hm 1; have a0 := hm 0
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero] at a1 a0
    rw [a1, a0, add_sub_add_right_eq_sub, i0]
  -- the last circle
  have h2 : Λ (1, 1) - Λ (1, 0) = L (2 * π * Complex.I) - L 0 := by
    obtain ⟨m, hm⟩ := continuous_log_unique (L₁ := fun t : 𝕀 => Λ (1, t)) (L₂ := fun t : 𝕀 => L (((2 * π * (t : ℝ) : ℝ) : ℂ) * Complex.I)) (by fun_prop) (hL.comp (by fun_prop)) fun t => by
      have hρz : ρ ((1 : 𝕀) : ℝ) = 1 := by simp [hρ]
      rw [hΛ, hLf, hHf, hρz, Set.Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, zero_add, one_mul, h0, sub_zero]
    have a1 := hm 1; have a0 := hm 0
    simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, Complex.ofReal_zero, zero_mul] at a1 a0
    rw [a1, a0, add_sub_add_right_eq_sub]; push_cast; rfl
  have h3 := (hn 1).trans (hn 0).symm
  rw [h1, h2] at h3
  linear_combination h3

/-- The lift commutes with the translation. -/
theorem exp_lift_add {f : ℂ → ℂ} (hf : SensePreserving f) (h0 : f 0 = 0) {L : ℂ → ℂ} (hL : Continuous L) (hLf : ∀ w, Complex.exp (L w) = f (Complex.exp w)) (w : ℂ) : L (w + 2 * π * Complex.I) = L w + 2 * π * Complex.I := by
  obtain ⟨n, hn⟩ := continuous_log_unique (L₁ := fun w => L (w + 2 * π * Complex.I)) (L₂ := L) (hL.comp (by fun_prop)) hL fun w => by rw [hLf, hLf, Complex.exp_periodic w]
  have h1 := hn 0
  rw [zero_add, winding_one hf h0 hL hLf] at h1
  have h2 : L (w + 2 * π * Complex.I) = L w + n * (2 * π * Complex.I) := hn w
  rw [h2]; linear_combination -h1

/-- **The lift of a homeomorphism is a homeomorphism.** -/
theorem exp_lift_isHomeomorph {f : ℂ → ℂ} (hf : IsHomeomorph f) (h0 : f 0 = 0) {L : ℂ → ℂ} (hL : Continuous L) (hLf : ∀ w, Complex.exp (L w) = f (Complex.exp w)) : IsHomeomorph L := by
  set g : ℂ → ℂ := ⇑(hf.homeomorph f).symm with hg
  have gc : Continuous g := (hf.homeomorph f).continuous_symm
  have fg : ∀ w, f (g w) = w := fun w => (hf.homeomorph f).apply_symm_apply w
  have gf : ∀ z, g (f z) = z := fun z => hf.injective (fg (f z))
  have g0 : g 0 = 0 := by have := gf 0; rwa [h0] at this
  obtain ⟨M, hM, hMg⟩ := exists_exp_lift gc fun z hz h => hz (by rw [← fg z, h, h0])
  obtain ⟨n, hn⟩ := continuous_log_unique (L₁ := fun w => M (L w)) (L₂ := id) (hM.comp hL) continuous_id fun w => by rw [hMg, hLf, gf]; rfl
  obtain ⟨m, hm⟩ := continuous_log_unique (L₁ := fun w => L (M w)) (L₂ := id) (hL.comp hM) continuous_id fun w => by rw [hLf, hMg, fg]; rfl
  change ∀ w, M (L w) = w + n * (2 * π * Complex.I) at hn
  change ∀ w, L (M w) = w + m * (2 * π * Complex.I) at hm
  have hinj : Function.Injective L := fun a b e => by
    have h1 := hn a; have h2 := hn b
    rw [e] at h1; exact add_right_cancel (h1.symm.trans h2)
  have hsurj : ∀ w, L (M (w - m * (2 * π * Complex.I))) = w := fun w => by rw [hm]; ring
  refine isHomeomorph_iff_exists_homeomorph.2 ⟨⟨⟨L, fun w => M (w - m * (2 * π * Complex.I)), fun w => hinj (hsurj (L w)), hsurj⟩, hL, hM.comp (by fun_prop)⟩, rfl⟩

/-- Properties that hold almost everywhere near every point hold almost everywhere. -/
lemma ae_of_local {P : ℂ → Prop} (h : ∀ z, ∃ U ∈ 𝓝 z, ∀ᵐ w, w ∈ U → P w) : ∀ᵐ w, P w := by
  refine ae_iff.2 (measure_null_of_locally_null _ fun z _ => ?_)
  obtain ⟨U, hU, hP⟩ := h z
  refine ⟨U ∩ {w | ¬ P w}, by rw [inter_comm]; exact inter_mem_nhdsWithin _ hU, measure_mono_null (fun w hw => ?_) (ae_iff.1 hP)⟩
  exact fun h' => hw.2 (h' hw.1)

/-- Near a point the exponential function agrees with a quasiconformal map of the plane. -/
lemma exists_global_holo {G : ℂ → ℂ} {z₀ : ℂ} (hG : AnalyticAt ℂ G z₀) (hd : deriv G z₀ ≠ 0) : ∃ (H : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic H b ∧ H =ᶠ[𝓝 z₀] G := by
  refine exists_global (hG.contDiffAt.restrict_scalars ℝ) ?_
  have h2 := hG.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  obtain ⟨h3, h4⟩ := dz_of_hasFDerivAt (a := deriv G z₀) (b := 0) h2 fun v => by simp [mul_comm]
  rw [det_fderiv_eq_wirtinger, h3, h4, norm_zero]
  have := norm_pos_iff.2 hd
  nlinarith

/-- A property that holds almost everywhere holds at `exp w` for almost all `w`. -/
lemma ae_exp {P : ℂ → Prop} (hP : ∀ᵐ z, P z) : ∀ᵐ w, P (Complex.exp w) := by
  refine ae_of_local fun w₀ => ?_
  obtain ⟨H, b, hH, he⟩ := exists_global_holo (G := Complex.exp) (z₀ := w₀) (Complex.differentiable_exp.analyticAt w₀) (by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero _)
  obtain ⟨k, hk⟩ : ∃ k : ℂ → ℂ, ∀ w, H (k w) = w := ⟨_, fun w => (hH.1.1.surjective w).choose_spec⟩
  obtain ⟨bk, -, hk'⟩ := isQCAnalytic_of_isQCGeometric b.one_le_K (geometric_inverse hH hk)
  have hkH : ∀ z, k (H z) = z := fun z => hH.1.1.injective (hk (H z))
  refine ⟨_, he, ?_⟩
  filter_upwards [ae_of_ae_inverse hk' hkH hP] with w hw hwU
  rwa [show H w = Complex.exp w from hwU] at hw

lemma dz_exp (w : ℂ) : dz Complex.exp w = Complex.exp w ∧ dzbar Complex.exp w = 0 := by
  have h2 := (Complex.hasDerivAt_exp w).hasFDerivAt.restrictScalars ℝ
  exact dz_of_hasFDerivAt (a := Complex.exp w) (b := 0) h2 fun v => by simp [mul_comm]

/-- The derivatives of the lift. -/
lemma exp_lift_derivs {f L : ℂ → ℂ} (hLf : ∀ w, Complex.exp (L w) = f (Complex.exp w)) {w : ℂ} (h1 : DifferentiableAt ℝ L w) (h2 : DifferentiableAt ℝ f (Complex.exp w)) :
    Complex.exp (L w) * dz L w = dz f (Complex.exp w) * Complex.exp w ∧ Complex.exp (L w) * dzbar L w = dzbar f (Complex.exp w) * (starRingEnd ℂ) (Complex.exp w) := by
  have d : ∀ w, DifferentiableAt ℝ Complex.exp w := fun w => Complex.differentiable_exp (𝕜 := ℝ) w
  have e : Complex.exp ∘ L = f ∘ Complex.exp := funext hLf
  obtain ⟨c1, c2⟩ := dz_comp (f := Complex.exp) (H := L) (d _) h1
  obtain ⟨d1, d2⟩ := dz_comp (f := f) (H := Complex.exp) h2 (d w)
  rw [e, d1] at c1
  rw [e, d2] at c2
  simp only [(dz_exp w).1, (dz_exp w).2, (dz_exp (L w)).1, (dz_exp (L w)).2, map_zero, mul_zero, zero_mul, add_zero, zero_add] at c1 c2
  exact ⟨c1.symm, c2.symm⟩

lemma ae_norm_le {b : BeltramiCoeff} {k : ℝ} (hk0 : 0 ≤ k) (hb : b.normInf ≤ k) : ∀ᵐ z, ‖b.μ z‖ ≤ k := by
  filter_upwards [ae_le_eLpNormEssSup (f := b.μ) (μ := volume)] with z hz
  have h1 : ‖b.μ z‖ₑ ≤ ENNReal.ofReal k := hz.trans ((ENNReal.le_ofReal_iff_toReal_le (ne_top_of_lt b.bound) hk0).2 hb)
  rw [← ofReal_norm] at h1
  exact (ENNReal.ofReal_le_ofReal_iff hk0).1 h1

/-- **The lift of a quasiconformal map is quasiconformal** with the same bound. -/
theorem exp_lift_qc {f : ℂ → ℂ} {b : BeltramiCoeff} (hf : IsQCAnalytic f b) (h0 : f 0 = 0) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hb : b.normInf ≤ k) {L : ℂ → ℂ} (hL : Continuous L) (hLf : ∀ w, Complex.exp (L w) = f (Complex.exp w)) :
    ∃ β : BeltramiCoeff, IsQCAnalytic L β ∧ β.normInf ≤ k := by
  have hh := exp_lift_isHomeomorph hf.1.1 h0 hL hLf
  -- the local form
  have hloc : ∀ w₀, ∃ U : Set ℂ, IsOpen U ∧ w₀ ∈ U ∧ ∃ (g : ℂ → ℂ) (b' : BeltramiCoeff), IsQCAnalytic g b' ∧ EqOn L g U := fun w₀ => by
    obtain ⟨H₂, b₂, hH₂, he₂⟩ := exists_global_holo (G := Complex.exp) (z₀ := w₀) (Complex.differentiable_exp.analyticAt w₀) (by rw [Complex.deriv_exp]; exact Complex.exp_ne_zero _)
    -- the local inverse of the exponential function
    obtain ⟨ℓ, hℓa, hℓd, hℓ⟩ : ∃ ℓ : ℂ → ℂ, AnalyticAt ℂ ℓ (Complex.exp (L w₀)) ∧ deriv ℓ (Complex.exp (L w₀)) ≠ 0 ∧ ∀ᶠ w in 𝓝 (L w₀), ℓ (Complex.exp w) = w := by
      set p := Complex.exp (L w₀) with hp
      have hne : p ≠ 0 := Complex.exp_ne_zero (L w₀)
      have h1 : p / p ∈ Complex.slitPlane := by rw [div_self hne]; exact Complex.one_mem_slitPlane
      have hd : HasDerivAt (fun z => Complex.log (z / p) + L w₀) (1 / p / (p / p)) p := (((hasDerivAt_id p).div_const p).clog h1).add_const (L w₀)
      refine ⟨fun z => Complex.log (z / p) + L w₀, ((analyticAt_id.div_const).clog h1).add analyticAt_const, ?_, ?_⟩
      · rw [hd.deriv]; exact div_ne_zero (one_div_ne_zero hne) (div_ne_zero hne hne)
      · have h2 : ∀ᶠ w in 𝓝 (L w₀), |(w - L w₀).im| < π := by
          have hc : Continuous fun w : ℂ => |(w - L w₀).im| := by fun_prop
          exact (hc.tendsto (L w₀)).eventually (gt_mem_nhds (by simpa using Real.pi_pos))
        filter_upwards [h2] with w hw
        rw [abs_lt] at hw
        rw [hp, ← Complex.exp_sub, Complex.log_exp hw.1 hw.2.le]; ring
    obtain ⟨H₁, b₁, hH₁, he₁⟩ := exists_global_holo hℓa hℓd
    have gq := ((geometric hH₁).comp (geometric hf)).comp (geometric hH₂)
    obtain ⟨b', -, hb'⟩ := isQCAnalytic_of_isQCGeometric gq.1 gq
    have ev : ∀ᶠ w in 𝓝 w₀, L w = ((H₁ ∘ f) ∘ H₂) w := by
      have t1 : Tendsto (fun w => f (Complex.exp w)) (𝓝 w₀) (𝓝 (Complex.exp (L w₀))) := by
        rw [hLf]; exact (hf.1.1.continuous.comp Complex.continuous_exp).tendsto w₀
      filter_upwards [he₂, (hL.tendsto w₀).eventually hℓ, t1.eventually he₁] with w a1 a2 a3
      simp only [Function.comp_apply]
      rw [a1, a3, ← hLf, a2]
    obtain ⟨U, hUs, hU, hU0⟩ := mem_nhds_iff.1 ev
    exact ⟨U, hU, hU0, _, b', hb', fun w hw => hUs hw⟩
  -- the dilatation
  have hLd : ∀ᵐ w, DifferentiableAt ℝ L w := ae_of_local fun w₀ => by
    obtain ⟨U, hU, hU0, g, b', hg, he⟩ := hloc w₀
    refine ⟨U, hU.mem_nhds hU0, ?_⟩
    filter_upwards [IsQCAnalytic.ae_differentiableAt hg] with w hw hwU
    exact hw.congr_of_eventuallyEq (by filter_upwards [hU.mem_nhds hwU] with x hx using he hx)
  have hbk := ae_norm_le hk0 hb
  refine isQCAnalytic_of_local hh hk0 hk hloc ?_
  filter_upwards [hLd, ae_exp ((IsQCAnalytic.ae_differentiableAt hf).and (hf.2.2.and hbk))] with w a1 ⟨a2, a3, a4⟩
  obtain ⟨c1, c2⟩ := exp_lift_derivs hLf a1 a2
  have n1 := congrArg norm c1
  have n2 := congrArg norm c2
  rw [norm_mul, norm_mul] at n1
  rw [norm_mul] at n2
  rw [norm_mul, RCLike.norm_conj, a3, norm_mul] at n2
  have p1 : 0 < ‖Complex.exp (L w)‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
  refine le_of_mul_le_mul_left ?_ p1
  rw [n2, mul_left_comm, n1]
  have p2 : 0 ≤ ‖dz f (Complex.exp w)‖ * ‖Complex.exp w‖ := by positivity
  calc _ = ‖b.μ (Complex.exp w)‖ * (‖dz f (Complex.exp w)‖ * ‖Complex.exp w‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right a4 p2

/-- A property that holds almost everywhere holds at `log z` for almost all `z`. -/
lemma ae_log {P : ℂ → Prop} (hP : ∀ᵐ w, P w) : ∀ᵐ z, P (Complex.log z) := by
  have h1 : volume (Complex.exp '' {w | ¬ P w}) = 0 := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (fun w _ => ((Complex.differentiable_exp (𝕜 := ℝ) w)).differentiableWithinAt) (ae_iff.1 hP)
  have h2 : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  filter_upwards [h2, measure_eq_zero_iff_ae_notMem.1 h1] with z hz hz'
  by_contra hno
  exact hz' ⟨_, hno, Complex.exp_log hz⟩

/-- A measurable function with a bound below `1` is a Beltrami coefficient. -/
lemma exists_coeff {μ : ℂ → ℂ} (hm : Measurable μ) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hle : ∀ᵐ z, ‖μ z‖ ≤ k) : ∃ b : BeltramiCoeff, b.normInf ≤ k ∧ ∀ z, b.μ z = μ z := by
  have hess : eLpNormEssSup μ volume ≤ ENNReal.ofReal k := eLpNormEssSup_le_of_ae_bound hle
  exact ⟨⟨μ, hm, hess.trans_lt (by rwa [ENNReal.ofReal_lt_one])⟩, ENNReal.toReal_le_of_le_ofReal hk0 hess, fun _ => rfl⟩

/-- The pushed coefficient. -/
lemma exists_push_coeff (β : BeltramiCoeff) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hβ : β.normInf ≤ k) : ∃ b : BeltramiCoeff, b.normInf ≤ k ∧ ∀ z, b.μ z = β.μ (Complex.log z) * (z / (starRingEnd ℂ) z) := by
  obtain ⟨q, hqm, hq1, hq⟩ : ∃ q : ℂ → ℂ, Measurable q ∧ (∀ z, ‖q z‖ ≤ 1) ∧ ∀ z, q z = z / (starRingEnd ℂ) z := by
    have h1 : Measurable fun z : ℂ => (starRingEnd ℂ) z := Complex.continuous_conj.measurable
    refine ⟨fun z => z / (starRingEnd ℂ) z, by simp only [div_eq_mul_inv]; exact Measurable.mul (f := fun z : ℂ => z) measurable_id' (Measurable.inv (f := fun z : ℂ => (starRingEnd ℂ) z) h1), fun z => ?_, fun _ => rfl⟩
    show ‖z / (starRingEnd ℂ) z‖ ≤ 1
    rw [norm_div, RCLike.norm_conj]; exact div_self_le_one _
  obtain ⟨p, hpm, hp1, hp⟩ : ∃ p : ℂ → ℂ, Measurable p ∧ (∀ᵐ z, ‖p z‖ ≤ k) ∧ ∀ z, p z = β.μ (Complex.log z) :=
    ⟨fun z => β.μ (Complex.log z), β.measurable.comp Complex.measurable_log, ae_log (P := fun w => ‖β.μ w‖ ≤ k) (ae_norm_le hk0 hβ), fun _ => rfl⟩
  obtain ⟨b, hb, hbμ⟩ := exists_coeff (μ := fun z => p z * q z) (hpm.mul hqm) hk0 hk (hp1.mono fun z hz => by
    rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (hq1 z)).trans hz)
  exact ⟨b, hb, fun z => by rw [hbμ, hp, hq]⟩

/-- Translations by the multiples of the period. -/
lemma add_int_period {F : ℂ → ℂ} (hadd : ∀ w, F (w + 2 * π * Complex.I) = F w + 2 * π * Complex.I) (n : ℤ) : ∀ w, F (w + n * (2 * π * Complex.I)) = F w + n * (2 * π * Complex.I) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => intro w; push_cast at ih ⊢; rw [add_mul, one_mul, ← add_assoc, hadd, ih]; ring
  | pred n ih =>
    intro w
    have h1 := hadd (w + (((-n - 1 : ℤ)) : ℂ) * (2 * π * Complex.I))
    push_cast at ih h1 ⊢
    rw [show w + (-(n : ℂ) - 1) * (2 * π * Complex.I) + 2 * π * Complex.I = w + -(n : ℂ) * (2 * π * Complex.I) by ring, ih] at h1
    linear_combination -h1

lemma ae_translate {P : ℂ → Prop} (hP : ∀ᵐ w, P w) (c : ℂ) : ∀ᵐ w, P (w + c) := (measurePreserving_add_right volume c).quasiMeasurePreserving.ae (p := P) hP

/-- **The coefficient is periodic.** -/
lemma ae_coeff_log_exp {F : ℂ → ℂ} {β : BeltramiCoeff} (hF : IsQCAnalytic F β) (hadd : ∀ w, F (w + 2 * π * Complex.I) = F w + 2 * π * Complex.I) : ∀ᵐ w, β.μ (Complex.log (Complex.exp w)) = β.μ w := by
  have hFn : ∀ᵐ w, ∀ n : ℤ, dzbar F (w + n * (2 * π * Complex.I)) = β.μ (w + n * (2 * π * Complex.I)) * dz F (w + n * (2 * π * Complex.I)) := by
    exact ae_all_iff.2 fun n => ae_translate (P := fun z => dzbar F z = β.μ z * dz F z) hF.2.2 _
  have hFd : ∀ (n : ℤ) w, fderiv ℝ F (w + n * (2 * π * Complex.I)) = fderiv ℝ F w := fun n w => by
    have h1 : (fun w => F (w + n * (2 * π * Complex.I))) = fun w => F w + n * (2 * π * Complex.I) := funext (add_int_period hadd n)
    have h2 := congrArg (fun G => fderiv ℝ G w) h1
    simp only [fderiv_comp_add_right, fderiv_add_const] at h2
    exact h2
  filter_upwards [hF.2.2, hFn, hF.1.2] with w a4 a5 a6
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Complex.log (Complex.exp w) = w + n * (2 * π * Complex.I) := Complex.exp_eq_exp_iff_exists_int.1 (Complex.exp_log (Complex.exp_ne_zero w))
  have h1 := a5 n
  have e1 : dz F (w + n * (2 * π * Complex.I)) = dz F w := by rw [dz, dz, hFd]
  have e2 : dzbar F (w + n * (2 * π * Complex.I)) = dzbar F w := by rw [dzbar, dzbar, hFd]
  have hne : dz F w ≠ 0 := by
    intro h0; rw [det_fderiv_eq_wirtinger, h0, norm_zero] at a6
    nlinarith [sq_nonneg ‖dzbar F w‖]
  rw [e1, e2, a4] at h1
  rw [hn]; exact (mul_right_cancel₀ hne h1).symm

/-- **From the cover down.** A quasiconformal map that commutes with the translation by `2πi` is the lift of a quasiconformal map. -/
theorem exists_exp_push {F : ℂ → ℂ} {β : BeltramiCoeff} (hF : IsQCAnalytic F β) {k : ℝ} (hk0 : 0 ≤ k) (hk : k < 1) (hβ : β.normInf ≤ k) (hadd : ∀ w, F (w + 2 * π * Complex.I) = F w + 2 * π * Complex.I) :
    ∃ (f : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic f b ∧ b.normInf ≤ k ∧ f 0 = 0 ∧ ∀ w, f (Complex.exp w) = Complex.exp (F w) := by
  obtain ⟨b, hbk, hbμ⟩ := exists_push_coeff β hk0 hk hβ
  obtain ⟨Φ, ⟨hΦ, Φ0, -⟩, -⟩ := mrmt_unique_normalized b
  obtain ⟨L, hL, hLf⟩ := exists_exp_lift hΦ.1.1.continuous fun z hz h => hz (hΦ.1.1.injective (h.trans Φ0.symm))
  obtain ⟨β', hLq, -⟩ := exp_lift_qc hΦ Φ0 hk0 hk hbk hL hLf
  -- the coefficient of the lift is the given one
  have hLβ : ∀ᵐ w, dzbar L w = β.μ w * dz L w := by
    filter_upwards [IsQCAnalytic.ae_differentiableAt hLq, ae_exp ((IsQCAnalytic.ae_differentiableAt hΦ).and hΦ.2.2), ae_coeff_log_exp hF hadd] with w a1 ⟨a2, a3⟩ hper
    obtain ⟨c1, c2⟩ := exp_lift_derivs hLf a1 a2
    have he := Complex.exp_ne_zero w
    have hec : (starRingEnd ℂ) (Complex.exp w) ≠ 0 := (map_ne_zero _).2 he
    refine mul_left_cancel₀ (Complex.exp_ne_zero (L w)) ?_
    rw [c2, mul_left_comm, c1, a3, hbμ, hper]; field_simp
  have hLq' : IsQCAnalytic L β := ⟨hLq.1, hLq.2.1, hLβ⟩
  -- the two solutions
  have n1 := isQCAnalytic_affine hF one_ne_zero (-F 0)
  have n2 := isQCAnalytic_affine hLq' one_ne_zero (-L 0)
  obtain ⟨a, -, ha⟩ := eq_mul_of_same n1 n2 (by ring) (by ring)
  have hLadd := exp_lift_add (geometric hΦ).2.1 Φ0 hL hLf 0
  have h1 := ha (0 + 2 * π * Complex.I)
  simp only [one_mul] at h1
  rw [hadd, hLadd] at h1
  have h2pi : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have ha1 : a = 1 := by
    have : (2 * π * Complex.I : ℂ) * (a - 1) = 0 := by linear_combination -h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2pi)
  have hFL : ∀ w, F w = L w + (F 0 - L 0) := fun w => by
    have := ha w; simp only [one_mul, ha1] at this; linear_combination this
  refine ⟨fun z => Complex.exp (F 0 - L 0) * Φ z + 0, b, isQCAnalytic_affine hΦ (Complex.exp_ne_zero _) 0, hbk, by simp [Φ0], fun w => ?_⟩
  show Complex.exp (F 0 - L 0) * Φ (Complex.exp w) + 0 = Complex.exp (F w)
  rw [add_zero, ← hLf, ← Complex.exp_add, show F w = L w + (F 0 - L 0) from hFL w, add_comm]

end

end MLC.Qc
