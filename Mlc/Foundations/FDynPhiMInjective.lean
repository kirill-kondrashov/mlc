import Mlc.Foundations.FDynPhiMProper
import Mlc.Foundations.FFormProperDegree

/-!
# `Φ_M` is injective on `ℂ ∖ M`

`Φ_M : ℂ ∖ M → {|w| > 1}` is a proper holomorphic map between open connected sets. By the
Rouché-based fibre bound for proper holomorphic maps (`ProperHolomorphic.fibre_bound_of_regular_value`),
no fibre has more points than a regular fibre. Far from `M`, `Φ_M = ± PhiM`, which is injective with
non-vanishing derivative, and the preimage of a large value lies far from `M` (the bands of
`G_c(c)` are compact), so the fibre over a large value is a single regular point. Hence every
fibre has at most one point.
-/

open Complex Filter Topology Set Metric
open MLC.Foundations.Form

namespace MLC.Quadratic

noncomputable section

/-- `Φ_M` is not constant on `ℂ ∖ M`. -/
lemma phiMExt_not_const : ¬ ∃ w₀ : ℂ, ∀ c ∈ (MandelbrotSetᶜ : Set ℂ), PhiMExt c = w₀ := by
  rintro ⟨w₀, hw₀⟩
  set t : ℝ := 2 * ‖w₀‖ + 51 with ht
  have ht51 : 51 ≤ t := by have := norm_nonneg w₀; rw [ht]; linarith
  have hcn : ‖((t : ℝ) : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have h50 : 50 < ‖((t : ℝ) : ℂ)‖ := by rw [hcn]; linarith
  have hcW : ((t : ℝ) : ℂ) ∈ (MandelbrotSetᶜ : Set ℂ) := not_mem_M_of_norm_gt (by linarith)
  have h1 := sq_norm_div_two_le_exp_greenM h50
  have h2 : ‖PhiMExt ((t : ℝ) : ℂ)‖ ^ 2 = Real.exp (2 * greenM ((t : ℝ) : ℂ)) := by
    rw [norm_phiMExt hcW, ← Real.exp_nat_mul]; norm_num
  rw [hw₀ _ hcW] at h2
  rw [hcn, ← h2] at h1
  nlinarith [norm_nonneg w₀]

/-- `Φ_M : ℂ ∖ M → {|w| > 1}` is a proper holomorphic map. -/
theorem properHolomorphic_phiMExt :
    ProperHolomorphic PhiMExt (MandelbrotSetᶜ : Set ℂ) {w : ℂ | 1 < ‖w‖} where
  isOpen_dom := isClosed_mandelbrot.isOpen_compl
  isOpen_cod := isOpen_lt continuous_const continuous_norm
  mapsTo := fun _ hc => one_lt_norm_phiMExt hc
  holo := phiMExt_differentiableOn
  proper := fun K hK hKc => by
    have := isCompact_phiMExt_preimage hKc hK
    convert this using 1
    ext c; simp

/-- `Φ_M` is locally non-constant at every point of `ℂ ∖ M`. -/
lemma phiMExt_nonconst : ∀ z ∈ (MandelbrotSetᶜ : Set ℂ),
    ¬ (PhiMExt =ᶠ[𝓝 z] fun _ => PhiMExt z) := by
  intro z hz hev
  have hWo : IsOpen (MandelbrotSetᶜ : Set ℂ) := isClosed_mandelbrot.isOpen_compl
  have hAn : AnalyticOnNhd ℂ PhiMExt (MandelbrotSetᶜ : Set ℂ) :=
    phiMExt_differentiableOn.analyticOnNhd hWo
  have := hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    isConnected_compl_mandelbrot.isPreconnected hz hev
  exact phiMExt_not_const ⟨PhiMExt z, fun c hc => this hc⟩

lemma deriv_phiM_ne_zero {u : ℂ} (hu : 12 < ‖u‖) : deriv PhiM u ≠ 0 := by
  have hu4 : 4 < ‖u‖ := by linarith
  have hd : DifferentiableAt ℂ (fun v => PhiM v - v) u :=
    (phiM_differentiableOn.sub differentiableOn_id).differentiableAt
      ((isOpen_lt continuous_const continuous_norm).mem_nhds hu4)
  have hP : DifferentiableAt ℂ PhiM u :=
    phiM_differentiableOn.differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hu4)
  have h1 : deriv (fun v => PhiM v - v) u = deriv PhiM u - 1 := by
    have := deriv_sub (f := PhiM) (g := fun v : ℂ => v) hP differentiableAt_id
    rw [deriv_id''] at this
    exact this
  have h2 := norm_deriv_phiM_sub_le hu
  rw [h1] at h2
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at h2
  linarith

/-- Far from `M` there is a point `c₀` that is the only preimage of its value and at which
`Φ_M' ≠ 0`. -/
lemma exists_regular_single_fibre :
    ∃ c₀ : ℂ, c₀ ∈ (MandelbrotSetᶜ : Set ℂ) ∧
      (∀ z ∈ (MandelbrotSetᶜ : Set ℂ), PhiMExt z = PhiMExt c₀ → z = c₀) ∧ deriv PhiMExt c₀ ≠ 0 := by
  -- a bound for `g = G_c(c)` on the disc of radius 50
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ c : ℂ, ‖c‖ ≤ 50 → greenM c ≤ B := by
    obtain ⟨c₁, -, hmax⟩ := (isCompact_closedBall (0 : ℂ) 50).exists_isMaxOn
      ⟨0, mem_closedBall_self (by norm_num)⟩ continuous_greenM.continuousOn
    exact ⟨greenM c₁, fun c hc => hmax (by simpa using hc)⟩
  set t : ℝ := 2 * Real.exp B + 51 with ht
  have hexp : 0 < Real.exp B := Real.exp_pos B
  have ht51 : 51 ≤ t := by rw [ht]; linarith
  have hcn : ‖((t : ℝ) : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  set c₀ : ℂ := ((t : ℝ) : ℂ) with hc₀
  have h50 : 50 < ‖c₀‖ := by rw [hcn]; linarith
  have hc₀W : c₀ ∈ (MandelbrotSetᶜ : Set ℂ) := not_mem_M_of_norm_gt (by linarith)
  have hgB : B < greenM c₀ := by
    have h1 := sq_norm_div_two_le_exp_greenM h50
    have h2 : Real.exp (2 * B) = Real.exp B ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hcn] at h1
    have h3 : Real.exp (2 * B) < Real.exp (2 * greenM c₀) := by
      rw [h2]; nlinarith
    have := Real.exp_lt_exp.mp h3
    linarith
  obtain ⟨ε, hε, hεeq⟩ := phiMExt_eq_sign_phiM
  have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; norm_num at hε
  refine ⟨c₀, hc₀W, ?_, ?_⟩
  · intro z hzW hz
    have hg : greenM z = greenM c₀ := by
      have := congrArg norm hz
      rw [norm_phiMExt hzW, norm_phiMExt hc₀W] at this
      exact Real.exp_injective this
    have hz50 : 50 < ‖z‖ := by
      by_contra hle
      have := hB z (not_lt.mp hle)
      linarith
    rw [hεeq z hz50, hεeq c₀ h50] at hz
    exact phiM_injOn (by show 24 < ‖z‖; linarith) (by show 24 < ‖c₀‖; linarith)
      (mul_left_cancel₀ hε0 hz)
  · have hev : PhiMExt =ᶠ[𝓝 c₀] fun c => ε * PhiM c := by
      have hmem : {b : ℂ | (50 : ℝ) < ‖b‖} ∈ 𝓝 c₀ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds h50
      filter_upwards [hmem] with c hc
      exact hεeq c hc
    rw [hev.deriv_eq, deriv_const_mul_field']
    exact mul_ne_zero hε0 (deriv_phiM_ne_zero (by linarith))

/-- **`Φ_M` is injective on `ℂ ∖ M`.** -/
theorem phiMExt_injOn : Set.InjOn PhiMExt (MandelbrotSetᶜ : Set ℂ) := by
  have hP := properHolomorphic_phiMExt
  have hΩc : IsPreconnected {w : ℂ | 1 < ‖w‖} := (isConnected_norm_gt (by norm_num)).isPreconnected
  obtain ⟨c₀, hc₀W, hsingle, hder⟩ := exists_regular_single_fibre
  have hw₀ : PhiMExt c₀ ∈ {w : ℂ | 1 < ‖w‖} := one_lt_norm_phiMExt hc₀W
  have hfib : {z : ℂ | z ∈ (MandelbrotSetᶜ : Set ℂ) ∧ PhiMExt z = PhiMExt c₀} = {c₀} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun h => hsingle z h.1 h.2, by rintro rfl; exact ⟨hc₀W, rfl⟩⟩
  have hbound := hP.fibre_bound_of_regular_value (phiMExt_nonconst) hΩc hw₀
    (fun z hz hzz => by rw [hsingle z hz hzz]; exact hder)
  intro a ha b hb hab
  have h1 := hbound (PhiMExt a)
  rw [hfib, Set.ncard_singleton] at h1
  have : ({z : ℂ | z ∈ (MandelbrotSetᶜ : Set ℂ) ∧ PhiMExt z = PhiMExt a}).encard ≤ 1 := by
    simpa using h1
  exact (Set.encard_le_one_iff.mp this) a b ⟨ha, rfl⟩ ⟨hb, hab.symm⟩

/-- **`Φ_M' ≠ 0` on `ℂ ∖ M`** (the local degree is one everywhere): the total zero count of
`Φ_M - w` is `1` over every `w`, since it is `1` over the regular value `Φ_M(c₀)`. -/
theorem deriv_phiMExt_ne_zero {c : ℂ} (hc : c ∈ (MandelbrotSetᶜ : Set ℂ)) :
    deriv PhiMExt c ≠ 0 := by
  classical
  have hP := properHolomorphic_phiMExt
  have hΩc : IsPreconnected {w : ℂ | 1 < ‖w‖} := (isConnected_norm_gt (by norm_num)).isPreconnected
  obtain ⟨c₀, hc₀W, hsingle, hder⟩ := exists_regular_single_fibre
  have hana := hP.analyticOnNhd
  have hsub : ∀ v : ℂ, AnalyticOnNhd ℂ (fun t => PhiMExt t - v) (MandelbrotSetᶜ : Set ℂ) :=
    fun v => hana.sub analyticOnNhd_const
  have hsum := hP.sum_divisor_eq_of_mem phiMExt_nonconst hΩc (one_lt_norm_phiMExt hc₀W)
    (one_lt_norm_phiMExt hc)
  -- total count over `Φ_M(c₀)` is `1`
  have h1 : ∑ᶠ z, MeromorphicOn.divisor (fun t => PhiMExt t - PhiMExt c₀)
      (MandelbrotSetᶜ : Set ℂ) z = 1 := by
    rw [finsum_eq_single _ c₀]
    · have ho := (hana c₀ hc₀W).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hder
      rw [MeromorphicOn.divisor_apply (hsub _).meromorphicOn hc₀W,
        ((hsub _) c₀ hc₀W).meromorphicOrderAt_eq]
      rw [ho]; rfl
    · intro z hz
      by_cases hzW : z ∈ (MandelbrotSetᶜ : Set ℂ)
      · have hne : PhiMExt z ≠ PhiMExt c₀ := fun h => hz (hsingle z hzW h)
        rw [MeromorphicOn.divisor_apply (hsub _).meromorphicOn hzW,
          ((hsub _) z hzW).meromorphicOrderAt_eq,
          ((hsub _) z hzW).analyticOrderAt_eq_zero.2 (sub_ne_zero.mpr hne)]
        rfl
      · exact (MeromorphicOn.divisor _ _).apply_eq_zero_of_notMem hzW
  -- if `Φ_M' (c) = 0`, the order at `c` is at least `2`
  intro h0
  have hAc := hana c hc
  have hdne : analyticOrderAt (deriv PhiMExt) c ≠ 0 := by
    intro h
    exact (hAc.deriv.analyticOrderAt_eq_zero.1 h) h0
  have hord := hAc.analyticOrderAt_deriv_add_one
  have hge : (2 : ℕ∞) ≤ analyticOrderAt (fun t => PhiMExt t - PhiMExt c) c := by
    rw [← hord]
    have : (1 : ℕ∞) ≤ analyticOrderAt (deriv PhiMExt) c := Order.one_le_iff_ne_zero.2 hdne
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ _ := by rw [add_comm]; exact add_le_add_left this 1
  have hfin : analyticOrderAt (fun t => PhiMExt t - PhiMExt c) c ≠ ⊤ := by
    intro h
    apply phiMExt_nonconst c hc
    filter_upwards [analyticOrderAt_eq_top.1 h] with t ht using sub_eq_zero.1 ht
  have hdiv : (2 : ℤ) ≤ MeromorphicOn.divisor (fun t => PhiMExt t - PhiMExt c)
      (MandelbrotSetᶜ : Set ℂ) c := by
    rw [MeromorphicOn.divisor_apply (hsub _).meromorphicOn hc,
      ((hsub _) c hc).meromorphicOrderAt_eq]
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hfin
    rw [← hm] at hge ⊢
    have : 2 ≤ m := by exact_mod_cast hge
    simp only [ENat.map_natCast, WithTop.untop₀_coe]
    exact_mod_cast this
  -- total count over `Φ_M(c)` is at least `2`
  have hnn : ∀ z, 0 ≤ MeromorphicOn.divisor (fun t => PhiMExt t - PhiMExt c)
      (MandelbrotSetᶜ : Set ℂ) z := fun z => MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hsub _) z
  have hfs : (MeromorphicOn.divisor (fun t => PhiMExt t - PhiMExt c)
      (MandelbrotSetᶜ : Set ℂ)).support.Finite := by
    refine ((hP.finite_fibre phiMExt_nonconst (PhiMExt c))).subset fun z hz => ?_
    have hzW := (MeromorphicOn.divisor _ _).supportWithinDomain hz
    refine ⟨hzW, ?_⟩
    by_contra hne
    apply hz
    rw [MeromorphicOn.divisor_apply (hsub _).meromorphicOn hzW,
      ((hsub _) z hzW).meromorphicOrderAt_eq,
      ((hsub _) z hzW).analyticOrderAt_eq_zero.2 (sub_ne_zero.mpr hne)]
    rfl
  have h2 := single_le_finsum c hfs hnn
  rw [← hsum, h1] at h2
  omega

end

end MLC.Quadratic
