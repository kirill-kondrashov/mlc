import Mathlib
import Mlc.Foundations.FDynRootParabolic
import Mlc.Foundations.FDynWake
import Mlc.Foundations.FDynLandingContinuity

/-!
# Complex conjugation, and the root of the `1/2`-limb

The family `z ↦ z² + c` commutes with complex conjugation: `f_{c̄}(z̄) = \overline{f_c(z)}`. This file
transports the symmetry to the objects of the parameter and dynamical planes, and uses it to locate
the landing point of the first pair of periodic parameter rays.

* Orbits, filled Julia sets, the Mandelbrot set and the Green functions are symmetric
  (`orbit_conj`, `mem_K_conj`, `conj_mem_mandelbrot`, `green_function_conj`, `greenM_conj`).
* **Parameter plane.** `Φ_M(c̄) = \overline{Φ_M(c)}` (`phiMExt_conj`): both sides are holomorphic on the
  connected set `ℂ ∖ M` and agree near `∞`, where `Φ_M = ±` the Böttcher coordinate of the critical
  value, a convergent series of logarithms that commute with conjugation. Hence
  `ψ_M(w̄) = \overline{ψ_M(w)}` and `R_{-θ}(r) = \overline{R_θ(r)}` (`paraRay_neg`): the parameter rays of
  angles `θ` and `1 - θ` are mirror images, and so are their landing points.
* **Dynamical plane.** An inverse Böttcher coordinate is unique (`IsInvBottcher.eqOn`: `Φ ∘ ψ` is a
  holomorphic map of `{|w| > 1}` with `|Φ(ψ w)| = |w|` and `Φ(ψ w)/w → 1`, so it is the identity). For
  real `c ∈ M` the mirror image `w ↦ \overline{ψ(w̄)}` is again one, so the dynamical rays of angles `θ`
  and `-θ` are mirror images (`dynRay_neg`), and a ray of an angle outside `½ℤ` never meets `ℝ`.
* **The root of the `1/2`-limb** (`paraRay_one_third_lands`, `paraRay_two_thirds_lands`): the parameter
  rays of angles `1/3` and `2/3` land at `c = -3/4`. A periodic parameter ray of period `2` lands at a
  parameter where `f_c^2` has a fixed point of multiplier `1` (`rayAccum_periodic_parabolic`); these are
  `c = 1/4` and `c = -3/4`. At `c = 1/4` the dynamical ray of angle `1/3` would land at the parabolic
  fixed point `1/2`, where `f(1/2 + u) = 1/2 + u + u²` keeps the sign of `Im u`; but `f` carries the ray
  of angle `1/3` onto its mirror image, the ray of angle `2/3`, on the other side of `ℝ`.

This is the first parameter ray of the tree whose landing point is identified; it bounds the wake of
the `1/2`-limb, which contains the tip `c = -2` (the subclass of question Q33).
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

/-! ## Orbits, filled Julia sets and Green functions -/

lemma fc_conj (c z : ℂ) : fc (conj c) (conj z) = conj (fc c z) := by
  simp [fc, map_add, map_pow]

lemma orbit_conj (c z : ℂ) (n : ℕ) : orbit (conj c) (conj z) n = conj (orbit c z n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [orbit_succ, orbit_succ, ih, fc_conj]

lemma boundedOrbit_conj {c z : ℂ} : boundedOrbit (conj c) (conj z) ↔ boundedOrbit c z := by
  simp only [boundedOrbit, orbit_conj, Complex.norm_conj]

lemma mem_K_conj {c z : ℂ} : conj z ∈ K (conj c) ↔ z ∈ K c := boundedOrbit_conj

lemma conj_mem_mandelbrot {c : ℂ} : conj c ∈ MandelbrotSet ↔ c ∈ MandelbrotSet := by
  have h := @boundedOrbit_conj c 0
  rw [map_zero] at h
  exact h

lemma green_function_conj (c z : ℂ) : green_function (conj c) (conj z) = green_function c z := by
  unfold green_function
  congr 1
  funext n
  simp [potential_seq, orbit_conj]

lemma greenM_conj (c : ℂ) : greenM (conj c) = greenM c := green_function_conj c c

/-- For real `c` the filled Julia set is symmetric. -/
lemma mem_K_conj_of_real {c z : ℂ} (hc : conj c = c) : conj z ∈ K c ↔ z ∈ K c := by
  conv_lhs => rw [← hc]
  exact mem_K_conj

/-! ## The parameter plane -/

lemma conj_two : conj (2 : ℂ) = 2 := Complex.conj_eq_iff_im.2 (by simp)

lemma arg_ne_pi_of_norm_sub_one_lt {x : ℂ} (hx : ‖x - 1‖ < 1) : x.arg ≠ π := by
  intro h
  have h1 := (arg_eq_pi_iff.1 h).1
  have h2 : |(x - 1).re| ≤ ‖x - 1‖ := abs_re_le_norm _
  have h3 : (x - 1).re = x.re - 1 := by simp
  rw [h3] at h2
  have := (abs_le.1 (h2.trans hx.le)).1
  linarith

lemma bottcherTerm_diag_conj {c : ℂ} (hc : 4 < ‖c‖) (j : ℕ) :
    bottcherTerm (conj c) (conj c) j = conj (bottcherTerm c c j) := by
  have hb : ‖c / orbit c c j ^ 2‖ ≤ 1 / ‖c‖ := norm_div_orbit_diag_le hc j
  have hlt : ‖(1 + c / orbit c c j ^ 2) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    have := one_div_norm_lt hc
    linarith
  have harg := arg_ne_pi_of_norm_sub_one_lt hlt
  simp only [bottcherTerm, orbit_conj]
  rw [← map_pow, ← map_div₀, ← map_one (starRingEnd ℂ), ← map_add, log_conj _ harg, map_mul]
  congr 1
  simp only [map_pow, map_div₀, map_one, conj_two]

lemma bottcherExp_diag_conj {c : ℂ} (hc : 4 < ‖c‖) :
    bottcherExp (conj c) (conj c) = conj (bottcherExp c c) := by
  show ∑' j, bottcherTerm (conj c) (conj c) j = conj (∑' j, bottcherTerm c c j)
  rw [Complex.conj_tsum (fun j => bottcherTerm c c j)]
  exact tsum_congr (fun j => bottcherTerm_diag_conj hc j)

lemma phiM_conj {c : ℂ} (hc : 4 < ‖c‖) : PhiM (conj c) = conj (PhiM c) := by
  have e1 : PhiM (conj c) = conj c * Complex.exp (bottcherExp (conj c) (conj c)) := rfl
  have e2 : PhiM c = c * Complex.exp (bottcherExp c c) := rfl
  rw [e1, e2, bottcherExp_diag_conj hc, map_mul, Complex.exp_conj]

/-- **`Φ_M` commutes with complex conjugation.** -/
theorem phiMExt_conj {c : ℂ} (hc : c ∉ MandelbrotSet) : PhiMExt (conj c) = conj (PhiMExt c) := by
  obtain ⟨ε, hε2, hε⟩ := phiMExt_eq_sign_phiM
  have hεr : conj ε = ε := by
    have h2 : (ε - 1) * (ε + 1) = 0 := by linear_combination hε2
    rcases mul_eq_zero.1 h2 with h | h
    · rw [show ε = 1 by linear_combination h]; simp
    · rw [show ε = -1 by linear_combination h]; simp
  set U : Set ℂ := (MandelbrotSetᶜ : Set ℂ) with hU
  have hUo : IsOpen U := isClosed_mandelbrot.isOpen_compl
  set F : ℂ → ℂ := fun c => conj (PhiMExt (conj c)) with hF
  have hFd : DifferentiableOn ℂ F U := by
    intro x hx
    have hx' : conj x ∈ U := by
      show conj x ∉ MandelbrotSet
      rw [conj_mem_mandelbrot]; exact hx
    have hd : DifferentiableAt ℂ PhiMExt (conj x) := phiMExt_differentiableAt hx'
    have := hd.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  have hfar : ∀ x : ℂ, 50 < ‖x‖ → F x = PhiMExt x := by
    intro x hx
    have hx' : 50 < ‖conj x‖ := by rwa [Complex.norm_conj]
    simp only [hF]
    rw [hε _ hx', phiM_conj (by linarith), hε _ hx, map_mul, Complex.conj_conj, hεr]
  have h100 : (100 : ℂ) ∈ U := not_mem_M_of_norm_gt (by norm_num)
  have hev : F =ᶠ[𝓝 (100 : ℂ)] PhiMExt := by
    have hopen : IsOpen {x : ℂ | 50 < ‖x‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds (by norm_num : (50 : ℝ) < ‖(100 : ℂ)‖)] with x hx
    exact hfar x hx
  have heq := (hFd.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
    (phiMExt_differentiableOn.analyticOnNhd hUo) isConnected_compl_mandelbrot.isPreconnected h100 hev
  have := heq hc
  simp only [hF] at this
  rw [← this, Complex.conj_conj]

lemma conj_not_mem_mandelbrot {c : ℂ} (hc : c ∉ MandelbrotSet) : conj c ∉ MandelbrotSet := by
  rwa [conj_mem_mandelbrot]

/-- **`ψ_M` commutes with complex conjugation.** -/
theorem psiM_conj {w : ℂ} (hw : 1 < ‖w‖) : psiM (conj w) = conj (psiM w) := by
  obtain ⟨hm, hΦ⟩ := psiM_mem hw
  have h := phiMExt_conj hm
  rw [hΦ] at h
  rw [← h, psiM_phiMExt (conj_not_mem_mandelbrot hm)]

lemma paraRayPt_neg (θ r : ℝ) : paraRayPt (-θ) r = conj (paraRayPt θ r) := by
  unfold paraRayPt
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 2
  push_cast
  ring

/-- **The parameter rays of angles `θ` and `-θ` are mirror images.** -/
theorem paraRay_neg (θ : ℝ) {r : ℝ} (hr : 1 < r) : paraRay (-θ) r = conj (paraRay θ r) := by
  unfold paraRay
  rw [paraRayPt_neg, psiM_conj (one_lt_norm_paraRayPt hr)]

lemma paraRay_add_int (θ : ℝ) (m : ℤ) {r : ℝ} (hr : 1 < r) : paraRay (θ + m) r = paraRay θ r :=
  (paraRay_eq_iff' hr hr).2 ⟨rfl, m, by ring⟩

lemma paraRay_one_sub (θ : ℝ) {r : ℝ} (hr : 1 < r) : paraRay (1 - θ) r = conj (paraRay θ r) := by
  rw [show 1 - θ = -θ + ((1 : ℤ) : ℝ) by push_cast; ring, paraRay_add_int _ _ hr, paraRay_neg θ hr]

/-- **Landing points of mirror rays are mirror images.** -/
theorem paraRay_one_sub_tendsto {θ : ℝ} {c : ℂ} (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c)) :
    Tendsto (paraRay (1 - θ)) (𝓝[>] 1) (𝓝 (conj c)) := by
  have h2 := (Complex.continuous_conj.tendsto c).comp h
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (paraRay_one_sub θ hr).symm

/-- A parameter ray of angle outside `½ℤ` never meets the real axis. -/
theorem paraRay_im_ne_zero {θ r : ℝ} (hr : 1 < r) (hθ : Real.sin (2 * π * θ) ≠ 0) :
    (paraRay θ r).im ≠ 0 := by
  intro him
  have hreal : conj (paraRay θ r) = paraRay θ r := Complex.conj_eq_iff_im.2 him
  have hw := one_lt_norm_paraRayPt (θ := θ) hr
  have hw' : 1 < ‖conj (paraRayPt θ r)‖ := by rwa [Complex.norm_conj]
  have h1 : psiM (conj (paraRayPt θ r)) = psiM (paraRayPt θ r) := by
    rw [psiM_conj hw]; exact hreal
  have h2 : conj (paraRayPt θ r) = paraRayPt θ r := psiM_injOn hw' hw h1
  have h3 : (paraRayPt θ r).im = 0 := Complex.conj_eq_iff_im.1 h2
  have h4 : (paraRayPt θ r).im = r * Real.sin (2 * π * θ) := by
    rw [paraRayPt, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [h4] at h3
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact hθ h

/-! ## The dynamical plane -/

/-- **An inverse Böttcher coordinate is unique.** `g = Φ ∘ ψ` is holomorphic on `{|w| > 1}` with
`|g w| = |w|`, so `g w / w` is a unimodular constant `k` (open mapping), and `g(w²) = g(w)²` forces
`k = 1`; then `ψ = Φ⁻¹`. -/
theorem IsInvBottcher.eqOn {c : ℂ} (hc : c ∈ MandelbrotSet) {ψ₁ ψ₂ : ℂ → ℂ}
    (h₁ : IsInvBottcher c ψ₁) (h₂ : IsInvBottcher c ψ₂) : EqOn ψ₁ ψ₂ {w : ℂ | 1 < ‖w‖} := by
  obtain ⟨Φ, hΦd, hΦi, hΦim, hΦf, hΦl, -, -, -⟩ := bottcher_global_theorem hc
  set Ω : Set ℂ := {w : ℂ | 1 < ‖w‖} with hΩ
  have hΩo : IsOpen Ω := isOpen_lt continuous_const continuous_norm
  have hΩc : IsPreconnected Ω := (isConnected_norm_gt (r := 1) zero_le_one).isPreconnected
  have hKo : IsOpen (K c)ᶜ := isOpen_compl_K c
  have key : ∀ ψ, IsInvBottcher c ψ → ∀ w ∈ Ω, Φ (ψ w) = w := by
    intro ψ h
    have hmem : ∀ w ∈ Ω, ψ w ∈ (K c)ᶜ := fun w hw => h.not_mem w hw
    have hnorm : ∀ w ∈ Ω, ‖Φ (ψ w)‖ = ‖w‖ := by
      intro w hw
      have hw1 : (1 : ℝ) < ‖w‖ := hw
      have hpos : 0 < ‖Φ (ψ w)‖ := by
        have : Φ (ψ w) ∈ Φ '' (K c)ᶜ := ⟨ψ w, hmem w hw, rfl⟩
        rw [hΦim] at this
        have : (1 : ℝ) < ‖Φ (ψ w)‖ := this
        linarith
      have e : Real.log ‖Φ (ψ w)‖ = Real.log ‖w‖ := by rw [hΦl _ (hmem w hw), h.green w hw]
      exact Real.log_injOn_pos hpos (by simp only [mem_Ioi]; linarith) e
    have hne : ∀ w ∈ Ω, w ≠ 0 := fun w hw h0 => by
      have : (1 : ℝ) < ‖w‖ := hw
      rw [h0, norm_zero] at this; linarith
    set q : ℂ → ℂ := fun w => Φ (ψ w) / w with hq
    have hqd : DifferentiableOn ℂ q Ω := by
      have h1 : DifferentiableOn ℂ (fun w => Φ (ψ w)) Ω :=
        hΦd.comp h.diff (fun w hw => hmem w hw)
      exact h1.div differentiableOn_id hne
    have hqn : ∀ w ∈ Ω, ‖q w‖ = 1 := fun w hw => by
      simp only [hq, norm_div, hnorm w hw]
      exact div_self (by have : (1 : ℝ) < ‖w‖ := hw; positivity)
    have h2Ω : (2 : ℂ) ∈ Ω := by show (1 : ℝ) < ‖(2 : ℂ)‖; norm_num
    obtain ⟨k, hk⟩ : ∃ k, ∀ w ∈ Ω, q w = k := by
      rcases (hqd.analyticOnNhd hΩo).is_constant_or_isOpen hΩc with h | h
      · exact h
      · exfalso
        have hopen := h Ω subset_rfl hΩo
        set y := q 2 with hy
        have hyim : y ∈ q '' Ω := ⟨2, h2Ω, rfl⟩
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen y hyim
        have hy1 : ‖y‖ = 1 := hqn 2 h2Ω
        have hmemb : (1 + δ / 2 : ℂ) * y ∈ ball y δ := by
          rw [mem_ball, dist_eq_norm]
          have : (1 + δ / 2 : ℂ) * y - y = (δ / 2 : ℂ) * y := by ring
          rw [this, norm_mul, hy1, mul_one]
          have : ‖((δ / 2 : ℝ) : ℂ)‖ = δ / 2 := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
          push_cast at this
          rw [this]; linarith
        obtain ⟨w, hw, hwq⟩ := hball hmemb
        have h1 := hqn w hw
        rw [hwq, norm_mul, hy1, mul_one] at h1
        have : ‖(1 + δ / 2 : ℂ)‖ = 1 + δ / 2 := by
          have e : (1 + δ / 2 : ℂ) = ((1 + δ / 2 : ℝ) : ℂ) := by push_cast; ring
          rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
        rw [this] at h1
        linarith
    have hk1 : k = 1 := by
      have hw2 : (2 : ℂ) ^ 2 ∈ Ω := by show (1 : ℝ) < ‖(2 : ℂ) ^ 2‖; norm_num
      have e1 : Φ (ψ ((2 : ℂ) ^ 2)) = k * 2 ^ 2 := by
        have := hk _ hw2; simp only [hq] at this
        rw [← this, div_mul_cancel₀ _ (pow_ne_zero 2 two_ne_zero)]
      have e2 : Φ (ψ 2) = k * 2 := by
        have := hk _ h2Ω; simp only [hq] at this
        rw [← this, div_mul_cancel₀ _ two_ne_zero]
      have e3 : Φ (ψ ((2 : ℂ) ^ 2)) = Φ (ψ 2) ^ 2 := by
        rw [h.sq 2 h2Ω, hΦf _ (hmem 2 h2Ω)]
      rw [e1, e2] at e3
      have hk0 : k ≠ 0 := by
        intro h0
        have := hqn 2 h2Ω
        rw [hk 2 h2Ω, h0, norm_zero] at this
        exact zero_ne_one this
      have : k * (k - 1) * 4 = 0 := by linear_combination -e3
      rcases mul_eq_zero.1 this with h | h
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h hk0
        · linear_combination h
      · norm_num at h
    intro w hw
    have := hk w hw
    simp only [hq, hk1] at this
    exact (div_eq_one_iff_eq (hne w hw)).1 this
  intro w hw
  exact hΦi (h₁.not_mem w hw) (h₂.not_mem w hw) ((key ψ₁ h₁ w hw).trans (key ψ₂ h₂ w hw).symm)

/-- For real `c ∈ M` the mirror image of an inverse Böttcher coordinate is one. -/
theorem IsInvBottcher.conj {c : ℂ} (hc : conj c = c) {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) :
    IsInvBottcher c (fun w => conj (ψ (conj w))) where
  diff := by
    intro w hw
    have hw' : (1 : ℝ) < ‖conj w‖ := by rw [Complex.norm_conj]; exact hw
    have hd : DifferentiableAt ℂ ψ (conj w) :=
      (h.diff _ hw').differentiableAt ((isOpen_lt continuous_const continuous_norm).mem_nhds hw')
    have := hd.conj_conj
    rw [Complex.conj_conj] at this
    exact this.differentiableWithinAt
  not_mem := by
    intro w hw hK
    have hw' : (1 : ℝ) < ‖conj w‖ := by rw [Complex.norm_conj]; exact hw
    exact h.not_mem _ hw' ((mem_K_conj_of_real hc).1 hK)
  green := by
    intro w hw
    have hw' : (1 : ℝ) < ‖conj w‖ := by rw [Complex.norm_conj]; exact hw
    conv_lhs => rw [← hc]
    rw [green_function_conj, h.green _ hw', Complex.norm_conj]
  sq := by
    intro w hw
    have hw' : (1 : ℝ) < ‖conj w‖ := by rw [Complex.norm_conj]; exact hw
    show conj (ψ (conj (w ^ 2))) = fc c (conj (ψ (conj w)))
    rw [map_pow, h.sq _ hw', ← fc_conj, hc]
  inj := by
    intro w hw w' hw' e
    have hw1 : (1 : ℝ) < ‖conj w‖ := by rw [Complex.norm_conj]; exact hw
    have hw1' : (1 : ℝ) < ‖conj w'‖ := by rw [Complex.norm_conj]; exact hw'
    have e' : ψ (conj w) = ψ (conj w') := by simpa using congrArg conj e
    have := h.inj hw1 hw1' e'
    simpa using congrArg conj this
  asymp := by
    intro ε hε
    obtain ⟨R', hR'⟩ := h.asymp ε hε
    refine ⟨R', fun w hw => ?_⟩
    have hw' : R' < ‖conj w‖ := by rwa [Complex.norm_conj]
    have e : conj (ψ (conj w)) / w - 1 = conj (ψ (conj w) / conj w - 1) := by
      simp [map_sub, map_div₀]
    rw [e, Complex.norm_conj]
    exact hR' _ hw'
  surj := by
    intro z hz
    have hz' : conj z ∉ K c := fun h' => hz ((mem_K_conj_of_real hc).1 h')
    obtain ⟨w, hw, hψ⟩ := h.surj _ hz'
    refine ⟨conj w, by rwa [Complex.norm_conj], ?_⟩
    simp [hψ]

/-- **For real `c ∈ M` the inverse Böttcher coordinate commutes with conjugation.** -/
theorem psiU_conj {c : ℂ} (hc : conj c = c) (hM : c ∈ MandelbrotSet) {w : ℂ} (hw : 1 < ‖w‖) :
    psiU c (conj w) = conj (psiU c w) := by
  have h := isInvBottcher_psiU hM
  have e := IsInvBottcher.eqOn hM (h.conj hc) h (show (1 : ℝ) < ‖conj w‖ by rwa [Complex.norm_conj])
  simp only [Complex.conj_conj] at e
  exact e.symm

/-- **For real `c ∈ M` the dynamical rays of angles `θ` and `-θ` are mirror images.** -/
theorem dynRay_neg {c : ℂ} (hc : conj c = c) (hM : c ∈ MandelbrotSet) (θ : ℝ) {s : ℝ} (hs : 1 < s) :
    dynRay c (-θ) s = conj (dynRay c θ s) := by
  show psiU c (paraRayPt (-θ) s) = conj (psiU c (paraRayPt θ s))
  rw [paraRayPt_neg, psiU_conj hc hM (one_lt_norm_paraRayPt hs)]

/-- For real `c ∈ M` a dynamical ray of angle outside `½ℤ` never meets the real axis. -/
theorem dynRay_im_ne_zero {c : ℂ} (hc : conj c = c) (hM : c ∈ MandelbrotSet) {θ s : ℝ} (hs : 1 < s)
    (hθ : Real.sin (2 * π * θ) ≠ 0) : (dynRay c θ s).im ≠ 0 := by
  intro him
  have hreal : conj (dynRay c θ s) = dynRay c θ s := Complex.conj_eq_iff_im.2 him
  have hw := one_lt_norm_paraRayPt (θ := θ) hs
  have hw' : 1 < ‖conj (paraRayPt θ s)‖ := by rwa [Complex.norm_conj]
  have h1 : psiU c (conj (paraRayPt θ s)) = psiU c (paraRayPt θ s) := by
    rw [psiU_conj hc hM hw]; exact hreal
  have h2 : conj (paraRayPt θ s) = paraRayPt θ s := (isInvBottcher_psiU hM).inj hw' hw h1
  have h3 : (paraRayPt θ s).im = 0 := Complex.conj_eq_iff_im.1 h2
  have h4 : (paraRayPt θ s).im = s * Real.sin (2 * π * θ) := by
    rw [paraRayPt, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  rw [h4] at h3
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact hθ h

/-! ## The root of the `1/2`-limb -/

/-- The parabolic parameters of period dividing `2`. -/
lemma parabolic_two_cases {c z : ℂ} (hfix : (fc c)^[2] z = z) (hd : deriv ((fc c)^[2]) z = 1) :
    (c = 1 / 4 ∧ z = 1 / 2) ∨ c = -3 / 4 := by
  have hfun : (fc c)^[2] = fun z => (z ^ 2 + c) ^ 2 + c := by
    funext z; simp [fc]
  have hder : HasDerivAt (fun z : ℂ => (z ^ 2 + c) ^ 2 + c) (2 * (z ^ 2 + c) * (2 * z)) z := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * z) z := by
      simpa using (hasDerivAt_pow 2 z).add_const c
    have h2 := (h1.pow 2).add_const c
    simpa [pow_one, mul_comm, mul_left_comm, mul_assoc] using h2
  rw [hfun] at hfix hd
  rw [hder.deriv] at hd
  simp only at hfix
  have hprod : (z ^ 2 - z + c) * (z ^ 2 + z + c + 1) = 0 := by linear_combination hfix
  rcases mul_eq_zero.1 hprod with hA | hB
  · have hw : z ^ 2 + c = z := by linear_combination hA
    rw [hw] at hd
    have : (2 * z - 1) * (2 * z + 1) = 0 := by linear_combination hd
    rcases mul_eq_zero.1 this with h | h
    · left
      have hz : z = 1 / 2 := by linear_combination h / 2
      refine ⟨?_, hz⟩
      rw [hz] at hA; linear_combination hA
    · right
      have hz : z = -1 / 2 := by linear_combination h / 2
      rw [hz] at hA; linear_combination hA
  · right
    have hw : z ^ 2 + c = -z - 1 := by linear_combination hB
    rw [hw] at hd
    have : (2 * z + 1) ^ 2 = 0 := by linear_combination -hd
    have hz : z = -1 / 2 := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
      linear_combination this / 2
    rw [hz] at hB; linear_combination hB

/-- At `c = 1/4` the dynamical ray of angle `1/3` does not land at the parabolic fixed point `1/2`. -/
lemma not_tendsto_dynRay_third_quarter (hM : (1 / 4 : ℂ) ∈ MandelbrotSet) :
    ¬ Tendsto (fun s : ℝ => dynRay (1 / 4) (1 / 3) s) (𝓝[>] 1) (𝓝 (1 / 2)) := by
  intro hland
  set c : ℂ := 1 / 4 with hcdef
  have hc : conj c = c := Complex.conj_eq_iff_im.2 (by simp [hcdef])
  set γ : ℝ → ℂ := fun s => dynRay c (1 / 3) s with hγ
  have hsin : Real.sin (2 * π * (1 / 3)) ≠ 0 := by
    apply ne_of_gt
    apply Real.sin_pos_of_pos_of_lt_pi <;> nlinarith [Real.pi_pos]
  have him : ∀ s : ℝ, 1 < s → (γ s).im ≠ 0 := fun s hs => dynRay_im_ne_zero hc hM hs hsin
  have hcont : ContinuousOn γ (Ioi 1) := by
    have h := (isInvBottcher_psiU hM).diff.continuousOn
    refine h.comp (continuous_paraRayPt _).continuousOn ?_
    intro s hs
    exact one_lt_norm_paraRayPt hs
  -- the image of the ray of angle `1/3` is the mirror image of the ray
  have hmap : ∀ s : ℝ, 1 < s → fc c (γ s) = conj (γ (s ^ 2)) := by
    intro s hs
    have h1 : Real.exp (green_function c 0) < s := by rw [exp_green_zero_of_mem hM]; exact hs
    have hs2 : 1 < s ^ 2 := by nlinarith
    simp only [hγ]
    rw [fc_dynRay h1, show (2 : ℝ) * (1 / 3) = -(1 / 3) + ((1 : ℤ) : ℝ) by push_cast; ring,
      dynRay_angle, dynRay_neg hc hM _ hs2]
  -- a point of the ray close to `1/2`
  obtain ⟨s, hsclose, hs1⟩ : ∃ s : ℝ, ‖γ s - 1 / 2‖ < 1 / 2 ∧ 1 < s := by
    have hev := (hland.eventually (Metric.ball_mem_nhds (1 / 2 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))).and
      self_mem_nhdsWithin
    obtain ⟨s, hs, hs1⟩ := hev.exists
    exact ⟨s, by simpa [dist_eq_norm] using hs, hs1⟩
  set u := γ s - 1 / 2 with hu
  have hre : -(1 / 2 : ℝ) < u.re := by
    have := (abs_lt.1 (lt_of_le_of_lt (abs_re_le_norm u) hsclose)).1
    linarith
  have hfu : fc c (γ s) = 1 / 2 + u + u ^ 2 := by
    simp only [fc, hcdef, hu]; ring
  have hims : (fc c (γ s)).im = u.im * (1 + 2 * u.re) := by
    rw [hfu]; simp [pow_two]; ring
  have huim : u.im = (γ s).im := by simp [hu]
  have hopp : (γ s).im * (1 + 2 * u.re) = -(γ (s ^ 2)).im := by
    rw [← huim, ← hims, hmap s hs1, Complex.conj_im]
  have hpos : 0 < 1 + 2 * u.re := by linarith
  have hs2 : s < s ^ 2 := by nlinarith
  -- the imaginary parts at `s` and `s²` have opposite signs, so `Im γ` vanishes in between
  have hsub : Icc s (s ^ 2) ⊆ Ioi 1 := fun t ht => lt_of_lt_of_le hs1 ht.1
  have hcI : ContinuousOn (fun t => (γ t).im) (Icc s (s ^ 2)) :=
    Complex.continuous_im.comp_continuousOn (hcont.mono hsub)
  rcases lt_or_gt_of_ne (him s hs1) with hneg | hposi
  · have h2 : 0 < (γ (s ^ 2)).im := by nlinarith
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc hs2.le hcI ⟨hneg.le, h2.le⟩
    exact him t (hsub ht) ht0
  · have h2 : (γ (s ^ 2)).im < 0 := by nlinarith
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' hs2.le hcI ⟨h2.le, hposi.le⟩
    exact him t (hsub ht) ht0

/-- **The parameter ray of angle `1/3` lands at `-3/4`**, the root of the period-`2` component. -/
theorem paraRay_one_third_lands : Tendsto (paraRay (1 / 3)) (𝓝[>] 1) (𝓝 (-3 / 4)) := by
  have hq : (((1 / 3 : ℚ)) : ℝ) = 1 / 3 := by norm_num
  obtain ⟨c₀, hc₀⟩ := (isConnected_rayAccum (1 / 3)).nonempty
  have hsub : (rayAccum (1 / 3 : ℝ)).Subsingleton := by
    have := rayAccum_subsingleton_of_rat (1 / 3)
    rwa [hq] at this
  have hland := paraRay_tendsto_of_subsingleton hc₀ hsub
  have hm : (2 : ℝ) ^ 2 * (1 / 3) = 1 / 3 + ((1 : ℤ) : ℝ) := by norm_num
  obtain ⟨z, hz, hfix, hd⟩ := rayAccum_periodic_parabolic (p := 2) (by norm_num) hm hc₀
  rcases parabolic_two_cases hfix hd with ⟨hc, hz2⟩ | hc
  · exfalso
    have hM : (1 / 4 : ℂ) ∈ MandelbrotSet := hc ▸ rayAccum_subset_mandelbrot _ hc₀
    rw [hc, hz2] at hz
    exact not_tendsto_dynRay_third_quarter hM hz
  · rwa [hc] at hland

/-- **The parameter ray of angle `2/3` lands at `-3/4`.** -/
theorem paraRay_two_thirds_lands : Tendsto (paraRay (2 / 3)) (𝓝[>] 1) (𝓝 (-3 / 4)) := by
  have h := paraRay_one_sub_tendsto paraRay_one_third_lands
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num] at h
  have e : conj (-3 / 4 : ℂ) = -3 / 4 := Complex.conj_eq_iff_im.2 (by norm_num)
  rwa [e] at h

end

end MLC.Quadratic
