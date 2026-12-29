import MlcUnconditional.JoinInner

/-!
# The joining of a quasiconformal map with the identity on a ring

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, the proposition on the joining. No code of Kurik, no result of Jaswal.

* `disc_univalent`: `Ψ ∘ Φ⁻¹` is univalent near the unit disc, if the two maps have the same coefficient on `{|ζ| < R}`, with bounds of the derivative at `0`.
* **`exists_join`**: for `k < 1` and `R > 1` there are `δ > 0` and `Q` such that every quasiconformal map with a coefficient of norm at most `k` that is the identity on the unit disc agrees on `{|ζ| ≥ R}` with a `Q`-quasiconformal map that is the identity on `{|ζ| ≤ 1 + δ}`.
-/

open Set Filter Topology MeasureTheory NoWanderingDomains
open scoped ComplexConjugate ENNReal Real

namespace MLC.Qc

noncomputable section

/-- **The univalent map near the disc.** -/
lemma disc_univalent {Φ Ψ g : ℂ → ℂ} {b₁ b₂ : BeltramiCoeff} (hΦ : IsQCAnalytic Φ b₁) (hΨ : IsQCAnalytic Ψ b₂) (hg : ∀ w, Φ (g w) = w) {R δ C : ℝ} (hR : 1 < R) (hδ : 0 < δ) (hC : 0 < C) (h0 : Φ 0 = 0) (h0' : Ψ 0 = 0) (hb : ∀ᵐ z, z ∈ Metric.ball (0 : ℂ) R → b₁.μ z = b₂.μ z)
    (hout : ∀ z, R ≤ ‖z‖ → 1 + 2 * δ ≤ ‖Φ z‖) (hin : ∀ z, ‖z‖ ≤ R → ‖Φ z‖ < C) (hΨR : ∀ z, ‖Ψ z‖ < R ↔ ‖z‖ < R) :
    DifferentiableOn ℂ (Ψ ∘ g) (Metric.ball 0 (1 + 2 * δ)) ∧ Function.Injective (Ψ ∘ g) ∧ (Ψ ∘ g) 0 = 0 ∧ (∀ z, ‖z‖ < 1 + 2 * δ → ‖(Ψ ∘ g) z‖ ≤ R / (1 + 2 * δ) * ‖z‖) ∧ R / C ≤ ‖deriv (Ψ ∘ g) 0‖ ∧ ‖deriv (Ψ ∘ g) 0‖ ≤ R / (1 + 2 * δ) := by
  have hR0 : 0 < R := by linarith
  have hr0 : 0 < 1 + 2 * δ := by linarith
  have hgΦ : ∀ z, g (Φ z) = z := fun z => hΦ.1.1.injective (hg (Φ z))
  have g0 : g 0 = 0 := by have := hgΦ 0; rwa [h0] at this
  have gi : Function.Injective g := fun a b e => by rw [← hg a, e, hg]
  have hz : (Ψ ∘ g) 0 = 0 := by simp [g0, h0']
  have hgb : ∀ w, ‖w‖ < 1 + 2 * δ → ‖g w‖ < R := fun w hw => by
    by_contra hno
    have := hout _ (not_lt.1 hno)
    rw [hg] at this; linarith
  have hd : DifferentiableOn ℂ (Ψ ∘ g) (Metric.ball 0 (1 + 2 * δ)) := (differentiableOn_comp_inverse hΦ hΨ hg Metric.isOpen_ball hb).mono fun w hw => ⟨g w, mem_ball_zero_iff.2 (hgb w (mem_ball_zero_iff.1 hw)), hg w⟩
  have hm : MapsTo (Ψ ∘ g) (Metric.ball 0 (1 + 2 * δ)) (Metric.ball ((Ψ ∘ g) 0) R) := fun w hw => by
    rw [hz, mem_ball_zero_iff]; exact (hΨR _).2 (hgb w (mem_ball_zero_iff.1 hw))
  -- the inverse
  obtain ⟨p, hp⟩ : ∃ p : ℂ → ℂ, ∀ w, Ψ (p w) = w := ⟨_, fun w => (hΨ.1.1.surjective w).choose_spec⟩
  have hpΨ : ∀ z, p (Ψ z) = z := fun z => hΨ.1.1.injective (hp (Ψ z))
  have p0 : p 0 = 0 := by have := hpΨ 0; rwa [h0'] at this
  have hd' : DifferentiableOn ℂ (Φ ∘ p) (Metric.ball 0 R) := (differentiableOn_comp_inverse hΨ hΦ hp Metric.isOpen_ball (hb.mono fun z h1 h2 => (h1 h2).symm)).mono fun w hw => ⟨p w, mem_ball_zero_iff.2 ((hΨR _).1 (by rw [hp]; exact mem_ball_zero_iff.1 hw)), hp w⟩
  have hm' : MapsTo (Φ ∘ p) (Metric.ball 0 R) (Metric.ball ((Φ ∘ p) 0) C) := fun w hw => by
    have h1 : (Φ ∘ p) 0 = 0 := by simp [p0, h0]
    rw [h1, mem_ball_zero_iff]
    exact hin _ ((hΨR _).1 (by rw [hp]; exact mem_ball_zero_iff.1 hw)).le
  have d1 := Complex.norm_deriv_le_div_of_mapsTo_ball hd (hm.mono_right Metric.ball_subset_closedBall) hr0
  have d2 := Complex.norm_deriv_le_div_of_mapsTo_ball hd' (hm'.mono_right Metric.ball_subset_closedBall) hR0
  have hprod : deriv (Φ ∘ p) 0 * deriv (Ψ ∘ g) 0 = 1 := by
    have e1 : HasDerivAt (Ψ ∘ g) (deriv (Ψ ∘ g) 0) 0 := (hd.differentiableAt (Metric.ball_mem_nhds _ hr0)).hasDerivAt
    have e2 : HasDerivAt (Φ ∘ p) (deriv (Φ ∘ p) 0) ((Ψ ∘ g) 0) := by rw [hz]; exact (hd'.differentiableAt (Metric.ball_mem_nhds _ hR0)).hasDerivAt
    have e3 := e2.comp (0 : ℂ) e1
    have e4 : (Φ ∘ p) ∘ (Ψ ∘ g) = id := funext fun w => by simp [hpΨ, hg]
    rw [e4] at e3
    exact e3.unique (hasDerivAt_id 0)
  refine ⟨hd, hΨ.1.1.injective.comp gi, hz, fun z hz' => ?_, ?_, d1⟩
  · have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (hm.mono_right Metric.ball_subset_closedBall) (mem_ball_zero_iff.2 hz')
    rwa [hz, dist_zero_right, dist_zero_right] at this
  · have h1 := congrArg norm hprod
    rw [norm_mul, norm_one] at h1
    have h2 : 1 ≤ C / R * ‖deriv (Ψ ∘ g) 0‖ := by rw [← h1]; exact mul_le_mul_of_nonneg_right d2 (norm_nonneg _)
    rw [div_le_iff₀ hC]
    have h3 : C / R * ‖deriv (Ψ ∘ g) 0‖ * R = ‖deriv (Ψ ∘ g) 0‖ * C := by field_simp
    nlinarith

/-- A quasiconformal map that takes a circle around `0` exactly to itself and fixes `0` keeps the disc. -/
lemma keeps_disc {Ψ : ℂ → ℂ} (hΨ : IsHomeomorph Ψ) (h0 : Ψ 0 = 0) {R : ℝ} (hR : 0 < R) (hc : ∀ z, ‖Ψ z‖ = R ↔ ‖z‖ = R) (z : ℂ) : ‖Ψ z‖ < R ↔ ‖z‖ < R := by
  have key : ∀ {f : ℂ → ℂ}, Continuous f → f 0 = 0 → (∀ z, ‖f z‖ = R → ‖z‖ = R) → ∀ z, ‖z‖ < R → ‖f z‖ < R := fun {f} hf hf0 hfc z hz => by
    by_contra hno
    have hpc : IsPreconnected (Metric.ball (0 : ℂ) R) := (convex_ball 0 R).isPreconnected
    obtain ⟨w, hw, hw'⟩ := hpc.intermediate_value (Metric.mem_ball_self hR) (mem_ball_zero_iff.2 hz) hf.norm.continuousOn (show R ∈ Icc ‖f 0‖ ‖f z‖ from ⟨by rw [hf0, norm_zero]; exact hR.le, not_lt.1 hno⟩)
    have := hfc w hw'
    rw [mem_ball_zero_iff] at hw; linarith
  constructor
  · intro h
    set p : ℂ → ℂ := ⇑(hΨ.homeomorph Ψ).symm with hp
    have pΨ : ∀ z, p (Ψ z) = z := fun z => (hΨ.homeomorph Ψ).symm_apply_apply z
    have Ψp : ∀ z, Ψ (p z) = z := fun z => (hΨ.homeomorph Ψ).apply_symm_apply z
    have := key (f := p) (hΨ.homeomorph Ψ).continuous_symm (by have := pΨ 0; rwa [h0] at this) (fun z hz => by rw [← Ψp z]; exact (hc _).2 hz) (Ψ z) h
    rwa [pΨ] at this
  · exact key hΨ.continuous h0 (fun z hz => (hc z).1 hz) z

/-- The boundary values on a line that is kept. -/
lemma exists_boundary (Q : ℝ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ (Ψ : ℂ → ℂ) (h c₀ : ℝ), IsQCGeometric Ψ Q → (∀ v, Ψ (v + 2 * π) = Ψ v + 2 * π) → (∀ v : ℂ, v.im = h → (Ψ v).im = h) →
    ∃ (n : ℤ) (u : ℝ → ℝ), QuasiSym u M ∧ (∀ x, u (x + 2 * π) = u x + 2 * π) ∧ (∀ x : ℝ, Ψ (x + h * Complex.I) + n * (2 * π) = u x + h * Complex.I) ∧ ∀ x, |x + c₀ - u x| ≤ 6 * π := by
  obtain ⟨M₀, hM₀⟩ := exists_quasiSym Q
  refine ⟨max 1 M₀, le_max_left _ _, fun Ψ h c₀ hΨ hadd hline => ?_⟩
  have hpi := Real.pi_pos
  -- the integer
  set w₀ : ℝ := (Ψ (h * Complex.I)).re with hw₀
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |c₀ - (w₀ + n * (2 * π))| ≤ 2 * π := by
    refine ⟨⌊(c₀ - w₀) / (2 * π)⌋, ?_⟩
    have h1 := Int.floor_le ((c₀ - w₀) / (2 * π))
    have h2 := Int.lt_floor_add_one ((c₀ - w₀) / (2 * π))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    rw [abs_le]; constructor <;> linarith
  set u : ℝ → ℝ := fun x => (Ψ (x + h * Complex.I)).re + n * (2 * π) with hu
  have himl : ∀ x : ℝ, ((x : ℂ) + h * Complex.I).im = h := fun x => by simp
  have hval : ∀ x : ℝ, Ψ (x + h * Complex.I) + n * (2 * π) = u x + h * Complex.I := fun x => by
    have e1 : Ψ (x + h * Complex.I) = ((Ψ (x + h * Complex.I)).re : ℂ) + h * Complex.I := by
      conv_lhs => rw [← Complex.re_add_im (Ψ (x + h * Complex.I)), hline _ (himl x)]
    rw [e1]; simp only [hu]; push_cast; ring
  have hua : ∀ x, u (x + 2 * π) = u x + 2 * π := fun x => by
    have h1 := hadd (x + h * Complex.I)
    have e : ((x + 2 * π : ℝ) : ℂ) + h * Complex.I = x + h * Complex.I + 2 * π := by push_cast; ring
    simp only [hu]; rw [e, h1]; simp; ring
  have hΨh := hΨ.2.1.isHomeomorph
  have huc : Continuous u := (Complex.continuous_re.comp (hΨh.continuous.comp (by fun_prop))).add continuous_const
  have hui : Function.Injective u := fun x y e => by
    have h1 : Ψ (x + h * Complex.I) = Ψ (y + h * Complex.I) := add_right_cancel ((hval x).trans ((by rw [e]) : _ = _) |>.trans (hval y).symm)
    have h2 := hΨh.injective h1
    simpa using h2
  have hum : StrictMono u := by
    rcases huc.strictMono_of_inj hui with h1 | h1
    · exact h1
    · have h2 := h1 (show (0 : ℝ) < 0 + 2 * π by linarith)
      rw [hua] at h2; linarith
  -- quasisymmetry
  have hq := isQCGeometric_affine_affine hΨ one_ne_zero one_ne_zero (h * Complex.I) (n * (2 * π) - h * Complex.I)
  have hQ := hM₀ _ u hq (fun x => by rw [one_mul, one_mul]; linear_combination hval x) hum
  refine ⟨n, u, hQ.mono_const (le_max_right _ _), hua, hval, fun x => ?_⟩
  -- the distance to the translation
  have hper : Function.Periodic (fun x => x + c₀ - u x) (2 * π) := fun x => by simp only [hua]; ring
  obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ (by positivity) x
  rw [show x + c₀ - u x = y + c₀ - u y from e]
  have u0 : u 0 = w₀ + n * (2 * π) := by simp [hu, hw₀]
  have m1 := hum.monotone hy.1
  have m2 := hum.monotone hy.2.le
  have m3 := hua 0
  rw [zero_add] at m3
  have h3 := abs_le.1 hn
  rw [abs_le]; constructor <;> linarith [hy.1, hy.2, h3.1, h3.2]

/-- From an exact line and a strict half plane to the closed half plane. -/
lemma le_of_lt_line {F : ℂ → ℂ} (hF : Function.Injective F) {u : ℝ → ℝ} (hu : Function.Surjective u) {h h' : ℝ} (hl : ∀ x : ℝ, F (x + h * Complex.I) = u x + h' * Complex.I) (hs : ∀ z, (F z).im < h' ↔ z.im < h) (z : ℂ) : (F z).im ≤ h' ↔ z.im ≤ h := by
  constructor
  · intro h1
    rcases h1.lt_or_eq with h2 | h2
    · exact ((hs z).1 h2).le
    · obtain ⟨x, hx⟩ := hu (F z).re
      have h3 : F z = F (x + h * Complex.I) := by
        rw [hl, hx]; exact Complex.ext (by simp) (by simp [h2])
      rw [hF h3]; simp
  · intro h1
    rcases h1.lt_or_eq with h2 | h2
    · exact ((hs z).2 h2).le
    · have h3 : z = z.re + h * Complex.I := Complex.ext (by simp) (by simp [h2])
      rw [h3, hl]; simp

lemma QuasiSym.surjective {u : ℝ → ℝ} {M : ℝ} (h : QuasiSym u M) : Function.Surjective u := h.cont.surjective h.tendsto_atTop h.tendsto_atBot

/-- **The inner map in the cover.** It lifts a map that is `ψ` near the disc, and it takes the line `{Im = a₁}` to the line `{Im = b₁}` by a translation. -/
lemma exists_inner {δ R C : ℝ} (hδ : 0 < δ) (hδR : 1 + 2 * δ < R) (hC : 0 < C) : ∃ (Q a₁ b₁ : ℝ), a₁ < Real.log R ∧ b₁ < Real.log R ∧ 1 + δ < Real.exp a₁ ∧ ∀ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball 0 (1 + 2 * δ)) → Function.Injective ψ → ψ 0 = 0 → (∀ z, ‖z‖ < 1 + 2 * δ → ‖ψ z‖ ≤ R / (1 + 2 * δ) * ‖z‖) → R / C ≤ ‖deriv ψ 0‖ → ‖deriv ψ 0‖ ≤ R / (1 + 2 * δ) →
    ∃ (G : ℂ → ℂ) (c₀ : ℝ), IsQCGeometric G Q ∧ (∀ v, G (v + 2 * π) = G v + 2 * π) ∧ (∀ v : ℂ, ‖ex v‖ ≤ 1 + δ → ex (G v) = ψ (ex v)) ∧ (∀ v : ℂ, v.im = a₁ → G v = (v.re + c₀ : ℝ) + b₁ * Complex.I) ∧ ∀ v, (G v).im ≤ b₁ ↔ v.im ≤ a₁ := by
  have hR0 : 0 < R := by linarith
  have h1δ : 0 < 1 + δ := by linarith
  have h2δ : 0 < 1 + 2 * δ := by linarith
  -- the radii
  set R₁ : ℝ := (1 + 3 * δ / 2) / (1 + δ) with hR₁
  have hR₁1 : 1 < R₁ := by rw [hR₁, lt_div_iff₀ h1δ]; linarith
  obtain ⟨k, l, hk0, hk1, hl, hext⟩ := exists_extension_deriv hR₁1
  set r₀ : ℝ := R * (1 + 3 * δ / 2) / (1 + 2 * δ) with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hr₀R : r₀ < R := by rw [hr₀, div_lt_iff₀ h2δ]; nlinarith
  set r₁ : ℝ := (r₀ + R) / 2 with hr₁
  have hr₁0 : 0 < r₁ := by rw [hr₁]; positivity
  have h01 : r₀ < r₁ := by rw [hr₁]; linarith
  have h1R : r₁ < R := by rw [hr₁]; linarith
  set ρ : ℝ := (1 + δ + R) / 2 with hρ
  have hρ1 : 1 + δ < ρ := by rw [hρ]; linarith
  have hρR : ρ < R := by rw [hρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  set a₀ := Real.log (1 + δ) with ha₀
  set a₁ := Real.log ρ with ha₁
  set b₁ := Real.log r₁ with hb₁
  have ha01 : a₀ < a₁ := Real.log_lt_log h1δ hρ1
  have hea₀ : Real.exp a₀ = 1 + δ := Real.exp_log h1δ
  have heb₁ : Real.exp b₁ = r₁ := Real.exp_log hr₁0
  -- the bounds of the linear factor
  set A₁ : ℝ := R / C * l with hA₁
  set A₂ : ℝ := R / (1 + 2 * δ) * l with hA₂
  have hA₁0 : 0 < A₁ := by positivity
  -- the slope of the stretch
  set τ₁ : ℝ := (Real.log r₁ - Real.log r₀) / (a₁ - a₀) with hτ₁
  have hτ₁0 : 0 < τ₁ := div_pos (sub_pos.2 (Real.log_lt_log hr₀0 h01)) (by linarith)
  set τ₂ : ℝ := (Real.log (r₁ / A₁) - a₀) / (a₁ - a₀) with hτ₂
  obtain ⟨k', hk0', hk1', hvert⟩ := vert_qc a₀ a₁ τ₁ τ₂ ha01 hτ₁0
  refine ⟨(1 + k) / (1 - k) * ((1 + k') / (1 - k')), a₁, b₁, Real.log_lt_log hρ0 hρR, Real.log_lt_log hr₁0 h1R, by rw [ha₁, Real.exp_log hρ0]; exact hρ1, fun ψ hd hi h0 hS hD1 hD2 => ?_⟩
  -- the extension
  set m : ℂ → ℂ := fun t => ψ (((1 + δ : ℝ) : ℂ) * t) with hm
  have hcδ : ((1 + δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1δ.ne'
  have hnδ : ‖((1 + δ : ℝ) : ℂ)‖ = 1 + δ := by rw [Complex.norm_real, Real.norm_of_nonneg h1δ.le]
  have hmb : ∀ t ∈ Metric.ball (0 : ℂ) R₁, ‖((1 + δ : ℝ) : ℂ) * t‖ < 1 + 3 * δ / 2 := fun t ht => by
    have h1 := mem_ball_zero_iff.1 ht
    rw [hR₁, lt_div_iff₀ h1δ] at h1
    rw [norm_mul, hnδ]; linarith
  have hmd : DifferentiableOn ℂ m (Metric.ball 0 R₁) := hd.comp (by fun_prop) fun t ht => mem_ball_zero_iff.2 ((hmb t ht).trans (by linarith))
  have hmi : InjOn m (Metric.ball 0 R₁) := fun x _ y _ e => mul_left_cancel₀ hcδ (hi e)
  have hm0 : m 0 = 0 := by simp [hm, h0]
  have hmr : MapsTo m (Metric.ball 0 R₁) (Metric.ball 0 r₀) := fun t ht => by
    rw [mem_ball_zero_iff]
    have h1 := hmb t ht
    refine (hS _ (h1.trans (by linarith))).trans_lt ?_
    calc R / (1 + 2 * δ) * ‖((1 + δ : ℝ) : ℂ) * t‖ < R / (1 + 2 * δ) * (1 + 3 * δ / 2) := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = r₀ := by rw [hr₀]; ring
  obtain ⟨Ω, hΩ, hΩ1, hΩ2⟩ := hext m hmd hmi
  have hdm : deriv m 0 = ((1 + δ : ℝ) : ℂ) * deriv ψ 0 := by
    have e1 : HasDerivAt ψ (deriv ψ 0) (((1 + δ : ℝ) : ℂ) * 0) := by rw [mul_zero]; exact (hd.differentiableAt (Metric.ball_mem_nhds _ h2δ)).hasDerivAt
    have e2 : HasDerivAt (fun t : ℂ => ((1 + δ : ℝ) : ℂ) * t) ((1 + δ : ℝ) : ℂ) 0 := by simpa using (hasDerivAt_id (0 : ℂ)).const_mul ((1 + δ : ℝ) : ℂ)
    have e3 : HasDerivAt m (deriv ψ 0 * ((1 + δ : ℝ) : ℂ)) 0 := e1.comp (0 : ℂ) e2
    rw [e3.deriv, mul_comm]
  have hD0 : 0 < ‖deriv ψ 0‖ := lt_of_lt_of_le (by positivity) hD1
  have hψ'0 : deriv ψ 0 ≠ 0 := norm_pos_iff.1 hD0
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  set A : ℂ := deriv ψ 0 * l with hA
  have hA0 : A ≠ 0 := mul_ne_zero hψ'0 hlc
  have hAn : ‖A‖ = ‖deriv ψ 0‖ * l := by rw [hA, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
  have hAp : 0 < ‖A‖ := norm_pos_iff.2 hA0
  have hA1 : A₁ ≤ ‖A‖ := by rw [hAn]; exact mul_le_mul_of_nonneg_right hD1 hl.le
  -- the map downstairs
  set Ω₁ : ℂ → ℂ := fun z => Ω (z / ((1 + δ : ℝ) : ℂ)) with hΩ₁
  have w1 : ∀ z, ‖z‖ ≤ 1 + δ → Ω₁ z = ψ z := fun z hz => by
    simp only [hΩ₁]
    rw [hΩ1 _ (by rw [norm_div, hnδ, div_le_one h1δ]; exact hz)]
    simp only [hm]; rw [mul_div_cancel₀ _ hcδ]
  have w2 : ∀ w, r₀ ≤ ‖w‖ → Ω₁ (w / A) = w := fun w hw => by
    have h1 := hΩ2 r₀ hmr w hw
    rw [hm0, sub_zero, hdm] at h1
    have h2 : w / A / ((1 + δ : ℝ) : ℂ) = w / (((1 + δ : ℝ) : ℂ) * deriv ψ 0 * l) := by rw [hA]; field_simp
    simp only [hΩ₁]
    rw [h2]; exact h1
  have hΩ₁i : Function.Injective Ω₁ := fun x y e => by
    have := hΩ.homeo.injective e
    exact (div_left_inj' hcδ).1 this
  have w3 : ∀ z, r₀ ≤ ‖A * z‖ → Ω₁ z = A * z := fun z hz => by
    have h1 := w2 (A * z) hz
    rwa [mul_div_cancel_left₀ _ hA0] at h1
  have w4 : ∀ z, ‖A * z‖ < r₀ → ‖Ω₁ z‖ < r₀ := fun z hz => by
    by_contra hno
    have h1 := w2 (Ω₁ z) (not_lt.1 hno)
    have h2 := hΩ₁i h1
    have h3 : Ω₁ z = A * z := ((div_eq_iff hA0).1 h2).trans (mul_comm _ _)
    rw [h3] at hno; exact hno hz
  have hΩ₁0 : Ω₁ 0 = 0 := by rw [w1 0 (by simp; linarith), h0]
  -- the linear part begins after the disc
  have hAδ : ‖A‖ * (1 + δ) < r₀ := by
    by_contra hno
    have h1 : ‖A * ((1 + δ : ℝ) : ℂ)‖ = ‖A‖ * (1 + δ) := by rw [norm_mul, hnδ]
    have h2 := w3 ((1 + δ : ℝ) : ℂ) (by rw [h1]; exact not_lt.1 hno)
    rw [w1 _ hnδ.le] at h2
    have h3 : ‖ψ ((1 + δ : ℝ) : ℂ)‖ < r₀ := by
      have h4 := hmr (show (1 : ℂ) ∈ Metric.ball (0 : ℂ) R₁ by rw [mem_ball_zero_iff, norm_one]; exact hR₁1)
      rw [mem_ball_zero_iff] at h4
      simpa only [hm, mul_one] using h4
    rw [h2, h1] at h3; exact hno h3
  -- its lift
  obtain ⟨β, hβ, hβk⟩ : ∃ β : BeltramiCoeff, IsQCAnalytic Ω₁ β ∧ β.normInf ≤ k := by
    obtain ⟨β, h1, h2⟩ := normInf_of_diffeo hΩ hk0
    have g := isQCGeometric_affine_affine (geometric_of_normInf hk0 hk1 h1 h2) (inv_ne_zero hcδ) one_ne_zero 0 0
    have e : (fun z => 1 * Ω ((((1 + δ : ℝ) : ℂ))⁻¹ * z + 0) + 0) = Ω₁ := funext fun z => by simp only [hΩ₁]; rw [one_mul, add_zero, add_zero, div_eq_inv_mul]
    rw [e] at g
    obtain ⟨β', h3, h4⟩ := isQCAnalytic_of_isQCGeometric g.1 g
    rw [bound_eq hk1] at h3
    exact ⟨β', h4, h3⟩
  obtain ⟨O, β', hO, hOk, hOe, hOa⟩ := exists_ex_lift hβ hΩ₁0 hk0 hk1 hβk
  set t₁ : ℝ := Real.log (r₁ / ‖A‖) with ht₁
  set t₀ : ℝ := Real.log (r₀ / ‖A‖) with ht₀
  have et₁ : Real.exp t₁ = r₁ / ‖A‖ := Real.exp_log (by positivity)
  have et₀ : Real.exp t₀ = r₀ / ‖A‖ := Real.exp_log (by positivity)
  have ht01 : t₀ < t₁ := Real.log_lt_log (by positivity) (div_lt_div_of_pos_right h01 hAp)
  have ha0t : a₀ < t₀ := Real.log_lt_log h1δ (by rw [lt_div_iff₀ hAp]; linarith)
  obtain ⟨c, hc, hOc⟩ := lift_eq_translation hO.1.1.continuous hOe hA0 (t := t₀) fun z hz => w3 z (by
    rw [et₀, div_le_iff₀ hAp] at hz; rw [norm_mul]; linarith)
  have hcb : t₁ + c.im = b₁ := by rw [hc, ht₁, Real.log_div hr₁0.ne' hAp.ne']; ring
  -- the levels of the lift
  have lO : ∀ v, (O v).im ≤ b₁ ↔ v.im ≤ t₁ := fun v => by
    rcases le_or_gt t₀ v.im with h1 | h1
    · rw [hOc v h1, Complex.add_im, ← hcb]; constructor <;> intro <;> linarith
    · refine ⟨fun _ => by linarith, fun _ => ?_⟩
      have h2 : ‖A * ex v‖ < r₀ := by
        rw [norm_mul, norm_ex]
        have := Real.exp_lt_exp.2 h1
        rw [et₀, lt_div_iff₀ hAp] at this; linarith
      have h3 := w4 _ h2
      rw [← hOe, norm_ex] at h3
      rw [← Real.exp_le_exp, heb₁]; linarith
  -- the stretch
  have hτa : τ₁ ≤ (t₁ - a₀) / (a₁ - a₀) := by
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have : t₁ - t₀ = Real.log r₁ - Real.log r₀ := by rw [ht₁, ht₀, Real.log_div hr₁0.ne' hAp.ne', Real.log_div hr₀0.ne' hAp.ne']; ring
    linarith
  have hτb : (t₁ - a₀) / (a₁ - a₀) ≤ τ₂ := by
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have : t₁ ≤ Real.log (r₁ / A₁) := Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hr₁0.le hA₁0 hA1)
    linarith
  obtain ⟨βs, hs, hsk⟩ := hvert t₁ (ha0t.trans ht01) hτa hτb
  have hmono := strictMono_stretch ha01 (ha0t.trans ht01)
  refine ⟨O ∘ vert a₀ a₁ t₁, c.re, (geometric_of_normInf hk0 hk1 hO hOk).comp (geometric_of_normInf hk0' hk1' hs hsk), fun v => ?_, fun v hv => ?_, fun v hv => ?_, fun v => ?_⟩
  · simp only [Function.comp_apply]; rw [vert_add, hOa]
  · -- near the disc
    have h1 : v.im ≤ a₀ := by rw [norm_ex, ← hea₀] at hv; exact Real.exp_le_exp.1 hv
    have h2 : vert a₀ a₁ t₁ v = v := by
      obtain ⟨r1, i1⟩ := vert_re_im (a₀ := a₀) (a₁ := a₁) (t₁ := t₁) v
      exact Complex.ext r1 (by rw [i1, stretch_low h1])
    simp only [Function.comp_apply]
    rw [h2, hOe, w1 _ hv]
  · obtain ⟨r1, i1⟩ := vert_re_im (a₀ := a₀) (a₁ := a₁) (t₁ := t₁) v
    rw [hv, stretch_top ha01] at i1
    simp only [Function.comp_apply]
    rw [hOc _ (by rw [i1]; exact ht01.le)]
    refine Complex.ext ?_ ?_
    · rw [Complex.add_re, r1]; simp
    · rw [Complex.add_im, i1, hcb]; simp
  · obtain ⟨-, i1⟩ := vert_re_im (a₀ := a₀) (a₁ := a₁) (t₁ := t₁) v
    simp only [Function.comp_apply]
    rw [lO, i1]
    have h1 := hmono.le_iff_le (a := v.im) (b := a₁)
    rwa [stretch_top ha01] at h1

/-- **The joining.** -/
theorem exists_join {k R : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hR : 1 < R) : ∃ δ Q : ℝ, 0 < δ ∧ 1 + δ < R ∧ ∀ (Φ : ℂ → ℂ) (b : BeltramiCoeff), IsQCAnalytic Φ b → b.normInf ≤ k → (∀ z : ℂ, ‖z‖ ≤ 1 → Φ z = z) →
    ∃ Φ' : ℂ → ℂ, IsQCGeometric Φ' Q ∧ (∀ z : ℂ, R ≤ ‖z‖ → Φ' z = Φ z) ∧ ∀ z : ℂ, ‖z‖ ≤ 1 + δ → Φ' z = z := by
  have hR0 : 0 < R := by linarith
  have hpi := Real.pi_pos
  set Q₀ : ℝ := (1 + k) / (1 - k) with hQ₀
  obtain ⟨δ, C, hδ, hδR, hC, hrad⟩ := exists_join_radius Q₀ R hR
  obtain ⟨Q₁, a₁, b₁, ha, hb, ha₁, hinner⟩ := exists_inner hδ hδR hC
  obtain ⟨M, hM1, hbdry⟩ := exists_boundary Q₀
  set h : ℝ := Real.log R with hh
  have heh : Real.exp h = R := Real.exp_log hR0
  obtain ⟨Q₂, hstrip⟩ := exists_periodic_strip_map M (2 * π) (6 * π) (h - a₁) (h - b₁) (by positivity) (by linarith) (by linarith)
  set Q₃ : ℝ := max Q₀ (max Q₁ Q₂) with hQ₃
  -- a larger constant
  have up : ∀ {f : ℂ → ℂ} {q q' : ℝ}, IsQCGeometric f q → q ≤ q' → IsQCGeometric f q' := fun {f q q'} hf hq => by
    obtain ⟨β, h1, h2⟩ := isQCAnalytic_of_isQCGeometric hf.1 hf
    refine isQCGeometric_of_isQCAnalytic (hf.1.trans hq) (h1.trans ?_) h2
    have := hf.1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  refine ⟨δ, Q₀ * Q₀ * Q₃, hδ, by linarith, fun Φ bΦ hΦ hΦk hid => ?_⟩
  have gΦ := geometric_of_normInf hk0 hk1 hΦ hΦk
  obtain ⟨hout, hin⟩ := hrad Φ gΦ hid
  have hΦ0 : Φ 0 = 0 := hid 0 (by simp)
  -- the lift and the symmetric solution
  obtain ⟨F, βF, hF, hFk, hFe, hFa⟩ := exists_ex_lift hΦ hΦ0 hk0 hk1 hΦk
  obtain ⟨S, βS, hS, hSk, hSa, hSβ, hSl⟩ := exists_symmetric_solution hF hk0 hk1 hFk hFa h
  obtain ⟨Ψ, bΨ, hΨ, hΨk, hΨ0, hΨe⟩ := exists_ex_push hS hk0 hk1 hSk hSa
  have hcoeff := coeff_eq_of_lifts hΦ hΨ hF hS hFe (fun v => (hΨe v).symm) (h := h) fun v hv => (hSβ v hv).symm
  rw [heh] at hcoeff
  -- `Ψ` keeps the circle and the disc
  have hcirc : ∀ z, ‖Ψ z‖ = R ↔ ‖z‖ = R := fun z => by
    by_cases hz : z = 0
    · rw [hz, hΨ0]
    · obtain ⟨v, rfl⟩ : ∃ v, ex v = z := ⟨_, ex_surj hz⟩
      rw [hΨe, norm_ex, norm_ex, ← heh, Real.exp_eq_exp, Real.exp_eq_exp]; exact hSl v
  have hdisc := keeps_disc hΨ.1.1 hΨ0 hR0 hcirc
  have hSlt : ∀ v, (S v).im < h ↔ v.im < h := fun v => by
    have h1 := hdisc (ex v)
    rwa [hΨe, norm_ex, norm_ex, ← heh, Real.exp_lt_exp, Real.exp_lt_exp] at h1
  have hSle : ∀ v, (S v).im ≤ h ↔ v.im ≤ h := fun v => by rw [le_iff_lt_or_eq, le_iff_lt_or_eq, hSlt, hSl]
  -- the univalent map and the inner part
  obtain ⟨g, hg⟩ : ∃ g : ℂ → ℂ, ∀ w, Φ (g w) = w := ⟨_, fun w => (hΦ.1.1.surjective w).choose_spec⟩
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := disc_univalent hΦ hΨ hg hR hδ hC hΦ0 hΨ0 hcoeff hout hin hdisc
  obtain ⟨G, c₀, hG, hGa, hGe, hGl, hGle⟩ := hinner _ u1 u2 u3 u4 u5 u6
  -- the outer boundary values
  have gS := geometric_of_normInf hk0 hk1 hS hSk
  obtain ⟨n, u, hu, hua, hul, hud⟩ := hbdry S h c₀ gS hSa fun v hv => (hSl v).2 hv
  set S' : ℂ → ℂ := fun v => S v + n * (2 * π) with hS'
  have gS' : IsQCGeometric S' Q₀ := by
    have h1 := isQCGeometric_affine_affine gS one_ne_zero one_ne_zero 0 (n * (2 * π))
    have e : (fun z => 1 * S (1 * z + 0) + (n : ℂ) * (2 * π)) = S' := funext fun z => by rw [one_mul, one_mul, add_zero]
    rwa [e] at h1
  have him : ∀ v, (S' v).im = (S v).im := fun v => by
    have : ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) := by push_cast; ring
    simp only [hS']; rw [this, Complex.add_im, Complex.ofReal_im, add_zero]
  have hS'e : ∀ v, ex (S' v) = Ψ (ex v) := fun v => by
    have h1 : ex ((n : ℂ) * (2 * π)) = 1 := by
      rw [ex, show -Complex.I * ((n : ℂ) * (2 * π)) = ((-n : ℤ) : ℂ) * (2 * π * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I _
    simp only [hS']; rw [ex_add, h1, mul_one, hΨe]
  have hS'a : ∀ v, S' (v + 2 * π) = S' v + 2 * π := fun v => by simp only [hS']; rw [hSa]; ring
  -- the strip
  have h2π : 1 / (2 * π) ≤ 2 * π := by rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  obtain ⟨T, hT, T0, T1, Tp, Tl, Ta⟩ := hstrip (fun x => x + c₀) u (2 * π) (2 * π) ((quasiSym_translation c₀).mono_const hM1) hu h2π le_rfl h2π le_rfl (fun x => by ring) hua hud
  set T' : ℂ → ℂ := fun v => T (v - a₁ * Complex.I) + b₁ * Complex.I with hT'
  have gT' : IsQCGeometric T' Q₂ := by
    have h1 := isQCGeometric_affine_affine hT one_ne_zero one_ne_zero (-(a₁ * Complex.I)) (b₁ * Complex.I)
    have e : (fun z => 1 * T (1 * z + -(a₁ * Complex.I)) + b₁ * Complex.I) = T' := funext fun z => by simp only [hT']; rw [one_mul, one_mul, ← sub_eq_add_neg]
    rwa [e] at h1
  have hsub : ∀ v : ℂ, (v - a₁ * Complex.I).im = v.im - a₁ := fun v => by simp
  have hTim : ∀ v, (T' v).im = (T (v - a₁ * Complex.I)).im + b₁ := fun v => by simp [hT']
  have hT'a : ∀ v, T' (v + 2 * π) = T' v + 2 * π := fun v => by
    have h1 := Ta (v - a₁ * Complex.I)
    push_cast at h1
    simp only [hT']; rw [show v + 2 * π - a₁ * Complex.I = v - a₁ * Complex.I + 2 * π by ring, h1]; ring
  have lT1 : ∀ v, (T' v).im ≤ b₁ ↔ v.im ≤ a₁ := fun v => by
    have h1 := (Tp (v - a₁ * Complex.I)).not
    rw [not_lt, not_lt, hsub] at h1
    rw [hTim]; constructor
    · intro h2; linarith [h1.1 (by linarith)]
    · intro h2; linarith [h1.2 (by linarith)]
  have lT2 : ∀ v, (T' v).im ≤ h ↔ v.im ≤ h := fun v => by
    have h1 := le_of_lt_line hT.2.1.isHomeomorph.injective hu.surjective T1 Tl (v - a₁ * Complex.I)
    rw [hsub] at h1
    rw [hTim]; constructor
    · intro h2; linarith [h1.1 (by linarith)]
    · intro h2; linarith [h1.2 (by linarith)]
  -- the values on the two lines
  have e1 : ∀ v : ℂ, v.im = a₁ → G v = T' v := fun v hv => by
    have h1 : v - a₁ * Complex.I = (v.re : ℂ) := Complex.ext (by simp) (by simp [hv])
    rw [hGl v hv]; simp only [hT']; rw [h1, T0]
  have e2 : ∀ v : ℂ, v.im = h → T' v = S' v := fun v hv => by
    have h1 : v - a₁ * Complex.I = v.re + (h - a₁ : ℝ) * Complex.I := Complex.ext (by simp) (by simp [hv])
    have h2 : v = v.re + h * Complex.I := Complex.ext (by simp) (by simp [hv])
    have h3 : S' v = u v.re + h * Complex.I := by
      have := hul v.re
      rw [← h2] at this; exact this
    simp only [hT']; rw [h1, T1, h3]; push_cast; ring
  -- the gluing
  have q0 : Q₀ ≤ Q₃ := le_max_left _ _
  have q1 : Q₁ ≤ Q₃ := (le_max_left _ _).trans (le_max_right _ _)
  have q2 : Q₂ ≤ Q₃ := (le_max_right _ _).trans (le_max_right _ _)
  have J1 := isQCGeometric_glue_line (up hG q1) (up gT' q2) hGle lT1 e1
  set H₁ : ℂ → ℂ := fun v => if v.im ≤ a₁ then G v else T' v with hH₁
  have lH₁ : ∀ v, (H₁ v).im ≤ h ↔ v.im ≤ h := fun v => by
    by_cases hv : v.im ≤ a₁
    · rw [show H₁ v = G v from ite_eq_left hv]
      exact ⟨fun _ => by linarith, fun _ => ((hGle v).2 hv).trans hb.le⟩
    · rw [show H₁ v = T' v from ite_eq_right hv]; exact lT2 v
  have J2 := isQCGeometric_glue_line J1 (up gS' q0) lH₁ (fun v => by rw [him]; exact hSle v) fun v hv => by
    rw [show H₁ v = T' v from ite_eq_right (by linarith), e2 v hv]
  set H : ℂ → ℂ := fun v => if v.im ≤ h then H₁ v else S' v with hH
  have Ha : ∀ v, H (v + 2 * π) = H v + 2 * π := fun v => by
    have h1 : (v + 2 * π).im = v.im := by simp
    simp only [hH, hH₁, h1, hGa, hT'a, hS'a]
    split_ifs <;> rfl
  -- the composition
  set P : ℂ → ℂ := ⇑(gS'.2.1.isHomeomorph.homeomorph S').symm with hP
  have gP : IsQCGeometric P Q₀ := isQCGeometric_inv_of_isQCGeometric gS'
  have hPS : ∀ v, P (S' v) = v := fun v => (gS'.2.1.isHomeomorph.homeomorph S').symm_apply_apply v
  have hSP : ∀ v, S' (P v) = v := fun v => (gS'.2.1.isHomeomorph.homeomorph S').apply_symm_apply v
  have Pa : ∀ v, P (v + 2 * π) = P v + 2 * π := fun v => gS'.2.1.isHomeomorph.injective (by rw [hSP, hS'a, hSP])
  have gF := geometric_of_normInf hk0 hk1 hF hFk
  have gE := (gF.comp gP).comp J2
  set Q₄ : ℝ := Q₀ * Q₀ * Q₃ with hQ₄
  obtain ⟨βE, hβE, aE⟩ := isQCAnalytic_of_isQCGeometric gE.1 gE
  have hq1 : 1 ≤ Q₄ := gE.1
  have hk4 : 0 ≤ (Q₄ - 1) / (Q₄ + 1) := div_nonneg (by linarith) (by linarith)
  have hk4' : (Q₄ - 1) / (Q₄ + 1) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨Φ', b', hΦ', hb'k, hΦ'0, hΦ'e⟩ := exists_ex_push aE hk4 hk4' hβE fun v => by
    simp only [Function.comp_apply]; rw [Ha, Pa, hFa]
  refine ⟨Φ', isQCGeometric_of_isQCAnalytic hq1 hb'k hΦ', fun z hz => ?_, fun z hz => ?_⟩
  · -- outside
    obtain ⟨v, rfl⟩ : ∃ v, ex v = z := ⟨_, ex_surj (norm_pos_iff.1 (hR0.trans_le hz))⟩
    have hv : h ≤ v.im := by rw [norm_ex, ← heh] at hz; exact Real.exp_le_exp.1 hz
    have hHv : H v = S' v := by
      rcases hv.lt_or_eq with h1 | h1
      · exact ite_eq_right (not_le.2 h1)
      · rw [show H v = H₁ v from ite_eq_left h1.ge, show H₁ v = T' v from ite_eq_right (by linarith), e2 v h1.symm]
    rw [hΦ'e]
    simp only [Function.comp_apply]
    rw [hHv, hPS, hFe]
  · -- near the disc
    by_cases hz0 : z = 0
    · rw [hz0, hΦ'0]
    obtain ⟨v, rfl⟩ : ∃ v, ex v = z := ⟨_, ex_surj hz0⟩
    have hv : v.im ≤ a₁ := by
      by_contra hno
      -- the line `{Im = a₁}` is outside of the disc of radius `1 + δ`
      have h1 := Real.exp_lt_exp.2 (not_le.1 hno)
      rw [norm_ex] at hz; linarith
    have hHv : H v = G v := by rw [show H v = H₁ v from ite_eq_left (by linarith), show H₁ v = G v from ite_eq_left hv]
    rw [hΦ'e]
    simp only [Function.comp_apply]
    rw [hHv, hFe]
    -- `ex (P (G v)) = g (ex v)`
    have h1 : Ψ (ex (P (G v))) = Ψ (g (ex v)) := by rw [← hS'e, hSP, hGe v hz]; rfl
    rw [hΨ.1.1.injective h1, hg]

end

end MLC.Qc
