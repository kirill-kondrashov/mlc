import MlcUnconditional.Transition

/-!
# The map between two pairs of straightenings

For stage 11 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 13, "All levels", the change of the coordinate. No code of Kurik, no result of Jaswal.

* `Coord k s η θ Ψ`: a quasiconformal map `Ψ` of the plane with a bound `k` that conjugates `z² + η` to `z² + θ` on `{G < s}`.
* **`exists_join_maps`**: for two such maps `Ψ`, `Ψ'` there is a map `Φ` in the logarithmic coordinate that is the identity for `Im v ≥ c` and covers `Ψ'⁻¹ ∘ B ∘ Ψ` near the filled Julia set, with one constant for all sizes `c / 2 ^ n`.
-/

open Set Filter Topology MeasureTheory Complex NoWanderingDomains
open scoped Real

namespace MLC.Qc

open MLC.Quadratic MLC.Research

noncomputable section

/-- **A change of the straightening**: a quasiconformal map of the plane that conjugates `z² + η` to `z² + θ` on `{G < s}`. -/
structure Coord (k s : ℝ) (η θ : ℂ) (Ψ : ℂ → ℂ) : Prop where
  mem : η ∈ MandelbrotSet
  mem' : θ ∈ MandelbrotSet
  qc : ∃ β : BeltramiCoeff, IsQCAnalytic Ψ β ∧ β.normInf ≤ k
  K_iff : ∀ z, z ∈ K η ↔ Ψ z ∈ K θ
  val : Ψ η = θ
  conj : ∀ z, green_function η z < s → Ψ (fc η z) = fc θ (Ψ z)

/-- The properties of a lift of a homeomorphism that is the identity below the real line. -/
structure PlaneCover (F : ℂ → ℂ) : Prop where
  homeo : IsHomeomorph F
  period : ∀ v, F (v + 2 * π) = F v + 2 * π
  low : ∀ v : ℂ, v.im ≤ 0 → F v = v

namespace PlaneCover

variable {F G : ℂ → ℂ}

lemma pos (h : PlaneCover F) {v : ℂ} (hv : 0 < v.im) : 0 < (F v).im := by
  by_contra hno
  have h1 := h.low (F v) (not_lt.1 hno)
  have h2 := h.homeo.injective h1
  rw [h2] at hno; exact hno hv

lemma ringCover (h : PlaneCover F) : RingCover F := ⟨h.period, h.homeo.continuous.continuousOn, fun _ hv => h.pos hv⟩

lemma comp (h : PlaneCover F) (h' : PlaneCover G) : PlaneCover (F ∘ G) :=
  ⟨h.homeo.comp h'.homeo, fun v => by simp only [Function.comp_apply]; rw [h'.period, h.period], fun v hv => by simp only [Function.comp_apply]; rw [h'.low v hv, h.low v hv]⟩

/-- The inverse. -/
lemma exists_inv (h : PlaneCover F) : ∃ G, PlaneCover G ∧ (∀ v, G (F v) = v) ∧ ∀ v, F (G v) = v := by
  have e1 : ∀ v, (h.homeo.homeomorph F).symm (F v) = v := fun v => (h.homeo.homeomorph F).symm_apply_apply v
  have e2 : ∀ v, F ((h.homeo.homeomorph F).symm v) = v := fun v => (h.homeo.homeomorph F).apply_symm_apply v
  refine ⟨(h.homeo.homeomorph F).symm, ⟨(h.homeo.homeomorph F).symm.isHomeomorph, fun v => ?_, fun v hv => ?_⟩, e1, e2⟩
  · refine h.homeo.injective ?_
    rw [e2, h.period, e2]
  · refine h.homeo.injective ?_
    rw [e2, h.low v hv]

/-- Two lifts of one map are equal. -/
lemma eq (h : PlaneCover F) (h' : PlaneCover G) (e : ∀ v, ex (F v) = ex (G v)) : F = G := by
  obtain ⟨n, hn⟩ := lifts_differ h.homeo.continuous h'.homeo.continuous (S := univ) isPreconnected_univ fun v _ => e v
  have h1 := hn 0 (mem_univ _)
  rw [h.low 0 (by simp), h'.low 0 (by simp), zero_add] at h1
  funext v
  rw [hn v (mem_univ _), ← h1, add_zero]

/-- A cover that is the identity above a line keeps the part below. -/
lemma lt_iff (h : PlaneCover F) {c : ℝ} (hc : ∀ v : ℂ, c ≤ v.im → F v = v) (v : ℂ) : (F v).im < c ↔ v.im < c := by
  constructor
  · intro h1
    by_contra h2
    rw [hc v (not_lt.1 h2)] at h1; exact h2 h1
  · intro h1
    by_contra h2
    have h3 := h.homeo.injective (hc (F v) (not_lt.1 h2))
    rw [h3] at h2; exact h2 h1

end PlaneCover

/-- The lift of a homeomorphism that fixes `0` is a homeomorphism. -/
lemma ex_lift_homeo {f F : ℂ → ℂ} (hf : IsHomeomorph f) (h0 : f 0 = 0) (hF : Continuous F) (h : ∀ v, ex (F v) = f (ex v)) : IsHomeomorph F := by
  have h1 : IsHomeomorph fun w => -I * F (I * w) := exp_lift_isHomeomorph hf h0 (by fun_prop) fun w => by
    have h2 := h (I * w)
    rw [ex, ex] at h2
    rw [h2]; congr 2
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have e1 : IsHomeomorph fun w : ℂ => I * w := (Homeomorph.mulLeft₀ I Complex.I_ne_zero).isHomeomorph
  have e2 : IsHomeomorph fun w : ℂ => -I * w := (Homeomorph.mulLeft₀ (-I) (neg_ne_zero.2 Complex.I_ne_zero)).isHomeomorph
  have h3 := (e1.comp h1).comp e2
  have e : ((fun w : ℂ => I * w) ∘ fun w => -I * F (I * w)) ∘ (fun w : ℂ => -I * w) = F := funext fun v => by
    show I * (-I * F (I * (-I * v))) = F v
    rw [← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul, one_mul]
  rwa [e] at h3

/-- **A cover of a change of the straightening** in the logarithmic coordinates. -/
structure CoordCover (s : ℝ) (η θ : ℂ) (Ψ F : ℂ → ℂ) : Prop where
  plane : PlaneCover F
  two : ∀ v : ℂ, 0 ≤ v.im → 4 * v.im ≤ s → F (2 * v) = 2 * F v
  pt_eq : ∀ v : ℂ, 0 < v.im → 2 * v.im ≤ s → pt θ (F v) = Ψ (pt η v)

/-- **A map between two covers**: the identity for `c ≤ Im v`, and `F₂⁻¹ ∘ F₁` where `Im F₁ < 2 ρ`. -/
structure JoinMap (Q c ρ : ℝ) (F₁ F₂ Φ : ℂ → ℂ) : Prop where
  plane : PlaneCover Φ
  qc : ∃ m : ℂ → ℂ, IsQCGeometric m Q ∧ m 0 = 0 ∧ ∀ v, ex (Φ v) = m (ex v)
  high : ∀ v : ℂ, c ≤ v.im → Φ v = v
  far : ∀ v : ℂ, c ≤ v.im → 2 * ρ ≤ (F₁ v).im ∧ 2 * ρ ≤ (F₂ v).im
  iff : ∀ v : ℂ, 0 < v.im → v.im < c → ((F₂ (Φ v)).im < 2 * ρ ↔ (F₁ v).im < 2 * ρ)
  near : ∀ v : ℂ, 0 < v.im → v.im < c → (F₁ v).im < 2 * ρ → F₂ (Φ v) = F₁ v

/-- **The map between two pairs of straightenings**, for one size. -/
theorem exists_join_map {k s c : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hs : 0 < s) (hc : 0 < c) : ∃ (ρ Q : ℝ), 0 < ρ ∧ ∀ (η η' θ θ' : ℂ) (Ψ Ψ' : ℂ → ℂ), Coord k s η θ Ψ → Coord k s η' θ' Ψ' →
    ∃ F₁ F₂ Φ : ℂ → ℂ, CoordCover s η θ Ψ F₁ ∧ CoordCover s η' θ' Ψ' F₂ ∧ JoinMap Q c ρ F₁ F₂ Φ := by
  obtain ⟨Q₁, hQ₁⟩ := exists_transition hk0 hk1 hs
  by_cases hQ1 : 1 ≤ Q₁
  swap
  · have key : ∀ (η θ : ℂ) (Ψ : ℂ → ℂ), ¬ Coord k s η θ Ψ := fun η θ Ψ h => by
      obtain ⟨β, b1, b2⟩ := h.qc
      obtain ⟨g, -, h1, -⟩ := hQ₁ η h.mem θ h.mem' Ψ β b1 b2 h.K_iff h.val h.conj
      exact hQ1 h1.1
    exact ⟨1, 1, one_pos, fun η η' θ θ' Ψ Ψ' h h' => absurd h (key η θ Ψ)⟩
  -- the constants
  set k₁ : ℝ := (Q₁ * Q₁ - 1) / (Q₁ * Q₁ + 1) with hk₁
  have hQQ : 1 ≤ Q₁ * Q₁ := by nlinarith
  have k10 : 0 ≤ k₁ := div_nonneg (by linarith) (by linarith)
  have k11 : k₁ < 1 := by rw [hk₁, div_lt_one (by linarith)]; linarith
  obtain ⟨δ, Q₂, hδ, hδc, hjoin⟩ := exists_join_lift k10 k11 (Real.one_lt_exp_iff.2 hc)
  rw [Real.log_exp] at hδc
  obtain ⟨δ', C', hδ', -, -, hrad⟩ := exists_join_radius Q₁ (Real.exp δ) (Real.one_lt_exp_iff.2 hδ)
  set ρ : ℝ := Real.log (1 + 2 * δ') / 2 with hρ
  have hρ0 : 0 < ρ := by have := Real.log_pos (show (1 : ℝ) < 1 + 2 * δ' by linarith); positivity
  have hρe : Real.exp (2 * ρ) = 1 + 2 * δ' := by rw [hρ, mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by linarith)]
  have small' : ∀ (g F : ℂ → ℂ), IsQCGeometric g Q₁ → (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → g ζ = ζ) → (∀ v, ex (F v) = g (ex v)) → ∀ w : ℂ, δ ≤ w.im → 2 * ρ ≤ (F w).im := fun g F g1 g2 g3 w hw => by
    have h1 := (hrad g g1 g2).1 (ex w) (by rw [norm_ex]; exact Real.exp_le_exp.2 hw)
    rwa [← g3, norm_ex, ← hρe, Real.exp_le_exp] at h1
  refine ⟨ρ, Q₂ * (Q₁ * Q₁), hρ0, fun η η' θ θ' Ψ Ψ' h h' => ?_⟩
  obtain ⟨β, b1, b2⟩ := h.qc
  obtain ⟨β', b1', b2'⟩ := h'.qc
  obtain ⟨g₁, F₁, g11, g12, F11, F12, F13, F14, F15, F16⟩ := hQ₁ η h.mem θ h.mem' Ψ β b1 b2 h.K_iff h.val h.conj
  obtain ⟨g₂, F₂, g21, g22, F21, F22, F23, F24, F25, F26⟩ := hQ₁ η' h'.mem θ' h'.mem' Ψ' β' b1' b2' h'.K_iff h'.val h'.conj
  have P₁ : PlaneCover F₁ := ⟨F11, F13, F14⟩
  have P₂ : PlaneCover F₂ := ⟨F21, F23, F24⟩
  obtain ⟨F₂i, P₂i, j1, j2⟩ := P₂.exists_inv
  -- the transition
  have g2h := g21.2.1.isHomeomorph
  set gi : ℂ → ℂ := ⇑(g2h.homeomorph g₂).symm with hgi
  have e1 : ∀ z, gi (g₂ z) = z := fun z => (g2h.homeomorph g₂).symm_apply_apply z
  have qΘ : IsQCGeometric (gi ∘ g₁) (Q₁ * Q₁) := (isQCGeometric_inv_of_isQCGeometric g21).comp g11
  have Θid : ∀ z : ℂ, ‖z‖ ≤ 1 → (gi ∘ g₁) z = z := fun z hz => by
    show gi (g₁ z) = z
    rw [g12 z hz]; conv_lhs => rw [← g22 z hz]
    exact e1 z
  have PA := P₂i.comp P₁
  have Aex : ∀ v, ex ((F₂i ∘ F₁) v) = (gi ∘ g₁) (ex v) := fun v => by
    show _ = gi (g₁ (ex v))
    rw [← F12, ← j2 (F₁ v), F22, e1]; rfl
  obtain ⟨bΘ, bΘ1, bΘ2⟩ := isQCAnalytic_of_isQCGeometric hQQ qΘ
  obtain ⟨Θ', B₀, B₁, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10⟩ := hjoin (gi ∘ g₁) bΘ bΘ2 bΘ1 Θid
  rw [Real.log_exp] at t10
  have PB₀ : PlaneCover B₀ := ⟨ex_lift_homeo qΘ.2.1.isHomeomorph (Θid 0 (by simp)) t2 t4, t6, t8⟩
  have hB₀ : B₀ = F₂i ∘ F₁ := PB₀.eq PA fun v => by rw [t4, Aex]
  have Θ'0 : Θ' 0 = 0 := by
    -- by continuity from the lift
    have h1 : Tendsto Θ' (𝓝[≠] 0) (𝓝 (Θ' 0)) := t1.2.1.isHomeomorph.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Θ' =ᶠ[𝓝[≠] 0] fun z => z := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos), self_mem_nhdsWithin] with z h3 h4
      have h4' : z ≠ 0 := h4
      obtain ⟨v, rfl⟩ : ∃ v, ex v = z := ⟨_, ex_surj h4'⟩
      rw [mem_ball_zero_iff, norm_ex, Real.exp_lt_one_iff] at h3
      rw [← t5, t9 v (h3.le.trans hδ.le)]
    exact tendsto_nhds_unique (h1.congr' h2) (tendsto_id.mono_left nhdsWithin_le_nhds)
  have PB₁ : PlaneCover B₁ := ⟨ex_lift_homeo t1.2.1.isHomeomorph Θ'0 t3 t5, t7, fun v hv => t9 v (hv.trans hδ.le)⟩
  obtain ⟨Bi, PBi, i1, i2⟩ := PB₁.exists_inv
  have Th := t1.2.1.isHomeomorph
  set Ti : ℂ → ℂ := ⇑(Th.homeomorph Θ').symm with hTi
  have e2 : ∀ z, Ti (Θ' z) = z := fun z => (Th.homeomorph Θ').symm_apply_apply z
  have PΦ := PBi.comp PA
  have BΦ : ∀ v, B₁ ((Bi ∘ (F₂i ∘ F₁)) v) = F₂i (F₁ v) := fun v => i2 _
  have Φc : ∀ v : ℂ, c ≤ v.im → (Bi ∘ (F₂i ∘ F₁)) v = v := fun v hv => by
    refine PB₁.homeo.injective ?_
    rw [BΦ, t10 v hv, hB₀]; rfl
  -- near the filled Julia set
  have small : ∀ w : ℂ, (F₂ w).im < 2 * ρ → w.im < δ := fun w hw => by
    by_contra hno
    linarith [small' g₂ F₂ g21 g22 F22 w (not_lt.1 hno)]
  have low : ∀ v : ℂ, (F₁ v).im < 2 * ρ → (Bi ∘ (F₂i ∘ F₁)) v = F₂i (F₁ v) := fun v hv => by
    have h1 := small (F₂i (F₁ v)) (by rw [j2]; exact hv)
    refine PB₁.homeo.injective ?_
    rw [BΦ, t9 _ h1.le]
  have Ti0 : Ti 0 = 0 := by have := e2 0; rwa [Θ'0] at this
  refine ⟨F₁, F₂, Bi ∘ (F₂i ∘ F₁), ⟨P₁, F15, F16⟩, ⟨P₂, F25, F26⟩, PΦ, ⟨Ti ∘ (gi ∘ g₁), (isQCGeometric_inv_of_isQCGeometric t1).comp qΘ, by show Ti ((gi ∘ g₁) 0) = 0; rw [Θid 0 (by simp), Ti0], fun v => ?_⟩, Φc,
    fun v hv => ⟨small' g₁ F₁ g11 g12 F12 v (hδc.le.trans hv), small' g₂ F₂ g21 g22 F22 v (hδc.le.trans hv)⟩, fun v _ _ => ⟨fun h1 => ?_, fun h1 => by rw [low v h1, j2]; exact h1⟩, fun v _ _ h1 => by rw [low v h1, j2]⟩
  · show _ = Ti ((gi ∘ g₁) (ex v))
    rw [← Aex, ← e2 (ex _), ← t5, BΦ]; rfl
  · have h2 := small _ h1
    have h3 : F₂i (F₁ v) = (Bi ∘ (F₂i ∘ F₁)) v := by rw [← BΦ v, t9 _ h2.le]
    rw [← h3, j2] at h1; exact h1

/-- **Halving the size** with the same constant, by the dynamics. -/
theorem JoinMap.halve {Q c ρ s : ℝ} {η η' θ θ' : ℂ} {Ψ Ψ' F₁ F₂ Φ : ℂ → ℂ} (hc : 0 < c) (hcs : 4 * c ≤ s) (C₁ : CoordCover s η θ Ψ F₁) (C₂ : CoordCover s η' θ' Ψ' F₂) (J : JoinMap Q c ρ F₁ F₂ Φ) (hρ : 0 < ρ)
    (mono : ∀ v : ℂ, c / 2 ≤ v.im → v.im < c → 2 * v.im ≤ s) : JoinMap Q (c / 2) (ρ / 2) F₁ F₂ (half Φ) := by
  have im2 : ∀ {v : ℂ}, 0 < v.im → 0 < (2 * v).im := fun {v} hv => by rw [im_two_mul]; positivity
  have h2 : ∀ v, 2 * half Φ v = Φ (2 * v) := fun v => by show 2 * (Φ (2 * v) / 2) = _; ring
  have hΦi := J.plane.homeo
  have PH : PlaneCover (half Φ) := by
    refine ⟨?_, J.plane.ringCover.half.period, fun v hv => ?_⟩
    · have e1 : IsHomeomorph fun w : ℂ => 2 * w := (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).isHomeomorph
      have e2 : IsHomeomorph fun w : ℂ => (2 : ℂ)⁻¹ * w := (Homeomorph.mulLeft₀ (2 : ℂ)⁻¹ (inv_ne_zero two_ne_zero)).isHomeomorph
      have e3 := (e2.comp hΦi).comp e1
      have e : ((fun w : ℂ => (2 : ℂ)⁻¹ * w) ∘ Φ) ∘ (fun w : ℂ => 2 * w) = half Φ := funext fun v => by show (2 : ℂ)⁻¹ * Φ (2 * v) = Φ (2 * v) / 2; ring
      rwa [e] at e3
    · show Φ (2 * v) / 2 = v
      rw [J.plane.low _ (by rw [im_two_mul]; linarith)]; ring
  have lt2 : ∀ v : ℂ, v.im < c / 2 → (half Φ v).im < c / 2 := fun v hv => by
    have h1 := (J.plane.lt_iff J.high (2 * v)).2 (by rw [im_two_mul]; linarith)
    rw [← h2, im_two_mul] at h1; linarith
  -- the covers on the half
  have d₁ : ∀ v : ℂ, 0 < v.im → v.im < c → F₁ (2 * v) = 2 * F₁ v := fun v h h' => C₁.two v h.le (by linarith)
  have d₂ : ∀ v : ℂ, 0 < v.im → v.im < c → F₂ (2 * v) = 2 * F₂ v := fun v h h' => C₂.two v h.le (by linarith)
  have eq2 : ∀ v : ℂ, 0 < v.im → v.im < c / 2 → F₂ (Φ (2 * v)) = 2 * F₂ (half Φ v) := fun v h h' => by
    rw [← h2, d₂ _ (PH.pos h) (by linarith [lt2 v h'])]
  refine ⟨PH, ?_, fun v hv => ?_, fun v hv => ?_, fun v hv hv' => ?_, fun v hv hv' h => ?_⟩
  · -- the lift of the quasiconformal map
    obtain ⟨m, m1, m0, m2⟩ := J.qc
    obtain ⟨L, l1, l2, l3⟩ := exists_lift (x := 0) (y := 0) m1 m0
    have L2 : ∀ ζ, L ζ ^ 2 = m (ζ ^ 2) := fun ζ => by have := l3 ζ; rwa [fc_eq, fc_eq, add_zero, add_zero] at this
    have hsq : ∀ v ∈ (univ : Set ℂ), ex (half Φ v) ^ 2 = L (ex v) ^ 2 := fun v _ => by
      rw [L2, ← ex_two_mul, ← ex_two_mul, h2, m2]
    have Lh := l1.2.1.isHomeomorph
    have hL0 : ∀ v ∈ (univ : Set ℂ), L (ex v) ≠ 0 := fun v _ h => ex_ne_zero v (Lh.injective (h.trans l2.symm))
    rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq (continuous_ex.comp PH.homeo.continuous).continuousOn (Lh.continuous.comp continuous_ex).continuousOn hsq (fun {v} hv => hL0 v hv) with e | e
    · exact ⟨L, l1, l2, fun v => e (mem_univ v)⟩
    · have h1 := isQCGeometric_affine_affine l1 one_ne_zero (neg_ne_zero.2 one_ne_zero) 0 0
      refine ⟨_, h1, by simp [l2], fun v => ?_⟩
      have h3 : ex (half Φ v) = -L (ex v) := e (mem_univ v)
      rw [h3]; simp
  · show Φ (2 * v) / 2 = v
    rw [J.high _ (by rw [im_two_mul]; linarith)]; ring
  · by_cases h : c ≤ v.im
    · obtain ⟨h1, h3⟩ := J.far v h
      exact ⟨by linarith, by linarith⟩
    · have hv0 : 0 < v.im := by linarith
      obtain ⟨h1, h3⟩ := J.far (2 * v) (by rw [im_two_mul]; linarith)
      rw [d₁ v hv0 (not_le.1 h), im_two_mul] at h1
      rw [d₂ v hv0 (not_le.1 h), im_two_mul] at h3
      exact ⟨by linarith, by linarith⟩
  · have h1 := J.iff (2 * v) (im2 hv) (by rw [im_two_mul]; linarith)
    rw [eq2 v hv hv', d₁ v hv (by linarith), im_two_mul, im_two_mul] at h1
    constructor <;> intro h <;> [have := h1.1 (by linarith); have := h1.2 (by linarith)] <;> linarith
  · have h1 := J.near (2 * v) (im2 hv) (by rw [im_two_mul]; linarith) (by rw [d₁ v hv (by linarith), im_two_mul]; linarith)
    rw [eq2 v hv hv', d₁ v hv (by linarith)] at h1
    exact mul_left_cancel₀ two_ne_zero h1

/-- **The map between two pairs of straightenings**, for all sizes `c / 2 ^ n` with one constant. -/
theorem exists_join_maps {k s c : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hc : 0 < c) (hcs : 4 * c ≤ s) : ∃ (ρ Q : ℝ), 0 < ρ ∧ ∀ (n : ℕ) (η η' θ θ' : ℂ) (Ψ Ψ' : ℂ → ℂ), Coord k s η θ Ψ → Coord k s η' θ' Ψ' →
    ∃ F₁ F₂ Φ : ℂ → ℂ, CoordCover s η θ Ψ F₁ ∧ CoordCover s η' θ' Ψ' F₂ ∧ JoinMap Q (c / 2 ^ n) (ρ / 2 ^ n) F₁ F₂ Φ := by
  obtain ⟨ρ, Q, hρ, h⟩ := exists_join_map hk0 hk1 (show 0 < s by linarith) hc
  refine ⟨ρ, Q, hρ, fun n η η' θ θ' Ψ Ψ' C C' => ?_⟩
  obtain ⟨F₁, F₂, Φ, h1, h2, h3⟩ := h η η' θ θ' Ψ Ψ' C C'
  suffices key : ∀ n : ℕ, ∃ Φ, JoinMap Q (c / 2 ^ n) (ρ / 2 ^ n) F₁ F₂ Φ by
    obtain ⟨Φ, h⟩ := key n; exact ⟨F₁, F₂, Φ, h1, h2, h⟩
  intro n
  induction n with
  | zero => exact ⟨Φ, by simpa using h3⟩
  | succ n ih =>
    obtain ⟨Φ, h⟩ := ih
    have h4 : c / 2 ^ n ≤ c := div_le_self hc.le (one_le_pow₀ one_le_two)
    have h5 := h.halve (by positivity) (by linarith) h1 h2 (by positivity) fun v _ h' => by linarith
    refine ⟨half Φ, ?_⟩
    rwa [div_div, div_div, ← pow_succ] at h5

end

end MLC.Qc
