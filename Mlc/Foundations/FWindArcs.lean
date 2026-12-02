import Mlc.Foundations.FWindProps
/-!
# Interleaved chords of a disc meet (register entry R202(a))

**Theorem `interleaved_paths_meet`.** Let `a = e^{iα}`, `c = e^{iθ_c}`, `b = e^{iβ}`,
`d = e^{iθ_d}` with `α < θ_c < β < θ_d < α + 2π` (four points of the unit circle in this cyclic
order), and let `γ₁` be a path from `a` to `b` and `γ₂` a path from `c` to `d`, both in the closed
unit disc. Then `γ₁` and `γ₂` meet. `interleaved_paths_meet_closedBall` is the same statement for
every closed round disc. Paths need not be injective (arcs are a special case).

Proof (winding numbers). Suppose the paths are disjoint. Close `γ₁` by an outer path `P_c` from
`b` back to `a` (radial spike out to the circle of radius `2`, the arc of that circle through the
direction of `c`, spike back), giving a loop `Γ_c`, and similarly by `P_d` through the direction
of `d`, giving `Γ_d`.

* `γ₂` connects `c` to `d` in the complement of `Γ_c`, so `w(Γ_c, c) = w(Γ_c, d)`;
* the ray `{r d : r ≥ 1}` misses `Γ_c`, so `w(Γ_c, d) = w(Γ_c, ∞) = 0`; the ray through `c` misses
  `Γ_d`, so `w(Γ_d, c) = 0`;
* `w(Γ_c, c) - w(Γ_d, c)` is the winding around `c` of the loop `P_c · P_d⁻¹`, which equals its
  winding around `0` (the segment `[0, c]` misses it), computed explicitly as `-1`.

Hence `0 = -1`.
-/

open Complex Set Topology Metric
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- The point `e^{iθ}` of the unit circle. -/
def ePt (θ : ℝ) : ℂ := exp (θ * I)

theorem norm_ePt (θ : ℝ) : ‖ePt θ‖ = 1 := norm_exp_ofReal_mul_I θ

theorem ePt_ne_zero (θ : ℝ) : ePt θ ≠ 0 := exp_ne_zero _

theorem ePt_add_two_pi (θ : ℝ) : ePt (θ + 2 * π) = ePt θ := by
  rw [ePt, ePt]; push_cast
  rw [add_mul, exp_add]
  have : exp (2 * π * I) = 1 := exp_two_pi_mul_I
  rw [this, mul_one]

/-- Two angles at distance in `(0, 2π)` give distinct points of the circle. -/
theorem ePt_ne_of_lt {x y : ℝ} (h₁ : y < x) (h₂ : x < y + 2 * π) : ePt x ≠ ePt y := by
  intro h
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h
  have hre : x = y + n * (2 * π) := by
    have := congrArg Complex.im hn
    simpa using this
  have hpos : (0 : ℝ) < n := by
    by_contra hc; push_neg at hc; nlinarith [Real.pi_pos]
  have hlt : (n : ℝ) < 1 := by
    by_contra hc; push_neg at hc; nlinarith [Real.pi_pos]
  have h1 : (0 : ℤ) < n := by exact_mod_cast hpos
  have h2 : n < (1 : ℤ) := by exact_mod_cast hlt
  omega

/-- Equality of points `r e^{iθ} = s e^{iφ}` with `r, s > 0` forces `r = s` and
`e^{iθ} = e^{iφ}`. -/
theorem eq_of_smul_ePt_eq {r s θ φ : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (r : ℂ) * ePt θ = (s : ℂ) * ePt φ) : r = s ∧ ePt θ = ePt φ := by
  have hn := congrArg norm h
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_ePt, mul_one,
    abs_of_pos hr, abs_of_pos hs] at hn
  subst hn
  exact ⟨rfl, mul_left_cancel₀ (by exact_mod_cast hr.ne') h⟩

/-! ## The outer paths -/

/-- The radial segment from `e^{iθ}` to `2e^{iθ}`. -/
def spike (θ : ℝ) : Path (ePt θ) (2 * ePt θ) where
  toFun u := ((1 + (u : ℝ) : ℝ) : ℂ) * ePt θ
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by norm_num

/-- The arc `u ↦ 2 e^{i(θ₁ + u(θ₂ - θ₁))}` of the circle of radius `2`. -/
def arc (θ₁ θ₂ : ℝ) : Path (2 * ePt θ₁) (2 * ePt θ₂) where
  toFun u := 2 * ePt (θ₁ + u * (θ₂ - θ₁))
  continuous_toFun := by unfold ePt; fun_prop
  source' := by simp
  target' := by simp

/-- The outer path from `e^{iθ₁}` to `e^{iθ₂}`: out along a radius, along the circle of radius
`2` through the angles between `θ₁` and `θ₂`, back along a radius. -/
def outer (θ₁ θ₂ : ℝ) : Path (ePt θ₁) (ePt θ₂) :=
  (spike θ₁).trans ((arc θ₁ θ₂).trans (spike θ₂).symm)

theorem forall_trans {x y z : ℂ} {p : Path x y} {q : Path y z} {P : ℂ → Prop}
    (hp : ∀ t, P (p t)) (hq : ∀ t, P (q t)) : ∀ t, P ((p.trans q) t) := by
  intro t; rw [Path.trans_apply]; split_ifs
  · exact hp _
  · exact hq _

theorem forall_symm {x y : ℂ} {p : Path x y} {P : ℂ → Prop} (hp : ∀ t, P (p t)) :
    ∀ t, P (p.symm t) := fun t => by rw [Path.symm_apply]; exact hp _

theorem forall_outer {θ₁ θ₂ : ℝ} {P : ℂ → Prop}
    (h₁ : ∀ u : 𝕀, P (((1 + (u : ℝ) : ℝ) : ℂ) * ePt θ₁))
    (h₂ : ∀ u : 𝕀, P (((1 + (u : ℝ) : ℝ) : ℂ) * ePt θ₂))
    (h₃ : ∀ u : 𝕀, P ((2 : ℝ) * ePt (θ₁ + u * (θ₂ - θ₁)))) :
    ∀ t, P (outer θ₁ θ₂ t) :=
  forall_trans h₁ (forall_trans (fun u => by simpa [arc] using h₃ u) (forall_symm h₂))

/-! ## Explicit changes of logarithm around `0` -/

theorem logChange_spike (θ : ℝ) : logChange (spike θ).toContinuousMap 0 = Real.log 2 := by
  have hpos : ∀ u : 𝕀, (0 : ℝ) < 1 + u := fun u => by linarith [u.2.1]
  have hc : Continuous fun u : 𝕀 => Real.log (1 + u) :=
    (continuous_const.add continuous_subtype_val).log (fun u => (hpos u).ne')
  rw [logChange_eq_of_lift _ 0 (L := fun u => ((Real.log (1 + u) : ℝ) : ℂ) + θ * I)
    ((continuous_ofReal.comp hc).add continuous_const) (fun u => by
      rw [exp_add, ← ofReal_exp, Real.exp_log (hpos u), sub_zero]; rfl)]
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, add_zero, Real.log_one, ofReal_zero]
  norm_num

theorem logChange_arc (θ₁ θ₂ : ℝ) :
    logChange (arc θ₁ θ₂).toContinuousMap 0 = (θ₂ - θ₁ : ℝ) * I := by
  rw [logChange_eq_of_lift _ 0 (L := fun u => ((Real.log 2 : ℝ) : ℂ) +
      ((θ₁ + u * (θ₂ - θ₁) : ℝ) : ℂ) * I) (by fun_prop) (fun u => by
      rw [exp_add, ← ofReal_exp, Real.exp_log (by norm_num), sub_zero]; rfl)]
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero]
  push_cast; ring

theorem spike_ne_zero (θ : ℝ) (t : 𝕀) : spike θ t ≠ 0 := by
  change ((1 + (t : ℝ) : ℝ) : ℂ) * ePt θ ≠ 0
  refine mul_ne_zero ?_ (ePt_ne_zero θ)
  exact_mod_cast (show (1 + (t : ℝ)) ≠ 0 by linarith [t.2.1])

theorem arc_ne_zero (θ₁ θ₂ : ℝ) (t : 𝕀) : arc θ₁ θ₂ t ≠ 0 :=
  mul_ne_zero two_ne_zero (ePt_ne_zero _)

theorem logChange_outer (θ₁ θ₂ : ℝ) :
    logChange (outer θ₁ θ₂).toContinuousMap 0 = (θ₂ - θ₁ : ℝ) * I := by
  have h2 : ∀ t, (spike θ₂).symm t ≠ 0 := forall_symm (P := fun w => w ≠ 0) (spike_ne_zero θ₂)
  rw [outer, logChange_trans _ _ (spike_ne_zero θ₁)
      (forall_trans (P := fun w => w ≠ 0) (arc_ne_zero θ₁ θ₂) h2),
    logChange_trans _ _ (arc_ne_zero θ₁ θ₂) h2,
    logChange_symm _ (spike_ne_zero θ₂), logChange_spike, logChange_spike, logChange_arc]
  ring

/-! ## The theorem -/

/-- A point `ρ e^{iθ}` with `ρ ≥ 1` of a spike, a ray point `r e^{iφ}` with `r ≥ 1`. -/
theorem spike_ne_ray {θ φ : ℝ} (hθφ : ePt θ ≠ ePt φ) (u : 𝕀) {r : ℝ} (hr : 1 ≤ r) :
    ((1 + (u : ℝ) : ℝ) : ℂ) * ePt θ ≠ (r : ℂ) * ePt φ := fun h =>
  hθφ (eq_of_smul_ePt_eq (by linarith [u.2.1]) (by linarith) h).2

/-- **Interleaved chords meet** (R202(a)): if `a, c, b, d` lie on the unit circle in this
cyclic order and `γ₁ : a ⇝ b`, `γ₂ : c ⇝ d` are paths in the closed unit disc, they meet. -/
theorem interleaved_paths_meet {α θc β θd : ℝ} (h₁ : α < θc) (h₂ : θc < β) (h₃ : β < θd)
    (h₄ : θd < α + 2 * π) (γ₁ : Path (ePt α) (ePt β)) (γ₂ : Path (ePt θc) (ePt θd))
    (hγ₁ : ∀ t, γ₁ t ∈ closedBall (0 : ℂ) 1) (hγ₂ : ∀ t, γ₂ t ∈ closedBall (0 : ℂ) 1) :
    ∃ s t, γ₁ s = γ₂ t := by
  by_contra hno
  push_neg at hno
  have hn₁ : ∀ s, ‖γ₁ s‖ ≤ 1 := fun s => by simpa using hγ₁ s
  have hn₂ : ∀ t, ‖γ₂ t‖ ≤ 1 := fun t => by simpa using hγ₂ t
  -- the two outer paths from `b` to `a`
  let Pc : Path (ePt β) (ePt α) := outer β α
  let Pd : Path (ePt β) (ePt α) := (outer β (α + 2 * π)).cast rfl (ePt_add_two_pi α).symm
  have hPd : ∀ t, Pd t = outer β (α + 2 * π) t := fun t => rfl
  let Γc : Path (ePt α) (ePt α) := γ₁.trans Pc
  let Γd : Path (ePt α) (ePt α) := γ₁.trans Pd
  let B : Path (ePt β) (ePt β) := Pc.trans Pd.symm
  -- distinctness of the four directions
  have hβc : ePt β ≠ ePt θc := ePt_ne_of_lt h₂ (by linarith)
  have hcα : ePt θc ≠ ePt α := ePt_ne_of_lt h₁ (by linarith)
  have hdβ : ePt θd ≠ ePt β := ePt_ne_of_lt h₃ (by linarith)
  have hαd : ePt α ≠ ePt θd := by
    rw [← ePt_add_two_pi α]; exact ePt_ne_of_lt h₄ (by linarith)
  have hγ₁c : ∀ s, γ₁ s ≠ ePt θc := fun s h => hno s 0 (by rw [h, γ₂.source])
  have hγ₁d : ∀ s, γ₁ s ≠ ePt θd := fun s h => hno s 1 (by rw [h, γ₂.target])
  -- the ray through a point of the circle misses `γ₁` except at that point
  have hγ₁ray : ∀ (φ : ℝ), (∀ s, γ₁ s ≠ ePt φ) → ∀ s, ∀ r : ℝ, 1 ≤ r →
      γ₁ s ≠ (r : ℂ) * ePt φ := by
    intro φ hφ s r hr h
    have hr1 : r = 1 := by
      have := hn₁ s
      rw [h, norm_mul, norm_ePt, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)] at this
      linarith
    exact hφ s (by rw [h, hr1]; simp)
  -- arcs of radius 2 meet rays only in the right directions
  have arc_ray : ∀ {ψ φ : ℝ}, ePt ψ ≠ ePt φ → ∀ r : ℝ, 1 ≤ r →
      ((2 : ℝ) : ℂ) * ePt ψ ≠ (r : ℂ) * ePt φ := fun hψ r hr h =>
    hψ (eq_of_smul_ePt_eq (by norm_num) (by linarith) h).2
  -- (i) `Γc` misses every point of `γ₂`
  have hΓc_γ₂ : ∀ t' t, Γc t ≠ γ₂ t' := by
    intro t'
    refine forall_trans (P := fun w => w ≠ γ₂ t') (fun s => hno s t') ?_
    refine forall_outer (P := fun w => w ≠ γ₂ t') ?_ ?_ ?_
    · intro u h
      have hu : (u : ℝ) = 0 := by
        have := hn₂ t'
        rw [← h, norm_mul, norm_ePt, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [u.2.1])] at this
        linarith [u.2.1]
      exact hno 1 t' (by rw [← h, hu, γ₁.target]; simp)
    · intro u h
      have hu : (u : ℝ) = 0 := by
        have := hn₂ t'
        rw [← h, norm_mul, norm_ePt, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith [u.2.1])] at this
        linarith [u.2.1]
      exact hno 0 t' (by rw [← h, hu, γ₁.source]; simp)
    · intro u h
      have := hn₂ t'
      rw [← h, norm_mul, norm_ePt, mul_one, Complex.norm_real] at this
      norm_num at this
  -- (ii) the ray through `d` misses `Γc`
  have hΓc_ray : ∀ r : ℝ, 1 ≤ r → ∀ t, Γc t ≠ (r : ℂ) * ePt θd := by
    intro r hr
    refine forall_trans (P := fun w => w ≠ (r : ℂ) * ePt θd) (fun s => hγ₁ray θd hγ₁d s r hr) ?_
    refine forall_outer (P := fun w => w ≠ (r : ℂ) * ePt θd) (fun u => spike_ne_ray hdβ.symm u hr)
      (fun u => spike_ne_ray hαd u hr) (fun u => arc_ray ?_ r hr)
    have hu := u.2
    refine (ePt_ne_of_lt (x := θd) ?_ ?_).symm <;> nlinarith [hu.1, hu.2]
  -- (iii) the ray through `c` misses `Γd`
  have hΓd_ray : ∀ r : ℝ, 1 ≤ r → ∀ t, Γd t ≠ (r : ℂ) * ePt θc := by
    intro r hr
    refine forall_trans (P := fun w => w ≠ (r : ℂ) * ePt θc) (fun s => hγ₁ray θc hγ₁c s r hr) ?_
    intro t; rw [hPd]
    refine forall_outer (P := fun w => w ≠ (r : ℂ) * ePt θc) (fun u => spike_ne_ray hβc u hr)
      (fun u => spike_ne_ray ?_ u hr) (fun u => arc_ray ?_ r hr) t
    · rw [ePt_add_two_pi]; exact hcα.symm
    · have hu := u.2
      refine ePt_ne_of_lt ?_ ?_ <;> nlinarith [hu.1, hu.2]
  -- norms on the loops are at most `2`
  have hspike_le : ∀ (θ : ℝ) (u : 𝕀), ‖((1 + (u : ℝ) : ℝ) : ℂ) * ePt θ‖ ≤ 2 := fun θ u => by
    rw [norm_mul, norm_ePt, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith [u.2.1])]
    linarith [u.2.2]
  have harc_le : ∀ (ψ : ℝ), ‖((2 : ℝ) : ℂ) * ePt ψ‖ ≤ 2 := fun ψ => by
    rw [norm_mul, norm_ePt, mul_one, Complex.norm_real]; norm_num
  have hΓc_le : ∀ t, ‖Γc t‖ ≤ 2 :=
    forall_trans (P := fun w => ‖w‖ ≤ 2) (fun s => (hn₁ s).trans (by norm_num))
      (forall_outer (P := fun w => ‖w‖ ≤ 2) (hspike_le _) (hspike_le _) (fun _ => harc_le _))
  have hΓd_le : ∀ t, ‖Γd t‖ ≤ 2 :=
    forall_trans (P := fun w => ‖w‖ ≤ 2) (fun s => (hn₁ s).trans (by norm_num))
      (fun t => by
        rw [hPd]
        exact forall_outer (P := fun w => ‖w‖ ≤ 2) (hspike_le _) (hspike_le _)
          (fun _ => harc_le _) t)
  -- winding numbers vanish along rays
  have wind_ray : ∀ (Γ : Path (ePt α) (ePt α)) (φ : ℝ), (∀ t, ‖Γ t‖ ≤ 2) →
      (∀ r : ℝ, 1 ≤ r → ∀ t, Γ t ≠ (r : ℂ) * ePt φ) →
      windingNumber Γ.toContinuousMap (ePt φ) = 0 := by
    intro Γ φ hle hray
    let p : C(𝕀, ℂ) := ⟨fun u => ((1 + 2 * (u : ℝ) : ℝ) : ℂ) * ePt φ, by fun_prop⟩
    have hp := windingNumber_eq_of_path Γ.toContinuousMap (by simp) p (fun s t =>
      hray _ (by linarith [s.2.1]) t)
    have hp0 : p 0 = ePt φ := by simp [p]
    have hp1 : p 1 = 3 * ePt φ := by simp [p]; norm_num
    rw [hp0] at hp
    rw [hp, hp1]
    refine windingNumber_eq_zero_of_norm_lt _ (by simp) (w := 0) (fun t => ?_)
    rw [sub_zero, zero_sub, norm_neg, norm_mul, norm_ePt]
    have := hle t
    change ‖Γ t‖ < _
    norm_num; linarith
  have wΓc_d : windingNumber Γc.toContinuousMap (ePt θd) = 0 := wind_ray Γc θd hΓc_le hΓc_ray
  have wΓd_c : windingNumber Γd.toContinuousMap (ePt θc) = 0 := wind_ray Γd θc hΓd_le hΓd_ray
  have wΓc_c : windingNumber Γc.toContinuousMap (ePt θc) = 0 := by
    rw [← wΓc_d]
    have := windingNumber_eq_of_path Γc.toContinuousMap (by simp) γ₂.toContinuousMap
      (fun s t => hΓc_γ₂ s t)
    simpa using this
  -- the loop `B = Pc · Pd⁻¹` around `c` and around `0`
  have hPc_c : ∀ t, Pc t ≠ ePt θc := by
    intro t h
    refine forall_outer (P := fun w => w ≠ ePt θc) ?_ ?_ ?_ t h
    · intro u; simpa using spike_ne_ray (r := 1) hβc u le_rfl
    · intro u; simpa using spike_ne_ray (r := 1) hcα.symm u le_rfl
    · intro u h'
      have := congrArg norm h'
      rw [norm_mul, norm_ePt, mul_one, Complex.norm_real, norm_ePt] at this
      norm_num at this
  have hPd_c : ∀ t, Pd t ≠ ePt θc := fun t h => by
    have hall : ∀ t, Pd t ≠ (1 : ℝ) * ePt θc := by
      intro t
      rw [hPd]
      refine forall_outer (P := fun w => w ≠ (1 : ℝ) * ePt θc) (fun u => spike_ne_ray hβc u le_rfl)
        (fun u => spike_ne_ray ?_ u le_rfl) (fun u => arc_ray ?_ 1 le_rfl) t
      · rw [ePt_add_two_pi]; exact hcα.symm
      · have hu := u.2
        refine ePt_ne_of_lt ?_ ?_ <;> nlinarith [hu.1, hu.2]
    exact hall t (by simpa using h)
  have hB_ge : ∀ t, 1 ≤ ‖B t‖ ∧ B t ≠ ePt θc := by
    have hspike_ge : ∀ (θ : ℝ) (u : 𝕀), 1 ≤ ‖((1 + (u : ℝ) : ℝ) : ℂ) * ePt θ‖ := fun θ u => by
      rw [norm_mul, norm_ePt, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith [u.2.1])]
      linarith [u.2.1]
    have harc_ge : ∀ (ψ : ℝ), 1 ≤ ‖((2 : ℝ) : ℂ) * ePt ψ‖ := fun ψ => by
      rw [norm_mul, norm_ePt, mul_one, Complex.norm_real]; norm_num
    have hPc_ge : ∀ t, 1 ≤ ‖Pc t‖ :=
      forall_outer (P := fun w => 1 ≤ ‖w‖) (hspike_ge _) (hspike_ge _) (fun _ => harc_ge _)
    have hPd_ge : ∀ t, 1 ≤ ‖Pd t‖ := fun t => by
      rw [hPd]
      exact forall_outer (P := fun w => 1 ≤ ‖w‖) (hspike_ge _) (hspike_ge _)
        (fun _ => harc_ge _) t
    exact forall_trans (P := fun w => 1 ≤ ‖w‖ ∧ w ≠ ePt θc)
      (fun t => ⟨hPc_ge t, hPc_c t⟩)
      (forall_symm (P := fun w => 1 ≤ ‖w‖ ∧ w ≠ ePt θc) (fun t => ⟨hPd_ge t, hPd_c t⟩))
  have wB_c0 : windingNumber B.toContinuousMap (ePt θc) = windingNumber B.toContinuousMap 0 := by
    let p : C(𝕀, ℂ) := ⟨fun u => ((1 - (u : ℝ) : ℝ) : ℂ) * ePt θc, by fun_prop⟩
    have hp := windingNumber_eq_of_path B.toContinuousMap (by simp) p (fun s t h => by
      obtain ⟨hge, hne⟩ := hB_ge t
      have h' : B t = p s := h
      have hs : (s : ℝ) = 0 := by
        have := congrArg norm h'
        simp only [p, ContinuousMap.coe_mk, norm_mul, norm_ePt, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 1 - s by linarith [s.2.2])] at this
        rw [this] at hge; linarith [s.2.1]
      exact hne (by rw [h']; simp [p, hs]))
    simpa [p] using hp
  have hB0 : ∀ t, B t ≠ 0 := fun t h => by
    have := (hB_ge t).1; rw [h, norm_zero] at this; linarith
  have hPc0 : ∀ t, Pc t ≠ 0 :=
    forall_outer (P := fun w => w ≠ 0) (fun u => spike_ne_zero β u)
      (fun u => spike_ne_zero α u) (fun u => mul_ne_zero (by norm_num) (ePt_ne_zero _))
  have hPd0 : ∀ t, Pd t ≠ 0 := fun t => by
    rw [hPd]
    exact forall_outer (P := fun w => w ≠ 0) (fun u => spike_ne_zero β u)
      (fun u => spike_ne_zero _ u) (fun u => mul_ne_zero (by norm_num) (ePt_ne_zero _)) t
  have wB0 : windingNumber B.toContinuousMap 0 = -1 := by
    apply windingNumber_eq_of_logChange
    rw [logChange_trans _ _ hPc0 (forall_symm (P := fun w => w ≠ 0) hPd0),
      logChange_symm _ hPd0]
    have e1 : logChange Pc.toContinuousMap 0 = (α - β : ℝ) * I := logChange_outer β α
    have e2 : logChange Pd.toContinuousMap 0 = (α + 2 * π - β : ℝ) * I := by
      rw [← logChange_outer β (α + 2 * π)]; exact logChange_congr (fun t => rfl)
    rw [e1, e2]; push_cast; ring
  -- the contradiction
  have hc1 : logChange Γc.toContinuousMap (ePt θc) = 0 := by
    rw [logChange_eq_windingNumber _ (fun t => by
      have := hΓc_γ₂ 0 t; rwa [γ₂.source] at this) (by simp), wΓc_c]; simp
  have hc2 : logChange Γd.toContinuousMap (ePt θc) = 0 := by
    rw [logChange_eq_windingNumber _ (fun t => by simpa using hΓd_ray 1 le_rfl t) (by simp),
      wΓd_c]; simp
  have hBc : logChange B.toContinuousMap (ePt θc) = 0 := by
    rw [logChange_trans _ _ hPc_c (forall_symm (P := fun w => w ≠ ePt θc) hPd_c),
      logChange_symm _ hPd_c]
    rw [logChange_trans _ _ hγ₁c hPc_c] at hc1
    rw [logChange_trans _ _ hγ₁c hPd_c] at hc2
    linear_combination hc1 - hc2
  have := windingNumber_eq_of_logChange B.toContinuousMap (ePt θc) 0 (by rw [hBc]; simp)
  rw [wB_c0, wB0] at this
  exact absurd this (by norm_num)

/-- **Interleaved chords meet** in a closed round disc `closedBall z₀ r` (R202(a)): if the four
boundary points `z₀ + r e^{iα}, z₀ + r e^{iθ_c}, z₀ + r e^{iβ}, z₀ + r e^{iθ_d}` are in this cyclic
order, a path in the disc from the first to the third meets every path in the disc from the second
to the fourth. -/
theorem interleaved_paths_meet_closedBall {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {α θc β θd : ℝ}
    (h₁ : α < θc) (h₂ : θc < β) (h₃ : β < θd) (h₄ : θd < α + 2 * π)
    (γ₁ : Path (z₀ + r * ePt α) (z₀ + r * ePt β)) (γ₂ : Path (z₀ + r * ePt θc) (z₀ + r * ePt θd))
    (hγ₁ : ∀ t, γ₁ t ∈ closedBall z₀ r) (hγ₂ : ∀ t, γ₂ t ∈ closedBall z₀ r) :
    ∃ s t, γ₁ s = γ₂ t := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hφ : Continuous fun w : ℂ => (w - z₀) / r := by fun_prop
  have hval : ∀ θ : ℝ, (z₀ + r * ePt θ - z₀) / r = ePt θ := fun θ => by field_simp; ring
  have hmem : ∀ w ∈ closedBall z₀ r, (w - z₀) / r ∈ closedBall (0 : ℂ) 1 := fun w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_closedBall, dist_zero_right, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, div_le_one hr]
    exact hw
  obtain ⟨s, t, h⟩ := interleaved_paths_meet h₁ h₂ h₃ h₄
    ((γ₁.map hφ).cast (hval α).symm (hval β).symm) ((γ₂.map hφ).cast (hval θc).symm (hval θd).symm)
    (fun t => hmem _ (hγ₁ t)) (fun t => hmem _ (hγ₂ t))
  refine ⟨s, t, ?_⟩
  have h' : (γ₁ s - z₀) / r = (γ₂ t - z₀) / r := h
  rw [div_left_inj' hr', sub_left_inj] at h'
  exact h'

end MLC.Foundations.Wind
