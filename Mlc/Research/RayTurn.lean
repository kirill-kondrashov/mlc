import Mlc.Research.YoccozInequality

/-!
# The turn of the rays at a repelling periodic point

Let `z` be a repelling fixed point of `f_c^q`, `c ∈ M`. The turn of a ray at `z` over one period is defined in `YoccozInequality.lean` (`RayTurn`).

* **`RayTurn.mul_eq_mul`: rays at `z` turn at the same rate**: if `w₁, w₂` are the turns over `qm₁` and `qm₂` doublings, then `m₂w₁ = m₁w₂`. In the
  linearizing coordinate disjoint invariant curves turn by the same amount (`turn_eq_of_disjoint`). It is not used, or proved, that the periods are equal.
* `lands_eventually`: the ray lands at the continuation of `z` for `c' ∈ M` near `c`.
* **`RayTurn.eventually_near`: the turn is continuous in `c ∈ M`.** The end of the ray is in a small disc about `z`, uniformly in `c`
  (`dynRay_tail_uniform`). There `(f^Q(x) - z)/(x - z)` is close to the multiplier, so the change of the logarithm over one period is almost constant along
  the end (`turn_near`); at one place of the ray it is continuous in `c`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c z : ℂ}

/-! ## Rays at one point -/

/-- Koenigs' coordinate at a repelling point: `φ ∘ f^q = λ φ` as long as the orbit is near `z`. -/
lemma exists_koenigs {q : ℕ} (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) : ∃ (φ : ℂ → ℂ) (r : ℝ), 0 < r ∧
    DifferentiableOn ℂ φ (ball z r) ∧ InjOn φ (ball z r) ∧ φ z = 0 ∧ ∀ (m : ℕ) (x : ℂ), (∀ i ≤ m, ((fc c)^[q])^[i] x ∈ ball z r) →
      φ x = (deriv ((fc c)^[q]) z ^ m)⁻¹ * φ (((fc c)^[q])^[m] x) := by
  obtain ⟨g, R, κ, B⟩ := exists_repelling_branch hz hrep
  have hfd : Differentiable ℂ ((fc c)^[q]) := differentiable_iterate_fc c q
  have hzR := mem_ball_self (x := z) B.hR
  have hgz := B.hasDerivAt hfd hzR
  rw [B.fix] at hgz
  obtain ⟨φ, r, hr, hrR, hφd, hφi, hφz, hφ⟩ := exists_linearization (ρ := R)
    (by filter_upwards [isOpen_ball.mem_nhds hzR] with x hx using (B.hasDerivAt hfd hx).differentiableAt) B.fix hgz.deriv
    (inv_ne_zero (norm_pos_iff.1 (by linarith))) (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hrep) B.hR
  have hφn : ∀ n : ℕ, ∀ x ∈ ball z r, g^[n] x ∈ ball z r ∧ φ (g^[n] x) = (deriv ((fc c)^[q]) z ^ n)⁻¹ * φ x := by
    intro n x hx
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨(hφ _ ih.1).1, by rw [(hφ _ ih.1).2, ih.2, pow_succ, mul_inv]; ring⟩
  refine ⟨φ, r, hr, hφd, hφi, hφz, fun m x hx => ?_⟩
  rw [← (hφn m _ (hx m le_rfl)).2, B.left_iter m fun i hi => ball_subset_ball hrR (hx i hi)]

/-- The turn over several periods. -/
lemma RayTurn.nat_mul {θ T : ℝ} {w : ℂ} (h : RayTurn c z θ T w) (k : ℕ) : RayTurn c z θ (k * T) (k * w) := by
  obtain ⟨Λ, hc, he, hw⟩ := h
  refine ⟨Λ, hc, he, ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih.add (hw.comp (tendsto_atBot_add_const_right _ (-(k * T)) tendsto_id))
    rw [show (k : ℂ) * w + w = ((k + 1 : ℕ) : ℂ) * w by push_cast; ring] at h1
    refine h1.congr fun s => ?_
    simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg]
    rw [show s - ((k + 1 : ℕ) : ℝ) * T = s - k * T - T by push_cast; ring]; ring

/-- The logarithm of the ray in Koenigs' coordinate changes by the turn over one period. -/
lemma RayTurn.eventually_log (hc : c ∈ MandelbrotSet) {q M : ℕ} {l : ℂ} {θ : ℝ} (hper : ∃ j : ℤ, (2 : ℝ) ^ (q * M) * θ = θ + j)
    (hz : (fc c)^[q] z = z) (hl : Lands c θ z) {w : ℂ} (h : RayTurn c z θ (((q * M : ℕ) : ℝ) * Real.log 2) w) (hl0 : l ≠ 0)
    {φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hφd : DifferentiableOn ℂ φ (ball z r)) (hφi : InjOn φ (ball z r)) (hφz : φ z = 0)
    (hφ : ∀ (m : ℕ) (x : ℂ), (∀ i ≤ m, ((fc c)^[q])^[i] x ∈ ball z r) → φ x = (l ^ m)⁻¹ * φ (((fc c)^[q])^[m] x)) :
    ∀ᶠ X : ℝ in atBot, ∃ ζ : ℝ → ℂ, ContinuousOn ζ (Iic 0) ∧ (∀ s ≤ 0, exp (ζ s) = φ (rayF c θ (s + X : ℝ))) ∧
      (∀ s ≤ 0, φ (rayF c θ (s - ((q * M : ℕ) : ℝ) * Real.log 2 + X : ℝ)) = (l ^ M)⁻¹ * φ (rayF c θ (s + X : ℝ))) ∧
      (∀ s ≤ 0, rayF c θ (s + X : ℝ) ∈ ball z r) ∧ ζ 0 - ζ (-(((q * M : ℕ) : ℝ) * Real.log 2)) = w := by
  obtain ⟨κ, r', hr', hrr, hκ, hφκ⟩ := exists_log_factor hr hφd hφi hφz
  obtain ⟨Λ, hΛ, hΛe, hw⟩ := h
  set T := ((q * M : ℕ) : ℝ) * Real.log 2 with hT
  have hT0 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  have hF := tendsto_rayF hl
  have hV : ∀ᶠ x in 𝓝 z, ∀ i ∈ Finset.range (M + 1), ((fc c)^[q])^[i] x ∈ ball z r := by
    refine (Filter.eventually_all_finset _).2 fun i _ => (((continuous_iterate_fc c q).iterate i).continuousAt).preimage_mem_nhds ?_
    rw [Function.iterate_fixed hz]; exact ball_mem_nhds z hr
  obtain ⟨X₁, hX₁⟩ := eventually_atBot.1 (hF.eventually hV)
  obtain ⟨X₂, hX₂⟩ := eventually_atBot.1 (hF.eventually (ball_mem_nhds z hr'))
  filter_upwards [eventually_le_atBot X₁, eventually_le_atBot X₂] with X h1 h2
  have hin : ∀ s ≤ 0, rayF c θ (s + X : ℝ) ∈ ball z r' := fun s hs => hX₂ _ (by linarith)
  have hinv : ∀ s ≤ 0, φ (rayF c θ (s - T + X : ℝ)) = (l ^ M)⁻¹ * φ (rayF c θ (s + X : ℝ)) := fun s hs => by
    have h3 := hX₁ (s - T + X) (by linarith)
    rw [hφ M _ fun i hi => h3 i (Finset.mem_range.2 (by omega)), ← Function.iterate_mul,
      show ((s - T + X : ℝ) : ℂ) = ((s + X : ℝ) : ℂ) - (T : ℂ) by push_cast; ring, hT, iterate_rayF_sub hc hper (exp_ofReal_re_pos _)]
  set ζ : ℝ → ℂ := fun s => Λ (s + X) + κ (rayF c θ (s + X : ℝ)) with hζ
  have hζe : ∀ s ≤ 0, exp (ζ s) = φ (rayF c θ (s + X : ℝ)) := fun s hs => by
    rw [hζ, Complex.exp_add, hΛe, hφκ _ (hin s hs)]
  have hshift : Continuous fun s : ℝ => s + X := by fun_prop
  have hζc : ContinuousOn ζ (Iic 0) := (hΛ.comp hshift).continuousOn.add
    (hκ.comp ((continuous_rayF hc θ).comp hshift).continuousOn fun s hs => hin s hs)
  refine ⟨ζ, hζc, hζe, hinv, fun s hs => ball_subset_ball hrr (hin s hs), ?_⟩
  -- the change is constant, and its limit is `w`
  have hconst : ∀ s ≤ 0, ζ s - ζ (s - T) = ζ 0 - ζ (0 - T) := fun s hs =>
    MLC.Foundations.Wind.eq_of_exp_eq_const (w := l ^ M) (f := fun s => ζ s - ζ (s - T)) isPreconnected_Iic
      (hζc.sub (hζc.comp (by fun_prop) fun s (hs : s ≤ 0) => by show s - T ≤ 0; linarith))
      (fun s (hs : s ≤ 0) => by
        have h0 : exp (ζ s) ≠ 0 := Complex.exp_ne_zero _
        rw [Complex.exp_sub, hζe (s - T) (by linarith), hinv s hs, ← hζe s hs]
        field_simp) hs (le_refl (0 : ℝ))
  have hsh : ∀ a : ℝ, Tendsto (fun s : ℝ => s + a) atBot atBot := fun a => tendsto_atBot_add_const_right _ a tendsto_id
  have hκz : Tendsto (fun s : ℝ => κ (rayF c θ s)) atBot (𝓝 (κ z)) :=
    ((hκ.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).tendsto).comp hF
  have hlim : Tendsto (fun s => ζ s - ζ (s - T)) atBot (𝓝 (w + (κ z - κ z))) := by
    refine ((hw.comp (hsh X)).add ((hκz.comp (hsh X)).sub (hκz.comp (hsh (-T + X))))).congr fun s => ?_
    simp only [hζ, Function.comp_apply]
    rw [show s + X - T = s - T + X by ring, show s + (-T + X) = s - T + X by ring]; ring
  rw [sub_self, add_zero] at hlim
  rw [← zero_sub T]
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' (by filter_upwards [eventually_le_atBot 0] with s hs using (hconst s hs).symm)) hlim

/-- Rays at `z` with a common period have the same turn over it. -/
theorem RayTurn.eq_of_lands (hc : c ∈ MandelbrotSet) {q M : ℕ} (hM : 1 ≤ M) (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) {θ₁ θ₂ : ℝ}
    (hper₁ : ∃ j : ℤ, (2 : ℝ) ^ (q * M) * θ₁ = θ₁ + j) (hper₂ : ∃ j : ℤ, (2 : ℝ) ^ (q * M) * θ₂ = θ₂ + j) (hl₁ : Lands c θ₁ z) (hl₂ : Lands c θ₂ z)
    {w₁ w₂ : ℂ} (h₁ : RayTurn c z θ₁ (((q * M : ℕ) : ℝ) * Real.log 2) w₁) (h₂ : RayTurn c z θ₂ (((q * M : ℕ) : ℝ) * Real.log 2) w₂) : w₁ = w₂ := by
  by_cases hk : ∃ k : ℤ, θ₂ = θ₁ + k
  · obtain ⟨k, rfl⟩ := hk
    obtain ⟨Λ, hΛ, he, hw⟩ := h₂
    refine h₁.unique ⟨Λ, hΛ, fun s => ?_, hw⟩
    rw [he, rayF_ofReal, rayF_ofReal, dynRay_add_int c θ₁ k (Real.exp_pos _)]
  have hq := one_le_of_repelling hrep
  have hl0 : deriv ((fc c)^[q]) z ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨φ, r, hr, hφd, hφi, hφz, hφ⟩ := exists_koenigs hz hrep
  obtain ⟨X, ⟨ζ₁, c₁, e₁, i₁, b₁, t₁⟩, ζ₂, c₂, e₂, i₂, b₂, t₂⟩ := ((h₁.eventually_log hc hper₁ hz hl₁ hl0 hr hφd hφi hφz hφ).and
    (h₂.eventually_log hc hper₂ hz hl₂ hl0 hr hφd hφi hφz hφ)).exists
  have hlim : ∀ {θ : ℝ}, Lands c θ z → Tendsto (fun s : ℝ => φ (rayF c θ (s + X : ℝ))) atBot (𝓝 0) := fun {θ} hl => by
    have h1 : ContinuousAt φ z := hφd.continuousOn.continuousAt (ball_mem_nhds z hr)
    have h2 := h1.tendsto.comp ((tendsto_rayF hl).comp (tendsto_atBot_add_const_right _ X tendsto_id))
    rwa [hφz] at h2
  have hT : 0 < ((q * M : ℕ) : ℝ) * Real.log 2 := by
    have : (1 : ℝ) ≤ ((q * M : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hq hM
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  rw [← t₁, ← t₂]
  refine MLC.Foundations.Wind.turn_eq_of_disjoint hT (inv_ne_zero (pow_ne_zero M hl0)) i₁ i₂ c₁ c₂ e₁ e₂ (hlim hl₁) (hlim hl₂) fun s hs t ht e => hk ?_
  have h3 := hφi (b₁ s hs) (b₂ t ht) e
  have hre : ∀ (θ s : ℝ), 1 < ‖exp (((2 * π * θ : ℝ) : ℂ) * I + exp (s : ℂ))‖ := fun θ s => by
    rw [Complex.norm_exp, ray_arg_re]; exact Real.one_lt_exp_iff.2 (exp_ofReal_re_pos s)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((isInvBottcher_psiU hc).inj (hre _ _) (hre _ _) h3)
  refine ⟨-k, ?_⟩
  have h4 := congrArg Complex.im hk
  rw [← Complex.ofReal_exp, ← Complex.ofReal_exp] at h4
  simp only [add_im, mul_im, mul_re, ofReal_re, ofReal_im, I_re, I_im, intCast_re, intCast_im, re_ofNat, im_ofNat] at h4
  have h5 : 2 * π * θ₁ = 2 * π * (θ₂ + k) := by linarith
  have := mul_left_cancel₀ (by positivity) h5
  push_cast; linarith

/-- **Rays at a repelling point turn at the same rate**, also if their periods are not known to be equal. -/
theorem RayTurn.mul_eq_mul (hc : c ∈ MandelbrotSet) {q m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) (hz : (fc c)^[q] z = z)
    (hrep : 1 < ‖deriv ((fc c)^[q]) z‖) {θ₁ θ₂ : ℝ} (hper₁ : ∃ j : ℤ, (2 : ℝ) ^ (q * m₁) * θ₁ = θ₁ + j)
    (hper₂ : ∃ j : ℤ, (2 : ℝ) ^ (q * m₂) * θ₂ = θ₂ + j) (hl₁ : Lands c θ₁ z) (hl₂ : Lands c θ₂ z) {w₁ w₂ : ℂ}
    (h₁ : RayTurn c z θ₁ (((q * m₁ : ℕ) : ℝ) * Real.log 2) w₁) (h₂ : RayTurn c z θ₂ (((q * m₂ : ℕ) : ℝ) * Real.log 2) w₂) :
    m₂ * w₁ = m₁ * w₂ := by
  have p₁ := exists_period_mul hper₁ m₂
  have p₂ := exists_period_mul hper₂ m₁
  rw [mul_assoc] at p₁ p₂
  rw [mul_comm m₂] at p₂
  refine RayTurn.eq_of_lands hc (Nat.mul_pos hm₁ hm₂) hz hrep p₁ p₂ hl₁ hl₂ ?_ ?_
  · have := h₁.nat_mul m₂
    rwa [show (m₂ : ℝ) * (((q * m₁ : ℕ) : ℝ) * Real.log 2) = ((q * (m₁ * m₂) : ℕ) : ℝ) * Real.log 2 by push_cast; ring] at this
  · have := h₂.nat_mul m₁
    rwa [show (m₁ : ℝ) * (((q * m₂ : ℕ) : ℝ) * Real.log 2) = ((q * (m₁ * m₂) : ℕ) : ℝ) * Real.log 2 by push_cast; ring] at this

/-! ## Dependence on the parameter -/

/-- A periodic ray that lands at the repelling point `ζ(c)` lands at the continuation `ζ(c')` for `c' ∈ M` near `c`. -/
lemma lands_eventually (hc : c ∈ MandelbrotSet) {ζ : ℂ → ℂ} (hζ : ContinuousAt ζ c) {θ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q)
    (hper : ∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j) (hrep : 1 < ‖deriv ((fc c)^[Q]) (ζ c)‖) (hfix : ∀ᶠ c' in 𝓝 c, (fc c')^[Q] (ζ c') = ζ c')
    (hl : Lands c θ (ζ c)) : ∀ᶠ c' in 𝓝 c, c' ∈ MandelbrotSet → Lands c' θ (ζ c') := by
  obtain ⟨μ, hμ, ρ, hρ, δ, hδ, hexp⟩ := iterate_expansion hrep
  have hper' : ∃ m : ℤ, (2 : ℝ) ^ Q * (2 ^ 0 * θ) = 2 ^ 0 * θ + m := by simpa using hper
  have hP : ∀ᶠ q : ℂ × ℂ in 𝓝 (c, lp c θ), ‖q.2 - ζ c‖ ≤ ρ := by
    rw [hl.lp_eq]
    have : ContinuousAt (fun q : ℂ × ℂ => ‖q.2 - ζ c‖) (c, ζ c) := by fun_prop
    exact (this.eventually_lt continuousAt_const (by simpa using hρ)).mono fun q hq => hq.le
  have h1 := lp_eventually (k := 0) hc hQ hper' (by simpa using hl) hrep hP
  have h2 : ∀ᶠ c' in 𝓝 c, ‖ζ c' - ζ c‖ ≤ ρ :=
    ((hζ.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa using hρ)).mono fun q hq => hq.le
  filter_upwards [h1, h2, ball_mem_nhds c hδ, hfix] with c' h3 h4 h5 h8 hc'
  have hland := exists_lands_of_per hc' hQ hper'
  obtain ⟨j, hj⟩ := hper
  have h6 := hexp c' (by rwa [mem_ball, dist_eq_norm] at h5) (lp c' θ) (ζ c') (h3 hc') h4
  rw [iterate_fixed_of_landing hc' hj hland, h8] at h6
  have h7 : ‖lp c' θ - ζ c'‖ ≤ 0 := by by_contra h8; push Not at h8; nlinarith
  rwa [sub_eq_zero.1 (norm_le_zero_iff.1 h7)] at hland

/-- If the change over one step is near `log a` modulo `2πi` on `(-∞, s₀]`, it is near its limit. -/
lemma turn_near {Λ : ℝ → ℂ} (hΛ : Continuous Λ) {w a : ℂ} {T s₀ ε η : ℝ} (hη : ∀ u : ℂ, ‖u - 1‖ < η → u ∈ slitPlane ∧ ‖log u‖ < ε) (ha : a ≠ 0)
    (h : ∀ s ≤ s₀, ‖exp (Λ s - Λ (s - T)) / a - 1‖ < η) (hw : Tendsto (fun s => Λ s - Λ (s - T)) atBot (𝓝 w)) :
    ‖Λ s₀ - Λ (s₀ - T) - w‖ ≤ 2 * ε := by
  have hD : Continuous fun s => Λ s - Λ (s - T) := hΛ.sub (hΛ.comp (by fun_prop))
  have key : ∀ s ≤ s₀, ‖(Λ s₀ - Λ (s₀ - T)) - (Λ s - Λ (s - T))‖ ≤ 2 * ε := fun s hs => by
    have h1 := MLC.Foundations.Wind.eq_of_exp_eq_const (w := a) (f := fun s => Λ s - Λ (s - T) - log (exp (Λ s - Λ (s - T)) / a)) isPreconnected_Iic
      (hD.continuousOn.sub ((hD.cexp.div_const a).continuousOn.clog fun s hs => (hη _ (h s hs)).1))
      (fun s hs => by
        rw [Complex.exp_sub, Complex.exp_log (slitPlane_ne_zero (hη _ (h s hs)).1)]
        have := Complex.exp_ne_zero (Λ s - Λ (s - T))
        field_simp) (le_refl s₀) hs
    rw [show (Λ s₀ - Λ (s₀ - T)) - (Λ s - Λ (s - T)) = log (exp (Λ s₀ - Λ (s₀ - T)) / a) - log (exp (Λ s - Λ (s - T)) / a) by
      linear_combination h1]
    have h2 := (hη _ (h s hs)).2
    have h3 := (hη _ (h s₀ le_rfl)).2
    exact (norm_sub_le _ _).trans (by linarith)
  refine le_of_tendsto (hw.const_sub (Λ s₀ - Λ (s₀ - T))).norm ?_
  filter_upwards [eventually_le_atBot s₀] with s hs using key s hs

/-- Logarithms of functions with a ratio near `1` change by almost the same amount. -/
lemma change_near {Λ Λ' : ℝ → ℂ} (hΛ : Continuous Λ) (hΛ' : Continuous Λ') {T s₀ ε η : ℝ} (hT : 0 ≤ T)
    (hη : ∀ u : ℂ, ‖u - 1‖ < η → u ∈ slitPlane ∧ ‖log u‖ < ε) (h : ∀ s ∈ Icc (s₀ - T) s₀, ‖exp (Λ' s) / exp (Λ s) - 1‖ < η) :
    ‖(Λ' s₀ - Λ' (s₀ - T)) - (Λ s₀ - Λ (s₀ - T))‖ ≤ 2 * ε := by
  have h1 := MLC.Foundations.Wind.eq_of_exp_eq_const (w := 1) (f := fun s => Λ' s - Λ s - log (exp (Λ' s) / exp (Λ s))) isPreconnected_Icc
    ((hΛ'.sub hΛ).continuousOn.sub ((hΛ'.cexp.div hΛ.cexp fun s => Complex.exp_ne_zero _).continuousOn.clog fun s hs => (hη _ (h s hs)).1))
    (fun s hs => by
      rw [Complex.exp_sub, Complex.exp_log (slitPlane_ne_zero (hη _ (h s hs)).1), Complex.exp_sub]
      exact div_self (div_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)))
    (show s₀ ∈ Icc (s₀ - T) s₀ from ⟨by linarith, le_rfl⟩) (show s₀ - T ∈ Icc (s₀ - T) s₀ from ⟨le_rfl, by linarith⟩)
  rw [show (Λ' s₀ - Λ' (s₀ - T)) - (Λ s₀ - Λ (s₀ - T)) = log (exp (Λ' s₀) / exp (Λ s₀)) - log (exp (Λ' (s₀ - T)) / exp (Λ (s₀ - T))) by
    linear_combination h1]
  have h2 := (hη _ (h s₀ ⟨by linarith, le_rfl⟩)).2
  have h3 := (hη _ (h (s₀ - T) ⟨le_rfl, by linarith⟩)).2
  exact (norm_sub_le _ _).trans (by linarith)

/-- **The turn of a ray is continuous in `c ∈ M`.** -/
theorem RayTurn.eventually_near (hc : c ∈ MandelbrotSet) {ζ : ℂ → ℂ} (hζ : ContinuousAt ζ c) {θ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q)
    (hper : ∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j) (hrep : 1 < ‖deriv ((fc c)^[Q]) (ζ c)‖) (hfix : ∀ᶠ c' in 𝓝 c, (fc c')^[Q] (ζ c') = ζ c')
    (hl : Lands c θ (ζ c)) {w : ℂ} (h : RayTurn c (ζ c) θ (Q * Real.log 2) w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c' in 𝓝 c, c' ∈ MandelbrotSet → ∀ w' : ℂ, Lands c' θ (ζ c') → RayTurn c' (ζ c') θ (Q * Real.log 2) w' → ‖w' - w‖ < ε := by
  set a := deriv ((fc c)^[Q]) (ζ c) with ha
  have ha0 : a ≠ 0 := norm_pos_iff.1 (by linarith)
  set T := (Q : ℝ) * Real.log 2 with hT
  have hT0 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  obtain ⟨η, hη0, hη⟩ : ∃ η > 0, ∀ u : ℂ, ‖u - 1‖ < η → u ∈ slitPlane ∧ ‖log u‖ < ε / 7 := by
    have h1 : ContinuousAt (fun u : ℂ => ‖log u‖) 1 := (continuousAt_clog one_mem_slitPlane).norm
    obtain ⟨η, hη, H⟩ := Metric.eventually_nhds_iff.1 ((isOpen_slitPlane.eventually_mem one_mem_slitPlane).and
      (h1.eventually_lt (continuousAt_const (y := ε / 7)) (by simpa using hε)))
    exact ⟨η, hη, fun u hu => H (by rwa [dist_eq_norm])⟩
  obtain ⟨ρ, hρ, δ, hδ, hnear⟩ := iterate_sub_near c (ζ c) Q (half_pos hη0)
  obtain ⟨j, hj⟩ := id hper
  obtain ⟨δ', hδ', s₁, hs₁, htail⟩ := dynRay_tail_uniform hc hQ hj hl hrep hρ
  set s₀ := Real.log (Real.log s₁) with hs₀
  have hs₀' : ∀ s ≤ s₀, Real.exp (Real.exp s) ≤ s₁ := fun s hs => by
    rw [← Real.exp_log (by linarith : 0 < s₁), ← Real.exp_log (Real.log_pos hs₁)]
    exact Real.exp_le_exp.2 (Real.exp_le_exp.2 hs)
  -- the change over one period on the end of the ray
  have hend : ∀ c' ∈ MandelbrotSet, ‖c' - c‖ < δ → ‖c' - c‖ < δ' → ‖ζ c' - ζ c‖ ≤ ρ → (fc c')^[Q] (ζ c') = ζ c' → Lands c' θ (ζ c') →
      ∀ Λ : ℝ → ℂ, (∀ s : ℝ, exp (Λ s) = rayF c' θ s - ζ c') → ∀ s ≤ s₀, ‖exp (Λ s - Λ (s - T)) / a - 1‖ < η := by
    intro c' hc' h1 h2 h3 h4 hl' Λ hΛ s hs
    have h5 : ‖rayF c' θ ((s - T : ℝ) : ℂ) - ζ c‖ < ρ := by
      rw [rayF_ofReal]
      refine htail c' h2 _ ?_ (hs₀' _ (by linarith))
      rw [exp_green_zero_of_mem hc']; exact Real.one_lt_exp_iff.2 (Real.exp_pos _)
    have h6 := hnear c' h1 _ (ζ c') h5.le h3
    rw [show ((s - T : ℝ) : ℂ) = (s : ℂ) - (T : ℂ) by push_cast; rfl, hT, iterate_rayF_sub hc' hper (exp_ofReal_re_pos s), h4, ← hT, ← ha,
      show (s : ℂ) - (T : ℂ) = ((s - T : ℝ) : ℂ) by push_cast; rfl, ← hΛ, ← hΛ] at h6
    have h7 := Complex.exp_ne_zero (Λ (s - T))
    have h8 : 0 < ‖exp (Λ (s - T))‖ := norm_pos_iff.2 h7
    rw [Complex.exp_sub, show exp (Λ s) / exp (Λ (s - T)) / a - 1 = (exp (Λ s) - a * exp (Λ (s - T))) / (a * exp (Λ (s - T))) by field_simp,
      norm_div, norm_mul, div_lt_iff₀ (by positivity)]
    refine h6.trans_lt ?_
    have : 0 < ‖a‖ := norm_pos_iff.2 ha0
    calc η / 2 * ‖exp (Λ (s - T))‖ < η * ‖exp (Λ (s - T))‖ := by nlinarith
      _ ≤ η * (‖a‖ * ‖exp (Λ (s - T))‖) := by gcongr; nlinarith
  -- one period of the ray moves continuously
  have hmid : ∀ᶠ c' in 𝓝 c, ∀ s ∈ Icc (s₀ - T) s₀, ‖(rayF c' θ (s : ℂ) - ζ c') / (rayF c θ (s : ℂ) - ζ c) - 1‖ < η := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have h0 : rayF c θ (s : ℂ) - ζ c ≠ 0 := sub_ne_zero.2 (rayF_ne hc hl (exp_ofReal_re_pos s))
    have h1 : ContinuousAt (fun q : ℂ × ℝ => rayF q.1 θ (q.2 : ℂ)) (c, s) := by
      simp only [rayF_ofReal]
      have h2 : Real.exp (green_function c 0) < Real.exp (Real.exp s) := by
        rw [exp_green_zero_of_mem hc]; exact Real.one_lt_exp_iff.2 (Real.exp_pos _)
      exact ContinuousAt.comp (g := fun p : ℂ × ℝ × ℝ => dynRay p.1 p.2.1 p.2.2) (f := fun q : ℂ × ℝ => (q.1, θ, Real.exp (Real.exp q.2)))
        (continuousAt_dynRay (ξ := θ) h2) (by fun_prop)
    have h3 : ContinuousAt (fun q : ℂ × ℝ => ζ q.1) (c, s) := ContinuousAt.comp (g := ζ) (f := Prod.fst) hζ continuousAt_fst
    have h4 : ContinuousAt (fun q : ℂ × ℝ => rayF c θ (q.2 : ℂ)) (c, s) := ((continuous_rayF hc θ).comp continuous_snd).continuousAt
    exact ((((h1.sub h3).div (h4.sub continuousAt_const) h0).sub continuousAt_const).norm).eventually_lt continuousAt_const
      (by simpa [div_self h0] using hη0)
  have hζρ : ∀ᶠ c' in 𝓝 c, ‖ζ c' - ζ c‖ ≤ ρ :=
    ((hζ.sub continuousAt_const).norm.eventually_lt continuousAt_const (by simpa using hρ)).mono fun q hq => hq.le
  obtain ⟨Λ, hΛ, hΛe, hw⟩ := h
  have h9 := turn_near hΛ hη ha0 (hend c hc (by simpa using hδ) (by simpa using hδ') (by simpa using hρ.le) hfix.self_of_nhds hl Λ hΛe) hw
  filter_upwards [hmid, hζρ, hfix, ball_mem_nhds c hδ, ball_mem_nhds c hδ'] with c' h1 h2 h3 h4 h5 hc' w' hl' h'
  rw [mem_ball, dist_eq_norm] at h4 h5
  obtain ⟨Λ', hΛ', hΛe', hw'⟩ := h'
  have h6 := turn_near hΛ' hη ha0 (hend c' hc' h4 h5 h2 h3 hl' Λ' hΛe') hw'
  have h7 := change_near hΛ hΛ' hT0 hη fun s hs => by rw [hΛe, hΛe']; exact h1 s hs
  calc ‖w' - w‖ = ‖-(Λ' s₀ - Λ' (s₀ - T) - w') + ((Λ' s₀ - Λ' (s₀ - T)) - (Λ s₀ - Λ (s₀ - T))) + (Λ s₀ - Λ (s₀ - T) - w)‖ := by congr 1; ring
    _ ≤ 2 * (ε / 7) + 2 * (ε / 7) + 2 * (ε / 7) := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ h7)) h9)
      rwa [norm_neg]
    _ < ε := by linarith

end

end MLC.Quadratic
