import Mlc.Research.SatelliteRoot
import Mlc.Foundations.FDynThreeOrbits

/-!
# Two rays at a point near a cycle with the multiplier `1`

Let `z₀` have the exact period `n` for `f_{c₀}`, with the multiplier `1` over `n` (the root of a primitive component of `M`), and let two different rays
`θ`, `θ'` of the exact period `n` land at `z₀`.

* **`parabolic_rays`**: every ray fixed by `n` doublings that lands on the cycle of `z₀` is in the orbit of `θ` or of `θ'` (Milnor, *Periodic orbits,
  external rays and the Mandelbrot set*, <https://arxiv.org/abs/math/9905169>, Lemma 2.7). The combinatorial part is `GapPortrait.two_orbits`.
* **`eventually_near_cycle`**: if `θ`, `θ'` land together at a point `w` for `f_c`, `c ∈ M`, then `w` is near the cycle of `z₀` for `c` near `c₀`.
* **`eventually_not_cycleRoot_one`**: if `θ`, `θ'` land together at `w` for `f_c`, `c ∈ M` near `c₀`, a repelling point `y` of `f_c^n` near `z₀` that
  is not on the cycle of `w` does not have the root of unity `1`.

Proof of the second one. Otherwise there is a limit `p` of such points `w`, and `p` is not on the cycle of `z₀`. The multiplier of `p` over `n` is not of
modulus `≤ 1`: the ray `θ` has the exact period `n`, so the multiplier of `w` is near `1` if its modulus is near `1`, and `z₀` is on the only parabolic
cycle. So `p` is repelling and a periodic ray `φ` lands there (Douady, Yoccoz). This is stable, so `θ`, `θ'`, `φ` land together at `w` for `c` near `c₀`.
Then `φ` has the period `n` too (`period_of_lands`), and `φ` is in the orbit of `θ`, or equal to `θ'` (`three_rays`). For `c₀` this is false, as `φ` does
not land on the cycle of `z₀`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ z z₀ w : ℂ} {n : ℕ} {θ θ' φ : ℝ}

/-! ## The rays at one repelling point -/

lemma norm_deriv_iterate_mul (hz : (fc c)^[n] z = z) (k : ℕ) : deriv ((fc c)^[n * k]) z = deriv ((fc c)^[n]) z ^ k := by
  rw [Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc c n _).hasDerivAt hz k).deriv]

/-- **All periodic rays at a repelling point have the same period**: if one ray at `z` is fixed by `n` doublings, so are all. -/
theorem period_of_lands (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖)
    (hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j) (hl : Lands c θ z) {Q : ℕ} (hQ : 1 ≤ Q) (hφ : ∃ j : ℤ, (2 : ℝ) ^ Q * φ = φ + j) (hl' : Lands c φ z) :
    ∃ j : ℤ, (2 : ℝ) ^ n * φ = φ + j := by
  have hn := one_le_of_repelling hrep
  set m := Function.minimalPeriod (fc c) z with hm
  obtain ⟨k, hk⟩ : m ∣ n := Function.IsPeriodicPt.minimalPeriod_dvd hz
  have hzm : (fc c)^[m] z = z := Function.iterate_minimalPeriod
  have hrepm : 1 < ‖deriv ((fc c)^[m]) z‖ := by
    rw [hk, norm_deriv_iterate_mul hzm, norm_pow] at hrep
    by_contra h
    exact absurd hrep (not_lt.2 (pow_le_one₀ (norm_nonneg _) (not_lt.1 h)))
  -- the exact periods
  have hex : ∀ {ϑ : ℝ} {P : ℕ}, 1 ≤ P → (∃ j : ℤ, (2 : ℝ) ^ P * ϑ = ϑ + j) → Lands c ϑ z → ∃ a, 1 ≤ a ∧ (∃ j : ℤ, (2 : ℝ) ^ (m * a) * ϑ = ϑ + j) ∧
      ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * ϑ = ϑ + j) → m * a ∣ i := fun {ϑ P} hP hper hlϑ => by
    obtain ⟨q, hq, ⟨j, hj⟩, hd⟩ := exists_exact_period hP hper
    obtain ⟨a, rfl⟩ : m ∣ q := Function.IsPeriodicPt.minimalPeriod_dvd (iterate_fixed_of_landing hc hj hlϑ)
    exact ⟨a, Nat.pos_of_ne_zero (by rintro rfl; simp at hq), ⟨j, hj⟩, hd⟩
  obtain ⟨a, ha, h1, h2⟩ := hex hn hθ hl
  obtain ⟨b, hb, h3, h4⟩ := hex hQ hφ hl'
  obtain ⟨u, hu, -⟩ := exists_rayTurn hc ha hzm hrepm h1 h2 hl
  obtain ⟨v, hv, -⟩ := exists_rayTurn hc hb hzm hrepm h3 h4 hl'
  have r1 : CycleRoot c z m _ := ⟨θ, a, u, ha, h1, h2, hl, hu, rfl⟩
  have r2 : CycleRoot c z m _ := ⟨φ, b, v, hb, h3, h4, hl', hv, rfl⟩
  have h5 := (rayTurn_spec hc hzm hrepm ha h1 h2 hl hu).1
  rw [r1.unique hc hzm hrepm r2] at h5
  have h6 := ray_period_of_pow_eq_one hc hzm hrepm hb h3 h4 hl' hv h5
  obtain ⟨d, hd⟩ := h2 n hθ
  rw [hd]; exact exists_period_mul h6 d

/-- **Three rays at a repelling point**: let `θ` have the exact period `n`. If `θ`, `θ'`, `φ` land together, `φ` is in the orbit of `θ`, or two of the
rays are equal. -/
theorem three_rays (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) (hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j)
    (hex : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n ∣ i) (hθ' : ∃ j : ℤ, (2 : ℝ) ^ n * θ' = θ' + j) (hφ : ∃ j : ℤ, (2 : ℝ) ^ n * φ = φ + j)
    (h₁ : Lands c θ z) (h₂ : Lands c θ' z) (h₃ : Lands c φ z) :
    (∃ (j : ℕ) (m : ℤ), φ = 2 ^ j * θ + m) ∨ (∃ m : ℤ, θ' = θ + m) ∨ ∃ m : ℤ, φ = θ' + m := by
  have hn := one_le_of_repelling hrep
  set m := Function.minimalPeriod (fc c) z with hm
  obtain ⟨k, hk⟩ : m ∣ n := Function.IsPeriodicPt.minimalPeriod_dvd hz
  have hzm : (fc c)^[m] z = z := Function.iterate_minimalPeriod
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro h; rw [h, zero_mul] at hk; omega)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hk; omega)
  have hrepm : 1 < ‖deriv ((fc c)^[m]) z‖ := by
    rw [hk, norm_deriv_iterate_mul hzm, norm_pow] at hrep
    by_contra h
    exact absurd hrep (not_lt.2 (pow_le_one₀ (norm_nonneg _) (not_lt.1 h)))
  have hl0 : deriv ((fc c)^[m]) z ≠ 0 := norm_pos_iff.1 (by linarith)
  have P := rayPortrait_of_cycle hc hm1 hk1 hzm hl0
  rw [← hk] at P
  have hzS : z ∈ {w | ∃ i : ℕ, (fc c)^[i] z = w} := ⟨0, rfl⟩
  by_cases hmn : m = n
  · rw [hmn] at P
    rcases P.two_angles hzS (fun i hi => hmn ▸ Function.IsPeriodicPt.minimalPeriod_dvd hi) (θ₁ := θ) (θ₂ := θ') (θ₃ := φ) ⟨hθ, h₁⟩ ⟨hθ', h₂⟩
      ⟨hφ, h₃⟩ with e | ⟨l, e⟩ | e
    · exact Or.inr (Or.inl e)
    · exact Or.inl ⟨0, l, by rw [e]; ring⟩
    · exact Or.inr (Or.inr e)
  -- the rays rotate
  refine Or.inl (Portrait.one_orbit (f := fc c) ⟨P, ?_⟩ hzS hzS ⟨hθ, h₁⟩ ⟨hφ, h₃⟩)
  rintro _ ⟨i, rfl⟩ t ⟨-, ht⟩ j hj
  have h4 := period_of_lands hc (iterate_cycle hzm i) (by rw [deriv_iterate_cycle hm1 hzm hl0]; exact hrepm) ⟨j, hj⟩ ht hn
    (φ := 2 ^ i * θ) (by obtain ⟨l, hl⟩ := hθ; exact ⟨2 ^ i * l, by push_cast; linear_combination (2 : ℝ) ^ i * hl⟩) (h₁.iterate hc i)
  -- double on to a full number of periods
  obtain ⟨l, hl⟩ := h4
  obtain ⟨a, ha⟩ := exists_period_mul hθ i
  have h1 := Nat.le_mul_of_pos_left i hn
  have h5 : ∃ j : ℤ, (2 : ℝ) ^ m * θ = θ + j := by
    refine ⟨2 ^ (n * i - i) * l + a - 2 ^ m * a, ?_⟩
    have e : (2 : ℝ) ^ (n * i) = 2 ^ (n * i - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
    rw [e] at ha
    push_cast
    linear_combination (2 : ℝ) ^ (n * i - i) * hl + (1 - (2 : ℝ) ^ m) * ha
  exact hmn (Nat.dvd_antisymm ⟨k, hk⟩ (hex m h5))

/-! ## The rays at the parabolic cycle -/

/-- **The rays at a cycle with the multiplier `1`**: they are in the orbits of two rays that land at one point. -/
theorem parabolic_rays (hc : c₀ ∈ MandelbrotSet) (hn : 1 ≤ n) (hmin : Function.minimalPeriod (fc c₀) z₀ = n) (hd : deriv ((fc c₀)^[n]) z₀ = 1)
    (hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j) (hθ' : ∃ j : ℤ, (2 : ℝ) ^ n * θ' = θ' + j) (hne : ∀ m : ℤ, θ' ≠ θ + m) (h₁ : Lands c₀ θ z₀)
    (h₂ : Lands c₀ θ' z₀) (hφ : ∃ j : ℤ, (2 : ℝ) ^ n * φ = φ + j) {e : ℕ} (h₃ : Lands c₀ φ ((fc c₀)^[e] z₀)) :
    (∃ (j : ℕ) (m : ℤ), φ = 2 ^ j * θ + m) ∨ ∃ (j : ℕ) (m : ℤ), φ = 2 ^ j * θ' + m := by
  have hz : (fc c₀)^[n] z₀ = z₀ := by rw [← hmin]; exact Function.iterate_minimalPeriod
  have P := rayPortrait_of_cycle hc hn le_rfl hz (by rw [hd]; exact one_ne_zero)
  rw [mul_one] at P
  have hzS : z₀ ∈ {w | ∃ i : ℕ, (fc c₀)^[i] z₀ = w} := ⟨0, rfl⟩
  rcases (P.gapPortrait hzS (θ := θ) (θ' := θ') ⟨hθ, h₁⟩ ⟨hθ', h₂⟩ hne).two_orbits hzS hzS ⟨e, rfl⟩ (θ₁ := θ) (θ₂ := θ') (θ₃ := φ) ⟨hθ, h₁⟩ ⟨hθ', h₂⟩
    ⟨hφ, h₃⟩ with ⟨j, m, e⟩ | h | h
  · -- one orbit at one point: the angles are equal
    exfalso
    have h4 : (fc c₀)^[j] z₀ = z₀ := tendsto_nhds_unique (tendsto_dynRay_add_int m e (h₁.iterate hc j)) h₂
    obtain ⟨i, rfl⟩ : n ∣ j := by rw [← hmin]; exact Function.IsPeriodicPt.minimalPeriod_dvd h4
    obtain ⟨l, hl⟩ := exists_period_mul hθ i
    exact hne (l + m) (by rw [e, hl]; push_cast; ring)
  · exact Or.inl h
  · exact Or.inr h

/-! ## The place of the common landing point -/

/-- `θ`, `θ'` do not land together near a point that is not on the cycle of `z₀`. -/
lemma eventually_not_both_near (hc₀ : c₀ ∈ MandelbrotSet) (hn : 1 ≤ n) (hz : (fc c₀)^[n] z₀ = z₀) (hd : deriv ((fc c₀)^[n]) z₀ = 1)
    (hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j) (hex : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n ∣ i)
    (hθ' : ∃ j : ℤ, (2 : ℝ) ^ n * θ' = θ' + j) (hne : ∀ m : ℤ, θ' ≠ θ + m) (h₁ : Lands c₀ θ z₀) (h₂ : Lands c₀ θ' z₀) {p : ℂ}
    (hp : ∀ i : ℕ, (fc c₀)^[i] z₀ ≠ p) : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, p), q.1 ∈ MandelbrotSet → Lands q.1 θ q.2 → ¬ Lands q.1 θ' q.2 := by
  obtain ⟨j, hj⟩ := id hθ
  have hD : ContinuousAt (fun q : ℂ × ℂ => deriv ((fc q.1)^[n]) q.2) (c₀, p) := by
    have e : (fun q : ℂ × ℂ => deriv ((fc q.1)^[n]) q.2) = iterDeriv n := funext fun q => MLC.Foundations.Form.deriv_iterate_fc _ _ _
    rw [e]; exact (continuous_iterDeriv n).continuousAt
  by_cases hfix : (fc c₀)^[n] p = p
  swap
  · filter_upwards [((continuous_iterate_joint n).sub continuous_snd).continuousAt.eventually_ne (sub_ne_zero.2 hfix)] with q h1 hq h2 _
    exact h1 (sub_eq_zero.2 (iterate_fixed_of_landing hq hj h2))
  have hd1 : deriv ((fc c₀)^[n]) p ≠ 1 := fun h => by
    obtain ⟨e, he⟩ := parabolic_same_cycle hn hz hd hfix h
    exact hp e he
  rcases le_or_gt ‖deriv ((fc c₀)^[n]) p‖ 1 with hle | hrep
  · -- the multiplier at `w` would be near `1`
    have hR : ContinuousAt (fun q : ℂ × ℂ => rootRadius n (deriv ((fc q.1)^[n]) q.2)) (c₀, p) :=
      Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul ((continuousAt_const.max hD.norm).log (by positivity)))
    have hR0 : rootRadius n (deriv ((fc c₀)^[n]) p) = 0 := by simp [rootRadius, max_eq_left hle]
    have h3 : 0 < ‖1 - deriv ((fc c₀)^[n]) p‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hd1))
    filter_upwards [hR.eventually_lt continuousAt_const (by rw [hR0]; exact one_pos),
      (continuousAt_const.mul hR).eventually_lt (continuousAt_const.sub hD).norm (by simpa [hR0] using h3)] with q h4 h5 hq h6 _
    replace h5 : 2 * rootRadius n (deriv ((fc q.1)^[n]) q.2) < ‖1 - deriv ((fc q.1)^[n]) q.2‖ := h5
    have hfixq := iterate_fixed_of_landing hq hj h6
    obtain ⟨x, hx, hxf, hge⟩ := dynRay_lands_periodic hq hn hj
    obtain rfl := tendsto_nhds_unique hx h6
    have h7 : 0 ≤ rootRadius n (deriv ((fc q.1)^[n]) q.2) := Real.sqrt_nonneg _
    rcases hge.lt_or_eq with h8 | h8
    · have hex' : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n * 1 ∣ i := by simpa using hex
      obtain ⟨u, hu, -⟩ := exists_rayTurn hq (m := 1) le_rfl hfixq h8 (by simpa using hθ) hex' h6
      have r1 : CycleRoot q.1 q.2 n _ := ⟨θ, 1, u, le_rfl, by simpa using hθ, hex', h6, hu, rfl⟩
      have h9 := (rayTurn_spec hq hfixq h8 le_rfl (by simpa using hθ) hex' h6 hu).1
      rw [pow_one] at h9
      rw [h9] at r1
      exact absurd (r1.norm_sub_le hq hfixq h8 h4.le) (not_le.2 h5)
    · rw [dynRay_deriv_eq_one hq hn hj h6 hfixq h8.symm, sub_self, norm_zero] at h5
      rw [dynRay_deriv_eq_one hq hn hj h6 hfixq h8.symm] at h7
      linarith
  · -- a third ray
    obtain ⟨φ, Q, hQ, hφ, hlφ⟩ := exists_ray_lands_of_repelling hc₀ hfix hrep
    obtain ⟨ζ, hζ0, hζa, hζf⟩ := exists_cycle_continuation hfix hd1
    obtain ⟨ρ, hρ, huniq⟩ := eventually_unique_fixed hd1
    have hnQ : 1 ≤ n * Q := Nat.mul_pos hn hQ
    have hland := lands_eventually hc₀ hζa.continuousAt hnQ (θ := φ) (by rw [mul_comm n Q]; exact exists_period_mul hφ n)
      (by rw [hζ0, norm_deriv_iterate_mul hfix, norm_pow]; exact one_lt_pow₀ hrep (by omega))
      (hζf.mono fun c h => by rw [Function.iterate_mul]; exact Function.iterate_fixed h Q) (by rw [hζ0]; exact hlφ)
    have hζρ : ∀ᶠ c in 𝓝 c₀, ‖ζ c - p‖ < ρ :=
      (hζa.continuousAt.sub (continuousAt_const (y := p))).norm.eventually_lt continuousAt_const (by simpa [hζ0] using hρ)
    have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, p), ‖q.2 - p‖ < ρ :=
      ((continuous_snd.sub continuous_const).norm.continuousAt).eventually_lt continuousAt_const (by simpa using hρ)
    filter_upwards [(continuous_fst.tendsto (c₀, p)).eventually (huniq.and (hland.and (hζρ.and hζf))), h3,
      continuousAt_const.eventually_lt hD.norm hrep] with q ⟨a1, a2, a3, a4⟩ a5 a6 hq h6 h7
    have hfixq := iterate_fixed_of_landing hq hj h6
    have h8 : Lands q.1 φ q.2 := by rw [a1 _ _ a5.le a3.le hfixq a4]; exact a2 hq
    have hφn := period_of_lands hq hfixq a6 hθ h6 hQ hφ h8
    rcases three_rays hq hfixq a6 hθ hex hθ' hφn h6 h7 h8 with ⟨i, m, e⟩ | ⟨m, e⟩ | ⟨m, e⟩
    · exact hp i (tendsto_nhds_unique (tendsto_dynRay_add_int m e (h₁.iterate hc₀ i)) hlφ)
    · exact hne m e
    · exact hp 0 (tendsto_nhds_unique (tendsto_dynRay_add_int m e h₂) hlφ)

/-- **The place of the common landing point**: it is near the cycle of `z₀`. -/
theorem eventually_near_cycle (hc₀ : c₀ ∈ MandelbrotSet) (hn : 1 ≤ n) (hz : (fc c₀)^[n] z₀ = z₀) (hd : deriv ((fc c₀)^[n]) z₀ = 1)
    (hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j) (hex : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n ∣ i)
    (hθ' : ∃ j : ℤ, (2 : ℝ) ^ n * θ' = θ' + j) (hne : ∀ m : ℤ, θ' ≠ θ + m) (h₁ : Lands c₀ θ z₀) (h₂ : Lands c₀ θ' z₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet → ∀ w, Lands c θ w → Lands c θ' w → ∃ i : ℕ, ‖w - (fc c₀)^[i] z₀‖ < ε := by
  have hK : IsCompact (closedBall (0 : ℂ) 3 \ ⋃ i : ℕ, ball ((fc c₀)^[i] z₀) ε) :=
    (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)
  filter_upwards [hK.eventually_forall_of_forall_eventually (x₀ := c₀) (P := fun c w => c ∈ MandelbrotSet → Lands c θ w → ¬ Lands c θ' w)
    fun p hp => eventually_not_both_near hc₀ hn hz hd hθ hex hθ' hne h₁ h₂ fun i hi => hp.2 (mem_iUnion.2 ⟨i, by rw [hi]; exact mem_ball_self hε⟩)]
    with c H hc w hw hw'
  by_contra hno
  push Not at hno
  refine H w ⟨?_, fun h => ?_⟩ hc hw hw'
  · have h1 : ‖w‖ ≤ R c := norm_orbit_le_R_of_mem_K (landing_mem_K hc hw) 0
    have h2 : ‖c‖ ≤ 2 := by simpa using mandelbrot_subset_closedBall hc
    have h3 : R c ≤ 3 := max_le (by norm_num) (by linarith)
    simpa using h1.trans h3
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact absurd (by rwa [mem_ball, dist_eq_norm] at hi) (not_lt.2 (hno i))

/-- **A cycle near `z₀` on which `θ`, `θ'` do not land is not repelling with the root of unity `1`.** -/
theorem eventually_not_cycleRoot_one (hc₀ : c₀ ∈ MandelbrotSet) (hn : 1 ≤ n) (hmin : Function.minimalPeriod (fc c₀) z₀ = n)
    (hd : deriv ((fc c₀)^[n]) z₀ = 1) (hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j) (hθ' : ∃ j : ℤ, (2 : ℝ) ^ n * θ' = θ' + j)
    (hne : ∀ m : ℤ, θ' ≠ θ + m) (h₁ : Lands c₀ θ z₀) (h₂ : Lands c₀ θ' z₀) :
    ∃ ε > 0, ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet → ∀ w, Lands c θ w → Lands c θ' w → ∀ y, ‖y - z₀‖ < ε → (∀ i : ℕ, (fc c)^[i] w ≠ y) →
      (fc c)^[n] y = y → 1 < ‖deriv ((fc c)^[n]) y‖ → ¬ CycleRoot c y n 1 := by
  have hz : (fc c₀)^[n] z₀ = z₀ := by rw [← hmin]; exact Function.iterate_minimalPeriod
  have hray : ∀ φ : ℝ, (∃ j : ℤ, (2 : ℝ) ^ n * φ = φ + j) → ∃ ε > 0, ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet → ∀ w, Lands c θ w → Lands c θ' w →
      ∀ y, ‖y - z₀‖ < ε → (∀ i : ℕ, (fc c)^[i] w ≠ y) → ¬ Lands c φ y := fun φ hφ => by
    obtain ⟨j, hj⟩ := id hφ
    obtain ⟨p, hp, hfix, hge⟩ := dynRay_lands_periodic hc₀ hn hj
    rcases hge.lt_or_eq with h | h
    · obtain ⟨ε, hε, H⟩ := eventually_not_lands_near (z₀ := z₀) hc₀ hn hφ (by rintro rfl; rw [hd, norm_one] at h; exact lt_irrefl _ h) hp h
      exact ⟨ε, hε, H.mono fun c h3 hc _ _ _ y hy _ hl => absurd hy (not_lt.2 (h3 hc y hl))⟩
    · obtain ⟨e, rfl⟩ := parabolic_same_cycle hn hz hd hfix (dynRay_deriv_eq_one hc₀ hn hj hp hfix h.symm)
      refine ⟨1, one_pos, Eventually.of_forall fun c hc w hw hw' y _ hy hl => ?_⟩
      rcases parabolic_rays hc₀ hn hmin hd hθ hθ' hne h₁ h₂ hφ hp with ⟨i, m, e⟩ | ⟨i, m, e⟩
      · exact hy i (tendsto_nhds_unique (tendsto_dynRay_add_int m e (hw.iterate hc i)) hl)
      · exact hy i (tendsto_nhds_unique (tendsto_dynRay_add_int m e (hw'.iterate hc i)) hl)
  have h1 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
  have h2 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  have h3 : ∀ i : ℕ, ∃ j : ℤ, (2 : ℝ) ^ n * ((i : ℝ) / (2 ^ n - 1)) = (i : ℝ) / (2 ^ n - 1) + j := fun i => ⟨i, by push_cast; field_simp; ring⟩
  choose ε hε H using fun i : ℕ => hray _ (h3 i)
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ > 0, ∀ i ∈ Finset.range (2 ^ n), δ ≤ ε i := by
    refine ⟨(Finset.range (2 ^ n)).inf' ⟨0, by simp⟩ ε, (Finset.lt_inf'_iff _).2 fun i _ => hε i, fun i hi => Finset.inf'_le _ hi⟩
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [(Filter.eventually_all_finset (Finset.range (2 ^ n))).2 fun i _ => H i] with c h4 hc w hw hw' y hy hyw hfix hrep hx
  obtain ⟨φ, hφ, hl⟩ := hx.exists_ray hc hfix hrep (q := 1) (one_pow 1)
  rw [mul_one] at hφ
  obtain ⟨i, hi, m, e⟩ := exists_fin_angle hn hφ
  exact h4 i hi hc w hw hw' y (hy.trans_le (hδε i hi)) hyw (by rw [e]; exact tendsto_dynRay_add_int m rfl hl)

end

end MLC.Quadratic
