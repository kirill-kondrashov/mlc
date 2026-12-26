import Mlc.Research.RayPeriod
import Mlc.Foundations.FDynOneOrbit

/-!
# The rays at a cycle that rotates, and the turn along a cycle

* **`rays_one_orbit`**: let `z` have the exact period `n ≥ 1` for `f_c`, `c ∈ M`, with a multiplier `λ ≠ 1`, `|λ| = 1`, `λ^q = 1`. All rays that land on
  the cycle of `z` and are fixed by `nq` doublings are one orbit of the doubling (Milnor, *Periodic orbits, external rays and the Mandelbrot set*,
  Lemma 2.7). The combinatorial part is `Portrait.one_orbit`.
* **`CycleRoot.iterate`**: the root of unity of the rays is the same at all points of a repelling cycle.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c z x : ℂ} {n : ℕ}

/-! ## The multiplier along a cycle -/

lemma deriv_iterate_ne_zero (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h0 : deriv ((fc c)^[n]) z ≠ 0) (i : ℕ) : deriv ((fc c)^[i]) z ≠ 0 := by
  have h1 : deriv ((fc c)^[n * i]) z ≠ 0 := by
    rw [Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc c n _).hasDerivAt hz i).deriv]; exact pow_ne_zero _ h0
  obtain ⟨k, hk⟩ : ∃ k, n * i = k + i := ⟨n * i - i, by have := Nat.le_mul_of_pos_left i hn; omega⟩
  rw [hk, Function.iterate_add, ((differentiable_iterate_fc c k _).hasDerivAt.comp z (differentiable_iterate_fc c i z).hasDerivAt).deriv] at h1
  exact right_ne_zero_of_mul h1

lemma deriv_iterate_cycle (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (h0 : deriv ((fc c)^[n]) z ≠ 0) (i : ℕ) :
    deriv ((fc c)^[n]) ((fc c)^[i] z) = deriv ((fc c)^[n]) z := by
  have h1 := ((differentiable_iterate_fc c n ((fc c)^[i] z)).hasDerivAt.comp z (differentiable_iterate_fc c i z).hasDerivAt).deriv
  have h2 := ((differentiable_iterate_fc c i ((fc c)^[n] z)).hasDerivAt.comp z (differentiable_iterate_fc c n z).hasDerivAt).deriv
  rw [← Function.iterate_add] at h1 h2
  rw [add_comm, h1, hz, mul_comm] at h2
  exact mul_left_cancel₀ (deriv_iterate_ne_zero hn hz h0 i) h2

lemma iterate_cycle (hz : (fc c)^[n] z = z) (i : ℕ) : (fc c)^[n] ((fc c)^[i] z) = (fc c)^[i] z := by
  rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hz]

/-! ## One orbit of rays -/

/-- Rays that land at one point are not separated by two rays that land at another point. -/
lemma unlinked_of_lands (hc : c ∈ MandelbrotSet) {a b s s' : ℝ} {w w' : ℂ} (hne : w ≠ w') (ha : Lands c a w) (hb : Lands c b w) (hs : Lands c s w')
    (hs' : Lands c s' w') (hba : b < a + 1) (h1 : a < s) (h2 : s < b) : ∃ k : ℤ, a < s' + k ∧ s' + k < b :=
  PtSide.angle hc (h1.trans h2) hba ha hb
    ((isInvBottcher_psiU hc).ptSide_of_landing hba (tendsto_extRay_of_dynRay ha) h1 h2 (tendsto_extRay_of_dynRay hs) hne.symm) hs'

lemma Lands.add_half (hc : c ∈ MandelbrotSet) {t : ℝ} {w : ℂ} (h : Lands c t w) : Lands c (t + 1 / 2) (-w) := by simpa using h.neg hc 0

/-- The rays at a cycle that is not superattracting, fixed by `nq` doublings. -/
theorem rayPortrait_of_cycle (hc : c ∈ MandelbrotSet) (hn : 1 ≤ n) {q : ℕ} (hq : 1 ≤ q) (hz : (fc c)^[n] z = z)
    (hl0 : deriv ((fc c)^[n]) z ≠ 0) :
    RayPortrait (fc c) {w | ∃ i : ℕ, (fc c)^[i] z = w} (fun w => {t : ℝ | (∃ j : ℤ, (2 : ℝ) ^ (n * q) * t = t + j) ∧ Lands c t w}) n (n * q) := by
  have hit : ∀ w ∈ {w | ∃ i : ℕ, (fc c)^[i] z = w}, (fc c)^[n] w = w := by rintro _ ⟨i, rfl⟩; exact iterate_cycle hz i
  have hinj : ∀ w ∈ {w | ∃ i : ℕ, (fc c)^[i] z = w}, ∀ w' ∈ {w | ∃ i : ℕ, (fc c)^[i] z = w}, fc c w = fc c w' → w = w' := fun w hw w' hw' e => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [← hit w hw, ← hit w' hw', Function.iterate_succ_apply, Function.iterate_succ_apply, e]
  have hneg : ∀ w ∈ {w | ∃ i : ℕ, (fc c)^[i] z = w}, ∀ w' ∈ {w | ∃ i : ℕ, (fc c)^[i] z = w}, w ≠ -w' := fun w hw w' hw' e => by
    have h2 := hinj w hw w' hw' (by rw [e, fc_eq, fc_eq]; ring)
    have h3 : w = 0 := by rw [← h2] at e; linear_combination e / 2
    obtain ⟨i, rfl⟩ := hw
    have h4 := deriv_iterate_ne_zero hn hz hl0 (1 + i)
    rw [Function.iterate_add, ((differentiable_iterate_fc c 1 _).hasDerivAt.comp z (differentiable_iterate_fc c i z).hasDerivAt).deriv,
      deriv_iterate_one_fc, h3] at h4
    simp at h4
  have hdbl : ∀ (w : ℂ) (t : ℝ), Lands c t w → Lands c (2 * t) (fc c w) := fun w t ht => by simpa using ht.iterate hc 1
  refine
    { pos := Nat.mul_pos hn hq
      dvd := Dvd.intro q rfl
      maps := ?_
      inj := hinj
      reach := ?_
      iter := hit
      add_int := ?_
      double := ?_
      surj := ?_
      period := fun w t ht => ht.1
      disj := fun w _ w' _ hne t ht ht' => hne (tendsto_nhds_unique ht.2 ht'.2)
      anti := fun w hw w' hw' t ht ht' => hneg w' hw' w hw (tendsto_nhds_unique ht'.2 (ht.2.add_half hc))
      unlinked := fun w _ w' _ hne a ha b hb hba s hs g1 g2 s' hs' => unlinked_of_lands hc hne ha.2 hb.2 hs.2 hs'.2 hba g1 g2
      unlinked_half := fun w hw w' hw' a ha b hb hba s hs g1 g2 s' hs' =>
        unlinked_of_lands hc (hneg w hw w' hw') ha.2 hb.2 (hs.2.add_half hc) (hs'.2.add_half hc) hba g1 g2 }
  · rintro _ ⟨i, rfl⟩; exact ⟨i + 1, Function.iterate_succ_apply' _ _ _⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨j + (n * i - i), ?_⟩
    have := Nat.le_mul_of_pos_left i hn
    rw [← Function.iterate_add_apply, show j + (n * i - i) + i = j + n * i by omega, Function.iterate_add_apply, Function.iterate_mul,
      Function.iterate_fixed hz]
  · rintro w t ⟨⟨j, hj⟩, ht⟩ m
    exact ⟨⟨j + 2 ^ (n * q) * m - m, by push_cast; linear_combination hj⟩, tendsto_dynRay_add_int m rfl ht⟩
  · rintro w - t ⟨⟨j, hj⟩, ht⟩
    exact ⟨⟨2 * j, by push_cast; linear_combination 2 * hj⟩, hdbl w t ht⟩
  · rintro w hw y ⟨⟨j, hj⟩, hy⟩
    obtain ⟨k, hk⟩ : ∃ k, n * q = k + 1 := ⟨n * q - 1, by have := Nat.mul_pos hn hq; omega⟩
    refine ⟨2 ^ k * y, ⟨⟨2 ^ k * j, by push_cast; linear_combination (2 : ℝ) ^ k * hj⟩, ?_⟩, -j, ?_⟩
    · have := hy.iterate hc k
      rwa [← Function.iterate_succ_apply, show k.succ = n * q from hk.symm, Function.iterate_mul, Function.iterate_fixed (hit w hw)] at this
    · rw [hk] at hj; push_cast; linear_combination -hj

theorem portrait_of_indifferent (hc : c ∈ MandelbrotSet) (hn : 1 ≤ n) {q : ℕ} (hq : 1 ≤ q) (hz : (fc c)^[n] z = z)
    (h1 : ‖deriv ((fc c)^[n]) z‖ = 1) (hl : deriv ((fc c)^[n]) z ≠ 1) :
    Portrait (fc c) {w | ∃ i : ℕ, (fc c)^[i] z = w} (fun w => {t : ℝ | (∃ j : ℤ, (2 : ℝ) ^ (n * q) * t = t + j) ∧ Lands c t w}) n (n * q) := by
  have hl0 : deriv ((fc c)^[n]) z ≠ 0 := norm_pos_iff.1 (by rw [h1]; exact one_pos)
  refine ⟨rayPortrait_of_cycle hc hn hq hz hl0, ?_⟩
  rintro _ ⟨i, rfl⟩ t ⟨-, ht⟩ j hj
  refine hl ?_
  rw [← deriv_iterate_cycle hn hz hl0 i]
  exact dynRay_deriv_eq_one hc hn hj ht (iterate_cycle hz i) (by rw [deriv_iterate_cycle hn hz hl0, h1])

/-- **The rays at an indifferent cycle that rotates are one orbit of the doubling.** -/
theorem rays_one_orbit (hc : c ∈ MandelbrotSet) (hn : 1 ≤ n) {q : ℕ} (hq : 1 ≤ q) (hz : (fc c)^[n] z = z) (h1 : ‖deriv ((fc c)^[n]) z‖ = 1)
    (hl : deriv ((fc c)^[n]) z ≠ 1) {i i' : ℕ} {θ φ : ℝ} (hθ : ∃ j : ℤ, (2 : ℝ) ^ (n * q) * θ = θ + j) (hφ : ∃ j : ℤ, (2 : ℝ) ^ (n * q) * φ = φ + j)
    (h2 : Lands c θ ((fc c)^[i] z)) (h3 : Lands c φ ((fc c)^[i'] z)) : ∃ (j : ℕ) (m : ℤ), φ = 2 ^ j * θ + m :=
  (portrait_of_indifferent hc hn hq hz h1 hl).one_orbit ⟨i, rfl⟩ ⟨i', rfl⟩ ⟨hθ, h2⟩ ⟨hφ, h3⟩

/-! ## The root of unity along a cycle -/

/-- The turn of the image of a ray. -/
lemma RayTurn.iterate (hc : c ∈ MandelbrotSet) {θ T : ℝ} {w : ℂ} (hl : Lands c θ z) (h : RayTurn c z θ T w) (hT : 0 ≤ T) {i : ℕ}
    (h0 : deriv ((fc c)^[i]) z ≠ 0) : RayTurn c ((fc c)^[i] z) (2 ^ i * θ) T w := by
  obtain ⟨r, hr, hinj⟩ : ∃ r > 0, InjOn (fun x => (fc c)^[i] x - (fc c)^[i] z) (ball z r) := by
    have h1 := ((differentiable_iterate_fc c i).analyticAt z).hasStrictDerivAt
    obtain ⟨r, hr, H⟩ := Metric.eventually_nhds_iff_ball.1 (h1.hasStrictFDerivAt_equiv h0).eventually_left_inverse
    exact ⟨r, hr, fun a ha b hb e => by rw [← H a ha, ← H b hb, sub_left_injective e]⟩
  obtain ⟨κ, r', hr', -, hκ, hφκ⟩ := exists_log_factor hr ((differentiable_iterate_fc c i).sub_const _).differentiableOn hinj (sub_self _)
  obtain ⟨Λ, hΛ, hΛe, hw⟩ := h
  obtain ⟨Λ', hΛ', hΛe'⟩ := exists_rayLog hc (hl.iterate hc i)
  set S := (i : ℝ) * Real.log 2 with hS
  have hF := tendsto_rayF hl
  have hsh : ∀ a : ℝ, Tendsto (fun s : ℝ => s + a) atBot atBot := fun a => tendsto_atBot_add_const_right _ a tendsto_id
  obtain ⟨X, hX⟩ := eventually_atBot.1 ((hF.comp (hsh (-S))).eventually (ball_mem_nhds z hr'))
  have hcont : ContinuousOn (fun s : ℝ => Λ (s + -S) + κ (rayF c θ ((s + -S : ℝ) : ℂ))) (Iic X) :=
    (hΛ.comp (by fun_prop)).continuousOn.add (hκ.comp ((continuous_rayF hc θ).comp (by fun_prop)).continuousOn fun s hs => hX s hs)
  have hval : ∀ s ≤ X, exp (Λ (s + -S) + κ (rayF c θ ((s + -S : ℝ) : ℂ))) = exp (Λ' s) := fun s hs => by
    have h4 : (fc c)^[i] (rayF c θ ((s + -S : ℝ) : ℂ)) - (fc c)^[i] z = _ := hφκ _ (hX s hs)
    rw [Complex.exp_add, hΛe, ← h4, hΛe', iterate_rayF_add hc, ← hS, neg_add_cancel_right]
  have key : ∀ s ≤ X, ∀ t ≤ X, Λ' s - (Λ (s + -S) + κ (rayF c θ ((s + -S : ℝ) : ℂ))) = Λ' t - (Λ (t + -S) + κ (rayF c θ ((t + -S : ℝ) : ℂ))) :=
    fun s hs t ht => MLC.Foundations.Wind.eq_of_exp_eq_const (w := 1)
      (f := fun s : ℝ => Λ' s - (Λ (s + -S) + κ (rayF c θ ((s + -S : ℝ) : ℂ)))) isPreconnected_Iic (hΛ'.continuousOn.sub hcont)
      (fun s hs => by rw [Complex.exp_sub, hval s hs, div_self (Complex.exp_ne_zero _)]) hs ht
  refine ⟨Λ', hΛ', hΛe', ?_⟩
  have hκz : Tendsto (fun s : ℝ => κ (rayF c θ s)) atBot (𝓝 (κ z)) :=
    ((hκ.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).tendsto).comp hF
  have h2 := (hw.comp (hsh (-S))).add ((hκz.comp (hsh (-S))).sub (hκz.comp (hsh (-S - T))))
  rw [sub_self, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_le_atBot X] with s hs
  have h3 := key s hs (s - T) (by linarith)
  simp only [Function.comp_apply]
  rw [show s + (-S - T) = s - T + -S by ring, show s + -S - T = s - T + -S by ring]
  linear_combination -h3

/-- **The root of unity is the same at all points of the cycle.** -/
lemma CycleRoot.iterate (hc : c ∈ MandelbrotSet) (hz : (fc c)^[n] z = z) (hrep : 1 < ‖deriv ((fc c)^[n]) z‖) (hx : CycleRoot c z n x) (i : ℕ) :
    CycleRoot c ((fc c)^[i] z) n x := by
  have hn := one_le_of_repelling hrep
  have h0 : deriv ((fc c)^[n]) z ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨θ, m, w, hm, ⟨j, hj⟩, hmin, hl, hw, rfl⟩ := hx
  refine ⟨2 ^ i * θ, m, w, hm, ⟨2 ^ i * j, by push_cast; linear_combination (2 : ℝ) ^ i * hj⟩, fun k ⟨l, hk⟩ => hmin k ?_, hl.iterate hc i,
    hw.iterate hc hl (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) (deriv_iterate_ne_zero hn hz h0 i), by
    rw [deriv_iterate_cycle hn hz h0]⟩
  -- double on to a full number of periods
  obtain ⟨a, ha⟩ := exists_period_mul ⟨j, hj⟩ i
  have h1 := Nat.le_mul_of_pos_left i (Nat.mul_pos hn hm)
  refine ⟨2 ^ (n * m * i - i) * l + a - 2 ^ k * a, ?_⟩
  have e : (2 : ℝ) ^ (n * m * i) = 2 ^ (n * m * i - i) * 2 ^ i := by rw [← pow_add]; congr 1; omega
  rw [e] at ha
  push_cast
  linear_combination (2 : ℝ) ^ (n * m * i - i) * hk + (1 - (2 : ℝ) ^ k) * ha

end

end MLC.Quadratic
