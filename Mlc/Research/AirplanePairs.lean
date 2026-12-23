import Mlc.Research.WakePullback
import Mlc.Research.SeventhsInWake
import Mlc.Research.TipWakes

/-!
# The parameter rays at `-7/4`, the root of the primitive component of period `3`

Put `a_k = 3/7 - 1/(84 · 8^k)` and `b_k = 4/7 + 1/(84 · 8^k)` (`airA`, `airB`), so that `(a_0, b_0) = (5/12, 7/12)`, `a_k ↗ 3/7`, `b_k ↘ 4/7`.

* `airplane_rays`: **the parameter rays `3/7`, `4/7` land at `-7/4`.**
* `exists_airplane_nest`: **the parameter rays `a_k`, `b_k` land together at `x_k`**, for all `k`; the wakes `W_k` decrease, they contain `-7/4`
  and the wake of `3/7`, `4/7`; and for every `c ∈ M` in all the wakes `W_k` the dynamical rays `3/7`, `4/7` land together, if they land at
  repelling points.

The pull-backs are `PairPull.exists_wakeNest` and `WakeNest.periodic_land_together`; the base is the wake of `5/12`, `7/12`, where the rays
`1/3`, `2/3` land together at a repelling fixed point (`exists_tipWake_two`). The points `x_k` are algebraic integers, so they are not `-7/4`.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- The angles `a_k = 3/7 - 1/(84 · 8^k)`. -/
def airA (k : ℕ) : ℝ := 3 / 7 - 1 / (84 * 8 ^ k)

/-- The angles `b_k = 4/7 + 1/(84 · 8^k)`. -/
def airB (k : ℕ) : ℝ := 4 / 7 + 1 / (84 * 8 ^ k)

lemma airA_zero : airA 0 = 5 / 12 := by norm_num [airA]

lemma airB_zero : airB 0 = 7 / 12 := by norm_num [airB]

lemma airA_lt (k : ℕ) : airA k < 3 / 7 := by
  have : (0 : ℝ) < 1 / (84 * 8 ^ k) := by positivity
  unfold airA; linarith

lemma lt_airB (k : ℕ) : 4 / 7 < airB k := by
  have : (0 : ℝ) < 1 / (84 * 8 ^ k) := by positivity
  unfold airB; linarith

lemma offSector_five_twelfths : OffSector (5 / 12) (7 / 12) := by
  -- `2^j · t + 12 l = 6` is impossible for `t = 5, 7`, modulo `3`
  have key : ∀ (t : ℤ), ¬ (3 : ℤ) ∣ t → ∀ (j : ℕ) (l : ℤ), ¬ ((5 / 12 : ℝ) < 2 ^ j * (t / 12) + l ∧ (2 : ℝ) ^ j * (t / 12) + l < 7 / 12) := by
    rintro t ht j l ⟨h1, h2⟩
    have e1 : (5 : ℝ) < ((2 ^ j * t + 12 * l : ℤ) : ℝ) := by push_cast; linarith
    have e2 : ((2 ^ j * t + 12 * l : ℤ) : ℝ) < 7 := by push_cast; linarith
    have e1 : 5 < 2 ^ j * t + 12 * l := by exact_mod_cast e1
    have e2 : 2 ^ j * t + 12 * l < 7 := by exact_mod_cast e2
    have h3 : (3 : ℤ) ∣ 2 ^ j * t := ⟨2 - 4 * l, by omega⟩
    rcases Int.prime_three.dvd_or_dvd h3 with h | h
    · have := Int.prime_three.dvd_of_dvd_pow h
      omega
    · exact ht h
  exact fun j l => ⟨by simpa using key 5 (by norm_num) j l, by simpa using key 7 (by norm_num) j l⟩

theorem airplane_pull : PairPull 3 2 2 airA airB 3 where
  hn := by norm_num
  hq := by norm_num
  lt := by norm_num [airA, airB]
  len := by norm_num [airA, airB]
  left := by norm_num [airA]
  right := by norm_num [airB]
  rec_left k := by unfold airA; rw [pow_succ]; field_simp; push_cast; ring
  rec_right k := by unfold airB; rw [pow_succ]; field_simp; push_cast; ring
  per₁ := ⟨5, by norm_num [airA]⟩
  per₂ := ⟨7, by norm_num [airB]⟩
  out i h1 h2 := by
    interval_cases i
    · exact ⟨1, by norm_num [airA, airB], by norm_num [airA, airB]⟩
    · exact ⟨2, by norm_num [airA, airB], by norm_num [airA, airB]⟩
  off := by rw [airA_zero, airB_zero]; exact offSector_five_twelfths

lemma ThirdsAt.tailLands {z : ℂ} (h : ThirdsAt c z) : TailLands c (airA 0) (airB 0) 2 2 := by
  rw [airA_zero, airB_zero]
  exact ⟨z, tendsto_dynRay_add_int 1 (by norm_num) h.2.1, tendsto_dynRay_add_int 2 (by norm_num) h.1, h.2.2.2⟩

/-- The landing point of the ray `5/12` is not periodic. -/
lemma ThirdsAt.not_periodic {z : ℂ} (hc : c ∈ MandelbrotSet) (h : ThirdsAt c z) {w : ℂ} (hw : Lands c (airA 0) w) {p : ℕ} (hp : 1 ≤ p) :
    (fc c)^[p] w ≠ w := by
  intro e
  rw [airA_zero] at hw
  have h1 : fc c w = -z := tendsto_nhds_unique (hw.iterate hc 1) (tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h.1 0))
  have hz : (fc c)^[2] w = z := tendsto_nhds_unique (hw.iterate hc 2) (tendsto_dynRay_add_int 1 (by norm_num) h.2.1)
  have h2 : (fc c)^[p * 2] w = w := by rw [Function.iterate_mul]; exact Function.iterate_fixed e 2
  have h3 : (fc c)^[p * 2] w = z := by
    rw [show p * 2 = (p * 2 - 2) + 2 by omega, Function.iterate_add_apply, hz]
    exact Function.iterate_fixed h.2.2.1 _
  rw [h2.symm.trans h3, h.2.2.1] at h1
  exact h.ne_zero (self_eq_neg.1 h1)

/-- The data of the pair `(5/12, 7/12)` over its wake, without exceptional parameters. -/
theorem side_five_twelfths {x : ℂ} (h₁ : Tendsto (paraRay (airA 0)) (𝓝[>] 1) (𝓝 x)) (h₂ : Tendsto (paraRay (airB 0)) (𝓝[>] 1) (𝓝 x))
    (H : ∀ c ∈ MandelbrotSet, c ∈ wake (airA 0) (airB 0) x → ∃ z, ThirdsAt c z) (hc : c ∈ MandelbrotSet)
    (hcW : c ∈ wake (airA 0) (airB 0) x) : SideIn (airA 0) (airB 0) (airA 0) (airB 0) c ∧ SideData (airA 0) (airB 0) c := by
  have A : ChainAngles (airA 0) (airB 0) 1 1 2 := by
    rw [airA_zero, airB_zero]
    exact ⟨by norm_num, by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨7, by norm_num⟩⟩
  refine (chain_of_wake_of_off A airplane_pull.off h₁ h₂ (fun c hc hcW => ?_) (fun i h1 h2 => ⟨1, ?_⟩) hc hcW).2.2
  · obtain ⟨z, h⟩ := H c hc hcW
    rw [airA_zero, airB_zero]
    exact ⟨-z, z, tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h.1 0), tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h.2.1 0),
      tendsto_dynRay_add_int 1 (by norm_num) h.2.1, tendsto_dynRay_add_int 2 (by norm_num) h.1, h.2.2.2⟩
  · obtain rfl : i = 1 := by omega
    rw [airA_zero, airB_zero]
    norm_num

/-- `-7/4` is not an algebraic integer, so its critical value is not preperiodic. -/
lemma neg_seven_quarters_iterate_ne {k p : ℕ} (hp : 1 ≤ p) : (fc (-7 / 4))^[k + p] (-7 / 4) ≠ (fc (-7 / 4))^[k] (-7 / 4) := by
  intro h
  have h1 : IsIntegral ℤ (-7 / 4 : ℂ) := isIntegral_of_iterate_eq hp h
  rw [show (-7 / 4 : ℂ) = algebraMap ℚ ℂ (-7 / 4) by simp] at h1
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 h1)
  have h5 : ((4 * n : ℤ) : ℚ) = ((-7 : ℤ) : ℚ) := by
    have : (n : ℚ) = -7 / 4 := hn
    push_cast; rw [this]; norm_num
  have : 4 * n = -7 := by exact_mod_cast h5
  omega

/-- The roots `x_k` are not `-7/4`. -/
lemma airplane_root_ne {k : ℕ} {x : ℂ} (h₁ : Tendsto (paraRay (airA k)) (𝓝[>] 1) (𝓝 x)) (hT : TailLands x (airA 0) (airB 0) 2 2) :
    x ≠ -7 / 4 := by
  rintro rfl
  obtain ⟨α, hα, -, hrep⟩ := hT
  have hM := mem_mandelbrot_of_tendsto h₁
  obtain ⟨⟨L, h⟩, -⟩ := airplane_pull.pow_tail k
  obtain ⟨l, hl⟩ := PairPull.per_add airplane_pull.per₁ h
  have hα' := tendsto_dynRay_add_int L h hα
  have d := dynRay_lands_at_paraRay_landing (p := 2) (m := l) (by norm_num) (by rw [pow_add, mul_right_comm, mul_comm, hl]) h₁ hα' hrep
  have e := tendsto_nhds_unique (Lands.iterate hM d (3 * k + 2)) hα'
  refine neg_seven_quarters_iterate_ne (k := 3 * k + 2) (p := 2) (by norm_num) ?_
  rw [add_comm (3 * k + 2) 2, Function.iterate_add_apply, e, iterate_fixed_of_landing hM hl hα']

/-- **The parameter rays `3/7`, `4/7` land at `-7/4`.** -/
theorem airplane_rays : Tendsto (paraRay (3 / 7)) (𝓝[>] 1) (𝓝 (-7 / 4)) ∧ Tendsto (paraRay (4 / 7)) (𝓝[>] 1) (𝓝 (-7 / 4)) := by
  obtain ⟨x, T, H⟩ := exists_tipWake_two
  have hxr := T.conj_eq
  have l₁ := T.land₁
  have l₂ := T.land₂
  rw [show 1 - thetaN 2 = 7 / 12 by rw [thetaN_two]; norm_num, thetaN_two] at H
  rw [show 1 - thetaN 2 = 7 / 12 by rw [thetaN_two]; norm_num] at l₂
  rw [thetaN_two] at l₁
  have hq : (((3 / 7 : ℚ)) : ℝ) = 3 / 7 := by norm_num
  obtain ⟨y, hy⟩ := exists_paraRay_landing (3 / 7)
  rw [hq] at hy
  have hyM := mem_mandelbrot_of_tendsto hy
  -- the landing point is in the closure of the wake of `5/12`, `7/12`
  have hyW : y = x ∨ y ∈ wake (5 / 12) (7 / 12) x := or_iff_not_imp_left.2 fun e =>
    mem_wake_of_tendsto l₁ l₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hy e
  have hcl : y ∈ closure (wake (5 / 12) (7 / 12) x) := by
    rcases hyW with rfl | h
    · exact root_mem_closure_wake l₁ (by norm_num) (by norm_num)
    · exact subset_closure h
  have key : y = -7 / 4 := by
    rcases rayAccum_period_three_cases (m := 3) (by norm_num) (mem_rayAccum_of_tendsto hy) with e | e | e
    · -- at the cusp the only fixed point is `1/2`, of multiplier `1`
      exfalso
      obtain ⟨z, h⟩ := H y hyM hcl
      have h1 : fc y z = z := h.2.2.1
      have h2 : (z - 1 / 2) ^ 2 = 0 := by rw [fc_eq, e] at h1; linear_combination h1
      have h3 : z = 1 / 2 := by linear_combination (pow_eq_zero_iff (n := 2) two_ne_zero).1 h2
      have h4 := h.2.2.2
      rw [MLC.Foundations.Form.deriv_iterate_fc] at h4
      simp only [Function.iterate_fixed h1, Finset.prod_const, Finset.card_range] at h4
      rw [h3] at h4
      norm_num at h4
    · exact e
    · -- the two complex roots are landing points of rays from the opposite sector
      exfalso
      rcases hyW with rfl | hyW
      · exact im_ne_zero_of_root_seven e (Complex.conj_eq_iff_im.1 hxr)
      obtain ⟨r, hr, s₁, -⟩ := sevenths_land_together
      rcases eq_or_eq_conj_of_roots hr e with rfl | rfl
      · exact not_mem_wake_of_tendsto_opposite l₁ l₂ (by norm_num) (by norm_num) (φ := 1 / 7 + 1) ⟨by norm_num, by norm_num⟩
          (tendsto_paraRay_add_one s₁) hyW
      · exact not_mem_wake_of_tendsto_opposite l₁ l₂ (by norm_num) (by norm_num) (φ := 6 / 7) ⟨by norm_num, by norm_num⟩
          (tendsto_paraRay_one_sub (by norm_num) s₁) hyW
  rw [key] at hy
  refine ⟨hy, ?_⟩
  have := tendsto_paraRay_one_sub (θ' := 4 / 7) (by norm_num) hy
  rwa [Complex.conj_eq_iff_im.2 (by norm_num : (-7 / 4 : ℂ).im = 0)] at this

/-- **The nest of wakes around `-7/4`.** The parameter rays `a_k`, `b_k` land together at `x_k`; the wakes `W_k` contain `-7/4` and the wake of
`3/7`, `4/7`; for `c ∈ M` in all the wakes `W_k` the rays `3/7`, `4/7` of `f_c` land together, if they land at repelling points. -/
theorem exists_airplane_nest : ∃ x : ℕ → ℂ, WakeNest 3 airA airB x ∧ (∀ k, (-7 / 4 : ℂ) ∈ wake (airA k) (airB k) (x k)) ∧
    (∀ k, wake (3 / 7) (4 / 7) (-7 / 4) ⊆ wake (airA k) (airB k) (x k)) ∧
    ∀ c ∈ MandelbrotSet, (∀ k, c ∈ wake (airA k) (airB k) (x k)) → ∀ w w', Lands c (3 / 7) w → Lands c (4 / 7) w' →
      1 < ‖deriv ((fc c)^[3]) w‖ → 1 < ‖deriv ((fc c)^[3]) w'‖ → w = w' := by
  have P := airplane_pull
  obtain ⟨h₁, h₂⟩ := airplane_rays
  obtain ⟨x₀, T, H⟩ := exists_tipWake_two
  have l₁ := T.land₁
  have l₂ := T.land₂
  have e₁ : thetaN 2 = airA 0 := by rw [thetaN_two, airA_zero]
  have e₂ : 1 - thetaN 2 = airB 0 := by rw [thetaN_two, airB_zero]; norm_num
  rw [e₂, e₁] at H
  rw [e₂] at l₂
  rw [e₁] at l₁
  obtain ⟨x, hx0, W⟩ := P.exists_wakeNest l₁ l₂ (fun c hc hcl => by obtain ⟨z, hz⟩ := H c hc hcl; exact hz.tailLands)
    fun c hc hcW => side_five_twelfths l₁ l₂ (fun c hc hcW => H c hc (subset_closure hcW)) hc hcW
  subst hx0
  have hsub : ∀ k, wake (airA k) (airB k) (x k) ⊆ wake (airA 0) (airB 0) (x 0) := fun k => by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (W.sub k).trans ih
  refine ⟨x, W, fun k => ?_, fun k => wake_subset_wake (W.land_left k) (W.land_right k) h₁ h₂ (by norm_num) (airA_lt k) (lt_airB k) (P.len_k k),
    fun c hc hcW w w' hw hw' hrep hrep' => ?_⟩
  · refine mem_wake_of_tendsto (W.land_left k) (W.land_right k) (P.lt_k k) (P.len_k k) ⟨airA_lt k, by linarith [lt_airB k]⟩ h₁ (Ne.symm ?_)
    obtain ⟨z, hz⟩ := H (x k) (mem_mandelbrot_of_tendsto (W.land_left k))
      (closure_mono (hsub k) (root_mem_closure_wake (W.land_left k) (P.lt_k k) (P.len_k k)))
    exact airplane_root_ne (W.land_left k) hz.tailLands
  · obtain ⟨z, hz⟩ := H c hc (subset_closure (hcW 0))
    exact W.periodic_land_together P (θ := 3 / 7) (θ' := 4 / 7) (by norm_num) (by norm_num) (airA_lt 0) (by norm_num) (lt_airB 0) hc hcW
      (fun w hw p hp => hz.not_periodic hc hw hp) hw hw' hrep hrep'

end

end MLC.Quadratic
