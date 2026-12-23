import Mlc.Research.PrimitiveNhd
import Mlc.Foundations.FDynFixedRay

/-!
# Lemma T at infinitely many primitive roots on the real axis

For `n ≥ 3` put `θ_n = (2^{n-1} - 1)/(2^n - 1)`. The pairs `(θ_n, 1 - θ_n)` are the limits of the pull-backs of the one pair `(5/12, 7/12)` by `n` doublings
(`realPull_pull`), whose data are in `airplane_pullBase`.

* `minimalPeriod_of_two_rays`: if two rays of the period `n` land at one point of an indifferent cycle, one of them has the exact period `n`, and they are
  not in one orbit of the doubling, then the exact period of the point is `n`.
* `PullBase.exists_primRoot`: the parameter rays `θ`, `θ'` of a nest land at one parameter `c₀`, and `c₀` is a primitive root (`PrimRoot`) if the dynamical
  rays land at one point.
* **`exists_real_primRoot`**: the parameter rays `θ_n`, `1 - θ_n` land at one real parameter, the root of a primitive component of period `n`. On the real
  axis the parabolic cycle is real, as the critical orbit is real, so the two dynamical rays, which are symmetric, land at one point.
* **`nonempty_parameterRealization_real_primitive`**: Lemma T holds there. The case `n = 3` is `-7/4`. `infinite_real_primitive`: these are infinitely many
  parameters.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

variable {c c₀ z z₀ x₀ : ℂ} {n r q : ℕ} {a b : ℕ → ℝ} {θ θ' : ℝ} {m : ℤ}

/-! ## The exact period -/

/-- **The exact period of a point with two rays that are not in one orbit.** -/
theorem minimalPeriod_of_two_rays (hc : c ∈ MandelbrotSet) (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (hd : deriv ((fc c)^[n]) z ≠ 0)
    (hθ : ∃ j : ℤ, (2 : ℝ) ^ n * θ = θ + j) (hex : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n ∣ i) (hθ' : ∃ j : ℤ, (2 : ℝ) ^ n * θ' = θ' + j)
    (horb : ∀ (j : ℕ) (l : ℤ), θ' ≠ 2 ^ j * θ + l) (h₁ : Lands c θ z) (h₂ : Lands c θ' z) : Function.minimalPeriod (fc c) z = n := by
  set p := Function.minimalPeriod (fc c) z with hp
  obtain ⟨k, hk⟩ : p ∣ n := Function.IsPeriodicPt.minimalPeriod_dvd hz
  have hzp : (fc c)^[p] z = z := Function.iterate_minimalPeriod
  have hp1 : 1 ≤ p := Nat.pos_of_ne_zero (by rintro h; rw [h, zero_mul] at hk; omega)
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; rw [mul_zero] at hk; omega)
  have hdp : deriv ((fc c)^[p]) z ≠ 0 := fun h => hd (by rw [hk, norm_deriv_iterate_mul hzp, h, zero_pow (by omega)])
  have R := rayPortrait_of_cycle hc hp1 hk1 hzp hdp
  rw [← hk] at R
  have hzS : z ∈ {w | ∃ i : ℕ, (fc c)^[i] z = w} := ⟨0, rfl⟩
  by_cases hfix : ∃ j : ℤ, (2 : ℝ) ^ p * θ = θ + j
  · exact Nat.dvd_antisymm ⟨k, hk⟩ (hex p hfix)
  · obtain ⟨j, l, e⟩ := Portrait.one_orbit (f := fc c) ⟨R, fun w hw t ht j hj => hfix (R.fixed_of_fixed hw hzS ht ⟨hθ, h₁⟩ ⟨j, hj⟩)⟩ hzS hzS
      ⟨hθ, h₁⟩ ⟨hθ', h₂⟩
    exact absurd e (horb j l)

/-! ## The primitive root of a nest -/

/-- **The parameter rays `θ`, `θ'` of a nest land at one parameter `c₀`**, and `c₀` is a primitive root of period `n` if the dynamical rays land at one
point. -/
theorem PullBase.exists_primRoot (B : PullBase r q a b x₀) (P : PairPull n r q a b m) (T : PullLimit n a b θ θ' m)
    (hex : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → n ∣ i) (horb : ∀ (j : ℕ) (l : ℤ), θ' ≠ 2 ^ j * θ + l) :
    ∃ c₀, Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀) ∧ Tendsto (paraRay θ') (𝓝[>] 1) (𝓝 c₀) ∧ ∃ z z', Lands c₀ θ z ∧ Lands c₀ θ' z' ∧
      (fc c₀)^[n] z = z ∧ deriv ((fc c₀)^[n]) z = 1 ∧ (z = z' → PrimRoot c₀ z n θ θ' m) := by
  obtain ⟨c₀, h₁, h₂⟩ := B.limitRays_land_together P T
  obtain ⟨z, hz, hfix, hd⟩ := rayAccum_periodic_parabolic P.hn T.per (mem_rayAccum_of_tendsto h₁)
  obtain ⟨z', hz', -, -⟩ := rayAccum_periodic_parabolic P.hn T.per' (mem_rayAccum_of_tendsto h₂)
  refine ⟨c₀, h₁, h₂, z, z', hz, hz', hfix, hd, fun e => ?_⟩
  subst e
  exact ⟨P.hn, minimalPeriod_of_two_rays (mem_mandelbrot_of_tendsto h₁) P.hn hfix (by rw [hd]; exact one_ne_zero) ⟨m, T.per⟩ hex ⟨m + 1, T.per'⟩ horb hz hz',
    hd, T.lt, T.len P, T.per, T.per', hex, hz, hz', h₁, h₂⟩

/-! ## Real parameters -/

/-- The parabolic points of a real parameter are real. -/
lemma conj_parabolic (hc : conj c = c) (hn : 1 ≤ n) (hz : (fc c)^[n] z = z) (hd : deriv ((fc c)^[n]) z = 1) : conj z = z := by
  obtain ⟨i, hi⟩ := tendsto_parabolic hn hz hd
  have h1 : ∀ k : ℕ, conj ((fc c)^[k] c) = (fc c)^[k] c := fun k => by
    induction k with
    | zero => exact hc
    | succ k ih => rw [Function.iterate_succ_apply', fc_eq, map_add, map_pow, ih, hc]
  exact tendsto_nhds_unique (((Complex.continuous_conj.tendsto z).comp hi).congr fun j => h1 _) hi

/-- For a real parameter the rays `θ` and `1 - θ` land at conjugate points. -/
lemma Lands.one_sub (hc : conj c = c) (hM : c ∈ MandelbrotSet) (h : Lands c θ z) : Lands c (1 - θ) (conj z) := by
  have h1 : Lands c (-θ) (conj z) := by
    refine ((Complex.continuous_conj.tendsto z).comp h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (dynRay_neg hc hM θ hs).symm
  exact tendsto_dynRay_add_int 1 (by push_cast; ring) h1

/-! ## The pair `(5/12, 7/12)` -/

/-- The data of the pair `(5/12, 7/12)`. -/
theorem airplane_pullBase : ∃ x₀, PullBase 2 2 airA airB x₀ := by
  obtain ⟨x₀, T, H⟩ := exists_tipWake_two
  have l₁ := T.land₁
  have l₂ := T.land₂
  have e₁ : thetaN 2 = airA 0 := by rw [thetaN_two, airA_zero]
  have e₂ : 1 - thetaN 2 = airB 0 := by rw [thetaN_two, airB_zero]; norm_num
  rw [e₂, e₁] at H
  rw [e₂] at l₂
  rw [e₁] at l₁
  exact ⟨x₀, l₁, l₂, fun c hc hcl => by obtain ⟨z, hz⟩ := H c hc hcl; exact hz.tailLands,
    fun c hc hcW => side_five_twelfths l₁ l₂ (fun c hc hcW => H c hc (subset_closure hcW)) hc hcW,
    fun c hc hcW w hw p hp => by obtain ⟨z, hz⟩ := H c hc (subset_closure hcW); exact hz.not_periodic hc hw hp⟩

/-- The data depend on the pair `0` only. -/
lemma PullBase.congr (B : PullBase r q a b x₀) {a' b' : ℕ → ℝ} (ha : a' 0 = a 0) (hb : b' 0 = b 0) : PullBase r q a' b' x₀ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := B
  rw [← ha] at h1 h3 h4 h5
  rw [← hb] at h2 h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ## The angles -/

/-- `θ_n = (2^{n-1} - 1)/(2^n - 1)`. -/
def realAngle (n : ℕ) : ℝ := (2 ^ (n - 1) - 1) / (2 ^ n - 1)

/-- The pull-backs of `5/12` by `n` doublings to `θ_n`. -/
def realPull (n k : ℕ) : ℝ := realAngle n - (realAngle n - 5 / 12) / (2 ^ n) ^ k

lemma realPull_zero (n : ℕ) : realPull n 0 = 5 / 12 := by simp [realPull]

section Angles

variable (hn : 3 ≤ n)
include hn

lemma two_pow_pred : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega

lemma four_le_pow_pred : (4 : ℝ) ≤ 2 ^ (n - 1) := by
  have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 2 ≤ n - 1 by omega)
  linarith

lemma realAngle_per : (2 : ℝ) ^ n * realAngle n = realAngle n + ((2 ^ (n - 1) - 1 : ℤ) : ℝ) := by
  have h1 := two_pow_pred hn
  have h2 := four_le_pow_pred hn
  have h3 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  unfold realAngle; push_cast; field_simp; ring

lemma realAngle_bounds : 5 / 12 < realAngle n ∧ realAngle n < 1 / 2 := by
  have h1 := two_pow_pred hn
  have h2 := four_le_pow_pred hn
  unfold realAngle
  exact ⟨by rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith, by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith⟩

lemma realPull_rec (k : ℕ) : (2 : ℝ) ^ n * realPull n (k + 1) = realPull n k + ((2 ^ (n - 1) - 1 : ℤ) : ℝ) := by
  have h1 := realAngle_per hn
  have h2 : (2 : ℝ) ^ n * ((realAngle n - 5 / 12) / (2 ^ n) ^ (k + 1)) = (realAngle n - 5 / 12) / (2 ^ n) ^ k := by
    rw [pow_succ ((2 : ℝ) ^ n)]; field_simp
  unfold realPull
  rw [mul_sub, h2, h1]; ring

theorem realPull_pull : PairPull n 2 2 (realPull n) (fun k => 1 - realPull n k) (2 ^ (n - 1) - 1) := by
  have h1 := two_pow_pred hn
  have h2 := four_le_pow_pred hn
  have h3 := realPull_rec hn 0
  rw [realPull_zero] at h3
  push_cast at h3
  have h4 : 5 / 12 < realPull n 1 := by
    by_contra h
    nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 h) (show (0 : ℝ) ≤ 2 ^ n by positivity)]
  refine ⟨by omega, by norm_num, ?_, ?_, ?_, ?_, realPull_rec hn, fun k => ?_, ⟨5, ?_⟩, ⟨7, ?_⟩, fun i hi hin => ?_, ?_⟩
  · rw [realPull_zero]; norm_num
  · rw [realPull_zero]; norm_num
  · rw [realPull_zero]; exact h4
  · show 1 - realPull n 1 < 1 - realPull n 0
    rw [realPull_zero]; linarith
  · have := realPull_rec hn k
    push_cast at this ⊢
    linear_combination h1 - this
  · rw [realPull_zero]; norm_num
  · rw [realPull_zero]; norm_num
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    obtain ⟨t, rfl⟩ : ∃ t, n = (j + 1) + (t + 1) := ⟨n - j - 2, by omega⟩
    -- the width of the image of the pair `1` is `7/12 · 2^{i-n} ≤ 7/24`
    have ht : (1 : ℝ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    have h5 : (2 : ℝ) ^ (j + 1) * realPull (j + 1 + (t + 1)) 1 * (2 * 2 ^ t) = 2 * 2 ^ j * 2 ^ t - 7 / 12 := by
      have e : (2 : ℝ) ^ (j + 1 + (t + 1)) = 2 ^ (j + 1) * (2 * 2 ^ t) := by ring
      have e' : (2 : ℝ) ^ (j + 1 + t) = 2 * 2 ^ j * 2 ^ t := by ring
      rw [show j + 1 + (t + 1) - 1 = j + 1 + t by omega, e, e'] at h3
      linear_combination h3
    have h6 : (2 : ℝ) ^ j - 7 / 24 ≤ 2 ^ (j + 1) * realPull (j + 1 + (t + 1)) 1 := by
      by_contra h
      push Not at h
      nlinarith [mul_lt_mul_of_pos_right h (show (0 : ℝ) < 2 * 2 ^ t by positivity)]
    refine ⟨2 ^ j, ?_, ?_⟩
    · show (2 : ℝ) ^ (j + 1) * (1 - realPull (j + 1 + (t + 1)) 1) < realPull (j + 1 + (t + 1)) 0 + _
      rw [realPull_zero]; push_cast
      linarith [pow_succ (2 : ℝ) j]
    · show 1 - realPull (j + 1 + (t + 1)) 0 + _ < _
      rw [realPull_zero]; push_cast; linarith
  · show OffSector (realPull n 0) (1 - realPull n 0)
    rw [realPull_zero, show (1 : ℝ) - 5 / 12 = 7 / 12 by norm_num]; exact offSector_five_twelfths

lemma realPull_limit : PullLimit n (realPull n) (fun k => 1 - realPull n k) (realAngle n) (1 - realAngle n) (2 ^ (n - 1) - 1) := by
  obtain ⟨h1, h2⟩ := realAngle_bounds hn
  refine ⟨realAngle_per hn, ?_, by rw [realPull_zero]; exact h1, by linarith, by show _ < 1 - realPull n 0; rw [realPull_zero]; linarith⟩
  have := realAngle_per hn
  push_cast at this ⊢
  linear_combination two_pow_pred hn - this

omit hn in
/-- `2^i` modulo `2^n - 1` depends on `i` modulo `n`. -/
lemma dvd_pow_sub_pow_mod (i : ℕ) : (2 ^ n - 1 : ℤ) ∣ 2 ^ i - 2 ^ (i % n) := by
  have h1 : (2 ^ n : ℤ) ≡ 1 [ZMOD 2 ^ n - 1] := (Int.modEq_iff_dvd.2 ⟨-1, by ring⟩)
  have h2 : (2 ^ i : ℤ) ≡ 2 ^ (i % n) [ZMOD 2 ^ n - 1] := by
    conv_lhs => rw [← Nat.div_add_mod i n, pow_add, pow_mul]
    simpa using (h1.pow (i / n)).mul_right (2 ^ (i % n))
  exact Int.modEq_iff_dvd.1 h2.symm

lemma pow_mod_bounds (i : ℕ) : (1 : ℤ) ≤ 2 ^ (i % n) ∧ (2 : ℤ) * 2 ^ (i % n) ≤ 2 ^ n ∧ (8 : ℤ) ≤ 2 ^ n := by
  refine ⟨one_le_pow₀ (by norm_num), ?_, ?_⟩
  · rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (Nat.mod_lt _ (by omega))
  · simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) hn

/-- The equation of `θ_n` in integers. -/
lemma realAngle_mul : 2 * ((2 : ℝ) ^ n - 1) * realAngle n = 2 ^ n - 2 := by
  have h1 := two_pow_pred hn
  have h2 := four_le_pow_pred hn
  have h3 : (2 : ℝ) ^ n - 1 ≠ 0 := by linarith
  unfold realAngle; field_simp; linarith

lemma realAngle_exact (i : ℕ) (h : ∃ j : ℤ, (2 : ℝ) ^ i * realAngle n = realAngle n + j) : n ∣ i := by
  obtain ⟨j, hj⟩ := h
  have h1 : ((2 : ℝ) ^ i - 1) * (2 ^ n - 2) = 2 * (2 ^ n - 1) * j := by
    linear_combination 2 * ((2 : ℝ) ^ n - 1) * hj - ((2 : ℝ) ^ i - 1) * realAngle_mul hn
  have h2 : ((2 : ℤ) ^ i - 1) * (2 ^ n - 2) = 2 * (2 ^ n - 1) * j := by exact_mod_cast h1
  have h3 : (2 ^ n - 1 : ℤ) ∣ 2 ^ i - 1 := ⟨2 ^ i - 1 - 2 * j, by linear_combination -h2⟩
  obtain ⟨g1, g2, g3⟩ := pow_mod_bounds hn i
  have h4 : (2 ^ n - 1 : ℤ) ∣ 2 ^ (i % n) - 1 := by
    have := dvd_sub h3 (dvd_pow_sub_pow_mod i)
    rwa [show (2 ^ i - 1 - (2 ^ i - 2 ^ (i % n)) : ℤ) = 2 ^ (i % n) - 1 by ring] at this
  have h5 : (2 ^ (i % n) - 1 : ℤ) = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) h4
  by_contra h6
  have h7 : 1 ≤ i % n := Nat.pos_of_ne_zero fun h => h6 (Nat.dvd_of_mod_eq_zero h)
  have h8 : (2 : ℤ) ≤ 2 ^ (i % n) := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) h7
  linarith

lemma realAngle_not_orbit (j : ℕ) (l : ℤ) : 1 - realAngle n ≠ 2 ^ j * realAngle n + l := by
  intro h
  have h1 : (2 : ℝ) ^ n = 2 ^ j * (2 ^ n - 2) + 2 * (2 ^ n - 1) * l := by
    linear_combination 2 * ((2 : ℝ) ^ n - 1) * h + (1 + (2 : ℝ) ^ j) * realAngle_mul hn
  have h2 : (2 : ℤ) ^ n = 2 ^ j * (2 ^ n - 2) + 2 * (2 ^ n - 1) * l := by exact_mod_cast h1
  have h3 : (2 ^ n - 1 : ℤ) ∣ 2 ^ j + 1 := ⟨2 ^ j + 2 * l - 1, by linear_combination h2⟩
  obtain ⟨g1, g2, g3⟩ := pow_mod_bounds hn j
  have h4 : (2 ^ n - 1 : ℤ) ∣ 2 ^ (j % n) + 1 := by
    have := dvd_sub h3 (dvd_pow_sub_pow_mod j)
    rwa [show (2 ^ j + 1 - (2 ^ j - 2 ^ (j % n)) : ℤ) = 2 ^ (j % n) + 1 by ring] at this
  have h5 : (2 ^ (j % n) + 1 : ℤ) = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt (by linarith) (by linarith) h4
  linarith

/-! ## The roots -/

/-- **The parameter rays `θ_n`, `1 - θ_n` land at one real parameter, the root of a primitive component of period `n`**, for every `n ≥ 3`. -/
theorem exists_real_primRoot : ∃ c₀ z₀, conj c₀ = c₀ ∧ PrimRoot c₀ z₀ n (realAngle n) (1 - realAngle n) (2 ^ (n - 1) - 1) := by
  obtain ⟨x₀, B⟩ := airplane_pullBase
  have B' : PullBase 2 2 (realPull n) (fun k => 1 - realPull n k) x₀ :=
    B.congr (by rw [realPull_zero, airA_zero]) (by rw [realPull_zero, airB_zero]; norm_num)
  obtain ⟨c₀, h₁, h₂, z, z', hz, hz', hfix, hd, H⟩ := B'.exists_primRoot (realPull_pull hn) (realPull_limit hn) (realAngle_exact hn) (realAngle_not_orbit hn)
  have hc : conj c₀ = c₀ := tendsto_nhds_unique (paraRay_one_sub_tendsto h₁) h₂
  refine ⟨c₀, z, hc, H ?_⟩
  rw [tendsto_nhds_unique hz' (hz.one_sub hc (mem_mandelbrot_of_tendsto h₁)), conj_parabolic hc (by omega) hfix hd]

/-- **Lemma T at the real primitive root of period `n` where the parameter ray `θ_n = (2^{n-1} - 1)/(2^n - 1)` lands**, for every `n ≥ 3`. -/
theorem nonempty_parameterRealization_real_primitive : ∃ c₀ : ℂ, Tendsto (paraRay ((2 ^ (n - 1) - 1) / (2 ^ n - 1))) (𝓝[>] 1) (𝓝 c₀) ∧ conj c₀ = c₀ ∧
    (∃ z₀, Function.minimalPeriod (fc c₀) z₀ = n ∧ deriv ((fc c₀)^[n]) z₀ = 1) ∧
    ∀ β : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ β) := by
  obtain ⟨x₀, B⟩ := airplane_pullBase
  have B' : PullBase 2 2 (realPull n) (fun k => 1 - realPull n k) x₀ :=
    B.congr (by rw [realPull_zero, airA_zero]) (by rw [realPull_zero, airB_zero]; norm_num)
  obtain ⟨c₀, z₀, hc, D⟩ := exists_real_primRoot hn
  exact ⟨c₀, D.para, hc, ⟨z₀, D.hmin, D.mult⟩, fun β => D.nonempty_parameterRealization B' (realPull_pull hn) (realPull_limit hn) β⟩

end Angles

/-- The period of a cycle with the multiplier `1` over its exact period is determined by the parameter. -/
lemma period_unique {n' : ℕ} {z' : ℂ} (hn : 1 ≤ n) (hn' : 1 ≤ n') (h : Function.minimalPeriod (fc c) z = n) (hd : deriv ((fc c)^[n]) z = 1)
    (h' : Function.minimalPeriod (fc c) z' = n') (hd' : deriv ((fc c)^[n']) z' = 1) : n = n' := by
  have hz : (fc c)^[n] z = z := by rw [← h]; exact Function.iterate_minimalPeriod
  have hz' : (fc c)^[n'] z' = z' := by rw [← h']; exact Function.iterate_minimalPeriod
  obtain ⟨e, rfl⟩ := parabolic_same_cycle (N := n * n') (Nat.mul_pos hn hn') (by rw [Function.iterate_mul]; exact Function.iterate_fixed hz _)
    (by rw [norm_deriv_iterate_mul hz, hd, one_pow]) (by rw [mul_comm, Function.iterate_mul]; exact Function.iterate_fixed hz' _)
    (by rw [mul_comm, norm_deriv_iterate_mul hz', hd', one_pow])
  rw [← h, ← h']
  exact (Function.minimalPeriod_apply_iterate (Function.mk_mem_periodicPts hn hz) e).symm

/-- **Lemma T holds at infinitely many roots of primitive components**: the parameters with a cycle of an exact period `n ≥ 3` and the multiplier `1` over
`n` where Lemma T holds are infinitely many. -/
theorem infinite_real_primitive : {c₀ : ℂ | conj c₀ = c₀ ∧ (∃ n, 3 ≤ n ∧ ∃ z₀, Function.minimalPeriod (fc c₀) z₀ = n ∧ deriv ((fc c₀)^[n]) z₀ = 1) ∧
    ∀ β : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ β)}.Infinite := by
  choose c _ hreal hz hT using fun k : ℕ => nonempty_parameterRealization_real_primitive (n := k + 3) (by omega)
  refine Set.infinite_of_injective_forall_mem (f := c) (fun k k' e => ?_) fun k => ⟨hreal k, ⟨k + 3, by omega, hz k⟩, hT k⟩
  obtain ⟨z, h1, h2⟩ := hz k
  obtain ⟨z', h1', h2'⟩ := hz k'
  rw [← e] at h1' h2'
  have := period_unique (by omega) (by omega) h1 h2 h1' h2'
  omega

end

end MLC.Quadratic
