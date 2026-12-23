import Mlc.Research.YoccozInequality
import Mlc.Research.MainCardioid
import Mlc.Research.OpenBasis

/-!
# Lemma T at the main cardioid, off the roots of the limbs

Let `l` be a point of the closed unit disc that is not a root of unity. **`M` has arbitrarily small open connected neighbourhoods at
`c = l/2 - l²/4`** (`exists_open_connected_cardioid`), so Lemma T holds there (`nonempty_parameterRealization_cardioid`): in particular at every
irrational point of the boundary of the main cardioid, with a Siegel disc or a Cremer point (`nonempty_parameterRealization_cardioid_irrational`).
The theorem on the local connectivity is classical (Yoccoz; Hubbard 1993).

Proof. If `|mult c| > 1`, a periodic ray lands at `α`, and the inequality of Yoccoz gives a root of unity `e^{2πip/Q}` near `mult c`, `Q` the period of the
rays at `α` (`LimbPt`). It is unique, and locally constant on `M`. So the map `σ`, equal to `mult` on the closed main cardioid `W` and to this root of
unity off `W`, is a continuous retraction of `M` onto the closed disc (`continuous_cardioidMap`), locally constant off `W`. A general lemma
(`isPreconnected_preimage_of_retraction`) shows that the preimages of convex sets are connected, since `M` is connected. They are small by
compactness, since the fibre of `l` is one point. Neither wakes, nor parameter rays, nor the rotation number of `α` are used.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

open MLC.Research.WG1

noncomputable section

variable {c : ℂ}

/-! ## The root of unity of a parameter off the main cardioid -/

/-- `x = e^{2πip/Q}` for a ray `θ` of exact period `Q` that lands at `α`, and an integer `p` that satisfies the inequality of Yoccoz. -/
def LimbPt (c x : ℂ) : Prop := ∃ (θ : ℝ) (Q : ℕ) (p : ℤ) (L : ℂ), 1 ≤ Q ∧ (∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j) ∧
  (∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → Q ∣ i) ∧ Lands c θ (mult c / 2) ∧ exp L = mult c ∧
  ‖Q * L - 2 * π * I * p‖ ^ 2 ≤ 2 * (Q * Real.log 2 * L.re) ∧ x = exp (2 * π * I * p / Q)

/-- The periods of a periodic angle are the multiples of the least one. -/
lemma exists_exact_period {θ : ℝ} {m : ℕ} (hm : 1 ≤ m) (h : ∃ j : ℤ, (2 : ℝ) ^ m * θ = θ + j) :
    ∃ Q : ℕ, 1 ≤ Q ∧ (∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j) ∧ ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → Q ∣ i := by
  classical
  have hex : ∃ Q : ℕ, 1 ≤ Q ∧ ∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j := ⟨m, hm, h⟩
  obtain ⟨h1, j, hj⟩ := Nat.find_spec hex
  set Q := Nat.find hex with hQ
  have hmul : ∀ k : ℕ, ∃ l : ℤ, (2 : ℝ) ^ (Q * k) * θ = θ + l := fun k => by
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨j + 2 ^ Q * l, by rw [mul_add, mul_one, pow_add]; push_cast; linear_combination 2 ^ Q * hl + hj⟩
  refine ⟨Q, h1, ⟨j, hj⟩, fun i ⟨n, hn⟩ => ?_⟩
  by_contra hd
  have hr : 1 ≤ i % Q := Nat.pos_of_ne_zero fun h => hd (Nat.dvd_of_mod_eq_zero h)
  refine Nat.find_min hex (Nat.mod_lt i h1) ⟨hr, ?_⟩
  obtain ⟨l, hl⟩ := hmul (i / Q)
  refine ⟨n - 2 ^ (i % Q) * l, ?_⟩
  have e : (2 : ℝ) ^ i = 2 ^ (i % Q) * 2 ^ (Q * (i / Q)) := by rw [← pow_add, Nat.mod_add_div]
  rw [e, mul_assoc, hl] at hn
  push_cast; linear_combination hn

lemma deriv_iterate_alpha (c : ℂ) (n : ℕ) : deriv ((fc c)^[n]) (mult c / 2) = mult c ^ n :=
  (HasDerivAt.iterate _ (deriv_fc_alpha c) (fc_alpha c) n).deriv

lemma one_lt_deriv_iterate_alpha (h : 1 < ‖mult c‖) {n : ℕ} (hn : 1 ≤ n) : 1 < ‖deriv ((fc c)^[n]) (mult c / 2)‖ := by
  rw [deriv_iterate_alpha, norm_pow]; exact one_lt_pow₀ h (by omega)

/-- The inequality of Yoccoz at `α`. -/
lemma yoccoz_alpha (hc : c ∈ MandelbrotSet) (h : 1 < ‖mult c‖) {θ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q) (hper : ∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j)
    (hmin : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * θ = θ + j) → Q ∣ i) (hl : Lands c θ (mult c / 2)) {L : ℂ} (hL : exp L = mult c) :
    ∃ p : ℤ, ‖Q * L - 2 * π * I * p‖ ^ 2 ≤ 2 * (Q * Real.log 2 * L.re) := by
  obtain ⟨p, hp⟩ := yoccoz_inequality (q := 1) (m := Q) hc hQ (by simpa using fc_alpha c) (one_lt_deriv_iterate_alpha h le_rfl)
    (by simpa using hper) (by simpa using hmin) hl (by rw [deriv_iterate_alpha, pow_one, hL])
  exact ⟨p, by simpa using hp⟩

lemma exists_limbPt (hc : c ∈ MandelbrotSet) (h : 1 < ‖mult c‖) : ∃ x, LimbPt c x := by
  obtain ⟨θ, m, hm, hj, hl⟩ := exists_ray_lands_of_repelling (q := 1) hc (by simpa using fc_alpha c) (one_lt_deriv_iterate_alpha h le_rfl)
  obtain ⟨Q, hQ, hper, hmin⟩ := exists_exact_period hm hj
  have h0 : mult c ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨p, hp⟩ := yoccoz_alpha hc h hQ hper hmin hl (Complex.exp_log h0)
  exact ⟨_, θ, Q, p, _, hQ, hper, hmin, hl, Complex.exp_log h0, hp, rfl⟩

/-- The rays at `α` have the same exact period. -/
lemma period_dvd (hc : c ∈ MandelbrotSet) (h : 1 < ‖mult c‖) {θ φ : ℝ} {Q Q' : ℕ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q')
    (hθ : ∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j) (hφ : ∃ j : ℤ, (2 : ℝ) ^ Q' * φ = φ + j) (hmin : ∀ i : ℕ, (∃ j : ℤ, (2 : ℝ) ^ i * φ = φ + j) → Q' ∣ i)
    (hl : Lands c θ (mult c / 2)) (hl' : Lands c φ (mult c / 2)) : Q' ∣ Q := by
  have hrat : ∀ {t : ℝ} {n : ℕ}, 1 ≤ n → (∃ j : ℤ, (2 : ℝ) ^ n * t = t + j) → ∃ r : ℚ, (r : ℝ) = t := fun {t n} hn ⟨j, hj⟩ => by
    have h1 : (1 : ℝ) < 2 ^ n := one_lt_pow₀ (by norm_num) (by omega)
    exact ⟨j / (2 ^ n - 1), by push_cast; rw [div_eq_iff (by linarith)]; linear_combination -hj⟩
  obtain ⟨r, rfl⟩ := hrat hQ hθ
  obtain ⟨s, rfl⟩ := hrat hQ' hφ
  obtain ⟨j, hj⟩ := hθ
  obtain ⟨k, hk⟩ := hφ
  have h0 : mult c ≠ 0 := norm_pos_iff.1 (by linarith)
  have hcα : c ≠ mult c / 2 := fun e => by
    have h1 := fc_alpha c
    rw [fc_eq] at h1
    have h2 : (mult c / 2) ^ 2 = 0 := by linear_combination h1 - e
    exact h0 (by simpa using h2)
  exact hmin Q (dynRay_periodic_landing_period hc (div_ne_zero h0 two_ne_zero) hcα (fc_alpha c) hQ hj hl hQ' hk hl')

/-- The inequality of Yoccoz bounds the imaginary part. -/
lemma abs_im_le_log_two {Q : ℕ} {L : ℂ} {p : ℤ} (h : ‖Q * L - 2 * π * I * p‖ ^ 2 ≤ 2 * (Q * Real.log 2 * L.re)) :
    |Q * L.im - 2 * π * p| ≤ Real.log 2 := by
  have h1 : ‖Q * L - 2 * π * I * p‖ ^ 2 = (Q * L.re) ^ 2 + (Q * L.im - 2 * π * p) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  rw [h1] at h
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (Q * L.re - Real.log 2)]) (Real.log_nonneg (by norm_num))

lemma eq_of_abs_lt {p p' : ℤ} {a b : ℝ} (h1 : |a - 2 * π * p| ≤ Real.log 2) (h2 : |b - 2 * π * p'| ≤ Real.log 2) (h : |a - b| ≤ 1) : p = p' := by
  have h3 : |2 * π * ((p - p' : ℤ) : ℝ)| < 2 * π := by
    have e : 2 * π * ((p - p' : ℤ) : ℝ) = (b - 2 * π * p') - (a - 2 * π * p) + (a - b) := by push_cast; ring
    rw [e]
    have := (abs_add_le ((b - 2 * π * p') - (a - 2 * π * p)) (a - b)).trans (add_le_add_left (abs_sub _ _) _)
    linarith [Real.log_two_lt_d9, Real.pi_gt_three]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h3
  have h4 : |((p - p' : ℤ) : ℝ)| < 1 := by
    by_contra h5; push Not at h5; nlinarith [Real.pi_pos]
  rw [← Int.cast_abs] at h4
  have := Int.abs_lt_one_iff.1 (by exact_mod_cast h4 : |p - p'| < 1)
  omega

/-- The root of unity is unique. -/
lemma LimbPt.unique (hc : c ∈ MandelbrotSet) (h : 1 < ‖mult c‖) {x y : ℂ} (hx : LimbPt c x) (hy : LimbPt c y) : x = y := by
  obtain ⟨θ, Q, p, L, hQ, hper, hmin, hl, hL, hY, rfl⟩ := hx
  obtain ⟨θ', Q', p', L', hQ', hper', hmin', hl', hL', hY', rfl⟩ := hy
  obtain rfl : Q = Q' := Nat.dvd_antisymm (period_dvd hc h hQ' hQ hper' hper hmin hl' hl) (period_dvd hc h hQ hQ' hper hper' hmin' hl hl')
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hL.trans hL'.symm)
  have him : L.im = L'.im + k * (2 * π) := by rw [hk]; simp
  have h1 := abs_im_le_log_two hY
  have h2 := abs_im_le_log_two hY'
  have h3 : p = p' + Q * k := by
    refine eq_of_abs_lt h1 (b := Q * L.im) (p' := p' + Q * k) ?_ (by simp)
    rw [him]; push_cast
    rwa [show (Q : ℝ) * (L'.im + k * (2 * π)) - 2 * π * (p' + Q * k) = Q * L'.im - 2 * π * p' by ring]
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  rw [h3]; push_cast
  rw [show 2 * π * I * ((p' : ℂ) + Q * k) / Q = 2 * π * I * p' / Q + k * (2 * π * I) by field_simp,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- A periodic ray that lands at `α(c₀)` lands at `α(c)` for `c ∈ M` near `c₀`. -/
lemma lands_alpha_eventually (hc : c ∈ MandelbrotSet) (h : 1 < ‖mult c‖) {θ : ℝ} {Q : ℕ} (hQ : 1 ≤ Q) (hper : ∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j)
    (hl : Lands c θ (mult c / 2)) : ∀ᶠ c' in 𝓝 c, c' ∈ MandelbrotSet → Lands c' θ (mult c' / 2) := by
  have hrep := one_lt_deriv_iterate_alpha h hQ
  obtain ⟨μ, hμ, ρ, hρ, δ, hδ, hexp⟩ := iterate_expansion hrep
  have hper' : ∃ m : ℤ, (2 : ℝ) ^ Q * (2 ^ 0 * θ) = 2 ^ 0 * θ + m := by simpa using hper
  have hP : ∀ᶠ q : ℂ × ℂ in 𝓝 (c, lp c θ), ‖q.2 - mult c / 2‖ ≤ ρ := by
    rw [hl.lp_eq]
    have : ContinuousAt (fun q : ℂ × ℂ => ‖q.2 - mult c / 2‖) (c, mult c / 2) := by fun_prop
    exact (this.eventually_lt continuousAt_const (by simpa using hρ)).mono fun q hq => hq.le
  have h1 := lp_eventually (k := 0) hc hQ hper' (by simpa using hl) hrep hP
  have h2 : ∀ᶠ c' in 𝓝 c, ‖mult c' / 2 - mult c / 2‖ ≤ ρ := by
    have : ContinuousAt (fun c' => ‖mult c' / 2 - mult c / 2‖) c := (((continuousAt_mult hc).div_const 2).sub continuousAt_const).norm
    exact (this.eventually_lt continuousAt_const (by simpa using hρ)).mono fun q hq => hq.le
  filter_upwards [h1, h2, ball_mem_nhds c hδ] with c' h3 h4 h5 hc'
  have hland := exists_lands_of_per hc' hQ hper'
  have hfix : (fc c')^[Q] (lp c' θ) = lp c' θ := by
    obtain ⟨j, hj⟩ := hper
    exact tendsto_nhds_unique ((hland.iterate hc' Q)) (tendsto_dynRay_add_int j hj hland)
  have h6 := hexp c' (by rwa [mem_ball, dist_eq_norm] at h5) (lp c' θ) (mult c' / 2) (h3 hc') h4
  rw [hfix, Function.iterate_fixed (fc_alpha c')] at h6
  have h7 : ‖lp c' θ - mult c' / 2‖ ≤ 0 := by by_contra h8; push Not at h8; nlinarith
  rwa [sub_eq_zero.1 (norm_le_zero_iff.1 h7)] at hland

/-- **The root of unity is locally constant on `M`.** -/
lemma LimbPt.eventually (hc : c ∈ MandelbrotSet) (h : 1 < ‖mult c‖) {x : ℂ} (hx : LimbPt c x) :
    ∀ᶠ c' in 𝓝 c, c' ∈ MandelbrotSet → 1 < ‖mult c'‖ ∧ LimbPt c' x := by
  obtain ⟨θ, Q, p, L, hQ, hper, hmin, hl, hL, hY, rfl⟩ := hx
  have h0 : mult c ≠ 0 := norm_pos_iff.1 (by linarith)
  have hcm := continuousAt_mult hc
  have h1 : ∀ᶠ c' in 𝓝 c, 1 < ‖mult c'‖ := continuousAt_const.eventually_lt hcm.norm h
  have h2 : ∀ᶠ c' in 𝓝 c, |Q * L.im - Q * (L + log (mult c' / mult c)).im| < 1 := by
    have h3 : ContinuousAt (fun c' => log (mult c' / mult c)) c :=
      (hcm.div_const _).clog (by rw [div_self h0]; exact one_mem_slitPlane)
    have h4 : ContinuousAt (fun c' => |Q * L.im - Q * (L + log (mult c' / mult c)).im|) c :=
      (continuousAt_const.sub (continuousAt_const.mul (Complex.continuous_im.continuousAt.comp (continuousAt_const.add h3)))).abs
    refine h4.eventually_lt continuousAt_const ?_
    simp [div_self h0]
  filter_upwards [h1, h2, lands_alpha_eventually hc h hQ hper hl] with c' h3 h4 h5 hc'
  have h0' : mult c' ≠ 0 := norm_pos_iff.1 (by linarith)
  have hL' : exp (L + log (mult c' / mult c)) = mult c' := by
    rw [Complex.exp_add, hL, Complex.exp_log (div_ne_zero h0' h0), mul_div_cancel₀ _ h0]
  obtain ⟨p', hp'⟩ := yoccoz_alpha hc' h3 hQ hper hmin (h5 hc') hL'
  obtain rfl : p = p' := eq_of_abs_lt (abs_im_le_log_two hY) (abs_im_le_log_two hp') h4.le
  exact ⟨h3, θ, Q, p, _, hQ, hper, hmin, h5 hc', hL', hp', rfl⟩

/-- The distance to the multiplier. -/
def limbRadius (c : ℂ) : ℝ := Real.sqrt (2 * Real.log 2 * Real.log (max 1 ‖mult c‖))

lemma LimbPt.norm_sub_le (h : 1 < ‖mult c‖) {x : ℂ} (hx : LimbPt c x) (hr : limbRadius c ≤ 1) : ‖x - mult c‖ ≤ 2 * limbRadius c := by
  obtain ⟨θ, Q, p, L, hQ, -, -, -, hL, hY, rfl⟩ := hx
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  have hLre : L.re = Real.log ‖mult c‖ := by rw [← hL, Complex.norm_exp, Real.log_exp]
  have hLpos : 0 < L.re := by rw [hLre]; exact Real.log_pos h
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set u := L - 2 * π * I * p / Q with hu
  have e : (Q : ℂ) * L - 2 * π * I * p = Q * u := by rw [hu]; field_simp
  have h1 : ‖u‖ ≤ limbRadius c := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [max_eq_right h.le, ← hLre]
    rw [e, norm_mul, Complex.norm_natCast, mul_pow] at hY
    have h2 : Q * (Q * ‖u‖ ^ 2) ≤ Q * (2 * Real.log 2 * L.re) := by linarith
    have h3 := le_of_mul_le_mul_left h2 (by linarith)
    nlinarith [sq_nonneg ‖u‖]
  have h2 : mult c = exp (2 * π * I * p / Q) * exp u := by rw [← Complex.exp_add, hu, add_sub_cancel, hL]
  have h3 : ‖exp (2 * π * I * p / Q)‖ = 1 := by
    rw [show 2 * π * I * p / Q = ((2 * π * p / Q : ℝ) : ℂ) * I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
  calc ‖exp (2 * π * I * p / Q) - mult c‖ = ‖exp (2 * π * I * p / Q) * (exp u - 1)‖ := by rw [h2, ← norm_neg]; congr 1; ring
    _ ≤ 2 * ‖u‖ := by rw [norm_mul, h3, one_mul]; exact Complex.norm_exp_sub_one_le (h1.trans hr)
    _ ≤ _ := by linarith

/-! ## The retraction -/

open Classical in
/-- The retraction of `M` onto the closed main cardioid, in the coordinate `mult`: a limb goes to its root. -/
def cardioidMap (c : MandelbrotSet) : ℂ := if h : ‖mult c‖ ≤ 1 then mult c else (exists_limbPt c.2 (not_le.1 h)).choose

lemma cardioidMap_of_le {c : MandelbrotSet} (h : ‖mult c‖ ≤ 1) : cardioidMap c = mult c := by
  rw [cardioidMap, dite_eq_left h]

lemma limbPt_cardioidMap {c : MandelbrotSet} (h : 1 < ‖mult c‖) : LimbPt c (cardioidMap c) := by
  rw [cardioidMap, dite_eq_right (not_le.2 h)]; exact Exists.choose_spec _

/-- The retraction is locally constant off the closed main cardioid. -/
lemma cardioidMap_eventually_eq {c : MandelbrotSet} (h : 1 < ‖mult c‖) : ∀ᶠ c' in 𝓝 c, cardioidMap c' = cardioidMap c := by
  have h1 := (continuous_subtype_val.tendsto c).eventually ((limbPt_cardioidMap h).eventually c.2 h)
  filter_upwards [h1] with c' h2
  exact (limbPt_cardioidMap (h2 c'.2).1).unique c'.2 (h2 c'.2).1 (h2 c'.2).2

/-- **The retraction is continuous.** -/
theorem continuous_cardioidMap : Continuous cardioidMap := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  rcases lt_or_ge 1 ‖mult c‖ with h | h
  · exact continuousAt_const.congr ((cardioidMap_eventually_eq h).mono fun _ e => e.symm)
  have hm : ContinuousAt (fun c' : MandelbrotSet => mult c') c := (continuousAt_mult c.2).comp continuous_subtype_val.continuousAt
  have hR : ContinuousAt (fun c' : MandelbrotSet => limbRadius c') c :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul ((continuousAt_const.max hm.norm).log (by positivity)))
  have hR0 : limbRadius c = 0 := by simp [limbRadius, max_eq_left h]
  have hdist : ∀ᶠ c' in 𝓝 c, ‖cardioidMap c' - mult c'‖ ≤ 2 * limbRadius c' := by
    filter_upwards [hR.eventually_lt continuousAt_const (by rw [hR0]; exact one_pos)] with c' h1
    rcases lt_or_ge 1 ‖mult c'‖ with h2 | h2
    · exact (limbPt_cardioidMap h2).norm_sub_le h2 h1.le
    · rw [cardioidMap_of_le h2, sub_self, norm_zero]; exact mul_nonneg two_pos.le (Real.sqrt_nonneg _)
  have h1 : Tendsto (fun c' : MandelbrotSet => cardioidMap c' - mult c') (𝓝 c) (𝓝 0) :=
    squeeze_zero_norm' hdist (by have := hR.tendsto.const_mul 2; rwa [hR0, mul_zero] at this)
  have h2 := h1.add hm.tendsto
  rw [zero_add, ← cardioidMap_of_le h] at h2
  exact h2.congr fun c' => sub_add_cancel _ _

lemma cardioidMap_pow {c : MandelbrotSet} (h : 1 < ‖mult c‖) : ∃ Q : ℕ, 1 ≤ Q ∧ cardioidMap c ^ Q = 1 := by
  obtain ⟨-, Q, p, -, hQ, -, -, -, -, -, e⟩ := limbPt_cardioidMap h
  have hQ0 : (Q : ℂ) ≠ 0 := by exact_mod_cast (by omega : Q ≠ 0)
  exact ⟨Q, hQ, by rw [e, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hQ0, mul_comm, Complex.exp_int_mul_two_pi_mul_I]⟩

lemma norm_cardioidMap_le (c : MandelbrotSet) : ‖cardioidMap c‖ ≤ 1 := by
  rcases lt_or_ge 1 ‖mult c‖ with h | h
  · obtain ⟨Q, hQ, e⟩ := cardioidMap_pow h
    exact (Complex.norm_eq_one_of_pow_eq_one e (by omega)).le
  · rwa [cardioidMap_of_le h]

/-! ## Connected neighbourhoods -/

/-- **Preimages under a retraction that is locally constant off the retract.** Let `X` be connected, `σ` continuous and locally constant off `W`, and let
every fibre over `V` have exactly one point in `W`. If `W ∩ σ⁻¹(V)` is connected, so is `σ⁻¹(V)`. -/
theorem isPreconnected_preimage_of_retraction {X Y : Type*} [TopologicalSpace X] [NormalSpace X] [PreconnectedSpace X] [TopologicalSpace Y]
    [T1Space Y] {σ : X → Y} (hσ : Continuous σ) {W : Set X} {V : Set Y} (hWV : IsPreconnected (W ∩ σ ⁻¹' V))
    (hloc : ∀ x ∉ W, ∀ᶠ y in 𝓝 x, σ y = σ x) (hfib : ∀ x, σ x ∈ V → ∃ w ∈ W, σ w = σ x ∧ ∀ w' ∈ W, σ w' = σ x → w' = w) :
    IsPreconnected (σ ⁻¹' V) := by
  -- the fibres are connected
  have hfc : ∀ x, σ x ∈ V → IsPreconnected (σ ⁻¹' {σ x}) := by
    intro x hx
    obtain ⟨w, hw, hwx, huniq⟩ := hfib x hx
    have hT : IsClosed (σ ⁻¹' {σ x}) := isClosed_singleton.preimage hσ
    have key : ∀ u v : Set X, IsClosed u → IsClosed v → σ ⁻¹' {σ x} ⊆ u ∪ v → Disjoint u v → w ∈ u → σ ⁻¹' {σ x} ⊆ u := by
      intro u v hu hv huv hd hwu
      have hB : IsClopen (σ ⁻¹' {σ x} ∩ v) := by
        refine ⟨hT.inter hv, isOpen_iff_mem_nhds.2 fun b ⟨hb1, hb2⟩ => ?_⟩
        have hbu : b ∉ u := fun h => disjoint_left.1 hd h hb2
        have hbW : b ∉ W := fun h => hbu (huniq b h hb1 ▸ hwu)
        filter_upwards [hloc b hbW, hu.isOpen_compl.mem_nhds hbu] with y h1 h2
        have h3 : y ∈ σ ⁻¹' {σ x} := h1.trans hb1
        exact ⟨h3, (huv h3).resolve_left h2⟩
      rcases isClopen_iff.1 hB with h | h
      · exact fun y hy => (huv hy).resolve_right fun hyv => (h ▸ (⟨hy, hyv⟩ : y ∈ σ ⁻¹' {σ x} ∩ v) : y ∈ (∅ : Set X))
      · exact absurd (h ▸ mem_univ w : w ∈ σ ⁻¹' {σ x} ∩ v).2 (disjoint_left.1 hd hwu)
    refine (isPreconnected_iff_subset_of_fully_disjoint_closed hT).2 fun u v hu hv huv hd => ?_
    rcases huv (show w ∈ σ ⁻¹' {σ x} from hwx) with h | h
    · exact Or.inl (key u v hu hv huv hd h)
    · exact Or.inr (key v u hv hu (by rwa [union_comm]) hd.symm h)
  rcases (σ ⁻¹' V).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
  · rw [he]; exact isPreconnected_empty
  obtain ⟨w₀, hw₀, hw₀x, -⟩ := hfib x₀ hx₀
  have hw₀N : w₀ ∈ W ∩ σ ⁻¹' V := ⟨hw₀, by rw [mem_preimage, hw₀x]; exact hx₀⟩
  refine isPreconnected_of_forall w₀ fun y hy => ?_
  obtain ⟨w, hw, hwy, -⟩ := hfib y hy
  refine ⟨W ∩ σ ⁻¹' V ∪ σ ⁻¹' {σ y}, union_subset inter_subset_right ?_, Or.inl hw₀N, Or.inr rfl,
    hWV.union w ⟨hw, by rw [mem_preimage, hwy]; exact hy⟩ hwy (hfc y hy)⟩
  rintro x (hx : σ x = σ y); rw [mem_preimage, hx]; exact hy

/-- **Small connected neighbourhoods at the main cardioid**, off the roots of the limbs. -/
theorem exists_open_connected_cardioid {l : ℂ} (hl : ‖l‖ ≤ 1) (hroot : ∀ n : ℕ, 1 ≤ n → l ^ n ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ paramOfMultiplier l ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball (paramOfMultiplier l) ε := by
  have : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.1 isCompact_mandelbrot
  have : PreconnectedSpace MandelbrotSet := isPreconnected_iff_preconnectedSpace.1 isConnected_mandelbrot_set.isPreconnected
  set P : {l : ℂ // ‖l‖ ≤ 1} → MandelbrotSet := fun l => ⟨paramOfMultiplier l, paramOfMultiplier_mem l.2⟩ with hP
  have hPm : ∀ l, mult (P l) = l := fun l => mult_paramOfMultiplier l.2
  have hσP : ∀ l, cardioidMap (P l) = l := fun l => by rw [cardioidMap_of_le (by rw [hPm]; exact l.2), hPm]
  have hPu : ∀ c : MandelbrotSet, ∀ h : ‖mult c‖ ≤ 1, c = P ⟨mult c, h⟩ := fun c h => Subtype.ext (paramOfMultiplier_mult c).symm
  set c₀ := P ⟨l, hl⟩ with hc₀
  -- the fibre of `l` is one point
  have hfib : ∀ c, cardioidMap c = l → c = c₀ := fun c e => by
    rcases lt_or_ge 1 ‖mult c‖ with h | h
    · obtain ⟨Q, hQ, h1⟩ := cardioidMap_pow h
      exact absurd (e ▸ h1) (hroot Q hQ)
    · rw [cardioidMap_of_le h] at e
      rw [hPu c h, hc₀]; congr 1; exact Subtype.ext e
  -- a small preimage
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ c : MandelbrotSet, dist (cardioidMap c) l < δ → (c : ℂ) ∈ ball (paramOfMultiplier l) ε := by
    have hK : IsClosed (cardioidMap '' {c : MandelbrotSet | ε ≤ dist (c : ℂ) (paramOfMultiplier l)}) :=
      ((isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)).isCompact.image continuous_cardioidMap).isClosed
    have hlK : l ∈ (cardioidMap '' {c : MandelbrotSet | ε ≤ dist (c : ℂ) (paramOfMultiplier l)})ᶜ := by
      rintro ⟨c, hc, e⟩
      have h1 : ε ≤ dist (c : ℂ) (paramOfMultiplier l) := hc
      rw [hfib c e] at h1
      exact absurd h1 (not_le.2 (by simpa [hc₀, hP] using hε))
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl l hlK
    exact ⟨δ, hδ, fun c hc => by
      by_contra h1
      exact h hc ⟨c, (not_lt.1 h1 : ε ≤ dist (c : ℂ) (paramOfMultiplier l)), rfl⟩⟩
  set V : Set ℂ := ball l δ ∩ closedBall 0 1 with hV
  have hNeq : cardioidMap ⁻¹' V = cardioidMap ⁻¹' ball l δ := by
    ext c; exact ⟨fun h => h.1, fun h => ⟨h, by simpa using norm_cardioidMap_le c⟩⟩
  have hNc : IsPreconnected (cardioidMap ⁻¹' V) := by
    refine isPreconnected_preimage_of_retraction (W := {c : MandelbrotSet | ‖mult c‖ ≤ 1}) continuous_cardioidMap ?_
      (fun c hc => cardioidMap_eventually_eq (not_le.1 hc)) fun c hc => ?_
    · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
      have e : (Subtype.val '' ({c : MandelbrotSet | ‖mult c‖ ≤ 1} ∩ cardioidMap ⁻¹' V) : Set ℂ) = paramOfMultiplier '' V := by
        ext x; constructor
        · rintro ⟨c, ⟨h1, h2⟩, rfl⟩
          exact ⟨mult c, by rw [← cardioidMap_of_le h1]; exact h2, paramOfMultiplier_mult c⟩
        · rintro ⟨y, hy, rfl⟩
          have hy1 : ‖y‖ ≤ 1 := by simpa using hy.2
          exact ⟨P ⟨y, hy1⟩, ⟨by show ‖mult (P ⟨y, hy1⟩)‖ ≤ 1; rw [hPm]; exact hy1, by rw [mem_preimage, hσP]; exact hy⟩, rfl⟩
      rw [e]
      exact ((convex_ball l δ).inter (convex_closedBall 0 1)).isPreconnected.image _ continuous_paramOfMultiplier.continuousOn
    · refine ⟨P ⟨cardioidMap c, norm_cardioidMap_le c⟩, by show ‖mult (P _)‖ ≤ 1; rw [hPm]; exact norm_cardioidMap_le c, hσP _, fun c' h1 h2 => ?_⟩
      have h1 : ‖mult c'‖ ≤ 1 := h1
      rw [hPu c' h1]; congr 1; exact Subtype.ext ((cardioidMap_of_le h1).symm.trans h2)
  obtain ⟨O, hO, hON⟩ := isOpen_induced_iff.1 (isOpen_ball.preimage continuous_cardioidMap : IsOpen (cardioidMap ⁻¹' ball l δ))
  have hc₀N : c₀ ∈ cardioidMap ⁻¹' ball l δ := by rw [mem_preimage, hσP]; exact mem_ball_self hδ
  have hc₀O : (c₀ : ℂ) ∈ O := by rw [← hON] at hc₀N; exact hc₀N
  have hcap : O ∩ ball (paramOfMultiplier l) ε ∩ MandelbrotSet = Subtype.val '' (cardioidMap ⁻¹' V) := by
    rw [hNeq]; ext x; constructor
    · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨⟨x, h2⟩, hON ▸ h1, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨⟨by rw [← hON] at hc; exact hc, hsmall c hc⟩, c.2⟩
  refine ⟨O ∩ ball (paramOfMultiplier l) ε, hO.inter isOpen_ball, ⟨hc₀O, mem_ball_self hε⟩, ⟨⟨c₀, ⟨hc₀O, mem_ball_self hε⟩, c₀.2⟩, ?_⟩, inter_subset_right⟩
  rw [hcap]; exact hNc.image _ continuous_subtype_val.continuousOn

/-! ## Lemma T -/

/-- **Lemma T at the closed main cardioid off the roots of the limbs.** -/
theorem nonempty_parameterRealization_cardioid {l : ℂ} (hl : ‖l‖ ≤ 1) (hroot : ∀ n : ℕ, 1 ≤ n → l ^ n ≠ 1) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (paramOfMultiplier l) b) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis (fun _ hε => exists_open_connected_cardioid hl hroot hε) b

/-- **Lemma T at the irrational points of the boundary of the main cardioid**: `c = ω/2 - ω²/4`, `ω = e^{2πiθ}`, `θ` irrational. -/
theorem nonempty_parameterRealization_cardioid_irrational {θ : ℝ} (hθ : Irrational θ) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (exp (2 * π * I * θ) / 2 - exp (2 * π * I * θ) ^ 2 / 4) b) := by
  refine nonempty_parameterRealization_cardioid (l := exp (2 * π * I * θ)) ?_ (fun n hn h => ?_) b
  · rw [show 2 * π * I * θ = ((2 * π * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · rw [← Complex.exp_nat_mul] at h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
    have h1 : ((n * θ : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
      push_cast
      exact mul_right_cancel₀ Complex.two_pi_I_ne_zero (by linear_combination hk)
    exact (hθ.natCast_mul (by omega : n ≠ 0)).ne_int k (Complex.ofReal_injective h1)

end

end MLC.Quadratic
