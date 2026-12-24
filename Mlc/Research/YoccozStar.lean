import Mlc.Research.PairTransfer

/-!
# The star of the rays at the fixed point `α` moves continuously with the parameter

Let the rays of the angles `2^i a` of `f_c` continue below the critical level and land at one repelling fixed point `α` (`Star`). There is no
condition on `c`: it is in `M` or not.

* `Star.fixed`, `Star.green`: `α` is fixed, and `E_i(s)` has the potential `log s`.
* **`Star.stable`**: for `c` near `c₀` there is a star of `f_c`, uniformly close to the star of `f_{c₀}` on `1 < s ≤ S`.

Proof of the stability. Above a level `S₀` the rays are the dynamical rays, which are continuous in `c`. Below it `E_i(s)` is pulled back from
`E_{i+1}(s²)` by the branch of the square root that is near the old ray. The error grows by a bounded factor in finitely many steps, and it does not grow
near `α`, because `α` is repelling.

Part of `docs/plans/yoccoz_theorem.md`, step Y2. By hand: classical.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- **The star at `α`**: the continued rays `E_i` of the angles `2^i a`, of period `p`, land at the repelling fixed point `α`. -/
structure Star (c : ℂ) (a : ℝ) (p : ℕ) (E : ℕ → ℝ → ℂ) (α : ℂ) : Prop where
  cont : ∀ i, ContinuousOn (E i) (Ioi 1)
  lands : ∀ i, Tendsto (E i) (𝓝[>] 1) (𝓝 α)
  eq : ∀ i, ∀ s : ℝ, eG c < s → E i s = dynRay c (2 ^ i * a) s
  step : ∀ i, ∀ s : ℝ, 1 < s → fc c (E i s) = E (i + 1) (s ^ 2)
  per : ∀ i, ∀ s : ℝ, 1 < s → E (i + p) s = E i s
  ne : ∀ i, ∀ s : ℝ, 1 < s → E i s ≠ 0
  rep : 1 < ‖2 * α‖

variable {c c₀ α α₀ : ℂ} {a : ℝ} {p : ℕ} {E E₀ : ℕ → ℝ → ℂ}

lemma one_le_eG (c : ℂ) : 1 ≤ eG c := Real.one_le_exp (green_function_nonneg c 0)

lemma exists_pow_gt {s : ℝ} (hs : 1 < s) (B : ℝ) : ∃ n : ℕ, B < s ^ (2 ^ n) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hs
  exact ⟨n, hn.trans_le (pow_le_pow_right₀ hs.le (Nat.lt_two_pow_self).le)⟩

lemma tendsto_sq_nhdsGT_one : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 1) (𝓝[>] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Tendsto (fun s : ℝ => s ^ 2) (𝓝 1) (𝓝 (1 ^ 2)) := (continuous_pow 2).tendsto 1
    rw [one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs using one_lt_pow₀ (show (1 : ℝ) < s from hs) two_ne_zero

namespace Star

lemma fixed (h : Star c a p E α) : fc c α = α := by
  have h1 : Tendsto (fun s => fc c (E 0 s)) (𝓝[>] 1) (𝓝 (fc c α)) := ((continuous_fc c).tendsto α).comp (h.lands 0)
  have h2 : Tendsto (fun s : ℝ => E 1 (s ^ 2)) (𝓝[>] 1) (𝓝 α) := (h.lands 1).comp tendsto_sq_nhdsGT_one
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs using (h.step 0 s hs).symm

lemma iterate (h : Star c a p E α) (n i : ℕ) {s : ℝ} (hs : 1 < s) : (fc c)^[n] (E i s) = E (i + n) (s ^ 2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h.step _ _ (one_lt_pow₀ hs (by positivity)), ← pow_mul, ← pow_succ]
    rfl

lemma green (h : Star c a p E α) (i : ℕ) {s : ℝ} (hs : 1 < s) : green_function c (E i s) = Real.log s := by
  obtain ⟨n, hn⟩ := exists_pow_gt hs (eG c)
  have h1 := PuzzleBase.green_iterate (c := c) n (E i s)
  rw [h.iterate n i hs, h.eq _ _ hn, green_dynRay hn, Real.log_pow] at h1
  push_cast at h1
  exact (mul_left_cancel₀ (by positivity) h1).symm

lemma alpha_ne (h : Star c a p E α) : α ≠ 0 := fun e => by
  have := h.rep; rw [e, mul_zero, norm_zero] at this; linarith

lemma mod (h : Star c a p E α) (i : ℕ) {s : ℝ} (hs : 1 < s) : E i s = E (i % p) s := by
  have key : ∀ k j, E (j + p * k) s = E j s := fun k j => by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← add_assoc, h.per _ _ hs, ih]
  conv_lhs => rw [← Nat.mod_add_div i p]
  exact key _ _

/-- The star is away from the critical point on compact ranges of potentials. -/
lemma exists_norm_ge (h : Star c a p E α) (hp : 1 ≤ p) (S : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ i, ∀ s, 1 < s → s ≤ S → m ≤ ‖E i s‖ := by
  have key : ∀ i, ∃ m : ℝ, 0 < m ∧ ∀ s, 1 < s → s ≤ S → m ≤ ‖E i s‖ := fun i => by
    rcases le_or_gt S 1 with hS | hS
    · exact ⟨1, one_pos, fun s h1 h2 => by linarith⟩
    have hc : ContinuousOn (fun s => ‖closeAt (E i) α s‖) (Icc 1 S) :=
      ((continuousOn_closeAt (h.cont i) (h.lands i)).mono Icc_subset_Ici_self).norm
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hS.le) hc
    refine ⟨‖closeAt (E i) α s₀‖, ?_, fun s h1 h2 => ?_⟩
    · refine norm_pos_iff.2 (?_ : closeAt (E i) α s₀ ≠ 0)
      rcases hs₀.1.eq_or_lt with e | e
      · rw [← e]; simpa [closeAt] using h.alpha_ne
      · rw [closeAt_of_ne e.ne']; exact h.ne i _ e
    · have := hmin (show s ∈ Icc 1 S from ⟨h1.le, h2⟩)
      simp only [mem_ofPred_eq, closeAt_of_ne h1.ne'] at this
      exact this
  choose m hm0 hm using key
  obtain ⟨j, hj, hjm⟩ := Finset.exists_min_image (Finset.range p) m ⟨0, Finset.mem_range.2 hp⟩
  exact ⟨m j, hm0 j, fun i s h1 h2 => (hjm _ (Finset.mem_range.2 (Nat.mod_lt i hp))).trans (by rw [h.mod i h1]; exact hm _ s h1 h2)⟩

/-- The star near `α`. -/
lemma exists_near (h : Star c a p E α) (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) : ∃ s₁ : ℝ, 1 < s₁ ∧ ∀ i, ∀ s, 1 < s → s ≤ s₁ → ‖E i s - α‖ < ε := by
  have key : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ i ∈ Finset.range p, ‖E i s - α‖ < ε := by
    refine (Finset.eventually_all _).2 fun i _ => ?_
    filter_upwards [(h.lands i) (ball_mem_nhds α hε)] with s hs
    simpa [dist_eq_norm] using hs
  obtain ⟨s₁, hs₁, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  exact ⟨s₁, hs₁, fun i s h1 h2 => by rw [h.mod i h1]; exact H ⟨h1, h2⟩ _ (Finset.mem_range.2 (Nat.mod_lt i hp))⟩

end Star

/-! ## The square root near `1` -/

/-- The branch of the square root of `x` near `e`: `e √(x/e²)`. -/
def nearSqrt (e x : ℂ) : ℂ := e * (x / e ^ 2) ^ (1 / 2 : ℂ)

lemma nearSqrt_sq {e x : ℂ} (he : e ≠ 0) : nearSqrt e x ^ 2 = x := by
  unfold nearSqrt
  rw [mul_pow, ← Complex.cpow_nat_mul]
  norm_num
  field_simp

/-- `|√(x/e²) - 1| ≤ |x - e²|/|e|²`, and better near `e²`. -/
lemma nearSqrt_sub {e x : ℂ} {δ : ℝ} (he : e ≠ 0) (hx : ‖x - e ^ 2‖ ≤ δ) :
    ‖nearSqrt e x - e‖ ≤ δ / ‖e‖ ∧ ‖nearSqrt e x - e‖ * (2 - δ / ‖e‖ ^ 2) ≤ δ / ‖e‖ := by
  have hn : 0 < ‖e‖ := norm_pos_iff.2 he
  set R := (x / e ^ 2) ^ (1 / 2 : ℂ) with hR
  have hRe : 0 ≤ R.re := by
    rw [hR, Complex.cpow_def]
    split_ifs with h1 h2
    · norm_num at h2
    · simp
    · rw [Complex.exp_re]
      refine mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc ?_)
      have e1 : (Complex.log (x / e ^ 2) * (1 / 2)).im = (x / e ^ 2).arg / 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.log_im]; ring
      rw [e1]
      constructor <;> linarith [Complex.neg_pi_lt_arg (x / e ^ 2), Complex.arg_le_pi (x / e ^ 2)]
  have hsq : R ^ 2 = x / e ^ 2 := by rw [hR, ← Complex.cpow_nat_mul]; norm_num
  have hmul : ‖R - 1‖ * ‖R + 1‖ ≤ δ / ‖e‖ ^ 2 := by
    rw [← norm_mul, show (R - 1) * (R + 1) = (x - e ^ 2) / e ^ 2 by rw [sub_div, div_self (pow_ne_zero 2 he), ← hsq]; ring, norm_div, norm_pow]
    gcongr
  have h1 : 1 ≤ ‖R + 1‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp; exact hRe
  have h2 : ‖R - 1‖ ≤ δ / ‖e‖ ^ 2 := by nlinarith [norm_nonneg (R - 1)]
  have h3 : 2 - δ / ‖e‖ ^ 2 ≤ ‖R + 1‖ := by
    have : (2 : ℝ) ≤ ‖R + 1‖ + ‖R - 1‖ := by
      have := norm_sub_le (R + 1) (R - 1)
      rw [show R + 1 - (R - 1) = 2 by ring] at this
      simpa using this
    linarith
  have e1 : ‖nearSqrt e x - e‖ = ‖e‖ * ‖R - 1‖ := by rw [← norm_mul]; congr 1; unfold nearSqrt; ring
  have e2 : δ / ‖e‖ = ‖e‖ * (δ / ‖e‖ ^ 2) := by field_simp
  rw [e1, e2]
  refine ⟨by gcongr, ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans hmul) hn.le

lemma nearSqrt_slit {e x : ℂ} (he : e ≠ 0) (hx : ‖x - e ^ 2‖ < ‖e‖ ^ 2) : x / e ^ 2 ∈ slitPlane := by
  refine Complex.mem_slitPlane_of_norm_lt_one (z := x / e ^ 2 - 1) ?_ |> fun h => by simpa using h
  rw [show x / e ^ 2 - 1 = (x - e ^ 2) / e ^ 2 by rw [sub_div, div_self (pow_ne_zero 2 he)], norm_div, norm_pow, div_lt_one (by positivity)]
  exact hx

/-- The root of `w²  = x` near `e` is `nearSqrt e x`. -/
lemma eq_nearSqrt {e x w : ℂ} (he : e ≠ 0) (hw : w ^ 2 = x) (h : ‖w - e‖ < ‖e‖ / 2) (hx : ‖x - e ^ 2‖ < ‖e‖ ^ 2) : w = nearSqrt e x := by
  have hn : 0 < ‖e‖ := norm_pos_iff.2 he
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hw.trans (nearSqrt_sq he).symm) with h1 | h1
  · exact h1
  · exfalso
    have h2 := (nearSqrt_sub (x := x) he le_rfl).1
    have h3 : ‖nearSqrt e x - e‖ < ‖e‖ := h2.trans_lt ((div_lt_iff₀ hn).2 (by rw [← sq]; exact hx))
    have h4 : ‖2 * e‖ ≤ ‖w - e‖ + ‖nearSqrt e x - e‖ := by
      rw [show 2 * e = -((w - e) + (nearSqrt e x - e)) by rw [h1]; ring, norm_neg]; exact norm_add_le _ _
    rw [norm_mul] at h4
    norm_num at h4
    -- `w` is within `|e|/2` of `e`, and `-w` within `|e|`
    linarith

/-! ## The pull-back of the rays -/

/-- **The rays below the level `S`**, pulled back by the maps `Φ_{i,s}`. -/
lemma exists_pullback (c : ℂ) (a : ℝ) (Φ : ℕ → ℝ → ℂ → ℂ) (S : ℝ) : ∃ E : ℕ → ℝ → ℂ,
    (∀ i s, S < s → E i s = dynRay c (2 ^ i * a) s) ∧ (∀ i s, 1 < s → s ≤ S → E i s = Φ i s (E (i + 1) (s ^ 2))) := by
  classical
  let F : ℕ → ℕ → ℝ → ℂ := fun n => n.rec (fun i s => dynRay c (2 ^ i * a) s) fun _ G i s => Φ i s (G (i + 1) (s ^ 2))
  have hex : ∀ s : ℝ, 1 < s → ∃ n : ℕ, S < s ^ 2 ^ n := fun s hs => exists_pow_gt hs S
  refine ⟨fun i s => if h : ∃ n : ℕ, S < s ^ 2 ^ n then F (Nat.find h) i s else 0, fun i s hs => ?_, fun i s h1 h2 => ?_⟩
  · have h : ∃ n : ℕ, S < s ^ 2 ^ n := ⟨0, by simpa using hs⟩
    have h0 : Nat.find h = 0 := (Nat.find_eq_zero h).2 (by simpa using hs)
    simp only [dite_eq_left h, h0]; rfl
  · have hs2 : 1 < s ^ 2 := one_lt_pow₀ h1 two_ne_zero
    have h := hex s h1
    have h' := hex _ hs2
    have e : Nat.find h = Nat.find h' + 1 := by
      rw [Nat.find_eq_iff]
      refine ⟨?_, fun j hj => ?_⟩
      · have := Nat.find_spec h'
        rwa [← pow_mul, ← pow_succ'] at this
      · rcases j with _ | j
        · simpa using h2
        · have := Nat.find_min h' (show j < Nat.find h' by omega)
          rwa [← pow_mul, ← pow_succ'] at this
    simp only [dite_eq_left h, dite_eq_left h', e]; rfl

/-- Descent from the high levels. -/
lemma level_induction {T : ℝ} {P : ℕ → ℝ → Prop} (h0 : ∀ i s, T < s → P i s) (h1 : ∀ i s, 1 < s → s ≤ T → P (i + 1) (s ^ 2) → P i s) :
    ∀ i s, 1 < s → P i s := by
  have key : ∀ n i s, 1 < s → T < s ^ 2 ^ n → P i s := by
    intro n
    induction n with
    | zero => exact fun i s _ h => h0 i s (by simpa using h)
    | succ n ih =>
      intro i s hs h
      rcases le_or_gt s T with h2 | h2
      · exact h1 i s hs h2 (ih _ _ (one_lt_pow₀ hs two_ne_zero) (by rwa [← pow_mul, ← pow_succ']))
      · exact h0 i s h2
  intro i s hs
  obtain ⟨n, hn⟩ := exists_pow_gt hs T
  exact key n i s hs hn

/-- The one-step estimate. -/
lemma pull_step {e x x₀ c c₀ : ℂ} {b η : ℝ} (he : e ≠ 0) (hx₀ : fc c₀ e = x₀) (hx : ‖x - x₀‖ ≤ b) (hc : ‖c - c₀‖ ≤ η) :
    ‖x - c - e ^ 2‖ ≤ b + η ∧ ‖nearSqrt e (x - c) - e‖ ≤ (b + η) / ‖e‖ ∧
      ‖nearSqrt e (x - c) - e‖ * (2 - (b + η) / ‖e‖ ^ 2) ≤ (b + η) / ‖e‖ := by
  have h : ‖x - c - e ^ 2‖ ≤ b + η := by
    rw [show x - c - e ^ 2 = (x - x₀) - (c - c₀) by rw [← hx₀, fc_eq]; ring]
    exact (norm_sub_le _ _).trans (add_le_add hx hc)
  exact ⟨h, nearSqrt_sub he h⟩

/-- The error does not grow near a repelling point. -/
lemma no_growth {γ μ g w B : ℝ} (hγ : 2 * μ = 1 + 2 * γ) (hγ0 : 0 < γ) (hμ : 0 < μ) (hg : μ ≤ g) (hB : (1 + γ) * B ≤ γ * μ) (hw : 0 ≤ w)
    (h : w * (2 - (B + γ * B) / g ^ 2) ≤ (B + γ * B) / g) : w ≤ B := by
  have hg0 : 0 < g := hμ.trans_le hg
  by_contra hcon
  push Not at hcon
  have p4 : w * (2 * g ^ 2 - (B + γ * B)) ≤ (B + γ * B) * g := by
    have := mul_le_mul_of_nonneg_right h (sq_nonneg g)
    have e1 : w * (2 - (B + γ * B) / g ^ 2) * g ^ 2 = w * (2 * g ^ 2 - (B + γ * B)) := by field_simp
    have e2 : (B + γ * B) / g * g ^ 2 = (B + γ * B) * g := by field_simp
    rwa [e1, e2] at this
  have q1 : (1 + 2 * γ) * g ≤ 2 * g ^ 2 := by nlinarith
  have q2 : (B + γ * B) ≤ γ * g := by nlinarith
  have q3 : (1 + γ) * g ≤ 2 * g ^ 2 - (B + γ * B) := by linarith
  have q4 : B * ((1 + γ) * g) < w * ((1 + γ) * g) := mul_lt_mul_of_pos_right hcon (by positivity)
  have q5 : w * ((1 + γ) * g) ≤ w * (2 * g ^ 2 - (B + γ * B)) := mul_le_mul_of_nonneg_left q3 hw
  linarith

set_option maxHeartbeats 1000000 in
/-- **The star is stable.** Let the star of `f_{c₀}` be given. For `c` near `c₀` there is a star of `f_c` with the same angles, close to it on
`1 < s ≤ S`. -/
theorem Star.stable (h : Star c₀ a p E₀ α₀) (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) (S : ℝ) :
    ∀ᶠ c in 𝓝 c₀, ∃ (E : ℕ → ℝ → ℂ) (α : ℂ), Star c a p E α ∧ ‖α - α₀‖ < ε ∧ ∀ i s, 1 < s → s ≤ S → ‖E i s - E₀ i s‖ < ε := by
  -- the constants
  obtain ⟨T, hTS, hT0⟩ : ∃ T : ℝ, S ≤ T ∧ eG c₀ < T := ⟨max S (eG c₀ + 1), le_max_left _ _, (lt_add_one _).trans_le (le_max_right _ _)⟩
  have hT1 : 1 < T := (one_le_eG c₀).trans_lt hT0
  have hTT : T < T ^ 2 := by nlinarith
  have hTT4 : T ^ 2 < T ^ 4 := pow_lt_pow_right₀ hT1 (by norm_num)
  obtain ⟨m, hm0, hm⟩ := h.exists_norm_ge hp (T ^ 4)
  set κ := ‖α₀‖ with hκ
  have hκ1 : 1 / 2 < κ := by have := h.rep; rw [norm_mul] at this; norm_num at this; linarith
  set μ := (κ + 1 / 2) / 2 with hμ
  have hμ1 : 1 / 2 < μ := by rw [hμ]; linarith
  have hμκ : μ < κ := by rw [hμ]; linarith
  set τ := κ - μ with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  set γ := (2 * μ - 1) / 2 with hγ
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  obtain ⟨s₁, hs₁, hnear⟩ := h.exists_near hp (ε := min τ (γ / 4)) (lt_min hτ0 (by linarith))
  obtain ⟨N, hN⟩ := exists_pow_gt hs₁ T
  set A := max 1 (2 / m) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  have hAm : 2 / m ≤ A := le_max_right _ _
  obtain ⟨B, hB0, hBε, hBm, hBμ, hBγ, hBm'⟩ : ∃ B : ℝ, 0 < B ∧ B < ε ∧ B < m ^ 2 / 2 ∧ (1 + γ) * B ≤ γ * μ ∧ B ≤ γ / 4 ∧ B < m / 2 := by
    have h1 : 0 < min (min ε (m ^ 2 / 2)) (min (min (γ * μ / (1 + γ)) (γ / 4)) (m / 2)) := by
      refine lt_min (lt_min hε (by positivity)) (lt_min (lt_min (by positivity) (by positivity)) (by positivity))
    refine ⟨min (min ε (m ^ 2 / 2)) (min (min (γ * μ / (1 + γ)) (γ / 4)) (m / 2)) / 2, by linarith, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [(min_le_left (min ε (m ^ 2 / 2)) (min (min (γ * μ / (1 + γ)) (γ / 4)) (m / 2))).trans (min_le_left _ _)]
    · linarith [(min_le_left (min ε (m ^ 2 / 2)) (min (min (γ * μ / (1 + γ)) (γ / 4)) (m / 2))).trans (min_le_right _ _)]
    · rw [mul_comm, ← le_div_iff₀ (by positivity)]
      linarith [(min_le_right (min ε (m ^ 2 / 2)) (min (min (γ * μ / (1 + γ)) (γ / 4)) (m / 2))).trans ((min_le_left _ _).trans (min_le_left _ _))]
    · linarith [(min_le_right (min ε (m ^ 2 / 2)) (min (min (γ * μ / (1 + γ)) (γ / 4)) (m / 2))).trans ((min_le_left _ _).trans (min_le_right _ _))]
    · linarith [(min_le_right (min ε (m ^ 2 / 2)) (min (min (γ * μ / (1 + γ)) (γ / 4)) (m / 2))).trans (min_le_right _ _)]
  set β := B / A ^ N with hβ
  have hAN : 0 < A ^ N := by positivity
  have hβ0 : 0 < β := by positivity
  have hβB : ∀ n ≤ N, β * A ^ n ≤ B := fun n hn => by
    rw [hβ, div_mul_eq_mul_div, div_le_iff₀ hAN]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 hn) hB0.le
  have hβB0 : β ≤ B := by simpa using hβB 0 (Nat.zero_le _)
  -- the fixed point
  have hα0 : (1 : ℂ) - 4 * c₀ = (2 * α₀ - 1) ^ 2 := by have := h.fixed; rw [fc_eq] at this; linear_combination -4 * this
  have hfixev : ∀ᶠ c in 𝓝 c₀, ∃ α, fc c α = α ∧ ‖α - α₀‖ < min ε (γ / 4) := by
    have hne : 2 * α₀ - 1 ≠ 0 := fun e => by
      have := h.rep; rw [show 2 * α₀ = 1 by linear_combination e, norm_one] at this; exact lt_irrefl _ this
    have hcont : Tendsto (fun c : ℂ => ‖(1 - 4 * c) - (2 * α₀ - 1) ^ 2‖ / ‖2 * α₀ - 1‖) (𝓝 c₀) (𝓝 0) := by
      have : Continuous fun c : ℂ => ‖(1 - 4 * c) - (2 * α₀ - 1) ^ 2‖ / ‖2 * α₀ - 1‖ := by fun_prop
      have h1 := this.tendsto c₀
      rwa [hα0, sub_self, norm_zero, zero_div] at h1
    filter_upwards [hcont.eventually (gt_mem_nhds (lt_min hε (by linarith : 0 < γ / 4)))] with c hc
    refine ⟨(1 + nearSqrt (2 * α₀ - 1) (1 - 4 * c)) / 2, ?_, ?_⟩
    · have := nearSqrt_sq (x := 1 - 4 * c) hne
      rw [fc_eq]; linear_combination this / 4
    · have h1 := (nearSqrt_sub (x := 1 - 4 * c) hne le_rfl).1.trans_lt hc
      rw [show (1 + nearSqrt (2 * α₀ - 1) (1 - 4 * c)) / 2 - α₀ = (nearSqrt (2 * α₀ - 1) (1 - 4 * c) - (2 * α₀ - 1)) / 2 by ring, norm_div]
      norm_num
      have := norm_nonneg (nearSqrt (2 * α₀ - 1) (1 - 4 * c) - (2 * α₀ - 1))
      rw [lt_min_iff] at h1
      constructor <;> linarith [h1.1, h1.2]
  -- the rays above `T`
  have hGev : ∀ᶠ c in 𝓝 c₀, eG c < T :=
    ((Real.continuous_exp.comp continuous_green_zero).continuousAt (x := c₀)).eventually (gt_mem_nhds hT0)
  have hray : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ Finset.range p, ∀ s ∈ Icc T (T ^ 4), ‖dynRay c (2 ^ i * a) s - E₀ i s‖ < β := by
    refine (Finset.eventually_all _).2 fun i _ => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hsG : eG c₀ < s := hT0.trans_le hs.1
    have hO : IsOpen {q : ℂ × ℝ × ℝ | Real.exp (green_function q.1 0) < q.2.2} :=
      isOpen_lt (Real.continuous_exp.comp (continuous_green_zero.comp continuous_fst)) (by fun_prop)
    have c1 : ContinuousAt (fun q : ℂ × ℝ => dynRay q.1 (2 ^ i * a) q.2) (c₀, s) :=
      ContinuousAt.comp (g := fun q : ℂ × ℝ × ℝ => dynRay q.1 q.2.1 q.2.2) (f := fun q : ℂ × ℝ => (q.1, 2 ^ i * a, q.2))
        (continuousOn_dynRay.continuousAt (hO.mem_nhds hsG)) (by fun_prop)
    have c2 : ContinuousAt (fun q : ℂ × ℝ => E₀ i q.2) (c₀, s) :=
      ContinuousAt.comp (g := E₀ i) (f := fun q : ℂ × ℝ => q.2)
        ((h.cont i).continuousAt (Ioi_mem_nhds ((one_le_eG c₀).trans_lt hsG))) (by fun_prop)
    refine (c1.sub c2).norm.eventually (gt_mem_nhds ?_)
    show ‖dynRay c₀ (2 ^ i * a) s - E₀ i s‖ < β
    rw [h.eq i s hsG, sub_self, norm_zero]; exact hβ0
  have hcev : ∀ᶠ c in 𝓝 c₀, ‖c - c₀‖ < min β (γ * β) := by
    filter_upwards [ball_mem_nhds c₀ (lt_min hβ0 (mul_pos hγ0 hβ0))] with c hc
    simpa [dist_eq_norm] using hc
  filter_upwards [hfixev, hGev, hray, hcev] with c ⟨α, hαf, hαε⟩ hcT hcr hcc
  rw [lt_min_iff] at hαε hcc
  obtain ⟨E, hE0, hE1⟩ := exists_pullback c a (fun i s x => nearSqrt (E₀ i s) (x - c)) (T ^ 2)
  -- the angles have the period `p`
  have hang : ∃ n : ℤ, (2 : ℝ) ^ p * a = a + n := by
    set s := max (eG c₀) 1 + 1
    have hs : eG c₀ < s := (le_max_left _ _).trans_lt (lt_add_one _)
    have h1 := h.per 0 s ((one_le_eG c₀).trans_lt hs)
    rw [h.eq _ _ hs, h.eq _ _ hs] at h1
    obtain ⟨-, k, hk⟩ := dynRay_eq hs hs h1
    exact ⟨k, by simpa using hk⟩
  obtain ⟨n₀, hn₀⟩ := hang
  have hdper : ∀ i s, eG c < s → dynRay c (2 ^ (i + p) * a) s = dynRay c (2 ^ i * a) s := fun i s hs => by
    rw [pow_add, mul_assoc, hn₀, mul_add, show (2 : ℝ) ^ i * (n₀ : ℝ) = ((2 ^ i * n₀ : ℤ) : ℝ) by push_cast; ring]
    exact dynRay_add_int c _ _ ((eG_pos c).trans hs)
  have hcr' : ∀ i s, T ≤ s → s ≤ T ^ 4 → ‖dynRay c (2 ^ i * a) s - E₀ i s‖ ≤ β := by
    intro i s h1 h2
    have key : ∀ k j, dynRay c (2 ^ (j + p * k) * a) s = dynRay c (2 ^ j * a) s := fun k j => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.mul_succ, ← add_assoc, hdper _ _ (hcT.trans_le h1), ih]
    have := key (i / p) (i % p)
    rw [Nat.mod_add_div] at this
    rw [this, h.mod i (hT1.trans_le h1)]
    exact (hcr _ (Finset.mem_range.2 (Nat.mod_lt i hp)) s ⟨h1, h2⟩).le
  -- the rays above `T` are the dynamical rays
  have hE0' : ∀ i s, T < s → E i s = dynRay c (2 ^ i * a) s := by
    intro i s hs
    rcases le_or_gt s (T ^ 2) with h2 | h2
    · have h1 : 1 < s := hT1.trans hs
      have hs2 : T ^ 2 < s ^ 2 := pow_lt_pow_left₀ hs (by linarith) two_ne_zero
      have hs4 : s ^ 2 ≤ T ^ 4 := by
        rw [show T ^ 4 = (T ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (by linarith) h2 2
      have he := h.ne i s h1
      have hge := hm i s h1 (h2.trans hTT4.le)
      obtain ⟨p1, -, -⟩ := pull_step he (h.step i s h1) (hcr' (i + 1) (s ^ 2) (hTT.trans hs2).le hs4) hcc.1.le
      rw [hE1 i s h1 h2, hE0 _ _ hs2]
      refine (eq_nearSqrt he ?_ ?_ ?_).symm
      · have := fc_dynRay (c := c) (ξ := 2 ^ i * a) (hcT.trans hs)
        rw [fc_eq, ← mul_assoc, ← pow_succ'] at this
        linear_combination this
      · exact (hcr' i s hs.le (h2.trans hTT4.le)).trans_lt (by linarith)
      · refine p1.trans_lt ?_
        nlinarith
    · exact hE0 i s h2
  -- the first estimate
  have hest1 : ∀ n ≤ N, ∀ i s, 1 < s → s ≤ T ^ 4 → T < s ^ 2 ^ n → ‖E i s - E₀ i s‖ ≤ β * A ^ n := by
    intro n
    induction n with
    | zero =>
      intro _ i s _ h2 h3
      rw [pow_zero, pow_one] at h3
      rw [hE0' i s h3, pow_zero, mul_one]
      exact hcr' i s h3.le h2
    | succ n ih =>
      intro hn i s h1 h2 h3
      rcases lt_or_ge T s with h4 | h4
      · rw [hE0' i s h4]
        exact (hcr' i s h4.le h2).trans (le_mul_of_one_le_right hβ0.le (one_le_pow₀ hA1))
      · have hs2 : s ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
        have hb := ih (by omega) (i + 1) (s ^ 2) (one_lt_pow₀ h1 two_ne_zero) (hs2.trans hTT4.le) (by rwa [← pow_mul, ← pow_succ'])
        have hge := hm i s h1 h2
        obtain ⟨-, p2, -⟩ := pull_step (h.ne i s h1) (h.step i s h1) hb hcc.1.le
        rw [hE1 i s h1 (h4.trans hTT.le)]
        refine p2.trans ?_
        have hbβ : β ≤ β * A ^ n := le_mul_of_one_le_right hβ0.le (one_le_pow₀ hA1)
        calc (β * A ^ n + β) / ‖E₀ i s‖ ≤ (2 * (β * A ^ n)) / m := by gcongr; linarith
          _ = β * A ^ n * (2 / m) := by ring
          _ ≤ β * A ^ n * A := by gcongr
          _ = β * A ^ (n + 1) := by ring
  -- near `α` the error does not grow
  have hest : ∀ i s, 1 < s → s ≤ T ^ 4 → ‖E i s - E₀ i s‖ ≤ B := by
    refine level_induction (T := s₁) (P := fun i s => s ≤ T ^ 4 → ‖E i s - E₀ i s‖ ≤ B) (fun i s hs h2 => ?_) fun i s h1 h2 ih h3 => ?_
    · exact (hest1 N le_rfl i s (hs₁.trans hs) h2 (hN.trans (pow_lt_pow_left₀ hs (by linarith) (by positivity)))).trans (hβB N le_rfl)
    · rcases lt_or_ge T s with h4 | h4
      · rw [hE0' i s h4]; exact (hcr' i s h4.le h3).trans hβB0
      have hs2 : s ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
      have hb := ih (hs2.trans hTT4.le)
      have hn := (hnear i s h1 h2).trans_le (min_le_left _ _)
      have hge : μ ≤ ‖E₀ i s‖ := by
        have : κ ≤ ‖E₀ i s‖ + ‖E₀ i s - α₀‖ := by
          rw [hκ, show α₀ = E₀ i s - (E₀ i s - α₀) by ring]
          simpa using norm_sub_le (E₀ i s) (E₀ i s - α₀)
        rw [hτ] at hn; linarith
      have hη : ‖c - c₀‖ ≤ γ * B := hcc.2.le.trans (mul_le_mul_of_nonneg_left hβB0 hγ0.le)
      obtain ⟨-, -, p3⟩ := pull_step (h.ne i s h1) (h.step i s h1) hb hη
      rw [hE1 i s h1 (h4.trans hTT.le)]
      exact no_growth (by rw [hγ]; ring) hγ0 (by linarith) hge hBμ (norm_nonneg _) p3
  -- the value whose root is taken
  have hslit : ∀ i s, 1 < s → s ≤ T ^ 2 → ‖E (i + 1) (s ^ 2) - c - E₀ i s ^ 2‖ < ‖E₀ i s‖ ^ 2 := fun i s h1 h2 => by
    have hs4 : s ^ 2 ≤ T ^ 4 := by
      rw [show T ^ 4 = (T ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (by linarith) h2 2
    have hge := hm i s h1 (h2.trans hTT4.le)
    refine (pull_step (h.ne i s h1) (h.step i s h1) (hest _ _ (one_lt_pow₀ h1 two_ne_zero) hs4) hcc.1.le).1.trans_lt ?_
    nlinarith
  have hstep : ∀ i s, 1 < s → fc c (E i s) = E (i + 1) (s ^ 2) := fun i s h1 => by
    rcases le_or_gt s (T ^ 2) with h2 | h2
    · rw [fc_eq, hE1 i s h1 h2, nearSqrt_sq (h.ne i s h1)]; ring
    · have h3 : T < s := hTT.trans h2
      have h4 : T < s ^ 2 := h3.trans (by nlinarith)
      rw [hE0' i s h3, hE0' _ _ h4, fc_dynRay (hcT.trans h3), ← mul_assoc, ← pow_succ']
  have hcont : ∀ i s, 1 < s → ContinuousAt (E i) s := by
    refine level_induction (T := T) (P := fun i s => ContinuousAt (E i) s) (fun i s hs => ?_) fun i s h1 h2 ih => ?_
    · refine ((continuousOn_dynRay_level c (2 ^ i * a)).continuousAt (Ioi_mem_nhds (hcT.trans hs))).congr ?_
      filter_upwards [Ioi_mem_nhds hs] with t ht using (hE0' i t ht).symm
    · have e : (fun t => nearSqrt (E₀ i t) (E (i + 1) (t ^ 2) - c)) =ᶠ[𝓝 s] E i := by
        filter_upwards [Ioo_mem_nhds h1 (h2.trans_lt hTT)] with t ht using (hE1 i t ht.1 ht.2.le).symm
      refine ContinuousAt.congr ?_ e
      have c0 : ContinuousAt (E₀ i) s := (h.cont i).continuousAt (Ioi_mem_nhds h1)
      have c1 : ContinuousAt (fun t : ℝ => E (i + 1) (t ^ 2)) s :=
        ContinuousAt.comp (g := E (i + 1)) (f := fun t : ℝ => t ^ 2) ih (by fun_prop)
      exact c0.mul (((c1.sub continuousAt_const).div (c0.pow 2) (pow_ne_zero 2 (h.ne i s h1))).cpow continuousAt_const
        (nearSqrt_slit (h.ne i s h1) (hslit i s h1 (h2.trans hTT.le))))
  -- the landing
  have hsα : ∀ i s, 1 < s → s ≤ s₁ → s ≤ T ^ 4 → ‖E i s - α₀‖ ≤ γ / 2 := fun i s h1 h2 h3 => by
    have q1 := hest i s h1 h3
    have q2 := (hnear i s h1 h2).trans_le (min_le_right _ _)
    rw [show E i s - α₀ = (E i s - E₀ i s) + (E₀ i s - α₀) by ring]
    exact (norm_add_le _ _).trans (by linarith)
  have hcontr : ∀ i s, 1 < s → s ≤ s₁ → s ≤ T ^ 4 → (1 + γ) * ‖E i s - α‖ ≤ ‖E (i + 1) (s ^ 2) - α‖ := fun i s h1 h2 h3 => by
    have e : E (i + 1) (s ^ 2) - α = (E i s + α) * (E i s - α) := by
      rw [← hstep i s h1]
      nth_rewrite 1 [← hαf]
      rw [fc_eq, fc_eq]; ring
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have q1 := hsα i s h1 h2 h3
    have q2 : ‖2 * α₀‖ ≤ ‖E i s + α‖ + (‖E i s - α₀‖ + ‖α - α₀‖) := by
      rw [show 2 * α₀ = (E i s + α) - ((E i s - α₀) + (α - α₀)) by ring]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    rw [norm_mul] at q2
    norm_num at q2
    have q3 : 1 + 2 * γ = 2 * μ := by rw [hγ]; ring
    linarith [hαε.2]
  set s₂ := min s₁ T with hs₂
  have hs₂1 : 1 < s₂ := lt_min hs₁ hT1
  have hdec : ∀ n i s, 1 < s → s ^ 2 ^ n ≤ s₂ → (1 + γ) ^ n * ‖E i s - α‖ ≤ γ := by
    intro n
    induction n with
    | zero =>
      intro i s h1 h2
      rw [pow_zero, pow_one] at h2
      have q1 := hsα i s h1 (h2.trans (min_le_left _ _)) ((h2.trans (min_le_right _ _)).trans (hTT.trans hTT4).le)
      rw [pow_zero, one_mul, show E i s - α = (E i s - α₀) - (α - α₀) by ring]
      exact (norm_sub_le _ _).trans (by linarith [hαε.2])
    | succ n ih =>
      intro i s h1 h2
      have h3 : s ≤ s₂ := le_trans (le_self_pow₀ h1.le (by positivity)) h2
      have q1 := hcontr i s h1 (h3.trans (min_le_left _ _)) ((h3.trans (min_le_right _ _)).trans (hTT.trans hTT4).le)
      have q2 := ih (i + 1) (s ^ 2) (one_lt_pow₀ h1 two_ne_zero) (by rwa [← pow_mul, ← pow_succ'])
      calc (1 + γ) ^ (n + 1) * ‖E i s - α‖ = (1 + γ) ^ n * ((1 + γ) * ‖E i s - α‖) := by ring
        _ ≤ (1 + γ) ^ n * ‖E (i + 1) (s ^ 2) - α‖ := by gcongr
        _ ≤ γ := q2
  have hland : ∀ i, Tendsto (E i) (𝓝[>] 1) (𝓝 α) := by
    intro i
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (γ / δ) (by linarith : 1 < 1 + γ)
    have h1 : Tendsto (fun s : ℝ => s ^ 2 ^ n) (𝓝[>] 1) (𝓝 1) := by
      have := (continuous_pow (M := ℝ) (2 ^ n)).tendsto 1
      rw [one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, h1.eventually (gt_mem_nhds hs₂1)] with s hs hs'
    have q := hdec n i s hs hs'.le
    rw [div_lt_iff₀ hδ] at hn
    rw [dist_eq_norm]
    by_contra hcon
    push Not at hcon
    have : (1 + γ) ^ n * δ ≤ (1 + γ) ^ n * ‖E i s - α‖ := by gcongr
    linarith
  refine ⟨E, α, ⟨fun i s hs => (hcont i s hs).continuousWithinAt, hland, ?_, hstep, ?_, ?_, ?_⟩, hαε.1, fun i s h1 h2 => ?_⟩
  · -- above the critical level
    have key : ∀ n i s, eG c < s → T < s ^ 2 ^ n → E i s = dynRay c (2 ^ i * a) s := by
      intro n
      induction n with
      | zero => exact fun i s _ h2 => hE0' i s (by simpa using h2)
      | succ n ih =>
        intro i s h1 h2
        set J : Set ℝ := {t | eG c < t ∧ T < t ^ 2 ^ (n + 1)} with hJ
        have hJ1 : ∀ t ∈ J, 1 < t := fun t ht => (one_le_eG c).trans_lt ht.1
        have hJc : IsPreconnected J := by
          refine OrdConnected.isPreconnected ⟨fun x hx y _ z hz => ⟨hx.1.trans_le hz.1, hx.2.trans_le ?_⟩⟩
          exact pow_le_pow_left₀ (by linarith [hJ1 x hx]) hz.1 _
        refine hJc.eq_of_sq_eq (f := E i) (g := dynRay c (2 ^ i * a)) (fun t ht => (hcont i t (hJ1 t ht)).continuousWithinAt)
          ((continuousOn_dynRay_level c _).mono fun t ht => ht.1) (fun t ht => ?_) (fun {t} ht e => ?_) (y := T ^ 2) ?_ (hE0' i _ hTT) ⟨h1, h2⟩
        · have q1 := hstep i t (hJ1 t ht)
          have q2 := fc_dynRay (c := c) (ξ := 2 ^ i * a) ht.1
          have q3 := ih (i + 1) (t ^ 2) (ht.1.trans (by nlinarith [hJ1 t ht])) (by have := ht.2; rwa [pow_succ', pow_mul] at this)
          rw [pow_succ' (2 : ℝ) i, mul_assoc] at q3
          rw [q3, ← q2, fc_eq, fc_eq] at q1
          show E i t ^ 2 = _ ^ 2
          linear_combination q1
        · have h4 := green_dynRay (c := c) (ξ := 2 ^ i * a) ht.1
          rw [e] at h4
          have h5 := Real.log_lt_log (eG_pos c) ht.1
          rw [← h4] at h5
          simp [eG] at h5
        · exact ⟨hcT.trans hTT, hTT.trans_le (le_self_pow₀ (by nlinarith) (by positivity))⟩
    intro i s hs
    obtain ⟨n, hn⟩ := exists_pow_gt ((one_le_eG c).trans_lt hs) T
    exact key n i s hs hn
  · refine level_induction (T := T) (P := fun i s => E (i + p) s = E i s) (fun i s hs => ?_) fun i s h1 h2 ih => ?_
    · rw [hE0' _ _ hs, hE0' _ _ hs, hdper _ _ (hcT.trans hs)]
    · rw [hE1 _ _ h1 (h2.trans hTT.le), hE1 _ _ h1 (h2.trans hTT.le), h.per i s h1, show i + p + 1 = i + 1 + p by omega, ih]
  · intro i s h1 e
    rcases le_or_gt s (T ^ 2) with h2 | h2
    · have := hslit i s h1 h2
      rw [← hstep i s h1, e, fc_eq] at this
      simp at this
    · have h3 := hcT.trans (hTT.trans h2)
      rw [hE0' _ _ (hTT.trans h2)] at e
      have h4 := green_dynRay (c := c) (ξ := 2 ^ i * a) h3
      rw [e] at h4
      have h5 := Real.log_lt_log (eG_pos c) h3
      rw [← h4] at h5
      simp [eG] at h5
  · have q3 : 1 + 2 * γ = 2 * μ := by rw [hγ]; ring
    have q2 : ‖2 * α₀‖ ≤ ‖2 * α‖ + 2 * ‖α - α₀‖ := by
      rw [show 2 * α₀ = 2 * α - 2 * (α - α₀) by ring]
      refine (norm_sub_le _ _).trans (by rw [norm_mul 2 (α - α₀)]; norm_num)
    rw [norm_mul 2 α₀, Complex.norm_ofNat, ← hκ] at q2
    linarith [hαε.2]
  · exact (hest i s h1 (h2.trans (hTS.trans (hTT.trans hTT4).le))).trans_lt hBε

end

end MLC.Quadratic
