import Mlc.Research.YoccozStarOut

/-!
# Finite systems of rays at repelling cycles

`Star` (`YoccozStar.lean`) is the star of the rays of one cycle of angles at a repelling **fixed** point. For parameters that are renormalizable the
puzzle must use other periodic points. Here a finite index set `I` with a map `σ` replaces the cycle of angles: the ray `i` has the angle `θ i`, lands at
`A i`, and `f` maps it to the ray `σ i`. So the landing points can be on several repelling cycles.

* `RaySystem`: the rays, continued below the critical level, with their landing points. The expansion is given by weights:
  `w (σ i) < |2 A i| w i`.
* `exists_weights`: the weights exist if the points `A i` are on repelling cycles.
* `RaySystem.unique`: a system is unique.
* **`RaySystem.stable`**: for `c` near `c₀` there is a system of `f_c`, uniformly close to the system of `f_{c₀}`.
* **`RaySystem.stable_pattern`**: near `c₀` the same rays land together. The rays can be preperiodic.
* **`exists_raySystem`**: rays of `f_c`, `c ∈ M`, that land on repelling cycles are a system.

Step R1 of `docs/plans/finitely_renormalizable.md`. By hand: classical.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c c₀ : ℂ} {A A₀ A' : I → ℂ} {E E₀ E' : I → ℝ → ℂ}

/-- **A system of rays**: the continued ray `E i` of the angle `θ i` lands at `A i`, and `f` maps it to the ray `σ i`. The derivative of `f` expands
along the landing points in the metric of some weights. -/
structure RaySystem (c : ℂ) (σ : I → I) (θ : I → ℝ) (E : I → ℝ → ℂ) (A : I → ℂ) : Prop where
  cont : ∀ i, ContinuousOn (E i) (Ioi 1)
  lands : ∀ i, Tendsto (E i) (𝓝[>] 1) (𝓝 (A i))
  eq : ∀ i, ∀ s : ℝ, eG c < s → E i s = dynRay c (θ i) s
  step : ∀ i, ∀ s : ℝ, 1 < s → fc c (E i s) = E (σ i) (s ^ 2)
  ne : ∀ i, ∀ s : ℝ, 1 < s → E i s ≠ 0
  rep : ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ ∀ i, w (σ i) < ‖2 * A i‖ * w i

/-! ## The weights -/

/-- **Weights.** If the product of `m` along `p` steps is always `> 1`, then `w(x) = Σ_{j<p} 1/(m(x) ⋯ m(σ^{j-1} x))` works. The map `σ` need not be
periodic. -/
theorem exists_weights {m : I → ℝ} {p : ℕ} (hm : ∀ i, 0 < m i) (hp : 1 ≤ p)
    (hrep : ∀ i, 1 < ∏ j ∈ Finset.range p, m (σ^[j] i)) : ∃ w : I → ℝ, (∀ i, 0 < w i) ∧ ∀ i, w (σ i) < m i * w i := by
  set u : ℕ → I → ℝ := fun n i => ∏ j ∈ Finset.range n, m (σ^[j] i) with hu
  have hu0 : ∀ n i, 0 < u n i := fun n i => Finset.prod_pos fun j _ => hm _
  have hus : ∀ n i, u (n + 1) i = m i * u n (σ i) := fun n i => by
    simp only [hu]
    rw [Finset.prod_range_succ', mul_comm]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
  refine ⟨fun i => ∑ n ∈ Finset.range p, (u n i)⁻¹, fun i => Finset.sum_pos (fun n _ => inv_pos.2 (hu0 n i)) ⟨0, Finset.mem_range.2 hp⟩, fun i => ?_⟩
  have h1 : ∀ n, (u n (σ i))⁻¹ = m i * (u (n + 1) i)⁻¹ := fun n => by
    rw [hus, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hm i).ne', one_mul]
  simp only [h1, ← Finset.mul_sum]
  refine mul_lt_mul_of_pos_left ?_ (hm i)
  have h2 := Finset.sum_range_succ (fun n => (u n i)⁻¹) p
  have h3 := Finset.sum_range_succ' (fun n => (u n i)⁻¹) p
  have h4 : (u p i)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (hrep i)
  have h5 : (u 0 i)⁻¹ = 1 := by simp [hu]
  rw [h2, h5] at h3
  linarith

/-- A positive function on a finite set has a positive lower bound. -/
lemma exists_pos_le [Finite I] {f : I → ℝ} (hf : ∀ i, 0 < f i) : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ f i := by
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨1, one_pos, fun i => h.elim i⟩
  · obtain ⟨j, hj⟩ := Finite.exists_min f
    exact ⟨f j, hf j, hj⟩

namespace RaySystem

lemma fixed (h : RaySystem c σ θ E A) (i : I) : fc c (A i) = A (σ i) := by
  have h1 : Tendsto (fun s => fc c (E i s)) (𝓝[>] 1) (𝓝 (fc c (A i))) := ((continuous_fc c).tendsto _).comp (h.lands i)
  have h2 : Tendsto (fun s : ℝ => E (σ i) (s ^ 2)) (𝓝[>] 1) (𝓝 (A (σ i))) := (h.lands _).comp tendsto_sq_nhdsGT_one
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs using (h.step i s hs).symm

lemma iterate (h : RaySystem c σ θ E A) (n : ℕ) (i : I) {s : ℝ} (hs : 1 < s) : (fc c)^[n] (E i s) = E (σ^[n] i) (s ^ 2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, h.step _ _ (one_lt_pow₀ hs (by positivity)), ← pow_mul, ← pow_succ, Function.iterate_succ_apply']

lemma green (h : RaySystem c σ θ E A) (i : I) {s : ℝ} (hs : 1 < s) : green_function c (E i s) = Real.log s := by
  obtain ⟨n, hn⟩ := exists_pow_gt hs (eG c)
  have h1 := PuzzleBase.green_iterate (c := c) n (E i s)
  rw [h.iterate n i hs, h.eq _ _ hn, green_dynRay hn, Real.log_pow] at h1
  push_cast at h1
  exact (mul_left_cancel₀ (by positivity) h1).symm

lemma alpha_ne (h : RaySystem c σ θ E A) (i : I) : A i ≠ 0 := fun e => by
  obtain ⟨w, h0, h1⟩ := h.rep
  have := h1 i
  rw [e, mul_zero, norm_zero, zero_mul] at this
  exact absurd this (not_lt.2 (h0 _).le)

lemma green_alpha (h : RaySystem c σ θ E A) (i : I) : green_function c (A i) = 0 := by
  have h1 : Tendsto (fun s => green_function c (E i s)) (𝓝[>] 1) (𝓝 (green_function c (A i))) :=
    ((continuous_green_function c).tendsto _).comp (h.lands i)
  have h2 : Tendsto Real.log (𝓝[>] 1) (𝓝 0) := by
    have := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs using (h.green i hs).symm

/-- `σ` doubles the angles. -/
lemma angle (h : RaySystem c σ θ E A) (i : I) : ∃ k : ℤ, θ (σ i) = 2 * θ i + k := by
  set s := eG c + 1 with hs
  have h1 : eG c < s := lt_add_one _
  have h2 : 1 < s := (one_le_eG c).trans_lt h1
  have h3 : eG c < s ^ 2 := h1.trans (by nlinarith)
  have h4 := h.step i s h2
  rw [h.eq i s h1, h.eq _ _ h3, fc_dynRay h1] at h4
  exact (dynRay_eq h3 h3 h4.symm).2

/-- **A system of rays is unique.** -/
theorem unique (h : RaySystem c σ θ E A) (h' : RaySystem c σ θ E' A') : A = A' ∧ ∀ i s, 1 < s → E i s = E' i s := by
  have key : ∀ n i s, 1 < s → eG c < s ^ 2 ^ n → E i s = E' i s := by
    intro n
    induction n with
    | zero => exact fun i s _ h2 => by rw [pow_zero, pow_one] at h2; rw [h.eq i s h2, h'.eq i s h2]
    | succ n ih =>
      intro i s h1 h2
      set J : Set ℝ := {t | 1 < t ∧ eG c < t ^ 2 ^ (n + 1)} with hJ
      have hJc : IsPreconnected J := by
        refine OrdConnected.isPreconnected ⟨fun x hx y _ z hz => ⟨hx.1.trans_le hz.1, hx.2.trans_le ?_⟩⟩
        exact pow_le_pow_left₀ (by linarith [hx.1]) hz.1 _
      have hG := one_le_eG c
      have hJ2 : eG c + 1 ∈ J := ⟨by linarith, (lt_add_one _).trans_le (le_self_pow₀ (by linarith) (by positivity))⟩
      refine hJc.eq_of_sq_eq (f := E i) (g := E' i) ((h.cont i).mono fun t ht => ht.1) ((h'.cont i).mono fun t ht => ht.1)
        (fun t ht => ?_) (fun {t} ht => h'.ne i t ht.1) hJ2 (by rw [h.eq _ _ (lt_add_one _), h'.eq _ _ (lt_add_one _)]) ⟨h1, h2⟩
      have q1 := h.step i t ht.1
      have q2 := h'.step i t ht.1
      have q3 := ih (σ i) (t ^ 2) (one_lt_pow₀ ht.1 two_ne_zero) (by have := ht.2; rwa [pow_succ', pow_mul] at this)
      rw [q3, ← q2, fc_eq, fc_eq] at q1
      show E i t ^ 2 = E' i t ^ 2
      linear_combination q1
  have hE : ∀ i s, 1 < s → E i s = E' i s := fun i s hs => by
    obtain ⟨n, hn⟩ := exists_pow_gt hs (eG c)
    exact key n i s hs hn
  refine ⟨funext fun i => tendsto_nhds_unique (h.lands i) ((h'.lands i).congr' ?_), hE⟩
  filter_upwards [self_mem_nhdsWithin] with s hs using (hE i s hs).symm

/-- The system is away from the critical point on compact ranges of potentials. -/
lemma exists_norm_ge [Finite I] (h : RaySystem c σ θ E A) (S : ℝ) : ∃ m : ℝ, 0 < m ∧ ∀ i, ∀ s, 1 < s → s ≤ S → m ≤ ‖E i s‖ := by
  have key : ∀ i, ∃ m : ℝ, 0 < m ∧ ∀ s, 1 < s → s ≤ S → m ≤ ‖E i s‖ := fun i => by
    rcases le_or_gt S 1 with hS | hS
    · exact ⟨1, one_pos, fun s h1 h2 => by linarith⟩
    have hc : ContinuousOn (fun s => ‖closeAt (E i) (A i) s‖) (Icc 1 S) :=
      ((continuousOn_closeAt (h.cont i) (h.lands i)).mono Icc_subset_Ici_self).norm
    obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hS.le) hc
    refine ⟨‖closeAt (E i) (A i) s₀‖, ?_, fun s h1 h2 => ?_⟩
    · refine norm_pos_iff.2 (?_ : closeAt (E i) (A i) s₀ ≠ 0)
      rcases hs₀.1.eq_or_lt with e | e
      · rw [← e]; simpa [closeAt] using h.alpha_ne i
      · rw [closeAt_of_ne e.ne']; exact h.ne i _ e
    · have := hmin (show s ∈ Icc 1 S from ⟨h1.le, h2⟩)
      simp only [mem_ofPred_eq, closeAt_of_ne h1.ne'] at this
      exact this
  choose m hm0 hm using key
  obtain ⟨m', h0, h1⟩ := exists_pos_le hm0
  exact ⟨m', h0, fun i s h2 h3 => (h1 i).trans (hm i s h2 h3)⟩

/-- The system near the landing points. -/
lemma exists_near [Finite I] (h : RaySystem c σ θ E A) {ε : ℝ} (hε : 0 < ε) :
    ∃ s₁ : ℝ, 1 < s₁ ∧ ∀ i, ∀ s, 1 < s → s ≤ s₁ → ‖E i s - A i‖ < ε := by
  have key : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ i, ‖E i s - A i‖ < ε := by
    refine Filter.eventually_all.2 fun i => ?_
    filter_upwards [(h.lands i) (ball_mem_nhds _ hε)] with s hs
    simpa [dist_eq_norm] using hs
  obtain ⟨s₁, hs₁, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 key
  exact ⟨s₁, hs₁, fun i s h1 h2 => H ⟨h1, h2⟩ i⟩

end RaySystem

/-! ## The pull-back -/

/-- The rays below the level `S`, pulled back by the maps `Φ i s`. -/
lemma exists_pullback_system (σ : I → I) (R : I → ℝ → ℂ) (Φ : I → ℝ → ℂ → ℂ) (S : ℝ) : ∃ E : I → ℝ → ℂ,
    (∀ i s, S < s → E i s = R i s) ∧ (∀ i s, 1 < s → s ≤ S → E i s = Φ i s (E (σ i) (s ^ 2))) := by
  classical
  let F : ℕ → I → ℝ → ℂ := fun n => n.rec R fun _ G i s => Φ i s (G (σ i) (s ^ 2))
  refine ⟨fun i s => if h : ∃ n : ℕ, S < s ^ 2 ^ n then F (Nat.find h) i s else 0, fun i s hs => ?_, fun i s h1 h2 => ?_⟩
  · have h : ∃ n : ℕ, S < s ^ 2 ^ n := ⟨0, by simpa using hs⟩
    have h0 : Nat.find h = 0 := (Nat.find_eq_zero h).2 (by simpa using hs)
    simp only [dite_eq_left h, h0]; rfl
  · have hs2 : 1 < s ^ 2 := one_lt_pow₀ h1 two_ne_zero
    have h := exists_pow_gt h1 S
    have h' := exists_pow_gt hs2 S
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
lemma level_induction_system {σ : I → I} {T : ℝ} {P : I → ℝ → Prop} (h0 : ∀ i s, T < s → P i s)
    (h1 : ∀ i s, 1 < s → s ≤ T → P (σ i) (s ^ 2) → P i s) : ∀ i s, 1 < s → P i s := by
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

/-- The weighted error does not grow near the landing points. -/
lemma no_growth_weighted {γ μ g d B w w' : ℝ} (hγ0 : 0 < γ) (hμ : 0 < μ) (hw : 0 < w) (hw' : 0 < w') (hγ : (1 + 2 * γ) * w' ≤ 2 * μ * w)
    (hg : μ ≤ g) (hB : (1 + γ) * (B * w) ≤ γ * μ) (hd : 0 ≤ d)
    (h : d * (2 - (B * w' + γ * (B * w')) / g ^ 2) ≤ (B * w' + γ * (B * w')) / g) : d ≤ B * w := by
  have hg0 : 0 < g := hμ.trans_le hg
  by_contra hcon
  push Not at hcon
  set b := B * w' + γ * (B * w') with hb
  have p4 : d * (2 * g ^ 2 - b) ≤ b * g := by
    have := mul_le_mul_of_nonneg_right h (sq_nonneg g)
    have e1 : d * (2 - b / g ^ 2) * g ^ 2 = d * (2 * g ^ 2 - b) := by field_simp
    have e2 : b / g * g ^ 2 = b * g := by field_simp
    rwa [e1, e2] at this
  -- `(2 g² - b) w ≥ (1 + γ) w' g`
  have q1 : (1 + 2 * γ) * w' * g ≤ 2 * g ^ 2 * w := by nlinarith [mul_le_mul_of_nonneg_right hγ hg0.le, mul_le_mul_of_nonneg_right hg (mul_pos hg0 hw).le]
  have q2 : b * w ≤ γ * g * w' := by
    have : (1 + γ) * (B * w) * w' ≤ γ * g * w' := mul_le_mul_of_nonneg_right (hB.trans (mul_le_mul_of_nonneg_left hg hγ0.le)) hw'.le
    calc b * w = (1 + γ) * (B * w) * w' := by rw [hb]; ring
      _ ≤ _ := this
  have q3 : (1 + γ) * w' * g ≤ (2 * g ^ 2 - b) * w := by linarith
  have q5 : 0 < 2 * g ^ 2 - b := by
    by_contra hneg
    push Not at hneg
    have : (2 * g ^ 2 - b) * w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hw.le
    have : 0 < (1 + γ) * w' * g := by positivity
    linarith
  have q6 : B * w * (2 * g ^ 2 - b) < d * (2 * g ^ 2 - b) := mul_lt_mul_of_pos_right hcon q5
  have hB0 : 0 ≤ B ∨ B < 0 := le_or_gt 0 B
  rcases hB0 with hB0 | hB0
  · have q7 : B * ((1 + γ) * w' * g) ≤ B * ((2 * g ^ 2 - b) * w) := mul_le_mul_of_nonneg_left q3 hB0
    have : b * g = B * ((1 + γ) * w' * g) := by rw [hb]; ring
    linarith
  · have h1 : b < 0 := by
      have : b = B * ((1 + γ) * w') := by rw [hb]; ring
      rw [this]; exact mul_neg_of_neg_of_pos hB0 (by positivity)
    have h2 : b * g < 0 := mul_neg_of_neg_of_pos h1 hg0
    have h3 : 0 ≤ d * (2 * g ^ 2 - b) := mul_nonneg hd q5.le
    linarith

/-- The angles are doubled for all parameters. -/
lemma RaySystem.dynRay_double (h : RaySystem c₀ σ θ E₀ A₀) (c : ℂ) (i : I) {s : ℝ} (hs : 0 < s) : dynRay c (2 * θ i) s = dynRay c (θ (σ i)) s := by
  obtain ⟨k, hk⟩ := h.angle i
  rw [hk]; exact (dynRay_add_int c _ k hs).symm

set_option maxHeartbeats 1000000 in
/-- **A system of rays is stable.** For `c` near `c₀` there is a system of `f_c` with the same angles, close to it on `1 < s ≤ S`. -/
theorem RaySystem.stable [Finite I] (h : RaySystem c₀ σ θ E₀ A₀) {ε : ℝ} (hε : 0 < ε) (S : ℝ) :
    ∀ᶠ c in 𝓝 c₀, ∃ (E : I → ℝ → ℂ) (A : I → ℂ), RaySystem c σ θ E A ∧ (∀ i, ‖A i - A₀ i‖ < ε) ∧ ∀ i s, 1 < s → s ≤ S → ‖E i s - E₀ i s‖ < ε := by
  -- the constants
  obtain ⟨T, hTS, hT0⟩ : ∃ T : ℝ, S ≤ T ∧ eG c₀ < T := ⟨max S (eG c₀ + 1), le_max_left _ _, (lt_add_one _).trans_le (le_max_right _ _)⟩
  have hT1 : 1 < T := (one_le_eG c₀).trans_lt hT0
  have hTT : T < T ^ 2 := by nlinarith
  have hTT4 : T ^ 2 < T ^ 4 := pow_lt_pow_right₀ hT1 (by norm_num)
  obtain ⟨m, hm0, hm⟩ := h.exists_norm_ge (T ^ 4)
  obtain ⟨w, hw0, hw⟩ := h.rep
  obtain ⟨v, hv0, hv⟩ := exists_pos_le hw0
  obtain ⟨W', hW'0, hW'⟩ := exists_pos_le fun i => inv_pos.2 (hw0 i)
  set W := W'⁻¹ with hWdef
  have hW0 : 0 < W := inv_pos.2 hW'0
  have hW : ∀ i, w i ≤ W := fun i => by rw [hWdef, le_inv_comm₀ (hw0 i) hW'0]; exact hW' i
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_le (f := fun i => 2 * ‖A₀ i‖ * w i / w (σ i) - 1) fun i => by
    have := hw i
    rw [norm_mul, Complex.norm_ofNat] at this
    rw [sub_pos, one_lt_div (hw0 _)]; exact this
  set γ := δ / 4 with hγdef
  have hγ0 : 0 < γ := by rw [hγdef]; linarith
  set μ : I → ℝ := fun i => (1 + 2 * γ) * w (σ i) / (2 * w i) with hμdef
  have hμ0 : ∀ i, 0 < μ i := fun i => by have := hw0 i; have := hw0 (σ i); positivity
  have hμw : ∀ i, (1 + 2 * γ) * w (σ i) = 2 * μ i * w i := fun i => by have := (hw0 i).ne'; simp only [hμdef]; field_simp
  obtain ⟨τ, hτ0, hτ⟩ := exists_pos_le (f := fun i => ‖A₀ i‖ - μ i) fun i => by
    have h1 := hδ i
    rw [le_sub_iff_add_le, le_div_iff₀ (hw0 _)] at h1
    have h2 := hw0 (σ i)
    simp only [hμdef]
    rw [sub_pos, div_lt_iff₀ (by linarith [hw0 i])]
    have : (1 + 2 * γ) * w (σ i) < (δ + 1) * w (σ i) := by
      refine mul_lt_mul_of_pos_right ?_ h2
      rw [hγdef]; linarith
    linarith
  obtain ⟨μ₀, hμ₀0, hμ₀⟩ := exists_pos_le hμ0
  obtain ⟨s₁, hs₁, hnear⟩ := h.exists_near (ε := min (τ / 4) (ε / 4)) (lt_min (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := exists_pow_gt hs₁ T
  set K := max 1 (2 / m) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKm : 2 / m ≤ K := le_max_right _ _
  obtain ⟨B, hB0, hBτ, hBε, hBμ, hBm, hBm'⟩ : ∃ B : ℝ, 0 < B ∧ B * W < τ / 4 ∧ B * W < ε / 4 ∧ (1 + γ) * (B * W) ≤ γ * μ₀ ∧ B * W < m ^ 2 / 2 ∧
      B * W < m / 2 := by
    obtain ⟨x, hx0, hx⟩ := exists_between (show 0 < min (min (τ / 4) (ε / 4)) (min (min (γ * μ₀ / (1 + γ)) (m ^ 2 / 2)) (m / 2)) from
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (lt_min (by positivity) (by positivity)) (by linarith)))
    simp only [lt_min_iff] at hx
    refine ⟨x / W, by positivity, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [div_mul_cancel₀ _ hW0.ne']
    · exact hx.1.1
    · exact hx.1.2
    · have := hx.2.1.1.le
      rw [le_div_iff₀ (by linarith)] at this; linarith
    · exact hx.2.1.2
    · exact hx.2.2
  have hBw : ∀ i, B * w i ≤ B * W := fun i => mul_le_mul_of_nonneg_left (hW i) hB0.le
  have hvW : ∀ i : I, B * v ≤ B * w i := fun i => mul_le_mul_of_nonneg_left (hv i) hB0.le
  set β := B * v / K ^ N with hβ
  have hKN : 0 < K ^ N := by positivity
  have hβ0 : 0 < β := by positivity
  have hβB : ∀ n ≤ N, β * K ^ n ≤ B * v := fun n hn => by
    rw [hβ, div_mul_eq_mul_div, div_le_iff₀ hKN]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK1 hn) (by positivity)
  have hβB0 : β ≤ B * v := by simpa using hβB 0 (Nat.zero_le _)
  -- the rays above `T`
  have hGev : ∀ᶠ c in 𝓝 c₀, eG c < T :=
    ((Real.continuous_exp.comp continuous_green_zero).continuousAt (x := c₀)).eventually (gt_mem_nhds hT0)
  have hray : ∀ᶠ c in 𝓝 c₀, ∀ i, ∀ s ∈ Icc T (T ^ 4), ‖dynRay c (θ i) s - E₀ i s‖ < β := by
    refine Filter.eventually_all.2 fun i => ?_
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hsG : eG c₀ < s := hT0.trans_le hs.1
    have hO : IsOpen {q : ℂ × ℝ × ℝ | Real.exp (green_function q.1 0) < q.2.2} :=
      isOpen_lt (Real.continuous_exp.comp (continuous_green_zero.comp continuous_fst)) (by fun_prop)
    have c1 : ContinuousAt (fun q : ℂ × ℝ => dynRay q.1 (θ i) q.2) (c₀, s) :=
      ContinuousAt.comp (g := fun q : ℂ × ℝ × ℝ => dynRay q.1 q.2.1 q.2.2) (f := fun q : ℂ × ℝ => (q.1, θ i, q.2))
        (continuousOn_dynRay.continuousAt (hO.mem_nhds hsG)) (by fun_prop)
    have c2 : ContinuousAt (fun q : ℂ × ℝ => E₀ i q.2) (c₀, s) :=
      ContinuousAt.comp (g := E₀ i) (f := fun q : ℂ × ℝ => q.2)
        ((h.cont i).continuousAt (Ioi_mem_nhds ((one_le_eG c₀).trans_lt hsG))) (by fun_prop)
    refine (c1.sub c2).norm.eventually (gt_mem_nhds ?_)
    show ‖dynRay c₀ (θ i) s - E₀ i s‖ < β
    rw [h.eq i s hsG, sub_self, norm_zero]; exact hβ0
  have hcev : ∀ᶠ c in 𝓝 c₀, ‖c - c₀‖ < min β (γ * β) := by
    filter_upwards [ball_mem_nhds c₀ (lt_min hβ0 (mul_pos hγ0 hβ0))] with c hc
    simpa [dist_eq_norm] using hc
  filter_upwards [hGev, hray, hcev] with c hcT hcr' hcc
  rw [lt_min_iff] at hcc
  obtain ⟨E, hE0, hE1⟩ := exists_pullback_system σ (fun i s => dynRay c (θ i) s) (fun i s x => nearSqrt (E₀ i s) (x - c)) (T ^ 2)
  have hfd : ∀ i {s}, eG c < s → fc c (dynRay c (θ i) s) = dynRay c (θ (σ i)) (s ^ 2) := fun i {s} hs => by
    rw [fc_dynRay hs, h.dynRay_double c i (by have := (eG_pos c).trans hs; positivity)]
  -- the rays above `T` are the dynamical rays
  have hE0' : ∀ i s, T < s → E i s = dynRay c (θ i) s := by
    intro i s hs
    rcases le_or_gt s (T ^ 2) with h2 | h2
    · have h1 : 1 < s := hT1.trans hs
      have hs2 : T ^ 2 < s ^ 2 := pow_lt_pow_left₀ hs (by linarith) two_ne_zero
      have hs4 : s ^ 2 ≤ T ^ 4 := by
        rw [show T ^ 4 = (T ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (by linarith) h2 2
      have he := h.ne i s h1
      have hge := hm i s h1 (h2.trans hTT4.le)
      have hBvi := (hvW i).trans (hBw i)
      obtain ⟨p1, -, -⟩ := pull_step he (h.step i s h1) (hcr' (σ i) (s ^ 2) ⟨(hTT.trans hs2).le, hs4⟩).le hcc.1.le
      rw [hE1 i s h1 h2, hE0 _ _ hs2]
      refine (eq_nearSqrt he ?_ ?_ ?_).symm
      · have := hfd i (hcT.trans hs)
        rw [fc_eq] at this
        linear_combination this
      · exact (hcr' i s ⟨hs.le, h2.trans hTT4.le⟩).trans_le (by linarith)
      · refine p1.trans_lt ?_
        nlinarith
    · exact hE0 i s h2
  -- the first estimate
  have hest1 : ∀ n ≤ N, ∀ i s, 1 < s → s ≤ T ^ 4 → T < s ^ 2 ^ n → ‖E i s - E₀ i s‖ ≤ β * K ^ n := by
    intro n
    induction n with
    | zero =>
      intro _ i s _ h2 h3
      rw [pow_zero, pow_one] at h3
      rw [hE0' i s h3, pow_zero, mul_one]
      exact (hcr' i s ⟨h3.le, h2⟩).le
    | succ n ih =>
      intro hn i s h1 h2 h3
      rcases lt_or_ge T s with h4 | h4
      · rw [hE0' i s h4]
        exact (hcr' i s ⟨h4.le, h2⟩).le.trans (le_mul_of_one_le_right hβ0.le (one_le_pow₀ hK1))
      · have hs2 : s ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
        have hb := ih (by omega) (σ i) (s ^ 2) (one_lt_pow₀ h1 two_ne_zero) (hs2.trans hTT4.le) (by rwa [← pow_mul, ← pow_succ'])
        have hge := hm i s h1 h2
        obtain ⟨-, p2, -⟩ := pull_step (h.ne i s h1) (h.step i s h1) hb hcc.1.le
        rw [hE1 i s h1 (h4.trans hTT.le)]
        refine p2.trans ?_
        have hbβ : β ≤ β * K ^ n := le_mul_of_one_le_right hβ0.le (one_le_pow₀ hK1)
        calc (β * K ^ n + β) / ‖E₀ i s‖ ≤ (2 * (β * K ^ n)) / m := by gcongr; linarith
          _ = β * K ^ n * (2 / m) := by ring
          _ ≤ β * K ^ n * K := by gcongr
          _ = β * K ^ (n + 1) := by ring
  -- near the landing points the weighted error does not grow
  have hest : ∀ i s, 1 < s → s ≤ T ^ 4 → ‖E i s - E₀ i s‖ ≤ B * w i := by
    refine level_induction_system (σ := σ) (T := s₁) (P := fun i s => s ≤ T ^ 4 → ‖E i s - E₀ i s‖ ≤ B * w i) (fun i s hs h2 => ?_)
      fun i s h1 h2 ih h3 => ?_
    · exact (hest1 N le_rfl i s (hs₁.trans hs) h2 (hN.trans (pow_lt_pow_left₀ hs (by linarith) (by positivity)))).trans ((hβB N le_rfl).trans (hvW i))
    · rcases lt_or_ge T s with h4 | h4
      · rw [hE0' i s h4]; exact (hcr' i s ⟨h4.le, h3⟩).le.trans (hβB0.trans (hvW i))
      have hs2 : s ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
      have hb := ih (hs2.trans hTT4.le)
      have hn := (hnear i s h1 h2).trans_le (min_le_left _ _)
      have hge : μ i ≤ ‖E₀ i s‖ := by
        have h5 : ‖A₀ i‖ ≤ ‖E₀ i s‖ + ‖E₀ i s - A₀ i‖ := by
          have := norm_sub_le (E₀ i s) (E₀ i s - A₀ i)
          rwa [sub_sub_cancel] at this
        have := hτ i
        linarith
      have hη : ‖c - c₀‖ ≤ γ * (B * w (σ i)) := hcc.2.le.trans (mul_le_mul_of_nonneg_left (hβB0.trans (hvW _)) hγ0.le)
      obtain ⟨-, -, p3⟩ := pull_step (h.ne i s h1) (h.step i s h1) hb hη
      rw [hE1 i s h1 (h4.trans hTT.le)]
      refine no_growth_weighted hγ0 (hμ0 i) (hw0 i) (hw0 _) (hμw i).le hge ?_ (norm_nonneg _) p3
      calc (1 + γ) * (B * w i) ≤ (1 + γ) * (B * W) := by gcongr; exact hW i
        _ ≤ γ * μ₀ := hBμ
        _ ≤ γ * μ i := by gcongr; exact hμ₀ i
  have hestW : ∀ i s, 1 < s → s ≤ T ^ 4 → ‖E i s - E₀ i s‖ ≤ B * W := fun i s h1 h2 => (hest i s h1 h2).trans (hBw i)
  -- the value whose root is taken
  have hslit : ∀ i s, 1 < s → s ≤ T ^ 2 → ‖E (σ i) (s ^ 2) - c - E₀ i s ^ 2‖ < ‖E₀ i s‖ ^ 2 := fun i s h1 h2 => by
    have hs4 : s ^ 2 ≤ T ^ 4 := by
      rw [show T ^ 4 = (T ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (by linarith) h2 2
    have hge := hm i s h1 (h2.trans hTT4.le)
    refine (pull_step (h.ne i s h1) (h.step i s h1) (hestW _ _ (one_lt_pow₀ h1 two_ne_zero) hs4) hcc.1.le).1.trans_lt ?_
    have := (hvW i).trans (hBw i)
    nlinarith
  have hstep : ∀ i s, 1 < s → fc c (E i s) = E (σ i) (s ^ 2) := fun i s h1 => by
    rcases le_or_gt s (T ^ 2) with h2 | h2
    · rw [fc_eq, hE1 i s h1 h2, nearSqrt_sq (h.ne i s h1)]; ring
    · have h3 : T < s := hTT.trans h2
      have h4 : T < s ^ 2 := h3.trans (by nlinarith)
      rw [hE0' i s h3, hE0' _ _ h4, hfd i (hcT.trans h3)]
  have hcont : ∀ i s, 1 < s → ContinuousAt (E i) s := by
    refine level_induction_system (σ := σ) (T := T) (P := fun i s => ContinuousAt (E i) s) (fun i s hs => ?_) fun i s h1 h2 ih => ?_
    · refine ((continuousOn_dynRay_level c (θ i)).continuousAt (Ioi_mem_nhds (hcT.trans hs))).congr ?_
      filter_upwards [Ioi_mem_nhds hs] with t ht using (hE0' i t ht).symm
    · have e : (fun t => nearSqrt (E₀ i t) (E (σ i) (t ^ 2) - c)) =ᶠ[𝓝 s] E i := by
        filter_upwards [Ioo_mem_nhds h1 (h2.trans_lt hTT)] with t ht using (hE1 i t ht.1 ht.2.le).symm
      refine ContinuousAt.congr ?_ e
      have c0 : ContinuousAt (E₀ i) s := (h.cont i).continuousAt (Ioi_mem_nhds h1)
      have c1 : ContinuousAt (fun t : ℝ => E (σ i) (t ^ 2)) s :=
        ContinuousAt.comp (g := E (σ i)) (f := fun t : ℝ => t ^ 2) ih (by fun_prop)
      exact c0.mul (((c1.sub continuousAt_const).div (c0.pow 2) (pow_ne_zero 2 (h.ne i s h1))).cpow continuousAt_const
        (nearSqrt_slit (h.ne i s h1) (hslit i s h1 (h2.trans hTT.le))))
  -- the landing: two points of one ray are contracted by the pull-back
  set s₂ := min s₁ T with hs₂
  have hs₂1 : 1 < s₂ := lt_min hs₁ hT1
  have hsα : ∀ i s, 1 < s → s ≤ s₂ → ‖E i s - A₀ i‖ ≤ B * W + min (τ / 4) (ε / 4) := fun i s h1 h2 => by
    have q1 := hestW i s h1 ((h2.trans (min_le_right _ _)).trans (hTT.trans hTT4).le)
    have q2 := hnear i s h1 (h2.trans (min_le_left _ _))
    rw [show E i s - A₀ i = (E i s - E₀ i s) + (E₀ i s - A₀ i) by ring]
    exact (norm_add_le _ _).trans (add_le_add q1 q2.le)
  have hsατ : ∀ i s, 1 < s → s ≤ s₂ → ‖E i s - A₀ i‖ ≤ τ / 2 := fun i s h1 h2 => by linarith [hsα i s h1 h2, min_le_left (τ / 4) (ε / 4)]
  have hsum : ∀ i x y, ‖x - A₀ i‖ ≤ τ / 2 → ‖y - A₀ i‖ ≤ τ / 2 → 2 * μ i ≤ ‖x + y‖ := fun i x y hx hy => by
    have q : ‖2 * A₀ i‖ ≤ ‖x + y‖ + (‖x - A₀ i‖ + ‖y - A₀ i‖) := by
      rw [show 2 * A₀ i = (x + y) - ((x - A₀ i) + (y - A₀ i)) by ring]
      exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    rw [norm_mul, Complex.norm_ofNat] at q
    linarith [hτ i]
  have hdec : ∀ n i s t, 1 < s → 1 < t → s ^ 2 ^ n ≤ s₂ → t ^ 2 ^ n ≤ s₂ → (1 + 2 * γ) ^ n * ‖E i s - E i t‖ * v ≤ τ * w i := by
    intro n
    induction n with
    | zero =>
      intro i s t h1 h1' h2 h2'
      rw [pow_zero, pow_one] at h2 h2'
      have q1 := hsατ i s h1 h2
      have q2 := hsατ i t h1' h2'
      have q3 : ‖E i s - E i t‖ ≤ τ := by
        rw [show E i s - E i t = (E i s - A₀ i) - (E i t - A₀ i) by ring]
        exact (norm_sub_le _ _).trans (by linarith)
      rw [pow_zero, one_mul]
      exact mul_le_mul q3 (hv i) hv0.le hτ0.le
    | succ n ih =>
      intro i s t h1 h1' h2 h2'
      have h3 : s ≤ s₂ := le_trans (le_self_pow₀ h1.le (by positivity)) h2
      have h3' : t ≤ s₂ := le_trans (le_self_pow₀ h1'.le (by positivity)) h2'
      have q2 := ih (σ i) (s ^ 2) (t ^ 2) (one_lt_pow₀ h1 two_ne_zero) (one_lt_pow₀ h1' two_ne_zero) (by rwa [← pow_mul, ← pow_succ'])
        (by rwa [← pow_mul, ← pow_succ'])
      rw [← hstep i s h1, ← hstep i t h1', show fc c (E i s) - fc c (E i t) = (E i s + E i t) * (E i s - E i t) by rw [fc_eq, fc_eq]; ring, norm_mul] at q2
      have q3 := hsum i _ _ (hsατ i s h1 h3) (hsατ i t h1' h3')
      have q4 : (1 + 2 * γ) ^ n * (2 * μ i * ‖E i s - E i t‖) * v ≤ τ * w (σ i) := le_trans (by gcongr) q2
      have q5 := mul_le_mul_of_nonneg_right q4 (hw0 i).le
      have e1 : (1 + 2 * γ) ^ n * (2 * μ i * ‖E i s - E i t‖) * v * w i = (1 + 2 * γ) ^ (n + 1) * ‖E i s - E i t‖ * v * w (σ i) := by
        calc _ = (1 + 2 * γ) ^ n * ‖E i s - E i t‖ * v * (2 * μ i * w i) := by ring
          _ = _ := by rw [← hμw i]; ring
      rw [e1, show τ * w (σ i) * w i = τ * w i * w (σ i) by ring] at q5
      exact le_of_mul_le_mul_right q5 (hw0 _)
  have hland : ∀ i, ∃ z, Tendsto (E i) (𝓝[>] 1) (𝓝 z) := by
    intro i
    refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun δ' hδ' => ?_⟩)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (τ * w i / (δ' * v)) (by linarith : 1 < 1 + 2 * γ)
    have h1 : Tendsto (fun s : ℝ => s ^ 2 ^ n) (𝓝[>] 1) (𝓝 1) := by
      have := (continuous_pow (M := ℝ) (2 ^ n)).tendsto 1
      rw [one_pow] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine ⟨E i '' {s | 1 < s ∧ s ^ 2 ^ n < s₂}, image_mem_map (by
      filter_upwards [self_mem_nhdsWithin, h1.eventually (gt_mem_nhds hs₂1)] with s hs hs' using ⟨hs, hs'⟩), ?_⟩
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have q := hdec n i s t hs.1 ht.1 hs.2.le ht.2.le
    rw [div_lt_iff₀ (by positivity)] at hn
    rw [dist_eq_norm]
    by_contra hcon
    push Not at hcon
    have : (1 + 2 * γ) ^ n * (δ' * v) ≤ (1 + 2 * γ) ^ n * ‖E i s - E i t‖ * v := by
      rw [mul_assoc]; gcongr
    linarith
  choose A hA using hland
  have hAα : ∀ i, ‖A i - A₀ i‖ ≤ B * W + min (τ / 4) (ε / 4) := fun i => by
    refine le_of_tendsto (((hA i).sub_const (A₀ i)).norm) ?_
    filter_upwards [Ioc_mem_nhdsGT hs₂1] with s hs using hsα i s hs.1 hs.2
  refine ⟨E, A, ⟨fun i s hs => (hcont i s hs).continuousWithinAt, hA, ?_, hstep, ?_, w, hw0, fun i => ?_⟩, fun i => ?_, fun i s h1 h2 => ?_⟩
  · -- above the critical level
    have key : ∀ n i s, eG c < s → T < s ^ 2 ^ n → E i s = dynRay c (θ i) s := by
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
        refine hJc.eq_of_sq_eq (f := E i) (g := dynRay c (θ i)) (fun t ht => (hcont i t (hJ1 t ht)).continuousWithinAt)
          ((continuousOn_dynRay_level c _).mono fun t ht => ht.1) (fun t ht => ?_) (fun {t} ht e => ?_) (y := T ^ 2) ?_ (hE0' i _ hTT) ⟨h1, h2⟩
        · have q1 := hstep i t (hJ1 t ht)
          have q2 := hfd i ht.1
          have q3 := ih (σ i) (t ^ 2) (ht.1.trans (by nlinarith [hJ1 t ht])) (by have := ht.2; rwa [pow_succ', pow_mul] at this)
          rw [q3, ← q2, fc_eq, fc_eq] at q1
          show E i t ^ 2 = _ ^ 2
          linear_combination q1
        · have h4 := green_dynRay (c := c) (ξ := θ i) ht.1
          rw [e] at h4
          have h5 := Real.log_lt_log (eG_pos c) ht.1
          rw [← h4] at h5
          simp [eG] at h5
        · exact ⟨hcT.trans hTT, hTT.trans_le (le_self_pow₀ (by nlinarith) (by positivity))⟩
    intro i s hs
    obtain ⟨n, hn⟩ := exists_pow_gt ((one_le_eG c).trans_lt hs) T
    exact key n i s hs hn
  · intro i s h1 e
    rcases le_or_gt s (T ^ 2) with h2 | h2
    · have := hslit i s h1 h2
      rw [← hstep i s h1, e, fc_eq] at this
      simp at this
    · have h3 := hcT.trans (hTT.trans h2)
      rw [hE0' _ _ (hTT.trans h2)] at e
      have h4 := green_dynRay (c := c) (ξ := θ i) h3
      rw [e] at h4
      have h5 := Real.log_lt_log (eG_pos c) h3
      rw [← h4] at h5
      simp [eG] at h5
  · have q1 : ‖A i - A₀ i‖ ≤ τ / 2 := by linarith [hAα i, min_le_left (τ / 4) (ε / 4)]
    have q2 := hsum i _ _ q1 q1
    rw [← two_mul] at q2
    have q3 := hμw i
    have q4 : 2 * μ i * w i ≤ ‖2 * A i‖ * w i := mul_le_mul_of_nonneg_right q2 (hw0 i).le
    nlinarith [hw0 (σ i)]
  · linarith [hAα i, min_le_right (τ / 4) (ε / 4)]
  · exact (hestW i s h1 (h2.trans (hTS.trans (hTT.trans hTT4).le))).trans_lt (by linarith)

/-- **The pattern of the landing points is stable**: for `c` near `c₀` the rays `i`, `j` land at one point exactly when they do for `c₀`.
The map `σ` need not be periodic: if two points that agree for `c₀` were different for `c`, their weighted distance would grow for ever along the orbit of
`(i, j)`, which is finite. -/
theorem RaySystem.stable_pattern [Finite I] (h : RaySystem c₀ σ θ E₀ A₀) {ε : ℝ} (hε : 0 < ε) (S : ℝ) :
    ∀ᶠ c in 𝓝 c₀, ∃ (E : I → ℝ → ℂ) (A : I → ℂ), RaySystem c σ θ E A ∧ (∀ i, ‖A i - A₀ i‖ < ε) ∧ (∀ i s, 1 < s → s ≤ S → ‖E i s - E₀ i s‖ < ε) ∧
      ∀ i j, A i = A j ↔ A₀ i = A₀ j := by
  obtain ⟨w, hw0, hw⟩ := h.rep
  -- the expansion holds near the points
  obtain ⟨τ, hτ0, hτ⟩ := exists_pos_le (f := fun i => (‖2 * A₀ i‖ - w (σ i) / w i) / 2) fun i => by
    exact half_pos (sub_pos.2 ((div_lt_iff₀ (hw0 i)).2 (hw i)))
  -- different points are apart
  obtain ⟨κ, hκ0, hκ⟩ := exists_pos_le (I := I × I) (f := fun q => if A₀ q.1 = A₀ q.2 then 1 else ‖A₀ q.1 - A₀ q.2‖) fun q => by
    split_ifs with e
    · exact one_pos
    · exact norm_pos_iff.2 (sub_ne_zero.2 e)
  filter_upwards [h.stable (lt_min hε (lt_min (half_pos hτ0) (half_pos hκ0))) S] with c hc
  obtain ⟨E, A, H, hA, hE⟩ := hc
  simp only [lt_min_iff] at hA hE
  refine ⟨E, A, H, fun i => (hA i).1, fun i s h1 h2 => (hE i s h1 h2).1, fun i j => ⟨fun e => ?_, fun e => ?_⟩⟩
  · by_contra hne
    have h1 := hκ (i, j)
    simp only [ite_eq_right hne] at h1
    have h2 : ‖A₀ i - A₀ j‖ ≤ ‖A i - A₀ i‖ + ‖A j - A₀ j‖ := by
      rw [show A₀ i - A₀ j = (A j - A₀ j) - (A i - A₀ i) by rw [e]; ring, add_comm]
      exact norm_sub_le _ _
    linarith [(hA i).2.2, (hA j).2.2]
  · by_contra hne
    have hit : ∀ {c A E}, RaySystem c σ θ E A → ∀ n i, A (σ^[n] i) = (fc c)^[n] (A i) := fun {c A E} H n i => by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, H.fixed]
    have he : ∀ n, A₀ (σ^[n] i) = A₀ (σ^[n] j) := fun n => by rw [hit h, hit h, e]
    -- the weighted distance grows
    have hgrow : ∀ x y, A₀ x = A₀ y → A x ≠ A y → ‖A x - A y‖ * w (σ x) < ‖A (σ x) - A (σ y)‖ * w x := fun x y exy hxy => by
      have h1 : A (σ x) - A (σ y) = (A x + A y) * (A x - A y) := by rw [← H.fixed, ← H.fixed, fc_eq, fc_eq]; ring
      have h2 : ‖2 * A₀ x‖ ≤ ‖A x + A y‖ + (‖A x - A₀ x‖ + ‖A y - A₀ y‖) := by
        rw [show 2 * A₀ x = (A x + A y) - ((A x - A₀ x) + (A y - A₀ y)) by rw [← exy]; ring]
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
      have h3 : w (σ x) / w x < ‖A x + A y‖ := by linarith [hτ x, (hA x).2.1, (hA y).2.1]
      rw [div_lt_iff₀ (hw0 x)] at h3
      rw [h1, norm_mul]
      calc ‖A x - A y‖ * w (σ x) < ‖A x - A y‖ * (‖A x + A y‖ * w x) := mul_lt_mul_of_pos_left h3 (norm_pos_iff.2 (sub_ne_zero.2 hxy))
        _ = _ := by ring
    have hlt : ∀ n, A (σ^[n] i) ≠ A (σ^[n] j) →
        ‖A (σ^[n] i) - A (σ^[n] j)‖ / w (σ^[n] i) < ‖A (σ^[n + 1] i) - A (σ^[n + 1] j)‖ / w (σ^[n + 1] i) := fun n h1 => by
      have h2 := hgrow _ _ (he n) h1
      rw [← Function.iterate_succ_apply' σ n i, ← Function.iterate_succ_apply' σ n j] at h2
      rw [div_lt_div_iff₀ (hw0 _) (hw0 _)]; exact h2
    have hall : ∀ n, A (σ^[n] i) ≠ A (σ^[n] j) := fun n => by
      induction n with
      | zero => exact hne
      | succ n ih =>
        intro h3
        have h2 := hlt n ih
        rw [h3, sub_self, norm_zero, zero_div] at h2
        exact absurd h2 (not_lt.2 (div_nonneg (norm_nonneg _) (hw0 _).le))
    have hmono : StrictMono fun n => ‖A (σ^[n] i) - A (σ^[n] j)‖ / w (σ^[n] i) := strictMono_nat_of_lt_succ fun n => hlt n (hall n)
    -- but the pair of the indices takes one value twice
    obtain ⟨m, n, hmn, e2⟩ := Finite.exists_ne_map_eq_of_infinite fun n : ℕ => (σ^[n] i, σ^[n] j)
    rw [Prod.mk.injEq] at e2
    exact hmn (hmono.injective (by simp only [e2.1, e2.2]))

/-- **Rays of a parameter of `M` that land on repelling cycles are a system.** -/
theorem exists_raySystem (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hl : ∀ i, Lands c (θ i) (A i)) {p : ℕ} (hp : 1 ≤ p)
    (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) : RaySystem c σ θ (fun i s => dynRay c (θ i) s) A := by
  have hG : eG c = 1 := exp_green_zero_of_mem hc
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  have hstep : ∀ i s, 1 < s → fc c (dynRay c (θ i) s) = dynRay c (θ (σ i)) (s ^ 2) := fun i s hs => by
    obtain ⟨k, hk⟩ := hθ i
    rw [fc_dynRay (show eG c < s by rwa [hG]), hk]; exact (dynRay_add_int c _ k (by positivity)).symm
  have hfix : ∀ i, fc c (A i) = A (σ i) := fun i => by
    have h1 : Tendsto (fun s => fc c (dynRay c (θ i) s)) (𝓝[>] 1) (𝓝 (fc c (A i))) := ((continuous_fc c).tendsto _).comp (hl i)
    refine tendsto_nhds_unique h1 (((hl (σ i)).comp tendsto_sq_nhdsGT_one).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (hstep i s hs).symm
  have hit : ∀ n i, (fc c)^[n] (A i) = A (σ^[n] i) := fun n i => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, hfix, Function.iterate_succ_apply']
  have hder : ∀ n i, ‖deriv ((fc c)^[n]) (A i)‖ = ∏ j ∈ Finset.range n, ‖2 * A (σ^[j] i)‖ := fun n i => by
    have key : HasDerivAt ((fc c)^[n]) (∏ j ∈ Finset.range n, 2 * A (σ^[j] i)) (A i) := by
      induction n with
      | zero => simpa using hasDerivAt_id (A i)
      | succ n ih =>
        have h1 : HasDerivAt (fc c) (2 * A (σ^[n] i)) ((fc c)^[n] (A i)) := by
          rw [hit]
          have : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * A (σ^[n] i)) (A (σ^[n] i)) := by simpa using (hasDerivAt_pow 2 (A (σ^[n] i))).add_const c
          exact this
        rw [Function.iterate_succ', Finset.prod_range_succ, mul_comm]
        exact h1.comp (A i) ih
    rw [key.deriv, norm_prod]
  have hpos : ∀ i, 0 < ‖2 * A i‖ := fun i => by
    refine lt_of_le_of_ne (norm_nonneg _) fun e => ?_
    have h1 := hrep i
    rw [hder, Finset.prod_eq_zero (i := 0) (Finset.mem_range.2 hp) (by simpa using e.symm)] at h1
    linarith
  refine ⟨fun i => ?_, hl, fun _ _ _ => rfl, hstep, fun i s hs e => ?_, exists_weights hpos hp fun i => by rw [← hder]; exact hrep i⟩
  · have := continuousOn_dynRay_level c (θ i); rwa [hG] at this
  · have h4 := green_dynRay (c := c) (ξ := θ i) (show eG c < s by rwa [hG])
    rw [e, hG0] at h4
    exact (Real.log_pos hs).ne h4

end

end MLC.Quadratic
