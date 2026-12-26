import Mlc.Research.SatelliteCycle

/-!
# Lemma T at the satellite roots

Let `z₀` have the exact period `n` for `f_{c₀}`, and let its multiplier `λ₀` be a primitive `q`-th root of unity, `q ≥ 2`. **`M` has arbitrarily small
open connected neighbourhoods at `c₀`** (`exists_open_connected_of_satellite`), so Lemma T holds there (`nonempty_parameterRealization_of_satellite`).
Classically these `c₀` are the roots of the satellite components of `M`, for `n = 1` the roots `e^{2πip/q}` of the limbs of the main cardioid; this is
not used and not proved. The theorem is classical (Schleicher, *On fibers and local connectivity of Mandelbrot and Multibrot sets*,
<https://arxiv.org/abs/math/9902155>, Corollary 4.2); the proof is another one.

Proof. Let `λ(c)`, `μ(c)` be the multipliers of the continuation `ζ(c)` of `z₀` and of the new cycle near `z₀` of period `nq` (`Satellite`), and `σ(c)`
the root of unity of the rays at `ζ(c)`, or `λ(c)` where `|λ| ≤ 1`. Let `T = {|λ| > 1, σ = λ₀}`.

* **`Satellite.eventually_not_both`**: near `c₀` there is no `c ∈ T` where also the new cycle is repelling with the root of unity `1`. Otherwise a ray
  `θ` lands at `ζ(c)`, and a ray `φ` at a point `y` of the new cycle, both fixed by `nq` doublings; they are the same rays for infinitely many `c → c₀`.
  At `c₀` they land on the parabolic cycle, since a repelling landing point is stable, and there is one parabolic cycle (`parabolic_same_cycle`). There
  all rays are one orbit (`rays_one_orbit`), so `φ = 2^j θ`, and `y = f_c^j(ζ(c))`: but `y` is not on this cycle.
* Let `τ = 1` off `T`, and on `T` the root of unity of the new cycle, or `μ(c)` where `|μ| ≤ 1` (`Satellite.tau`). Then `(σ, τ)` is continuous on `M`
  near `c₀`, and `(σ, τ) = (λ₀, 1)` only at `c₀`. The preimage of a small ball is connected: a relatively clopen part without `c₀` does not meet
  `{|λ| ≤ 1}` and `{c ∈ T : |μ| ≤ 1}`, because `λ` and `μ` are open maps (`subset_of_openMap`), and elsewhere `(σ, τ)` is locally constant
  (`isPreconnected_of_fibres`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c₀ z₀ : ℂ} {n q : ℕ} {ζ μ : ℂ → ℂ} {r R : ℝ}

/-! ## The two cycles are not both repelling with the limit roots of unity -/

/-- A ray that lands at a repelling point other than `z₀` for `c₀` does not land near `z₀` for `c` near `c₀`. -/
lemma eventually_not_lands_near (hc : c₀ ∈ MandelbrotSet) {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : ∃ j : ℤ, (2 : ℝ) ^ N * θ = θ + j) {w : ℂ} (hw : w ≠ z₀)
    (hl : Lands c₀ θ w) (hrep : 1 < ‖deriv ((fc c₀)^[N]) w‖) :
    ∃ ε > 0, ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet → ∀ x, Lands c θ x → ε ≤ ‖x - z₀‖ := by
  obtain ⟨j, hj⟩ := id hθ
  obtain ⟨ξ, rfl, hξa, hξf⟩ := exists_cycle_continuation (iterate_fixed_of_landing hc hj hl) (fun h => by rw [h, norm_one] at hrep; exact lt_irrefl _ hrep)
  have h0 : 0 < ‖ξ c₀ - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  refine ⟨‖ξ c₀ - z₀‖ / 2, half_pos h0, ?_⟩
  have h1 : ∀ᶠ c in 𝓝 c₀, ‖ξ c₀ - z₀‖ / 2 < ‖ξ c - z₀‖ :=
    continuousAt_const.eventually_lt (hξa.continuousAt.sub continuousAt_const).norm (half_lt_self h0)
  filter_upwards [lands_eventually hc hξa.continuousAt hN hθ hrep hξf hl, h1] with c h2 h3 hcM x hx
  rw [tendsto_nhds_unique hx (h2 hcM)]; exact h3.le

/-- The angles fixed by `N` doublings, modulo `1`. -/
lemma exists_fin_angle {N : ℕ} (hN : 1 ≤ N) {θ : ℝ} (hθ : ∃ j : ℤ, (2 : ℝ) ^ N * θ = θ + j) :
    ∃ i ∈ Finset.range (2 ^ N), ∃ m : ℤ, (i : ℝ) / (2 ^ N - 1) = θ + m := by
  obtain ⟨j, hj⟩ := hθ
  have h1 : (1 : ℝ) < 2 ^ N := one_lt_pow₀ (by norm_num) (by omega)
  have h2 : (0 : ℝ) < 2 ^ N - 1 := by linarith
  set k : ℤ := j - (2 ^ N - 1) * ⌊θ⌋ with hk
  have h3 : (k : ℝ) = (2 ^ N - 1) * (θ - ⌊θ⌋) := by rw [hk]; push_cast; linear_combination -hj
  have h4 : (0 : ℝ) ≤ k := by rw [h3]; exact mul_nonneg h2.le (by linarith [Int.floor_le θ])
  have h5 : (k : ℝ) < 2 ^ N := by rw [h3]; nlinarith [Int.lt_floor_add_one θ, Int.floor_le θ]
  have h4' : 0 ≤ k := by exact_mod_cast h4
  have h5' : k < 2 ^ N := by exact_mod_cast h5
  refine ⟨k.toNat, Finset.mem_range.2 ?_, -⌊θ⌋, ?_⟩
  · have : ((k.toNat : ℕ) : ℤ) < ((2 ^ N : ℕ) : ℤ) := by rw [Int.toNat_of_nonneg h4']; push_cast; exact h5'
    exact_mod_cast this
  · have : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h4'
    rw [this, h3]; push_cast; field_simp; ring

/-- **Near `c₀` the two cycles are not both repelling with the roots of unity `λ₀` and `1`.** -/
theorem Satellite.eventually_not_both (S : Satellite c₀ z₀ n q ζ μ r R) (hc₀ : c₀ ∈ MandelbrotSet) (hn : 1 ≤ n) (hq : 2 ≤ q)
    (hmin : Function.minimalPeriod (fc c₀) z₀ = n) (hroot : IsPrimitiveRoot (deriv ((fc c₀)^[n]) z₀) q) :
    ∀ᶠ c in 𝓝 c₀, c ≠ c₀ → c ∈ MandelbrotSet → 1 < ‖deriv ((fc c)^[n]) (ζ c)‖ → CycleRoot c (ζ c) n (deriv ((fc c₀)^[n]) z₀) →
      ∀ y, NewPt z₀ (n * q) R ζ c y → 1 < ‖deriv ((fc c)^[n * q]) y‖ → ¬ CycleRoot c y (n * q) 1 := by
  have hN : 1 ≤ n * q := Nat.mul_pos hn (by omega)
  have hz : (fc c₀)^[n] z₀ = z₀ := by rw [← hmin]; exact Function.iterate_minimalPeriod
  have hl1 : ‖deriv ((fc c₀)^[n]) z₀‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hroot.pow_eq_one (by omega)
  have hzN : (fc c₀)^[n * q] z₀ = z₀ := by rw [Function.iterate_mul]; exact Function.iterate_fixed hz q
  have hdN : deriv ((fc c₀)^[n * q]) z₀ = 1 := by
    rw [Function.iterate_mul, (HasDerivAt.iterate _ (differentiable_iterate_fc c₀ n _).hasDerivAt hz q).deriv, hroot.pow_eq_one]
  -- a ray that lands near `z₀` lands on the parabolic cycle for `c₀`
  have hpar : ∀ θ : ℝ, (∃ j : ℤ, (2 : ℝ) ^ (n * q) * θ = θ + j) → (∃ e : ℕ, Lands c₀ θ ((fc c₀)^[e] z₀)) ∨
      ∃ ε > 0, ∀ᶠ c in 𝓝 c₀, c ∈ MandelbrotSet → ∀ x, Lands c θ x → ε ≤ ‖x - z₀‖ := fun θ hθ => by
    obtain ⟨j, hj⟩ := id hθ
    obtain ⟨w, hw, hfix, hge⟩ := dynRay_lands_periodic hc₀ hN hj
    rcases hge.lt_or_eq with h | h
    · refine Or.inr (eventually_not_lands_near hc₀ hN hθ ?_ hw h)
      rintro rfl; rw [hdN, norm_one] at h; exact lt_irrefl _ h
    · obtain ⟨e, rfl⟩ := parabolic_same_cycle hN hzN hdN hfix (dynRay_deriv_eq_one hc₀ hN hj hw hfix h.symm)
      exact Or.inl ⟨e, hw⟩
  -- one pair of rays
  have hpair : ∀ θ φ : ℝ, (∃ j : ℤ, (2 : ℝ) ^ (n * q) * θ = θ + j) → (∃ j : ℤ, (2 : ℝ) ^ (n * q) * φ = φ + j) → ∀ᶠ c in 𝓝 c₀, c ≠ c₀ →
      c ∈ MandelbrotSet → Lands c θ (ζ c) → ∀ y, NewPt z₀ (n * q) R ζ c y → ¬ Lands c φ y := fun θ φ hθ hφ => by
    rcases hpar θ hθ with ⟨e, h1⟩ | ⟨ε, hε, h1⟩
    · rcases hpar φ hφ with ⟨e', h2⟩ | ⟨ε, hε, h2⟩
      · obtain ⟨j, m, rfl⟩ := rays_one_orbit hc₀ hn (by omega) hz hl1 (hroot.ne_one (by omega)) hθ hφ h1 h2
        filter_upwards [ball_mem_nhds c₀ S.r_pos] with c hc hne hcM hl y hy hly
        have h3 : y = (fc c)^[j] (ζ c) := tendsto_nhds_unique hly (tendsto_dynRay_add_int m rfl (hl.iterate hcM j))
        have h4 : Function.IsPeriodicPt (fc c) n y := by rw [h3]; exact iterate_cycle (S.fixed c hc).1 j
        have h5 := h4.minimalPeriod_le (by omega)
        rw [S.period c hc hne y hy] at h5
        nlinarith
      · filter_upwards [h2, S.near ε hε] with c h3 h4 _ hcM _ y hy hly
        exact absurd (h4 y hy) (not_lt.2 (h3 hcM y hly))
    · have h2 : ∀ᶠ c in 𝓝 c₀, ‖ζ c - z₀‖ < ε :=
        ((S.analytic c₀ (mem_ball_self S.r_pos)).continuousAt.sub (continuousAt_const (y := z₀))).norm.eventually_lt continuousAt_const
          (by simpa [S.zeta] using hε)
      filter_upwards [h1, h2] with c h3 h4 _ hcM hl
      exact absurd h4 (not_lt.2 (h3 hcM _ hl))
  have hall : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ Finset.range (2 ^ (n * q)), ∀ i' ∈ Finset.range (2 ^ (n * q)), c ≠ c₀ → c ∈ MandelbrotSet →
      Lands c ((i : ℝ) / (2 ^ (n * q) - 1)) (ζ c) → ∀ y, NewPt z₀ (n * q) R ζ c y → ¬ Lands c ((i' : ℝ) / (2 ^ (n * q) - 1)) y := by
    have h1 : (1 : ℝ) < 2 ^ (n * q) := one_lt_pow₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ^ (n * q) - 1 ≠ 0 := by linarith
    have h3 : ∀ i : ℕ, ∃ j : ℤ, (2 : ℝ) ^ (n * q) * ((i : ℝ) / (2 ^ (n * q) - 1)) = (i : ℝ) / (2 ^ (n * q) - 1) + j := fun i =>
      ⟨i, by push_cast; field_simp; ring⟩
    exact (Filter.eventually_all_finset _).2 fun i _ => (Filter.eventually_all_finset _).2 fun i' _ => hpair _ _ (h3 i) (h3 i')
  filter_upwards [hall, ball_mem_nhds c₀ S.r_pos] with c h hc hne hcM hrep hx y hy hrepy hxy
  obtain ⟨θ, hθ, hl⟩ := hx.exists_ray hcM (S.fixed c hc).1 hrep hroot.pow_eq_one
  obtain ⟨φ, hφ, hl'⟩ := hxy.exists_ray hcM hy.2.1 hrepy (q := 1) (one_pow 1)
  rw [mul_one] at hφ
  obtain ⟨i, hi, m, e⟩ := exists_fin_angle hN hθ
  obtain ⟨i', hi', m', e'⟩ := exists_fin_angle hN hφ
  refine h i hi i' hi' hne hcM ?_ y hy ?_
  · rw [e]; exact tendsto_dynRay_add_int m rfl hl
  · rw [e']; exact tendsto_dynRay_add_int m' rfl hl'

/-! ## The second coordinate -/

open Classical in
/-- The multiplier of the new cycle if its modulus is at most `1`, and the root of unity of its rays otherwise. -/
def newMap (z₀ : ℂ) (N : ℕ) (R : ℝ) (ζ μ : ℂ → ℂ) (c : MandelbrotSet) : ℂ :=
  if ‖μ c‖ ≤ 1 then μ c else if h : ∃ x y, NewPt z₀ N R ζ c y ∧ CycleRoot c y N x then h.choose else 0

/-- The set `T`. -/
def limbSet (c₀ z₀ : ℂ) (n : ℕ) (ζ : ℂ → ℂ) (r : ℝ) : Set MandelbrotSet :=
  {c | (c : ℂ) ∈ ball c₀ r ∧ 1 < ‖deriv ((fc c)^[n]) (ζ c)‖ ∧ cycleMap ζ n c = deriv ((fc c₀)^[n]) z₀}

open Classical in
/-- `τ`. -/
def Satellite.tau (_S : Satellite c₀ z₀ n q ζ μ r R) (c : MandelbrotSet) : ℂ :=
  if c ∈ limbSet c₀ z₀ n ζ r then newMap z₀ (n * q) R ζ μ c else 1

namespace Satellite

variable (S : Satellite c₀ z₀ n q ζ μ r R)
include S

/-- `newMap` is the map `cycleMap` of a continuation of a point of the new cycle. -/
lemma newMap_eq {ζ₁ : ℂ → ℂ} {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r) (hne : (c : ℂ) ≠ c₀) (hy : NewPt z₀ (n * q) R ζ c (ζ₁ c)) :
    newMap z₀ (n * q) R ζ μ c = cycleMap ζ₁ (n * q) c := by
  have hd := S.multiplier c hc hne _ hy
  by_cases h : ‖μ c‖ ≤ 1
  · rw [newMap, ite_eq_left h, cycleMap_of_le (by rw [hd]; exact h), hd]
  · have hrep : 1 < ‖deriv ((fc c)^[n * q]) (ζ₁ c)‖ := by rw [hd]; exact not_le.1 h
    have h1 := cycleRoot_cycleMap hrep hy.2.1 (S.period c hc hne _ hy)
    have hex : ∃ x y, NewPt z₀ (n * q) R ζ c y ∧ CycleRoot c y (n * q) x := ⟨_, _, hy, h1⟩
    rw [newMap, ite_eq_right h, dite_eq_left hex]
    obtain ⟨y', hy', h2⟩ := hex.choose_spec
    obtain ⟨i, hi⟩ := S.orbit c hc hne _ hy y' hy'
    have h3 := h1.iterate c.2 hy.2.1 hrep i
    rw [hi] at h3
    exact h2.unique c.2 hy'.2.1 (by rw [S.multiplier c hc hne _ hy']; exact not_le.1 h) h3

omit S in
lemma eventually_ne {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r) (hne : (c : ℂ) ≠ c₀) :
    ∀ᶠ c' : MandelbrotSet in 𝓝 c, (c' : ℂ) ∈ ball c₀ r ∧ (c' : ℂ) ≠ c₀ :=
  (continuous_subtype_val.tendsto c).eventually ((isOpen_ball.eventually_mem hc).and (isOpen_ne.eventually_mem hne))

lemma continuation_period {c : ℂ} (hc : c ∈ ball c₀ r) (hne : c ≠ c₀) {ζ₁ : ℂ → ℂ} (h : ∀ᶠ c' in 𝓝 c, NewPt z₀ (n * q) R ζ c' (ζ₁ c')) :
    ∀ᶠ c' in 𝓝 c, (fc c')^[n * q] (ζ₁ c') = ζ₁ c' ∧ Function.minimalPeriod (fc c') (ζ₁ c') = n * q := by
  filter_upwards [h, isOpen_ball.eventually_mem hc, isOpen_ne.eventually_mem hne] with c' h1 h2 h3 using ⟨h1.2.1, S.period c' h2 h3 _ h1⟩

lemma continuousAt_newMap {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r) (hne : (c : ℂ) ≠ c₀) : ContinuousAt (newMap z₀ (n * q) R ζ μ) c := by
  obtain ⟨y, hy⟩ := S.exists_pt c hc hne
  obtain ⟨ζ₁, -, h2, h3⟩ := S.continuation c hc hne y hy
  refine (continuousAt_cycleMap h2 (S.continuation_period hc hne h3)).congr ?_
  filter_upwards [Satellite.eventually_ne hc hne, (continuous_subtype_val.tendsto c).eventually h3] with c' h4 h5 using (S.newMap_eq h4.1 h4.2 h5).symm

lemma newMap_eventually_eq {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r) (hne : (c : ℂ) ≠ c₀) (h : 1 < ‖μ c‖) :
    ∀ᶠ c' in 𝓝 c, newMap z₀ (n * q) R ζ μ c' = newMap z₀ (n * q) R ζ μ c := by
  obtain ⟨y, hy⟩ := S.exists_pt c hc hne
  obtain ⟨ζ₁, -, h2, h3⟩ := S.continuation c hc hne y hy
  filter_upwards [cycleMap_eventually_eq h2 (S.continuation_period hc hne h3) (by rw [S.multiplier c hc hne _ h3.self_of_nhds]; exact h),
    Satellite.eventually_ne hc hne, (continuous_subtype_val.tendsto c).eventually h3] with c' h4 h5 h6
  rw [S.newMap_eq h5.1 h5.2 h6, S.newMap_eq hc hne h3.self_of_nhds, h4]

/-- `newMap` is near `1` for `c` near `c₀`. -/
lemma tendsto_newMap {b₀ : MandelbrotSet} (hb : (b₀ : ℂ) = c₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝 b₀, c ≠ b₀ → dist (newMap z₀ (n * q) R ζ μ c) 1 < ε := by
  have hμ : ContinuousAt (fun c : MandelbrotSet => μ c) b₀ :=
    ContinuousAt.comp (g := μ) (by rw [hb]; exact (S.mu_analytic c₀ (mem_ball_self S.r_pos)).continuousAt) continuous_subtype_val.continuousAt
  have hμ1 : μ b₀ = 1 := by rw [hb, S.mu_self]
  have hR : ContinuousAt (fun c : MandelbrotSet => rootRadius (n * q) (μ c)) b₀ :=
    Real.continuous_sqrt.continuousAt.comp (continuousAt_const.mul ((continuousAt_const.max hμ.norm).log (by positivity)))
  have hR0 : rootRadius (n * q) (μ b₀) = 0 := by simp [rootRadius, hμ1]
  have h1 : ∀ᶠ c : MandelbrotSet in 𝓝 b₀, 2 * rootRadius (n * q) (μ c) + ‖μ c - 1‖ < ε :=
    ((hR.const_mul 2).add (hμ.sub continuousAt_const).norm).eventually_lt continuousAt_const (by
      show 2 * rootRadius (n * q) (μ b₀) + ‖μ b₀ - 1‖ < ε
      rw [hR0, hμ1]; simpa using hε)
  filter_upwards [h1, hR.eventually_lt continuousAt_const (by rw [hR0]; exact one_pos),
    (continuous_subtype_val.tendsto b₀).eventually (isOpen_ball.eventually_mem (by rw [hb]; exact mem_ball_self S.r_pos))] with c h2 h3 hc hne
  have hne : (c : ℂ) ≠ c₀ := fun e => hne (Subtype.ext (e.trans hb.symm))
  have h4 : ‖newMap z₀ (n * q) R ζ μ c - μ c‖ ≤ 2 * rootRadius (n * q) (μ c) := by
    by_cases h : ‖μ c‖ ≤ 1
    · rw [newMap, ite_eq_left h, sub_self, norm_zero]; exact mul_nonneg two_pos.le (Real.sqrt_nonneg _)
    · obtain ⟨y, hy⟩ := S.exists_pt c hc hne
      have hd := S.multiplier c hc hne _ hy
      have hrep : 1 < ‖deriv ((fc c)^[n * q]) y‖ := by rw [hd]; exact not_le.1 h
      have h5 := (cycleRoot_cycleMap (ζ := fun _ => y) hrep hy.2.1 (S.period c hc hne _ hy)).norm_sub_le c.2 hy.2.1 hrep (by rw [hd]; exact h3.le)
      rwa [hd, ← S.newMap_eq (ζ₁ := fun _ => y) hc hne hy] at h5
  rw [dist_eq_norm]
  calc _ = ‖(newMap z₀ (n * q) R ζ μ c - μ c) + (μ c - 1)‖ := by rw [sub_add_sub_cancel]
    _ ≤ _ := norm_add_le _ _
    _ < ε := by linarith

lemma continuousAt_sigma {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r) : ContinuousAt (cycleMap ζ n) c :=
  continuousAt_cycleMap (S.analytic c hc).continuousAt (by filter_upwards [isOpen_ball.mem_nhds hc] with c' hc' using S.fixed c' hc')

lemma sigma_eventually_eq {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r) (h : 1 < ‖deriv ((fc c)^[n]) (ζ c)‖) :
    ∀ᶠ c' in 𝓝 c, cycleMap ζ n c' = cycleMap ζ n c :=
  cycleMap_eventually_eq (S.analytic c hc).continuousAt (by filter_upwards [isOpen_ball.mem_nhds hc] with c' hc' using S.fixed c' hc') h

lemma isOpen_limbSet : IsOpen (limbSet c₀ z₀ n ζ r) := isOpen_iff_mem_nhds.2 fun c ⟨hc, h1, h2⟩ => by
  have h3 := continuousAt_const.eventually_lt (analyticAt_multiplier n (S.analytic c hc)).continuousAt.norm h1
  filter_upwards [(continuous_subtype_val.tendsto c).eventually ((isOpen_ball.eventually_mem hc).and h3), S.sigma_eventually_eq hc h1] with c' h4 h5
  exact ⟨h4.1, h4.2, h5.trans h2⟩

/-- `T ∪ {c₀}` is closed near `c₀`. -/
lemma eventually_not_mem {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r) (hne : (c : ℂ) ≠ c₀) (h : c ∉ limbSet c₀ z₀ n ζ r) :
    ∀ᶠ c' in 𝓝 c, c' ∉ limbSet c₀ z₀ n ζ r := by
  have h1 : cycleMap ζ n c ≠ deriv ((fc c₀)^[n]) z₀ := fun e => by
    by_cases h2 : ‖deriv ((fc c)^[n]) (ζ c)‖ ≤ 1
    · rw [cycleMap_of_le h2] at e; exact hne (S.isolated c hc e)
    · exact h ⟨hc, not_le.1 h2, e⟩
  exact ((S.continuousAt_sigma hc).eventually_ne h1).mono fun c' h3 h4 => h3 h4.2.2

lemma not_mem_self (h1 : ‖deriv ((fc c₀)^[n]) z₀‖ ≤ 1) {c : MandelbrotSet} (hc : c ∈ limbSet c₀ z₀ n ζ r) : (c : ℂ) ≠ c₀ := fun e => by
  have h2 := hc.2.1
  rw [e, S.zeta] at h2; exact absurd h1 (not_le.2 h2)

lemma continuousAt_tau (h1 : ‖deriv ((fc c₀)^[n]) z₀‖ ≤ 1) {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r) : ContinuousAt S.tau c := by
  by_cases h : c ∈ limbSet c₀ z₀ n ζ r
  · refine (S.continuousAt_newMap hc (S.not_mem_self h1 h)).congr ?_
    filter_upwards [S.isOpen_limbSet.mem_nhds h] with c' h2
    rw [tau, ite_eq_left h2]
  by_cases hne : (c : ℂ) = c₀
  · refine Metric.continuousAt_iff'.2 fun ε hε => ?_
    have e : S.tau c = 1 := by rw [tau, ite_eq_right h]
    filter_upwards [S.tendsto_newMap hne hε] with c' h2
    by_cases h3 : c' ∈ limbSet c₀ z₀ n ζ r
    · rw [e, tau, ite_eq_left h3]; exact h2 fun h4 => h (h4 ▸ h3)
    · rw [e, tau, ite_eq_right h3, dist_self]; exact hε
  · refine continuousAt_const.congr (f := fun _ => (1 : ℂ)) ?_
    filter_upwards [S.eventually_not_mem hc hne h] with c' h2
    rw [tau, ite_eq_right h2]

/-- `τ` is locally constant off `{c ∈ T : |μ(c)| ≤ 1}` and `c₀`. -/
lemma tau_eventually_eq {c : MandelbrotSet} (hc : (c : ℂ) ∈ ball c₀ r) (hne : (c : ℂ) ≠ c₀) (h : c ∈ limbSet c₀ z₀ n ζ r → 1 < ‖μ c‖) :
    ∀ᶠ c' in 𝓝 c, S.tau c' = S.tau c := by
  by_cases h1 : c ∈ limbSet c₀ z₀ n ζ r
  · filter_upwards [S.isOpen_limbSet.mem_nhds h1, S.newMap_eventually_eq hc hne (h h1)] with c' h2 h3
    rw [tau, tau, ite_eq_left h2, ite_eq_left h1, h3]
  · filter_upwards [S.eventually_not_mem hc hne h1] with c' h2
    rw [tau, tau, ite_eq_right h2, ite_eq_right h1]

end Satellite

/-! ## Connected neighbourhoods -/

/-- **Small connected neighbourhoods at a satellite root.** -/
theorem exists_open_connected_of_satellite (hn : 1 ≤ n) (hq : 2 ≤ q) (hmin : Function.minimalPeriod (fc c₀) z₀ = n)
    (hroot : IsPrimitiveRoot (deriv ((fc c₀)^[n]) z₀) q) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ c₀ ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c₀ ε := by
  have : CompactSpace MandelbrotSet := isCompact_iff_compactSpace.1 isCompact_mandelbrot
  obtain ⟨ζ, μ, r, R, S⟩ := exists_satellite hn hq hmin hroot
  have hr := S.r_pos
  have h0r := mem_ball_self (x := c₀) hr
  set l := deriv ((fc c₀)^[n]) z₀ with hl
  have hl1 : ‖l‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hroot.pow_eq_one (by omega)
  set lam : ℂ → ℂ := fun c => deriv ((fc c)^[n]) (ζ c) with hlam
  have hlam0 : lam c₀ = l := by rw [hlam, hl, ← S.zeta]
  have hopen : ∀ s ⊆ ball c₀ r, IsOpen s → IsOpen (lam '' s) := fun s hs hso =>
    isOpen_image_multiplier hn hr S.analytic (fun c hc => (S.fixed c hc).1) (by show ‖lam c₀‖ = 1; rw [hlam0, hl1]) hs hso
  have hopen' : ∀ s ⊆ ball c₀ r, IsOpen s → IsOpen (μ '' s) := fun s hs hso => by
    refine (AnalyticOnNhd.is_constant_or_isOpen (fun c hc => S.mu_analytic c hc) (convex_ball c₀ r).isPreconnected).resolve_left (fun ⟨w, hw⟩ => ?_) s hs hso
    obtain ⟨c, hc, hne⟩ := (infinite_of_mem_nhds c₀ (ball_mem_nhds c₀ hr)).exists_notMem_finite (finite_singleton c₀)
    exact S.mu_ne c hc hne (by rw [hw c hc, ← hw c₀ h0r, S.mu_self])
  have hM : ∀ c ∈ ball c₀ r, ‖lam c‖ ≤ 1 → c ∈ MandelbrotSet := fun c hc h =>
    mem_mandelbrot_of_norm_le isOpen_ball hopen (fun c hc h => mem_mandelbrot_of_attracting hn (S.fixed c hc).1 h) hc h
  have hM' : ∀ c ∈ ball c₀ r, ‖μ c‖ ≤ 1 → c ∈ MandelbrotSet := fun c hc h =>
    mem_mandelbrot_of_norm_le isOpen_ball hopen' (fun c hc h => by
      have hne : c ≠ c₀ := by rintro rfl; rw [S.mu_self, norm_one] at h; exact lt_irrefl _ h
      obtain ⟨y, hy⟩ := S.exists_pt c hc hne
      exact mem_mandelbrot_of_attracting (Nat.mul_pos hn (by omega)) hy.2.1 (by rw [S.multiplier c hc hne y hy]; exact h)) hc h
  set b₀ : MandelbrotSet := ⟨c₀, hM c₀ h0r (by rw [hlam0, hl1])⟩ with hb₀
  set T := limbSet c₀ z₀ n ζ r with hT
  set Φ : MandelbrotSet → ℂ × ℂ := fun c => (cycleMap ζ n c, S.tau c) with hΦ
  have hb₀T : b₀ ∉ T := fun h => S.not_mem_self hl1.le h rfl
  have hσ : ∀ c : MandelbrotSet, ‖lam c‖ ≤ 1 → Φ c = (lam c, 1) := fun c h => by
    have h1 : c ∉ T := fun h2 => absurd h (not_le.2 h2.2.1)
    rw [hΦ]; simp only [Satellite.tau]; rw [cycleMap_of_le h, ite_eq_right h1]
  have hτ : ∀ c : MandelbrotSet, (c ∈ T ∨ c = b₀) → ‖μ c‖ ≤ 1 → Φ c = (l, μ c) := fun c h h1 => by
    rcases h with h | rfl
    · rw [hΦ]; simp only [Satellite.tau]; rw [h.2.2, ite_eq_left h, newMap, ite_eq_left h1]
    · rw [hσ b₀ (by show ‖lam c₀‖ ≤ 1; rw [hlam0, hl1])]
      show (lam c₀, (1 : ℂ)) = (l, μ c₀)
      rw [hlam0, S.mu_self]
  have hΦ0 : Φ b₀ = (l, 1) := by rw [hτ b₀ (Or.inr rfl) (by show ‖μ c₀‖ ≤ 1; rw [S.mu_self, norm_one])]; show (l, μ c₀) = _; rw [S.mu_self]
  have hΦc : ∀ c : MandelbrotSet, (c : ℂ) ∈ ball c₀ r → ContinuousAt Φ c := fun c hc => (S.continuousAt_sigma hc).prodMk (S.continuousAt_tau hl1.le hc)
  -- the radii
  obtain ⟨r', hr', hK⟩ := Metric.eventually_nhds_iff_ball.1 (S.eventually_not_both b₀.2 hn hq hmin hroot)
  set ρ := min (min (r / 2) (r' / 2)) (ε / 2) with hρd
  have hρ : 0 < ρ := lt_min (lt_min (half_pos hr) (half_pos hr')) (half_pos hε)
  have hρr : ρ < r := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  have hρr' : ρ < r' := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr')
  have hρε : ρ < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  set K : Set MandelbrotSet := {c | dist c b₀ ≤ ρ} with hKd
  have hKcl : IsClosed K := isClosed_le (continuous_id.dist continuous_const) continuous_const
  have hKr : ∀ c ∈ K, (c : ℂ) ∈ ball c₀ r := fun c hc => lt_of_le_of_lt hc hρr
  -- the fibre of `(λ₀, 1)` is one point
  have hfib : ∀ c ∈ K, Φ c = (l, 1) → c = b₀ := fun c hc e => by
    by_contra hne
    have hne' : (c : ℂ) ≠ c₀ := fun h => hne (Subtype.ext h)
    have e1 : cycleMap ζ n c = l := congrArg Prod.fst e
    have e2 : S.tau c = 1 := congrArg Prod.snd e
    by_cases h : ‖lam c‖ ≤ 1
    · rw [cycleMap_of_le h] at e1; exact hne' (S.isolated c (hKr c hc) e1)
    · have h : 1 < ‖lam c‖ := not_le.1 h
      have hcT : c ∈ T := ⟨hKr c hc, h, e1⟩
      rw [Satellite.tau, ite_eq_left hcT] at e2
      by_cases h1 : ‖μ c‖ ≤ 1
      · rw [newMap, ite_eq_left h1] at e2; exact S.mu_ne c (hKr c hc) hne' e2
      · obtain ⟨y, hy⟩ := S.exists_pt c (hKr c hc) hne'
        have hrep : 1 < ‖deriv ((fc c)^[n * q]) y‖ := by rw [S.multiplier c (hKr c hc) hne' y hy]; exact not_le.1 h1
        have h2 := cycleRoot_cycleMap (ζ := fun _ => y) hrep hy.2.1 (S.period c (hKr c hc) hne' y hy)
        rw [← S.newMap_eq (ζ₁ := fun _ => y) (hKr c hc) hne' hy, e2] at h2
        have h3 := cycleRoot_cycleMap h (S.fixed c (hKr c hc)).1 (S.fixed c (hKr c hc)).2
        rw [e1] at h3
        exact hK c (lt_of_le_of_lt hc hρr') hne' c.2 h h3 y hy hrep h2
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ c ∈ K, dist (Φ c) (l, 1) < δ → dist c b₀ < ρ := by
    have h1 : IsClosed (Φ '' {c : MandelbrotSet | dist c b₀ = ρ}) :=
      ((isClosed_eq (continuous_id.dist continuous_const) continuous_const).isCompact.image_of_continuousOn fun c hc =>
        (hΦc c (hKr c (le_of_eq hc))).continuousWithinAt).isClosed
    obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 h1.isOpen_compl (l, 1) (by
      rintro ⟨c, hc, e⟩
      have h2 : dist c b₀ = ρ := hc
      rw [hfib c (le_of_eq hc) e, dist_self] at h2
      exact hρ.ne h2)
    exact ⟨δ, hδ, fun c h2 h3 => lt_of_le_of_ne h2 fun h4 => h h3 ⟨c, h4, rfl⟩⟩
  -- the neighbourhood
  set N : Set MandelbrotSet := {c | dist c b₀ < ρ ∧ dist (Φ c) (l, 1) < δ} with hN
  have hNK : N ⊆ K := fun c hc => hc.1.le
  have hNo : IsOpen N := isOpen_iff_mem_nhds.2 fun c hc =>
    (((continuous_id.dist continuous_const).continuousAt).eventually_lt (continuousAt_const (y := ρ)) hc.1).and
      (((hΦc c (hKr c hc.1.le)).dist continuousAt_const).eventually_lt continuousAt_const hc.2)
  have hNiff : ∀ c ∈ K, c ∈ N ↔ dist (Φ c) (l, 1) < δ := fun c hc => ⟨fun h => h.2, fun h => ⟨hsmall c hc h, h⟩⟩
  have hc₀N : b₀ ∈ N := ⟨by rw [dist_self]; exact hρ, by rw [hΦ0, dist_self]; exact hδ⟩
  have hnearK : ∀ c ∈ N, ∀ᶠ c' in 𝓝 (c : ℂ), dist c' c₀ < ρ := fun c hc => isOpen_ball.mem_nhds (show (c : ℂ) ∈ ball c₀ ρ from hc.1)
  have hlc : ContinuousOn (fun c : MandelbrotSet => lam c) K := fun c hc =>
    (ContinuousAt.comp (g := lam) (analyticAt_multiplier n (S.analytic c (hKr c hc))).continuousAt continuous_subtype_val.continuousAt).continuousWithinAt
  have hμc : ContinuousOn (fun c : MandelbrotSet => μ c) K := fun c hc =>
    (ContinuousAt.comp (g := μ) (S.mu_analytic c (hKr c hc)).continuousAt continuous_subtype_val.continuousAt).continuousWithinAt
  -- the closed set `T ∪ {c₀}`
  have hTcl : IsClosed {c | c ∈ K ∧ (c ∈ T ∨ c = b₀)} := by
    have h1 : IsOpen {c : MandelbrotSet | (c : ℂ) ∈ ball c₀ r ∧ (c : ℂ) ≠ c₀ ∧ c ∉ T} := isOpen_iff_mem_nhds.2 fun c hc => by
      filter_upwards [Satellite.eventually_ne hc.1 hc.2.1, S.eventually_not_mem hc.1 hc.2.1 hc.2.2] with c' h1 h2 using ⟨h1.1, h1.2, h2⟩
    convert hKcl.inter h1.isClosed_compl using 1
    ext c
    constructor
    · rintro ⟨h2, h3⟩
      refine ⟨h2, fun h4 => ?_⟩
      rcases h3 with h3 | rfl
      · exact h4.2.2 h3
      · exact h4.2.1 rfl
    · rintro ⟨h2, h3⟩
      refine ⟨h2, ?_⟩
      by_contra h4
      push Not at h4
      exact h3 ⟨hKr c h2, fun e => h4.2 (Subtype.ext e), h4.1⟩
  have hNc : IsPreconnected N := by
    refine isPreconnected_of_fibres hNo hKcl hNK hc₀N (fun c hc => (hΦc c (hKr c hc)).continuousWithinAt)
      (fun x hx a ha e => (hNiff x hx).2 (by rw [e]; exact ha.2)) fun u hu hv hcu b hbN hbu => ?_
    have hbK := hNK hbN
    have hbne : (b : ℂ) ≠ c₀ := fun e => hbu ((Subtype.ext e : b = b₀) ▸ hcu)
    -- not in `{|λ| ≤ 1}`
    have h1 : 1 < ‖lam b‖ := by
      by_contra hb
      push Not at hb
      refine hbu (subset_of_openMap (lam := lam) (l := l) (D := {c | c ∈ K ∧ ‖lam c‖ ≤ 1}) hu hv hcu hl1.le hδ hopen
        (hlc.norm.preimage_isClosed_of_isClosed hKcl isClosed_Iic) (fun c hc => hKr c hc.1) (hlc.mono fun c hc => hc.1) (fun c hc => hc.2)
        (fun c hc => ?_) (fun c hc e => Subtype.ext (S.isolated c (hKr c hc.1) e)) (fun c hc hcN _ => ?_) b hbN ⟨hbK, hb⟩)
      · rw [hNiff c hc.1, hσ c hc.2, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      · filter_upwards [hnearK c hcN] with c' h1 h2
        exact ⟨hM c' (ball_subset_ball hρr.le h1) h2, h1.le, h2⟩
    -- not in `{c ∈ T : |μ| ≤ 1}`
    have h2 : b ∈ T → 1 < ‖μ b‖ := fun hbT => by
      by_contra hb
      push Not at hb
      refine hbu (subset_of_openMap (lam := μ) (l := 1) (D := {c | (c ∈ K ∧ (c ∈ T ∨ c = b₀)) ∧ ‖μ c‖ ≤ 1}) hu hv hcu norm_one.le hδ hopen'
        ((hμc.mono (show {c | c ∈ K ∧ (c ∈ T ∨ c = b₀)} ⊆ K from fun c hc => hc.1)).norm.preimage_isClosed_of_isClosed hTcl isClosed_Iic) (fun c hc => hKr c hc.1.1)
        (hμc.mono fun c hc => hc.1.1) (fun c hc => hc.2) (fun c hc => ?_) (fun c hc e => ?_) (fun c hc hcN hne => ?_) b hbN ⟨⟨hbK, Or.inl hbT⟩, hb⟩)
      · rw [hNiff c hc.1.1, hτ c hc.1.2 hc.2, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      · by_contra hne
        exact S.mu_ne c (hKr c hc.1.1) (fun h => hne (Subtype.ext h)) e
      · obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 S.isOpen_limbSet
        have hOm : ∀ x : MandelbrotSet, (x : ℂ) ∈ O ↔ x ∈ T := fun x => by rw [hT, ← hOe]; rfl
        filter_upwards [hnearK c hcN, hO.mem_nhds ((hOm c).2 (hc.1.2.resolve_right hne))] with c' h1 h2 h3
        have hc'M := hM' c' (ball_subset_ball hρr.le h1) h3
        exact ⟨hc'M, ⟨h1.le, Or.inl ((hOm ⟨c', hc'M⟩).1 h2)⟩, h3⟩
    filter_upwards [S.sigma_eventually_eq (hKr b hbK) h1, S.tau_eventually_eq (hKr b hbK) hbne h2] with c' h3 h4
    rw [hΦ]; simp only [h3, h4]
  exact exists_open_of_nhds hNo hNc (c₀ := b₀) hc₀N fun c hc => hc.1.trans hρε

/-- **Lemma T at every satellite root**: at every `c` with a point `z` of the exact period `n` whose multiplier is a primitive `q`-th root of unity,
`q ≥ 2`. -/
theorem nonempty_parameterRealization_of_satellite {c z : ℂ} (hn : 1 ≤ n) (hq : 2 ≤ q) (hmin : Function.minimalPeriod (fc c) z = n)
    (hroot : IsPrimitiveRoot (deriv ((fc c)^[n]) z) q) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c b) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis (fun _ hε => exists_open_connected_of_satellite hn hq hmin hroot hε) b

/-- **Lemma T at the roots of the limbs of the main cardioid**: `c = l/2 - l²/4` for a primitive `q`-th root of unity `l`, `q ≥ 2`. -/
theorem nonempty_parameterRealization_cardioid_root {l : ℂ} (hq : 2 ≤ q) (hl : IsPrimitiveRoot l q) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (l / 2 - l ^ 2 / 4) b) := by
  refine nonempty_parameterRealization_of_satellite (z := l / 2) le_rfl hq (Function.minimalPeriod_eq_one_iff_isFixedPt.2 ?_) ?_ b
  · show fc _ _ = _
    rw [fc_eq]; ring
  · rwa [deriv_iterate_one_fc, mul_div_cancel₀ _ two_ne_zero]

/-- **Lemma T at every parameter with an indifferent cycle whose multiplier, over its exact period, is not `1`.** What is left of the parameters with an
indifferent cycle are those with the multiplier `1`, classically the cusp `1/4` and the roots of the primitive components. -/
theorem nonempty_parameterRealization_of_multiplier_ne_one {c z : ℂ} (hn : 1 ≤ n) (hmin : Function.minimalPeriod (fc c) z = n)
    (h1 : ‖deriv ((fc c)^[n]) z‖ = 1) (hne : deriv ((fc c)^[n]) z ≠ 1) (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c b) := by
  by_cases h : ∃ k : ℕ, 1 ≤ k ∧ deriv ((fc c)^[n]) z ^ k = 1
  · obtain ⟨k, hk, e⟩ := h
    have h2 : 0 < orderOf (deriv ((fc c)^[n]) z) := orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, e⟩)
    have h3 : orderOf (deriv ((fc c)^[n]) z) ≠ 1 := fun h => hne (orderOf_eq_one_iff.1 h)
    exact nonempty_parameterRealization_of_satellite hn (by omega) hmin (IsPrimitiveRoot.orderOf _) b
  · push Not at h
    exact nonempty_parameterRealization_of_indifferent hn (by rw [← hmin]; exact Function.iterate_minimalPeriod) h1 h b

end

end MLC.Quadratic
