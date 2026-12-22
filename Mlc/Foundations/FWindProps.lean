import Mlc.Foundations.FWindBasic
/-!
# Properties of the winding number: leash, homotopy invariance, concatenation, dependence on
the point

For loops `γ : [0,1] → ℂ` (`γ 0 = γ 1`) and the winding number `windingNumber γ z` of
`FWindBasic`, this file proves:

* `windingNumber_eq_of_leash` (**dog-on-a-leash**, the topological Rouché theorem): if
  `|γ₁ t - γ₂ t| < |γ₂ t - z|` for all `t`, the windings of `γ₁` and `γ₂` around `z` agree;
* `windingNumber_eq_of_homotopy`: invariance under free homotopies of loops in `ℂ ∖ {z}`;
  `logChange_eq_of_homotopy_rel`: the change of logarithm of a path is invariant under homotopies
  with fixed endpoints;
* `logChange_trans`, `logChange_symm`: additivity under concatenation of paths and change of sign
  under reversal; `windingNumber_trans`: additivity of windings of concatenated loops;
* `logChange_mul`, `windingNumber_mul`: the winding number of a product is the sum;
* `windingNumber_eq_of_isPreconnected`: the winding number is constant on every preconnected set
  disjoint from the loop (in particular on the components of `ℂ ∖ range γ`), and
  `windingNumber_eq_zero_of_norm_lt`: it vanishes at points far away (the unbounded component);
* `windingNumber_circleLoop_of_lt`, `windingNumber_circleLoop_of_gt`: the circle winds `n` times
  around the points of its open disc and `0` times around the points outside.
-/

open Complex Set Topology Metric
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- The change of logarithm only depends on the function `t ↦ γ t - z`. -/
theorem logChange_congr {γ γ' : C(𝕀, ℂ)} {z z' : ℂ} (h : ∀ t, γ t - z = γ' t - z') :
    logChange γ z = logChange γ' z' := by
  by_cases hz : ∀ t, γ t ≠ z
  · obtain ⟨L, hL⟩ := exists_lift γ hz
    rw [logChange_eq_of_lift γ z L.continuous hL,
      logChange_eq_of_lift γ' z' L.continuous (fun t => by rw [hL, h])]
  · push Not at hz
    obtain ⟨t, ht⟩ := hz
    have hz' : ¬ ∀ t, γ' t ≠ z' := fun h' => h' t (sub_eq_zero.mp (by rw [← h, ht, sub_self]))
    rw [logChange, logChange, dite_eq_right (fun h' => h' t ht), dite_eq_right hz']

/-- The winding number only depends on `t ↦ γ t - z`. -/
theorem windingNumber_congr {γ γ' : C(𝕀, ℂ)} {z z' : ℂ} (h : ∀ t, γ t - z = γ' t - z') :
    windingNumber γ z = windingNumber γ' z' :=
  windingNumber_eq_of_logChange_eq (logChange_congr h)

/-! ## Dog on a leash -/

/-- **Dog on a leash** for paths: if `|γ₁ t - γ₂ t| < |γ₂ t - z|`, the changes of logarithm
differ by the change of the principal logarithm of `(γ₁ - z)/(γ₂ - z)`, which stays in the
disc `|w - 1| < 1`. -/
theorem logChange_eq_of_leash (γ₁ γ₂ : C(𝕀, ℂ)) (z : ℂ)
    (h : ∀ t, ‖γ₁ t - γ₂ t‖ < ‖γ₂ t - z‖) :
    logChange γ₁ z = logChange γ₂ z +
      (log ((γ₁ 1 - z) / (γ₂ 1 - z)) - log ((γ₁ 0 - z) / (γ₂ 0 - z))) := by
  have h₂ : ∀ t, γ₂ t ≠ z := fun t ht => by
    have := h t; rw [ht, sub_self, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have h₂' : ∀ t, γ₂ t - z ≠ 0 := fun t => sub_ne_zero.mpr (h₂ t)
  obtain ⟨L, hL⟩ := exists_lift γ₂ h₂
  set q : 𝕀 → ℂ := fun t => (γ₁ t - z) / (γ₂ t - z) with hq_def
  have hq_cont : Continuous q := by
    exact (γ₁.continuous.sub continuous_const).div (γ₂.continuous.sub continuous_const) h₂'
  have hq_ball : ∀ t, q t ∈ ball (1 : ℂ) 1 := fun t => by
    rw [mem_ball, dist_eq_norm, hq_def]
    have : (γ₁ t - z) / (γ₂ t - z) - 1 = (γ₁ t - γ₂ t) / (γ₂ t - z) := by
      field_simp [h₂' t]; ring
    rw [this, norm_div, div_lt_one (norm_pos_iff.mpr (h₂' t))]
    exact h t
  have hq_slit : ∀ t, q t ∈ slitPlane := fun t => ball_one_subset_slitPlane (hq_ball t)
  have hq_ne : ∀ t, q t ≠ 0 := fun t => slitPlane_ne_zero (hq_slit t)
  have hlog : Continuous fun t => log (q t) :=
    continuous_iff_continuousAt.mpr fun t => (continuousAt_clog (hq_slit t)).comp
      hq_cont.continuousAt
  have key := logChange_eq_of_lift γ₁ z (L := fun t => L t + log (q t))
    (L.continuous.add hlog) (fun t => by
      rw [exp_add, hL, exp_log (hq_ne t), hq_def]; field_simp [h₂' t])
  rw [key, logChange_eq_of_lift γ₂ z L.continuous hL]
  ring

/-- **Dog on a leash** (topological Rouché theorem): if `|γ₁ t - γ₂ t| < |γ₂ t - z|` for all `t`,
the loops `γ₁` and `γ₂` have the same winding number around `z`. -/
theorem windingNumber_eq_of_leash (γ₁ γ₂ : C(𝕀, ℂ)) (z : ℂ) (h₁ : γ₁ 0 = γ₁ 1)
    (h₂ : γ₂ 0 = γ₂ 1) (h : ∀ t, ‖γ₁ t - γ₂ t‖ < ‖γ₂ t - z‖) :
    windingNumber γ₁ z = windingNumber γ₂ z := by
  apply windingNumber_eq_of_logChange_eq
  rw [logChange_eq_of_leash γ₁ γ₂ z h, h₁, h₂, sub_self, add_zero]

/-- Points close to `w` (closer than the loop) have the same winding number as `w`. -/
theorem windingNumber_eq_of_norm_lt (γ : C(𝕀, ℂ)) (hloop : γ 0 = γ 1) {z w : ℂ}
    (h : ∀ t, ‖z - w‖ < ‖γ t - w‖) : windingNumber γ z = windingNumber γ w := by
  let γ' : C(𝕀, ℂ) := ⟨fun t => γ t - z + w, by fun_prop⟩
  rw [windingNumber_congr (γ' := γ') (z' := w) (fun t => by simp [γ'])]
  refine windingNumber_eq_of_leash γ' γ w (by simp [γ', hloop]) hloop (fun t => ?_)
  have : γ' t - γ t = -(z - w) := by simp [γ']; ring
  rw [this, norm_neg]; exact h t

/-- The winding number vanishes at points farther from a centre `w` than the loop. -/
theorem windingNumber_eq_zero_of_norm_lt (γ : C(𝕀, ℂ)) (hloop : γ 0 = γ 1) {z w : ℂ}
    (h : ∀ t, ‖γ t - w‖ < ‖w - z‖) : windingNumber γ z = 0 := by
  rw [windingNumber_eq_of_leash γ (ContinuousMap.const 𝕀 w) z hloop rfl (fun t => h t),
    windingNumber_const]

/-! ## Dependence on the point -/

/-- The winding number is locally constant on the complement of the loop. -/
theorem windingNumber_eventuallyEq (γ : C(𝕀, ℂ)) (hloop : γ 0 = γ 1) {w : ℂ}
    (hw : ∀ t, γ t ≠ w) : ∀ᶠ z in 𝓝 w, windingNumber γ z = windingNumber γ w := by
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_univ (X := 𝕀)).exists_isMinOn univ_nonempty
    (f := fun t => ‖γ t - w‖) (by fun_prop)
  have hδ : 0 < ‖γ t₀ - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hw t₀))
  filter_upwards [ball_mem_nhds w hδ] with z hz
  refine windingNumber_eq_of_norm_lt γ hloop (fun t => ?_)
  rw [mem_ball, dist_eq_norm] at hz
  exact hz.trans_le (ht₀ (mem_univ t))

/-- The winding number is constant on every preconnected set disjoint from the loop. -/
theorem windingNumber_eq_of_isPreconnected (γ : C(𝕀, ℂ)) (hloop : γ 0 = γ 1) {S : Set ℂ}
    (hS : IsPreconnected S) (hSγ : ∀ z ∈ S, ∀ t, γ t ≠ z) {z w : ℂ} (hz : z ∈ S) (hw : w ∈ S) :
    windingNumber γ z = windingNumber γ w := by
  refine hS.constant (fun x hx => ?_) hz hw
  have h : windingNumber γ =ᶠ[𝓝 x] fun _ => windingNumber γ x :=
    windingNumber_eventuallyEq γ hloop (hSγ x hx)
  exact (continuousAt_const.congr h.symm).continuousWithinAt

/-- The winding number is constant along a path in the complement of the loop. -/
theorem windingNumber_eq_of_path (γ : C(𝕀, ℂ)) (hloop : γ 0 = γ 1) (p : C(𝕀, ℂ))
    (hp : ∀ s t, γ t ≠ p s) : windingNumber γ (p 0) = windingNumber γ (p 1) := by
  refine windingNumber_eq_of_isPreconnected γ hloop (isPreconnected_range p.continuous)
    ?_ (mem_range_self 0) (mem_range_self 1)
  rintro _ ⟨s, rfl⟩ t; exact hp s t

/-- The circle `t ↦ c + R e^{2πint}` winds `n` times around every point of its open disc. -/
theorem windingNumber_circleLoop_of_lt (c : ℂ) {R : ℝ} (n : ℤ) {z : ℂ} (hz : ‖z - c‖ < |R|) :
    windingNumber (circleLoop c R n) z = n := by
  have hR : R ≠ 0 := fun h => by simp [h] at hz; exact (norm_nonneg _).not_gt hz
  rw [windingNumber_eq_of_norm_lt _ (by rw [circleLoop_zero, circleLoop_one]) (w := c)
    (fun t => by rw [norm_circleLoop_sub]; exact hz), windingNumber_circleLoop c hR n]

/-- The circle `t ↦ c + R e^{2πint}` winds `0` times around every point outside its closed
disc. -/
theorem windingNumber_circleLoop_of_gt (c : ℂ) {R : ℝ} (n : ℤ) {z : ℂ} (hz : |R| < ‖z - c‖) :
    windingNumber (circleLoop c R n) z = 0 :=
  windingNumber_eq_zero_of_norm_lt _ (by rw [circleLoop_zero, circleLoop_one]) (w := c)
    (fun t => by rw [norm_circleLoop_sub, norm_sub_rev]; exact hz)

/-! ## Homotopy invariance -/

/-- **Homotopy invariance** of the winding number under free homotopies of loops in
`ℂ ∖ {z}`: `H (t, s)` is a loop in `t` for every `s`, from `γ₀ = H (·, 0)` to `γ₁ = H (·, 1)`. -/
theorem windingNumber_eq_of_homotopy (H : C(𝕀 × 𝕀, ℂ)) {z : ℂ} (hz : ∀ x, H x ≠ z)
    (hloop : ∀ s, H (0, s) = H (1, s)) {γ₀ γ₁ : C(𝕀, ℂ)} (h₀ : ∀ t, γ₀ t = H (t, 0))
    (h₁ : ∀ t, γ₁ t = H (t, 1)) : windingNumber γ₀ z = windingNumber γ₁ z := by
  obtain ⟨L, hL⟩ := exists_continuous_log_square ⟨fun x => H x - z, by fun_prop⟩
    (fun x => sub_ne_zero.mpr (hz x))
  obtain ⟨n, hn⟩ := continuous_log_unique (L₁ := fun s => L (1, s)) (L₂ := fun s => L (0, s))
    (by fun_prop) (by fun_prop) (fun s => by
      simp only [hL]; simp [hloop s])
  have hc : ∀ (γ : C(𝕀, ℂ)) (s : 𝕀), (∀ t, γ t = H (t, s)) → windingNumber γ z = n := by
    intro γ s hγ
    refine windingNumber_eq_of_lift γ z (L := fun t => L (t, s)) (by fun_prop)
      (fun t => by simp [hL, hγ]) n ?_
    simp only [hn s]; ring
  rw [hc γ₀ 0 h₀, hc γ₁ 1 h₁]

/-- The change of logarithm of a path is invariant under homotopies in `ℂ ∖ {z}` fixing the
endpoints. -/
theorem logChange_eq_of_homotopy_rel (H : C(𝕀 × 𝕀, ℂ)) {z : ℂ} (hz : ∀ x, H x ≠ z)
    (hstart : ∀ s, H (0, s) = H (0, 0)) (hend : ∀ s, H (1, s) = H (1, 0))
    {γ₀ γ₁ : C(𝕀, ℂ)} (h₀ : ∀ t, γ₀ t = H (t, 0))
    (h₁ : ∀ t, γ₁ t = H (t, 1)) : logChange γ₀ z = logChange γ₁ z := by
  obtain ⟨L, hL⟩ := exists_continuous_log_square ⟨fun x => H x - z, by fun_prop⟩
    (fun x => sub_ne_zero.mpr (hz x))
  have hconst : ∀ τ : 𝕀, (∀ s, H (τ, s) = H (τ, 0)) → ∀ s, L (τ, s) = L (τ, 0) := by
    intro τ hτ s
    obtain ⟨n, hn⟩ := continuous_log_unique (L₁ := fun s => L (τ, s))
      (L₂ := fun _ => L (τ, 0)) (by fun_prop) continuous_const (fun s => by
        simp only [hL]; simp [hτ s])
    have h0 := hn 0
    have hn0 : (n : ℂ) * (2 * π * I) = 0 := by
      simpa using h0
    rw [hn s, hn0, add_zero]
  rw [logChange_eq_of_lift γ₀ z (L := fun t => L (t, 0)) (by fun_prop)
      (fun t => by simp [hL, h₀]),
    logChange_eq_of_lift γ₁ z (L := fun t => L (t, 1)) (by fun_prop)
      (fun t => by simp [hL, h₁]),
    hconst 0 hstart 1, hconst 1 hend 1]

/-! ## Products, concatenation and reversal -/

/-- The change of logarithm of a product around `0` is the sum. -/
theorem logChange_mul {γ γ₁ γ₂ : C(𝕀, ℂ)} (h : ∀ t, γ t = γ₁ t * γ₂ t) (h₁ : ∀ t, γ₁ t ≠ 0)
    (h₂ : ∀ t, γ₂ t ≠ 0) : logChange γ 0 = logChange γ₁ 0 + logChange γ₂ 0 := by
  obtain ⟨L₁, hL₁⟩ := exists_lift γ₁ h₁
  obtain ⟨L₂, hL₂⟩ := exists_lift γ₂ h₂
  rw [logChange_eq_of_lift γ₁ 0 L₁.continuous hL₁, logChange_eq_of_lift γ₂ 0 L₂.continuous hL₂,
    logChange_eq_of_lift γ 0 (L := fun t => L₁ t + L₂ t) (by fun_prop)
      (fun t => by rw [exp_add, hL₁, hL₂, h]; ring)]
  ring

/-- The winding number of a product of loops around `0` is the sum of the winding numbers. -/
theorem windingNumber_mul {γ γ₁ γ₂ : C(𝕀, ℂ)} (h : ∀ t, γ t = γ₁ t * γ₂ t)
    (h₁ : ∀ t, γ₁ t ≠ 0) (h₂ : ∀ t, γ₂ t ≠ 0) (hl₁ : γ₁ 0 = γ₁ 1) (hl₂ : γ₂ 0 = γ₂ 1) :
    windingNumber γ 0 = windingNumber γ₁ 0 + windingNumber γ₂ 0 := by
  apply windingNumber_eq_of_logChange
  rw [logChange_mul h h₁ h₂, logChange_eq_windingNumber γ₁ h₁ hl₁,
    logChange_eq_windingNumber γ₂ h₂ hl₂]
  push_cast; ring

/-- Additivity of the change of logarithm under concatenation of paths. -/
theorem logChange_trans {x y w z : ℂ} (γ : Path x y) (δ : Path y w) (hγ : ∀ t, γ t ≠ z)
    (hδ : ∀ t, δ t ≠ z) :
    logChange (γ.trans δ).toContinuousMap z =
      logChange γ.toContinuousMap z + logChange δ.toContinuousMap z := by
  obtain ⟨Lγ, hLγ⟩ := exists_lift γ.toContinuousMap hγ
  obtain ⟨Lδ, hLδ⟩ := exists_lift δ.toContinuousMap hδ
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp (show exp (Lγ 1) = exp (Lδ 0) by
    rw [hLγ, hLδ]; simp)
  let Pγ : Path (Lγ 0) (Lγ 1) := ⟨Lγ, rfl, rfl⟩
  let Pδ : Path (Lγ 1) (Lδ 1 + n * (2 * π * I)) :=
    ⟨⟨fun t => Lδ t + n * (2 * π * I), by fun_prop⟩, by simp [hn], rfl⟩
  have hlift : ∀ t, exp ((Pγ.trans Pδ) t) = (γ.trans δ) t - z := by
    intro t
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · exact hLγ _
    · change exp (Lδ _ + n * (2 * π * I)) = _
      rw [exp_add, exp_int_mul_two_pi_mul_I, mul_one]; exact hLδ _
  rw [logChange_eq_of_lift _ z (Pγ.trans Pδ).continuous hlift,
    logChange_eq_of_lift _ z Lγ.continuous hLγ, logChange_eq_of_lift _ z Lδ.continuous hLδ]
  simp only [Path.source, Path.target]
  rw [hn]; ring

/-- Reversing a path changes the sign of the change of logarithm. -/
theorem logChange_symm {x y z : ℂ} (γ : Path x y) (hγ : ∀ t, γ t ≠ z) :
    logChange γ.symm.toContinuousMap z = -logChange γ.toContinuousMap z := by
  obtain ⟨L, hL⟩ := exists_lift γ.toContinuousMap hγ
  rw [logChange_eq_of_lift _ z L.continuous hL,
    logChange_eq_of_lift _ z (L := fun t => L (unitInterval.symm t)) (by fun_prop)
      (fun t => by rw [hL]; simp)]
  simp only [unitInterval.symm_one, unitInterval.symm_zero]
  ring

/-- Additivity of winding numbers under concatenation of loops. -/
theorem windingNumber_trans {x z : ℂ} (γ δ : Path x x) (hγ : ∀ t, γ t ≠ z)
    (hδ : ∀ t, δ t ≠ z) :
    windingNumber (γ.trans δ).toContinuousMap z =
      windingNumber γ.toContinuousMap z + windingNumber δ.toContinuousMap z := by
  apply windingNumber_eq_of_logChange
  rw [logChange_trans γ δ hγ hδ,
    logChange_eq_windingNumber _ hγ (by simp), logChange_eq_windingNumber _ hδ (by simp)]
  push_cast; ring

end MLC.Foundations.Wind
