import Mathlib

/-!
# The geometric series of errors: a Schwarz–Pick model of the non-invariance error

The pseudo-Siegel disks `Ẑ^{[m]}` of the survey (arXiv:2512.24171, §4.4) are almost invariant under
`f^{q^{[m+1]}}` only up to an error, and the survey expects that "since antirenormalization has
contracting properties, the non-invariance error is uniformly bounded by a geometric series" (the
rigorous neutral proof, Remark 7.2 of Dudko–Lyubich arXiv:2210.09280, uses the near-degenerate
analysis in the original plane instead). This module proves the model of that statement.

* `schwarz_contract`: a holomorphic self-map of the unit disk that fixes `0` and maps the disk into
  the disk of radius `r < 1` contracts: `|f z| ≤ r |z|` (Mathlib's Schwarz lemma for maps into a
  smaller disk). The radius `r = exp (-2π μ)` is the modulus `μ` of the annulus between the image and
  the disk (`rate`).
* `norm_comp_le`: the composition `φ_m ∘ ⋯ ∘ φ_{m+k-1}` of such maps contracts by `r^k`.
* `error_le_geometric`: if the error `e_m` at the scale `m` is at most `r e_{m+1} + ε` (the error of
  the next scale, contracted, plus the fresh error) and the errors are bounded, then `e_m ≤ ε / (1 - r)`
  for all `m`: errors do not accumulate. `error_le_of_modulus` gives the bound `ε (1 + 1/(2π μ))` in
  terms of the modulus `μ`.

What is not modelled: the antirenormalization branches are conformal embeddings between different
domains (an inverse branch of `f^{q}` from `Ẑ^{m}_{Rf}` into `Ẑ^{m}_{f}`), not self-maps of one disk.
The model replaces them by self-maps of the disk after a Riemann map, and the assumption `r < 1` is
the definite modulus that the uniform quasiconformality of `Ẑ^{-1}, Ẑ^0` is meant to provide, so the
model explains the shape of the statement and not its truth.
-/

namespace MLC.Research.WG1

open Metric Set Complex Finset Filter Topology

noncomputable section

/-- **Schwarz contraction.** A holomorphic map of the unit disk into the closed disk of radius `r`
that fixes `0` satisfies `‖f z‖ ≤ r ‖z‖`. -/
theorem schwarz_contract {f : ℂ → ℂ} {r : ℝ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hmaps : MapsTo f (ball 0 1) (closedBall 0 r)) (h0 : f 0 = 0) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖f z‖ ≤ r * ‖z‖ := by
  have hm : MapsTo f (ball 0 1) (closedBall (f 0) r) := by simpa [h0] using hmaps
  have := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm (mem_ball_zero_iff.mpr hz)
  simpa [h0] using this

/-- The composition `φ_m ∘ φ_{m+1} ∘ ⋯ ∘ φ_{m+k-1}` of a sequence of maps. -/
def comp (φ : ℕ → ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | _, 0 => id
  | m, k + 1 => fun z => φ m (comp φ (m + 1) k z)

@[simp] theorem comp_zero (φ : ℕ → ℂ → ℂ) (m : ℕ) : comp φ m 0 = id := rfl

theorem comp_succ (φ : ℕ → ℂ → ℂ) (m k : ℕ) (z : ℂ) :
    comp φ m (k + 1) z = φ m (comp φ (m + 1) k z) := rfl

/-- **The composition of contractions contracts.** If every `φ_j` is holomorphic on the unit disk,
fixes `0` and maps the disk into the disk of radius `r`, then
`‖φ_m ∘ ⋯ ∘ φ_{m+k-1} z‖ ≤ r^k ‖z‖`. -/
theorem norm_comp_le {φ : ℕ → ℂ → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hd : ∀ j, DifferentiableOn ℂ (φ j) (ball 0 1))
    (hmaps : ∀ j, MapsTo (φ j) (ball 0 1) (closedBall 0 r)) (h0 : ∀ j, φ j 0 = 0) :
    ∀ k m (z : ℂ), ‖z‖ < 1 → ‖comp φ m k z‖ ≤ r ^ k * ‖z‖ := by
  intro k
  induction k with
  | zero => intro m z _; simp
  | succ k ih =>
    intro m z hz
    have h1 := ih (m + 1) z hz
    have h2 : ‖comp φ (m + 1) k z‖ < 1 := by
      calc ‖comp φ (m + 1) k z‖ ≤ r ^ k * ‖z‖ := h1
        _ ≤ 1 * ‖z‖ := by
          gcongr
          exact pow_le_one₀ hr0 hr1.le
        _ < 1 := by simpa using hz
    have h3 := schwarz_contract (hd m) (hmaps m) (h0 m) h2
    rw [comp_succ]
    calc ‖φ m (comp φ (m + 1) k z)‖ ≤ r * ‖comp φ (m + 1) k z‖ := h3
      _ ≤ r * (r ^ k * ‖z‖) := mul_le_mul_of_nonneg_left h1 hr0
      _ = r ^ (k + 1) * ‖z‖ := by ring

/-- **Errors do not accumulate.** If the error `e_m` at the scale `m` satisfies
`e_m ≤ r e_{m+1} + ε` (`0 ≤ r < 1`, `ε ≥ 0`) and the errors are bounded, then `e_m ≤ ε / (1 - r)`
for every `m`: the errors injected at the deeper scales reach the scale `m` with the weights
`r^j` of a geometric series. -/
theorem error_le_geometric {e : ℕ → ℝ} {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 ≤ ε)
    (hb : ∃ B : ℝ, ∀ m, e m ≤ B) (h : ∀ m, e m ≤ r * e (m + 1) + ε) :
    ∀ m, e m ≤ ε / (1 - r) := by
  obtain ⟨B, hB⟩ := hb
  have hpos : 0 < 1 - r := by linarith
  have key : ∀ k m, e m ≤ ε * (1 - r ^ k) / (1 - r) + r ^ k * e (m + k) := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      have h1 := ih (m + 1)
      have h2 := h m
      have e1 : m + 1 + k = m + (k + 1) := by ring
      rw [e1] at h1
      have h3 : r * e (m + 1) ≤ r * (ε * (1 - r ^ k) / (1 - r) + r ^ k * e (m + (k + 1))) :=
        mul_le_mul_of_nonneg_left h1 hr0
      have h4 : ε * (1 - r ^ (k + 1)) / (1 - r) =
          r * (ε * (1 - r ^ k) / (1 - r)) + ε := by
        field_simp
        ring
      calc e m ≤ r * e (m + 1) + ε := h2
        _ ≤ r * (ε * (1 - r ^ k) / (1 - r) + r ^ k * e (m + (k + 1))) + ε := by linarith
        _ = ε * (1 - r ^ (k + 1)) / (1 - r) + r ^ (k + 1) * e (m + (k + 1)) := by
          rw [h4]
          ring
  intro m
  have hlim : Tendsto (fun k : ℕ => ε / (1 - r) + r ^ k * B) atTop (𝓝 (ε / (1 - r) + 0 * B)) := by
    refine Tendsto.add tendsto_const_nhds (Tendsto.mul ?_ tendsto_const_nhds)
    exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
  simp only [zero_mul, add_zero] at hlim
  refine ge_of_tendsto' hlim fun k => ?_
  have h1 := key k m
  have h2 : ε * (1 - r ^ k) / (1 - r) ≤ ε / (1 - r) := by
    apply div_le_div_of_nonneg_right _ hpos.le
    have : 0 ≤ r ^ k := pow_nonneg hr0 k
    nlinarith
  have h3 : r ^ k * e (m + k) ≤ r ^ k * B :=
    mul_le_mul_of_nonneg_left (hB _) (pow_nonneg hr0 k)
  linarith

/-- **The toy model, assembled.** For maps `φ_j` that are holomorphic on the unit disk, fix `0` and map
the disk into the disk of radius `r < 1`, the compositions contract by `r^k`, and any bounded
error sequence with the recursion `e_m ≤ r e_{m+1} + ε` is at most `ε / (1 - r)`. -/
theorem toy_model_package {φ : ℕ → ℂ → ℂ} {r ε : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 ≤ ε)
    (hd : ∀ j, DifferentiableOn ℂ (φ j) (ball 0 1))
    (hmaps : ∀ j, MapsTo (φ j) (ball 0 1) (closedBall 0 r)) (h0 : ∀ j, φ j 0 = 0) :
    (∀ k m (z : ℂ), ‖z‖ < 1 → ‖comp φ m k z‖ ≤ r ^ k * ‖z‖) ∧
      (∀ e : ℕ → ℝ, (∃ B : ℝ, ∀ m, e m ≤ B) → (∀ m, e m ≤ r * e (m + 1) + ε) →
        ∀ m, e m ≤ ε / (1 - r)) :=
  ⟨norm_comp_le hr0 hr1 hd hmaps h0, fun _ hb h => error_le_geometric hr0 hr1 hε hb h⟩

/-- The contraction rate of an annulus of modulus `μ`: the inner circle of a round annulus of
modulus `μ` (in the normalization `log (R/r)/2π`) has radius `exp (-2π μ)` times the outer one. -/
def rate (μ : ℝ) : ℝ := Real.exp (-(2 * Real.pi * μ))

theorem rate_nonneg (μ : ℝ) : 0 ≤ rate μ := (Real.exp_pos _).le

theorem rate_lt_one {μ : ℝ} (hμ : 0 < μ) : rate μ < 1 := by
  unfold rate
  rw [Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

/-- The error constant `1 / (1 - rate μ)` is at most `1 + 1 / (2π μ)`. -/
theorem inv_one_sub_rate_le {μ : ℝ} (hμ : 0 < μ) : 1 / (1 - rate μ) ≤ 1 + 1 / (2 * Real.pi * μ) := by
  set x : ℝ := 2 * Real.pi * μ with hx
  have hx0 : 0 < x := by positivity
  have h1 : x + 1 ≤ Real.exp x := Real.add_one_le_exp x
  have h2 : Real.exp (-x) * (x + 1) ≤ 1 := by
    have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos (-x)]
  have hrate : rate μ = Real.exp (-x) := rfl
  rw [hrate]
  have h3 : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := by rw [Real.exp_lt_one_iff]; linarith
    linarith
  rw [div_le_iff₀ h3]
  have e : (1 + 1 / x) * (1 - Real.exp (-x)) = (1 + 1 / x) - (1 + 1 / x) * Real.exp (-x) := by ring
  have h4 : (1 + 1 / x) * Real.exp (-x) ≤ 1 / x := by
    have e2 : (1 + 1 / x) * Real.exp (-x) = Real.exp (-x) * (x + 1) / x := by
      field_simp
    rw [e2]
    exact div_le_div_of_nonneg_right h2 hx0.le
  rw [e]
  linarith

/-- **The error bound in terms of the modulus.** If the errors satisfy the recursion with the rate of
an annulus of modulus `μ`, they are at most `ε (1 + 1 / (2π μ))`. -/
theorem error_le_of_modulus {e : ℕ → ℝ} {μ ε : ℝ} (hμ : 0 < μ) (hε : 0 ≤ ε)
    (hb : ∃ B : ℝ, ∀ m, e m ≤ B)
    (h : ∀ m, e m ≤ rate μ * e (m + 1) + ε) : ∀ m, e m ≤ ε * (1 + 1 / (2 * Real.pi * μ)) := by
  intro m
  have h1 := error_le_geometric (rate_nonneg μ) (rate_lt_one hμ) hε hb h m
  have h2 : ε / (1 - rate μ) = ε * (1 / (1 - rate μ)) := by ring
  rw [h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (inv_one_sub_rate_le hμ) hε)

end

end MLC.Research.WG1
