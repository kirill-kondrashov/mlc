import Mathlib

/-!
# The arithmetic of the Covering Lemma and of the Wave Lemma (V.3.1)

Drach (arXiv:2611.17326, Theorem 1) proves the Kahn–Lyubich Covering Lemma, for holomorphic maps
`f : U → V` between disks with at most `D` singular values (infinite degree allowed), by hyperbolic
area and Dirichlet energy. The proof has analytic inputs (the isoperimetric inequality
`Area_H(Ω) ≤ ℓ_H(∂Ω)`, the Steiner formula, the co-area formula, the Dirichlet principle, the
area gain `≤ 2π #Q` of removing `#Q` points) and a purely numerical part: the passage from the
estimates (3.5), (3.6), (3.8) to the conclusion `mod(U ∖ Λ̄) > η/(32 d²) mod(V ∖ B̄)`. This module
proves the numerical part and the real-analysis lemmas of the proof, so that what remains of the
Covering Lemma is the analytic inputs.

* `inv_ge_of_deriv_le` (Drach's Lemma 4): if a positive function `a` satisfies `a' ≤ -μ a²` on
  `(0, t)`, then `1/a(t) ≥ μ t`.
* `steiner_integral` and `modulus_le_length_add` (Lemma 3, numerical part): the integral
  `∫₀¹ ((1 + t²)/2 · ℓ + (1 - t²)/2 · B) dt = (2/3) ℓ + B/3`, and the bound
  `(2/3) ℓ + (2π + A)/3 ≤ ℓ + 2π/3` for `A ≤ ℓ`.
* `covering_arith` (proof of Theorem 1, from (3.5), (3.6), (3.8) to the conclusion): the explicit
  threshold `ε = η/(32 π D³)` is enough.
* `epsCover`, `lossPartial`: the effect of `k` partial returns, which multiply the degree by
  `d^k` and the number of singular values by `k`: the threshold degrades like `k⁻³`, and the loss
  `η/(32 d²)` like `4^{-k}` when every return is critical (`d = 2`).
* `widest_wave` (the argument of the Wave Lemma of Dudko–Lyubich, arXiv:2309.02107, Lemma 5.1):
  if for every wave `A` either the vertical width `V` is at least `W(A)/c₁` or there is a wave of
  width at least `4/3 W(A) - c₂`, and the widths of the waves are bounded, then every wave has
  width at most `max (3 c₂) (c₁ V)`.

What is not proved: the analytic inputs listed above, and the passage from a return map defined
only up to the escape time to a holomorphic map between disks with finitely many singular values.
-/

namespace MLC.Research.WV2

open Real Set Filter Topology

noncomputable section

/-! ### Lemma 4: the ODE for the area of a super-level set -/

/-- **Lemma 4 of Drach, the real-analysis part.** A positive function `a` on `(0, t]` that is
continuous, differentiable on `(0, t)` and satisfies `a' ≤ -μ a²` has `1/a(t) ≥ μ t`. -/
theorem inv_ge_of_deriv_le {a a' : ℝ → ℝ} {μ t : ℝ} (hμ : 0 < μ) (ht : 0 < t)
    (hpos : ∀ s ∈ Ioc 0 t, 0 < a s) (hcont : ContinuousOn a (Ioc 0 t))
    (hderiv : ∀ s ∈ Ioo 0 t, HasDerivAt a (a' s) s)
    (hineq : ∀ s ∈ Ioo 0 t, a' s ≤ -μ * a s ^ 2) : t * μ ≤ (a t)⁻¹ := by
  set g : ℝ → ℝ := fun s => (a s)⁻¹ - μ * s with hg
  have hder : ∀ s ∈ Ioo 0 t, HasDerivAt g (-a' s / a s ^ 2 - μ * 1) s := fun s hs =>
    ((hderiv s hs).inv (hpos s ⟨hs.1, hs.2.le⟩).ne').sub ((hasDerivAt_id s).const_mul μ)
  have hmono : MonotoneOn g (Ioc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 t) ?_ ?_ ?_
    · exact (hcont.inv₀ fun s hs => (hpos s hs).ne').sub (continuousOn_const.mul continuousOn_id)
    · rw [interior_Ioc]
      exact fun s hs => (hder s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro s hs
      rw [(hder s hs).deriv]
      have hs' := hpos s ⟨hs.1, hs.2.le⟩
      have h1 : μ ≤ -a' s / a s ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [hineq s hs]
      linarith
  by_contra hcon
  push_neg at hcon
  set ε : ℝ := (t * μ - (a t)⁻¹) / (2 * μ) with hε
  have hεpos : 0 < ε := div_pos (by linarith) (by positivity)
  set s : ℝ := min ε (t / 2) with hsdef
  have hs0 : 0 < s := lt_min hεpos (by linarith)
  have hst : s < t := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsε : s ≤ ε := min_le_left _ _
  have hgs : g s ≤ g t := hmono ⟨hs0, hst.le⟩ ⟨ht, le_rfl⟩ hst.le
  have has : 0 < (a s)⁻¹ := inv_pos.2 (hpos s ⟨hs0, hst.le⟩)
  have h1 : μ * s ≤ μ * ε := mul_le_mul_of_nonneg_left hsε hμ.le
  have h2 : μ * ε = (t * μ - (a t)⁻¹) / 2 := by rw [hε]; field_simp
  simp only [hg] at hgs
  linarith

/-! ### Lemma 3: the numerical part -/

/-- The integral of the Steiner formula: with `t = e^{-s}`, `e^{-s} cosh s = (1 + t²)/2` and
`e^{-s} sinh s = (1 - t²)/2`, so `∫₀¹ t · ℓ(∂Γ_{-log t}) dt = (2/3) ℓ + B/3` for the length
`ℓ(∂Γ_s) = ℓ cosh s + B sinh s` with `B = 2π + Area_H(Γ)`. -/
theorem steiner_integral (ℓ B : ℝ) :
    ∫ t in (0 : ℝ)..1, ((1 + t ^ 2) / 2 * ℓ + (1 - t ^ 2) / 2 * B) = 2 / 3 * ℓ + 1 / 3 * B := by
  have h1 : ∫ t in (0 : ℝ)..1, ((1 + t ^ 2) / 2 * ℓ + (1 - t ^ 2) / 2 * B) =
      ∫ t in (0 : ℝ)..1, ((ℓ + B) / 2 + (ℓ - B) / 2 * t ^ 2) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  rw [h1, intervalIntegral.integral_add (by simp) (by simp)]
  simp
  ring

/-- **Lemma 3 of Drach, the numerical part**: `(2/3) ℓ(∂Γ) + (2π + A)/3 ≤ ℓ(γ) + 2π/3` when
`A ≤ ℓ(∂Γ) ≤ ℓ(γ)` (the isoperimetric inequality and the convexity of the hull). -/
theorem modulus_le_length_add {ℓΓ ℓγ A : ℝ} (hA : A ≤ ℓΓ) (hℓ : ℓΓ ≤ ℓγ) :
    2 / 3 * ℓΓ + 1 / 3 * (2 * π + A) ≤ ℓγ + 2 * π / 3 := by
  linarith

/-! ### Theorem 1: the numerical part of the proof -/

/-- **The threshold of the Covering Lemma** of Drach: `ε = η / (32 π D³)`. -/
def epsCover (η D : ℝ) : ℝ := η / (32 * π * D ^ 3)

/-- **The numerical part of the proof of the Covering Lemma.** Let `m = mod(U ∖ Λ̄)`,
`μB = mod(B' ∖ B̄)`, `μV = mod(V ∖ B̄)`, `1 ≤ d ≤ D`, `0 < η ≤ 1`. Assume the area estimate (3.5),
`A ≤ 2d/μV + 2π d D`, the energy identity (3.6), `E = d/(2 μB)`, and the inequality (3.8),
`(1/2)(1/m - 2π/3) ≤ √(A E)` (the Cauchy–Schwarz estimate after the isoperimetric bound of
Lemma 3). If the collar assumption `μB ≥ η m` holds and `m < η/(32 π d² D)` (implied by
`m < ε(η, D)`), then `m > η/(32 d²) · μV`. -/
theorem covering_arith {m μB μV d D η A E : ℝ} (hm : 0 < m) (hμB : 0 < μB) (hμV : 0 < μV)
    (hd : 1 ≤ d) (hdD : d ≤ D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hA : A ≤ 2 * d / μV + 2 * π * d * D) (hE : E = d / (2 * μB))
    (hineq : (1 / 2) * (1 / m - 2 * π / 3) ≤ Real.sqrt (A * E))
    (hcollar : η * m ≤ μB) (hdeg : m < η / (32 * π * d ^ 2 * D)) :
    η / (32 * d ^ 2) * μV < m := by
  have hπ := Real.pi_pos
  have hD : 1 ≤ D := hd.trans hdD
  have hd0 : 0 < d := by linarith
  have hdeg' : m * (32 * π * d ^ 2 * D) < η := by
    rwa [lt_div_iff₀ (by positivity)] at hdeg
  have hdD2 : 1 ≤ d ^ 2 * D := by nlinarith
  have hm1 : m * (32 * π) < 1 := by
    have h1 : 32 * π ≤ 32 * π * d ^ 2 * D := by nlinarith
    have h2 : m * (32 * π) ≤ m * (32 * π * d ^ 2 * D) := mul_le_mul_of_nonneg_left h1 hm.le
    linarith
  -- step 1: the left side of (3.8) exceeds `1 / (4 m)`
  have hlow : 1 / (4 * m) < (1 / 2) * (1 / m - 2 * π / 3) := by
    have h1 : π / 3 < 1 / (4 * m) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have h2 : (1 / 2) * (1 / m - 2 * π / 3) = 1 / (4 * m) + (1 / (4 * m) - π / 3) := by
      field_simp
      ring
    linarith
  -- step 2: square
  have hsq : 1 / (16 * m ^ 2) < A * E := by
    have h1 := (Real.lt_sqrt (by positivity)).1 (hlow.trans_le hineq)
    have h2 : (1 / (4 * m)) ^ 2 = 1 / (16 * m ^ 2) := by field_simp; ring
    rwa [h2] at h1
  -- step 3: bound `A E` using the collar assumption
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hEle : E ≤ d / (2 * (η * m)) := by
    rw [hE]
    exact div_le_div_of_nonneg_left hd0.le (by positivity) (by linarith)
  have hB1 : 0 ≤ 2 * d / μV + 2 * π * d * D := by positivity
  have hAE : A * E ≤ (2 * d / μV + 2 * π * d * D) * (d / (2 * (η * m))) :=
    calc A * E ≤ (2 * d / μV + 2 * π * d * D) * E := mul_le_mul_of_nonneg_right hA hE0
      _ ≤ _ := mul_le_mul_of_nonneg_left hEle hB1
  have h4 : 1 / (16 * m ^ 2) < (2 * d / μV + 2 * π * d * D) * (d / (2 * (η * m))) :=
    hsq.trans_le hAE
  -- step 4: clear denominators; `u = 1/m`
  set u : ℝ := 1 / m with hu
  have hu0 : 0 < u := by positivity
  have hmu : m * u = 1 := by rw [hu]; field_simp
  have h5 : u / 16 < (2 * d ^ 2 / μV + 2 * π * d ^ 2 * D) / (2 * η) := by
    have e1 : 1 / (16 * m ^ 2) = u * u / 16 := by rw [hu]; field_simp
    have e2 : (2 * d / μV + 2 * π * d * D) * (d / (2 * (η * m))) =
        u * ((2 * d ^ 2 / μV + 2 * π * d ^ 2 * D) / (2 * η)) := by
      rw [hu]; field_simp
    rw [e1, e2] at h4
    have h6 : u * (u / 16) < u * ((2 * d ^ 2 / μV + 2 * π * d ^ 2 * D) / (2 * η)) := by
      linarith
    exact lt_of_mul_lt_mul_left h6 hu0.le
  have h6 : u < 16 * d ^ 2 / (η * μV) + 16 * π * d ^ 2 * D / η := by
    have : (2 * d ^ 2 / μV + 2 * π * d ^ 2 * D) / (2 * η) * 16 =
        16 * d ^ 2 / (η * μV) + 16 * π * d ^ 2 * D / η := by
      field_simp
    linarith
  have h7 : 16 * π * d ^ 2 * D / η < u / 2 := by
    rw [div_lt_iff₀ hη]
    have : u / 2 * η = η * u / 2 := by ring
    rw [this]
    have h8 : 16 * π * d ^ 2 * D * (m * u) < η * u / 2 := by
      have : 16 * π * d ^ 2 * D * (m * u) = (m * (32 * π * d ^ 2 * D)) * (u / 2) := by ring
      rw [this]
      nlinarith
    rwa [hmu, mul_one] at h8
  have h8 : u / 2 < 16 * d ^ 2 / (η * μV) := by linarith
  have h9 : 1 / (2 * m) < 16 * d ^ 2 / (η * μV) := by
    have : u / 2 = 1 / (2 * m) := by rw [hu]; field_simp
    linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h9
  have : η * μV < 32 * d ^ 2 * m := by nlinarith
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

/-- The threshold `ε(η, D)` is at most the threshold used in `covering_arith`, because `d ≤ D`. -/
theorem epsCover_le {η d D : ℝ} (hη : 0 < η) (hd : 1 ≤ d) (hdD : d ≤ D) :
    epsCover η D ≤ η / (32 * π * d ^ 2 * D) := by
  have hπ := Real.pi_pos
  have hd0 : 0 < d := by linarith
  have hD0 : 0 < D := by linarith
  unfold epsCover
  apply div_le_div_of_nonneg_left hη.le (by positivity)
  have h1 : d ^ 2 ≤ D ^ 2 := by nlinarith
  have h2 : d ^ 2 * D ≤ D ^ 2 * D := by nlinarith
  have h3 : 32 * π * (d ^ 2 * D) ≤ 32 * π * (D ^ 2 * D) := by gcongr
  calc 32 * π * d ^ 2 * D = 32 * π * (d ^ 2 * D) := by ring
    _ ≤ 32 * π * (D ^ 2 * D) := h3
    _ = 32 * π * D ^ 3 := by ring

/-- **The Covering Lemma, in the form of the proof of Drach.** -/
theorem covering_lemma_arith {m μB μV d D η A E : ℝ} (hm : 0 < m) (hμB : 0 < μB) (hμV : 0 < μV)
    (hd : 1 ≤ d) (hdD : d ≤ D) (hη : 0 < η) (hη1 : η ≤ 1)
    (hA : A ≤ 2 * d / μV + 2 * π * d * D) (hE : E = d / (2 * μB))
    (hineq : (1 / 2) * (1 / m - 2 * π / 3) ≤ Real.sqrt (A * E))
    (hcollar : η * m ≤ μB) (hdeg : m < epsCover η D) :
    η / (32 * d ^ 2) * μV < m :=
  covering_arith hm hμB hμV hd hdD hη hη1 hA hE hineq hcollar
    (hdeg.trans_le (epsCover_le hη hd hdD))

/-! ### Partial returns: the degradation of the constants -/

/-- The loss `η/(32 d²)` of the Covering Lemma for a composition of `k` returns, each of degree
at most `d`: the degree of the composition is at most `d^k`. -/
def lossPartial (η d : ℝ) (k : ℕ) : ℝ := η / (32 * (d ^ k) ^ 2)

/-- The threshold of the Covering Lemma for a composition of `k` returns with at most `D` singular
values each: the composition has at most `k D` singular values. -/
def epsPartial (η D : ℝ) (k : ℕ) : ℝ := epsCover η (k * D)

/-- With `k` returns the threshold is `k⁻³` times the threshold of one return. -/
theorem epsPartial_eq {η D : ℝ} {k : ℕ} (hk : 0 < k) :
    epsPartial η D k = epsCover η D / (k : ℝ) ^ 3 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  unfold epsPartial epsCover
  field_simp

/-- With `k` critical returns (`d = 2`) the loss is `4^{-k}` times the loss of the trivial
return. -/
theorem lossPartial_two (η : ℝ) (k : ℕ) : lossPartial η 2 k = η / 32 / 4 ^ k := by
  unfold lossPartial
  have : ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [this]
  field_simp

/-- **The loss of a composition of `k` returns is geometric in `k`**: it tends to `0`
for `d > 1`. For a virtual level that returns many times to the critical region the Covering
Lemma gives a vanishing constant unless the number of critical returns is bounded. -/
theorem lossPartial_tendsto {η d : ℝ} (hd : 1 < d) :
    Tendsto (lossPartial η d) atTop (𝓝 0) := by
  unfold lossPartial
  have h1 : Tendsto (fun k : ℕ => (d ^ k) ^ 2) atTop atTop := by
    have : Tendsto (fun k : ℕ => d ^ k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hd
    exact this.atTop_mul_atTop₀ this |>.congr fun k => by ring
  have h2 : Tendsto (fun k : ℕ => 32 * (d ^ k) ^ 2) atTop atTop :=
    h1.const_mul_atTop (by norm_num)
  exact h2.const_div_atTop η |>.congr' (Eventually.of_forall fun k => rfl)

/-! ### The Wave Lemma: the widest wave -/

/-- **The widest-wave argument of the Wave Lemma.** Let `S` be the set of widths of the waves,
bounded above. Suppose that for every wave of width `w` either the vertical width `V` satisfies
`V ≥ w/c₁` (a definite part of the wave lifts vertically), or there is a wave of width at least
`4/3 w - c₂` (the wave grows). Then every wave has width at most `max (3 c₂) (c₁ V)`. -/
theorem widest_wave {S : Set ℝ} (hbdd : BddAbove S) (hne : S.Nonempty) {c₁ c₂ V : ℝ}
    (hdich : ∀ w ∈ S, w ≤ c₁ * V ∨ ∃ w' ∈ S, 4 / 3 * w - c₂ ≤ w') :
    ∀ w ∈ S, w ≤ max (3 * c₂) (c₁ * V) := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨w₀, hw₀, hlt⟩ := hcon
  set M : ℝ := max (3 * c₂) (c₁ * V) with hM
  set s : ℝ := sSup S with hs
  have hw₀s : w₀ ≤ s := le_csSup hbdd hw₀
  have hMs : M < s := lt_of_lt_of_le hlt hw₀s
  set ε : ℝ := (s - M) / 4 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨w, hw, hws⟩ := exists_lt_of_lt_csSup hne (show s - ε < s by linarith)
  rcases hdich w hw with h | ⟨w', hw', hw'le⟩
  · have : w ≤ M := h.trans (le_max_right _ _)
    rw [hε] at hws
    linarith
  · have hw's : w' ≤ s := le_csSup hbdd hw'
    have h3 : 3 * c₂ ≤ M := le_max_left _ _
    rw [hε] at hws
    nlinarith

end

end MLC.Research.WV2
