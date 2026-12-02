import Mlc.Foundations.FKoebeAreaPolar
/-!
# The area theorem of Grönwall

**Theorem `area_theorem`** (Grönwall 1914; Pommerenke, *Univalent functions*, Thm. 1.1;
Duren, Thm. 2.1). Let `φ` be holomorphic on the unit disc and let
`g(ζ) = ζ + φ(1/ζ) = ζ + b₀ + Σ_{n ≥ 1} bₙ ζ^{-n}` (`bₙ = coeff φ n`) be injective on `|ζ| > 1`.
Then `Σ_{n ≥ 1} n |bₙ|² ≤ 1`; in particular `|b₁| ≤ 1` (`norm_coeff_one_le_one`).

The hypothesis is the classical class `Σ` (a univalent function on `|ζ| > 1` with a simple pole at
`∞` of residue `1`); writing it as `ζ + φ(1/ζ)` with `φ` holomorphic on the disc is the Laurent
expansion at `∞`. Non-vacuity: the identity `φ = 0` and the Joukowski map `ζ + 1/ζ` (`φ(z) = z`,
equality `|b₁| = 1`), `isInjOn_joukowski`.

**Route.** Mathlib has no Green formula for planar domains, so the area of the omitted set is
handled by measure theory only:
1. (`FKoebeAreaAnnulus.lean`) the change of variables formula, polar coordinates and Bessel's
   inequality give `area g({r < |ζ| < R}) ≥ π(R² - r²) + π Σ_{n ≤ N} n|bₙ|²(r^{-2n} - R^{-2n})`;
2. by injectivity `g({r < |ζ| < R})` lies in the omitted set `ℂ ∖ g({|ζ| > R})`;
3. (`FKoebeAreaInfinity.lean`, `FKoebeAreaPolar.lean`) the omitted set has area
   `≤ πR² + o(1)` as `R → ∞` (covering by the quantitative inverse function theorem and the
   mean-zero angular term);
4. let `R → ∞`, then `r → 1`.
-/

namespace MLC.Foundations.Koebe

open Complex Set Metric Filter Topology MeasureTheory Real

variable {φ : ℂ → ℂ}

/-- The finite sums `Σ_{n ≤ N} n |bₙ|² r^{-2n}` are at most `r²` for every `r > 1`, when
`φ(0) = 0`. -/
lemma sum_le_sq_of_map_zero (hφ : DifferentiableOn ℂ φ (ball 0 1)) (hφ0 : φ 0 = 0)
    (hinj : InjOn (extMap φ) {ζ | 1 < ‖ζ‖}) (N : ℕ) {r : ℝ} (hr : 1 < r) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * ‖coeff φ (j + 1)‖ ^ 2 * r⁻¹ ^ (2 * (j + 1)) ≤ r ^ 2 := by
  obtain ⟨R₀, hR₀, D, hD, hvol⟩ := volume_compl_image_le hφ hφ0
  set b := deriv φ 0
  set c : ℕ → ℝ := fun j => ((j : ℝ) + 1) * ‖coeff φ (j + 1)‖ ^ 2 with hc
  set h : ℝ → ℝ := fun x => 2 * D * x + D ^ 2 * x ^ 4 + ‖b‖ ^ 2 * x ^ 2 +
    ∑ j ∈ Finset.range N, c j * x ^ (2 * (j + 1)) with hh
  have hhc : Continuous h := by
    simp only [h]
    fun_prop
  have hh0 : h 0 = 0 := by simp [h]
  have htend : Tendsto (fun R : ℝ => r ^ 2 + h R⁻¹) atTop (𝓝 (r ^ 2)) := by
    have := (hhc.tendsto 0).comp tendsto_inv_atTop_zero
    rw [hh0] at this
    simpa using tendsto_const_nhds.add this
  refine ge_of_tendsto htend (eventually_atTop.2 ⟨max R₀ (r + 1), fun R hR => ?_⟩)
  have hR1 : R₀ ≤ R := le_of_max_le_left hR
  have hrR : r < R := by linarith [le_of_max_le_right hR]
  have hR0 : 0 < R := by linarith
  -- the image of the annulus lies in the omitted set
  have hsub : extMap φ '' annulus r R ⊆ (extMap φ '' {ζ | R < ‖ζ‖})ᶜ := by
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨ζ', hζ', heq⟩
    have h1 : ζ' = ζ := hinj (show 1 < ‖ζ'‖ by linarith [hζ'.out]) (show 1 < ‖ζ‖ by linarith [hζ.1])
      heq
    have := hζ'.out
    rw [h1] at this
    linarith [hζ.2]
  have hle := (area_image_annulus_ge hφ hinj hr hrR N).trans
    ((measure_mono hsub).trans (hvol R hR1))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  unfold radialPrimitive at hle
  have hpi : 0 < π := pi_pos
  have key : ∑ j ∈ Finset.range N, c j * r⁻¹ ^ (2 * (j + 1)) ≤
      r ^ 2 + ((R + D / R ^ 2) ^ 2 - R ^ 2 + ‖b‖ ^ 2 / R ^ 2) +
        ∑ j ∈ Finset.range N, c j * R⁻¹ ^ (2 * (j + 1)) := by
    have : π * ∑ j ∈ Finset.range N, c j * r⁻¹ ^ (2 * (j + 1)) ≤
        π * (r ^ 2 + ((R + D / R ^ 2) ^ 2 - R ^ 2 + ‖b‖ ^ 2 / R ^ 2) +
          ∑ j ∈ Finset.range N, c j * R⁻¹ ^ (2 * (j + 1))) := by
      have e : π * (r ^ 2 + ((R + D / R ^ 2) ^ 2 - R ^ 2 + ‖b‖ ^ 2 / R ^ 2) +
          ∑ j ∈ Finset.range N, c j * R⁻¹ ^ (2 * (j + 1))) =
          π * r ^ 2 + π * (R + D / R ^ 2) ^ 2 - π * R ^ 2 + π * ‖b‖ ^ 2 / R ^ 2 +
            π * ∑ j ∈ Finset.range N, c j * R⁻¹ ^ (2 * (j + 1)) := by ring
      rw [e]
      simp only [c]
      linarith
    exact le_of_mul_le_mul_left this hpi
  have heq : (R + D / R ^ 2) ^ 2 - R ^ 2 + ‖b‖ ^ 2 / R ^ 2 =
      2 * D * R⁻¹ + D ^ 2 * R⁻¹ ^ 4 + ‖b‖ ^ 2 * R⁻¹ ^ 2 := by
    field_simp
    ring
  rw [heq] at key
  simp only [h]
  linarith

/-- **The area theorem**, finite sums: `Σ_{n=1}^{N} n |bₙ|² ≤ 1`. -/
theorem area_theorem (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn (extMap φ) {ζ | 1 < ‖ζ‖}) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * ‖coeff φ (j + 1)‖ ^ 2 ≤ 1 := by
  -- reduction to `φ(0) = 0`
  set ψ : ℂ → ℂ := fun z => φ z - φ 0 with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := hφ.sub_const _
  have hψ0 : ψ 0 = 0 := sub_self _
  have hψinj : InjOn (extMap ψ) {ζ | 1 < ‖ζ‖} := by
    intro x hx y hy hxy
    apply hinj hx hy
    simp only [extMap, ψ] at hxy ⊢
    linear_combination hxy
  have hcoeff : ∀ j : ℕ, coeff ψ (j + 1) = coeff φ (j + 1) := by
    intro j
    have hd : deriv ψ = deriv φ := by
      ext z
      exact deriv_sub_const (φ 0)
    simp only [coeff, iteratedDeriv_succ', hd]
  have hS := fun r (hr : 1 < r) => sum_le_sq_of_map_zero hψd hψ0 hψinj N hr
  simp only [hcoeff] at hS
  -- let `r → 1`
  set S : ℝ → ℝ := fun r => ∑ j ∈ Finset.range N,
    ((j : ℝ) + 1) * ‖coeff φ (j + 1)‖ ^ 2 * r⁻¹ ^ (2 * (j + 1)) with hSdef
  have hSc : ContinuousAt S 1 := by
    simp only [S]
    fun_prop (disch := norm_num)
  have h1 : Tendsto S (𝓝[>] 1) (𝓝 (S 1)) := hSc.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun r : ℝ => r ^ 2) (𝓝[>] 1) (𝓝 1) := by
    have : Tendsto (fun r : ℝ => r ^ 2) (𝓝 1) (𝓝 (1 ^ 2)) := (continuous_pow 2).tendsto 1
    rw [one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h3 := le_of_tendsto_of_tendsto h1 h2
    (eventually_nhdsWithin_of_forall fun r (hr : r ∈ Ioi 1) => hS r hr)
  simpa [S] using h3

/-- **The area theorem**: `Σ n |bₙ|²` converges and is at most `1`. -/
theorem area_theorem_tsum (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn (extMap φ) {ζ | 1 < ‖ζ‖}) :
    Summable (fun n : ℕ => (n : ℝ) * ‖coeff φ n‖ ^ 2) ∧
      ∑' n : ℕ, (n : ℝ) * ‖coeff φ n‖ ^ 2 ≤ 1 := by
  have hpos : ∀ n : ℕ, 0 ≤ (n : ℝ) * ‖coeff φ n‖ ^ 2 := fun n => by positivity
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (i : ℝ) * ‖coeff φ i‖ ^ 2 ≤ 1 := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_one]
      exact area_theorem hφ hinj n
  exact ⟨summable_of_sum_range_le hpos hsum, tsum_le_of_sum_range_le hpos hsum⟩

/-- `|b₁| ≤ 1` for a univalent `g(ζ) = ζ + b₀ + b₁/ζ + ⋯` on `|ζ| > 1`. -/
theorem norm_coeff_one_le_one (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn (extMap φ) {ζ | 1 < ‖ζ‖}) : ‖coeff φ 1‖ ≤ 1 := by
  have h := area_theorem hφ hinj 1
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add, one_mul,
    sq] at h
  nlinarith [norm_nonneg (coeff φ 1)]

/-! ### Non-vacuity: the Joukowski map -/

/-- The Joukowski map `ζ + 1/ζ` is injective on `|ζ| > 1`; it is `extMap id`, with `b₁ = 1`, so the
bound `|b₁| ≤ 1` is sharp. -/
theorem isInjOn_joukowski : InjOn (extMap id) {ζ | 1 < ‖ζ‖} := by
  intro x hx y hy h
  simp only [extMap, id] at h
  have hx0 := ne_zero_of_one_lt_norm hx
  have hy0 := ne_zero_of_one_lt_norm hy
  have hprod : (x - y) * (x * y - 1) = 0 := by
    field_simp at h
    linear_combination h
  rcases mul_eq_zero.1 hprod with h' | h'
  · exact sub_eq_zero.1 h'
  · exfalso
    have : ‖x * y‖ = 1 := by rw [show x * y = 1 by linear_combination h', norm_one]
    rw [norm_mul] at this
    have hx' : 1 < ‖x‖ := hx
    have hy' : 1 < ‖y‖ := hy
    nlinarith

lemma coeff_one_id : coeff id 1 = 1 := by simp [coeff]

end MLC.Foundations.Koebe
