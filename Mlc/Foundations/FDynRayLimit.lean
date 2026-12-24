import Mlc.Foundations.FRiemMontel
import Mlc.Foundations.FDynRays

/-!
# Points near a landing ray tend to its landing point

Let the ray `θ` of `f_c`, `c ∈ M`, land at `w`, and let `τ_j ↘ 0`. **`tendsto_extRay_scaled`: for all `φ` and `s > 0` the points of the angle
`θ + (φ - θ) τ_j` and the potential `s τ_j` tend to `w`.** So the pull-backs of a ray point near a periodic ray tend to its landing point, also if that
point is parabolic: no local inverse branch and no petal is used.

Proof. The functions `F_j(ζ) = ψ(exp(τ_j ζ + 2πiθ))` are holomorphic and locally bounded on `Re ζ > 0`, and tend to `w` at every real `ζ`. By Montel's
theorem and the identity theorem every limit function is the constant `w`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

/-- **Points near a landing ray tend to its landing point**, if the angle and the potential are scaled together. -/
theorem tendsto_extRay_scaled {c w : ℂ} {ψ : ℂ → ℂ} (hψ : IsInvBottcher c ψ) {θ : ℝ} (hw : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 w)) {τ : ℕ → ℝ}
    (hτ : ∀ j, 0 < τ j) (hτ0 : Tendsto τ atTop (𝓝 0)) (φ : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun j => extRay ψ (θ + (φ - θ) * τ j) (s * τ j)) atTop (𝓝 w) := by
  set U : Set ℂ := {ζ | 0 < ζ.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  set F : ℕ → ℂ → ℂ := fun j ζ => ψ (cexp ((τ j : ℂ) * ζ + ((2 * π * θ : ℝ) : ℂ) * I)) with hF
  have hnorm : ∀ j ζ, ‖cexp ((τ j : ℂ) * ζ + ((2 * π * θ : ℝ) : ℂ) * I)‖ = Real.exp (τ j * ζ.re) := fun j ζ => by
    rw [Complex.norm_exp]; simp
  have hmem : ∀ j, ∀ ζ ∈ U, 1 < ‖cexp ((τ j : ℂ) * ζ + ((2 * π * θ : ℝ) : ℂ) * I)‖ := fun j ζ hζ => by
    rw [hnorm]; exact Real.one_lt_exp_iff.2 (mul_pos (hτ j) hζ)
  have hd : ∀ j, DifferentiableOn ℂ (F j) U := fun j =>
    hψ.diff.comp (g := ψ) (f := fun ζ => cexp ((τ j : ℂ) * ζ + ((2 * π * θ : ℝ) : ℂ) * I)) (by fun_prop) fun ζ hζ => hmem j ζ hζ
  obtain ⟨T, hT⟩ := hτ0.bddAbove_range
  have hb : MLC.Foundations.Riem.LocallyUniformlyBoundedOn F U := by
    intro K hK hKc
    obtain ⟨M, hM⟩ := hKc.bddAbove_image continuous_re.continuousOn
    refine ⟨_, fun j ζ hζ => norm_le_of_green_le c (B := T * M) ?_⟩
    rw [hψ.green _ (hmem j ζ (hK hζ)), hnorm, Real.log_exp]
    exact mul_le_mul (hT (mem_range_self j)) (hM (mem_image_of_mem _ hζ)) (le_of_lt (hK hζ)) ((hτ j).le.trans (hT (mem_range_self j)))
  -- on the ray itself
  have hreal : ∀ t : ℝ, 0 < t → Tendsto (fun j => F j t) atTop (𝓝 w) := fun t ht => by
    have h1 : Tendsto (fun j => τ j * t) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using hτ0.mul_const t, Eventually.of_forall fun j => mul_pos (hτ j) ht⟩
    refine (hw.comp h1).congr fun j => ?_
    simp only [hF, extRay, Function.comp]
    congr 2; push_cast; ring
  have key : Tendsto (fun j => F j (s + ((2 * π * (φ - θ) : ℝ) : ℂ) * I)) atTop (𝓝 w) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨h, κ, hκ, hlim, hh⟩ := MLC.Foundations.Riem.montel hUo (f := fun k => F (ns k)) (fun k => hd _)
      fun K hK hKc => (hb K hK hKc).imp fun M hM k => hM (ns k)
    have h1 : ∀ t : ℝ, 0 < t → h t = w := fun t ht =>
      tendsto_nhds_unique (hlim.tendsto_at (show (t : ℂ) ∈ U by simpa [hU] using ht)) ((hreal t ht).comp (hns.comp hκ.tendsto_atTop))
    have h2 : ∃ᶠ ζ in 𝓝[≠] (1 : ℂ), h ζ = w := by
      have h3 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
        refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with t ht e using ht (Complex.ofReal_eq_one.1 e)
      refine h3.frequently (Eventually.frequently ?_)
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds one_pos)] with t ht using h1 t ht
    have h4 : EqOn h (fun _ => w) U := (hh.analyticOnNhd hUo).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hUc
      (show (1 : ℂ) ∈ U by simp [hU]) h2
    have hx : (s + ((2 * π * (φ - θ) : ℝ) : ℂ) * I : ℂ) ∈ U := by simpa [hU] using hs
    exact ⟨κ, by simpa only [h4 hx] using hlim.tendsto_at hx⟩
  refine key.congr fun j => ?_
  simp only [hF, extRay]
  congr 2; push_cast; ring_nf

end MLC.Quadratic
