import Mlc.Foundations.FRiemMobius
import Mlc.Foundations.FRiemLog
import Mlc.Foundations.FRiemInverse
/-!
# Koebe's construction: the family of the Riemann mapping theorem

For an open set `U ⊆ ℂ` and `a ∈ U`, `koebeFamily U a` is the family of injective holomorphic maps
`f : U → 𝔻` with `f a = 0` (Ahlfors, *Complex Analysis*, §6.1.1; Rudin, *Real and Complex
Analysis*, 14.8). Proved here, for `U` with the square root property (`HasSqrtProperty U`):

* `koebeFamily_nonempty`: if moreover `U ≠ ℂ`, the family is nonempty (square root of `z - p` for
  some `p ∉ U`, then a Möbius normalisation);
* `exists_mem_koebeFamily_norm_deriv_gt` (**Koebe's square root trick**): if `F` is in the family,
  `deriv F a ≠ 0`, and `F` omits a value `c ∈ 𝔻`, then some `G` in the family has
  `‖deriv G a‖ > ‖deriv F a‖`; here `G = mobius (q a) ∘ q`, with `q ^ 2 = mobius c ∘ F`.
-/

open Set Filter Topology Metric ComplexConjugate

namespace MLC.Foundations.Riem

/-- The family of injective holomorphic maps of `U` into the unit disc that send `a` to `0`. -/
def koebeFamily (U : Set ℂ) (a : ℂ) : Set (ℂ → ℂ) :=
  {f | DifferentiableOn ℂ f U ∧ InjOn f U ∧ MapsTo f U (ball 0 1) ∧ f a = 0}

/-- Non-vacuity: the identity belongs to the Koebe family of the unit disc at `0`. -/
theorem id_mem_koebeFamily_ball : id ∈ koebeFamily (ball (0 : ℂ) 1) 0 :=
  ⟨differentiableOn_id, injOn_id _, mapsTo_id _, rfl⟩

variable {U : Set ℂ} {a : ℂ}

set_option maxHeartbeats 1600000 in
/-- If `U ≠ ℂ` has the square root property, the Koebe family is nonempty. -/
theorem koebeFamily_nonempty (hU : IsOpen U) (hsq : HasSqrtProperty U) (hne : U ≠ univ)
    (ha : a ∈ U) : (koebeFamily U a).Nonempty := by
  obtain ⟨p, hp⟩ : ∃ p, p ∉ U := by
    by_contra h; push Not at h; exact hne (eq_univ_of_forall h)
  obtain ⟨q, hqd, hq⟩ := hsq (fun z => z - p) (differentiableOn_id.sub_const p)
    (fun z hz h => hp (by rw [sub_eq_zero] at h; rwa [← h]))
  have hqinj : InjOn q U := by
    intro z hz w hw h
    have h1 := hq z hz
    have h2 := hq w hw
    rw [h] at h1
    simpa using h1.symm.trans h2
  have hqneg : ∀ z ∈ U, ∀ w ∈ U, q z ≠ -q w := by
    intro z hz w hw h
    have hzw : z = w := by
      have h1 := hq z hz
      have h2 := hq w hw
      rw [h, neg_sq] at h1
      simpa using h1.symm.trans h2
    subst hzw
    have hq0 : q z = 0 := by linear_combination h / 2
    have := hq z hz
    rw [hq0] at this
    have hzp : z = p := by linear_combination -this
    exact hp (hzp ▸ hz)
  have hopen : IsOpen (q '' U) := isOpen_image_of_injOn hU hqd hqinj hU le_rfl
  obtain ⟨ρ, hρ, hballρ⟩ := Metric.isOpen_iff.mp hopen (q a) ⟨a, ha, rfl⟩
  have hbound : ∀ z ∈ U, ρ ≤ ‖q z + q a‖ := by
    intro z hz
    by_contra h
    push Not at h
    have hmem : -q z ∈ ball (q a) ρ := by
      rw [mem_ball, dist_eq_norm, show -q z - q a = -(q z + q a) by ring, norm_neg]
      exact h
    obtain ⟨w, hw, hqw⟩ := hballρ hmem
    exact hqneg w hw z hz hqw
  have hden : ∀ z ∈ U, q z + q a ≠ 0 := fun z hz h => by
    have := hbound z hz; rw [h, norm_zero] at this; linarith
  set f₁ : ℂ → ℂ := fun z => ((ρ / 2 : ℝ) : ℂ) / (q z + q a) with hf₁
  have hf₁d : DifferentiableOn ℂ f₁ U := (differentiableOn_const _).div (hqd.add_const _) hden
  have hf₁n : ∀ z ∈ U, ‖f₁ z‖ ≤ 1 / 2 := by
    intro z hz
    rw [hf₁, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      div_le_iff₀ (norm_pos_iff.mpr (hden z hz))]
    linarith [hbound z hz]
  have hf₁m : MapsTo f₁ U (ball 0 1) := fun z hz => by
    rw [mem_ball_zero_iff]; linarith [hf₁n z hz]
  have hf₁inj : InjOn f₁ U := by
    intro z hz w hw h
    have hρ0 : ((ρ / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : ρ / 2 ≠ 0)
    have h' := congrArg (fun t => ((ρ / 2 : ℝ) : ℂ) / t) h
    simp only [hf₁, div_div_cancel₀ hρ0] at h'
    exact hqinj hz hw (add_right_cancel h')
  set c := f₁ a
  have hc : ‖c‖ < 1 := by linarith [hf₁n a ha]
  refine ⟨mobius c ∘ f₁, (differentiableOn_mobius hc).comp hf₁d hf₁m,
    (injOn_mobius hc).comp hf₁inj hf₁m, (mapsTo_mobius hc).comp hf₁m, ?_⟩
  simp [c]

/-- **Koebe's square root trick.** A member of the Koebe family that omits a value of the disc can
be improved: some member of the family has a strictly larger derivative at `a`. -/
theorem exists_mem_koebeFamily_norm_deriv_gt (hU : IsOpen U) (hsq : HasSqrtProperty U)
    {F : ℂ → ℂ} (hF : F ∈ koebeFamily U a) (ha : a ∈ U) (hF' : deriv F a ≠ 0) {c : ℂ}
    (hc : c ∈ ball (0 : ℂ) 1) (hcF : c ∉ F '' U) :
    ∃ G ∈ koebeFamily U a, ‖deriv F a‖ < ‖deriv G a‖ := by
  obtain ⟨hFd, hFinj, hFmaps, hFa⟩ := hF
  have hc' : ‖c‖ < 1 := mem_ball_zero_iff.mp hc
  have hFball : ∀ z ∈ U, ‖F z‖ < 1 := fun z hz => mem_ball_zero_iff.mp (hFmaps hz)
  set h : ℂ → ℂ := mobius c ∘ F with hh
  have hhd : DifferentiableOn ℂ h U := (differentiableOn_mobius hc').comp hFd hFmaps
  have hh0 : ∀ z ∈ U, h z ≠ 0 := fun z hz h0 =>
    hcF ⟨z, hz, (mobius_eq_zero_iff hc' (hFball z hz)).mp h0⟩
  obtain ⟨q, hqd, hq⟩ := hsq h hhd hh0
  have hqball : ∀ z ∈ U, ‖q z‖ < 1 := by
    intro z hz
    have h1 : ‖q z‖ ^ 2 = ‖h z‖ := by rw [← norm_pow, hq z hz]
    have h2 : ‖h z‖ < 1 := norm_mobius_lt hc' (hFball z hz)
    nlinarith [norm_nonneg (q z)]
  have hqm : MapsTo q U (ball 0 1) := fun z hz => mem_ball_zero_iff.mpr (hqball z hz)
  have hqinj : InjOn q U := by
    intro z hz w hw hzw
    have h1 : h z = h w := by rw [← hq z hz, ← hq w hw, hzw]
    exact hFinj hz hw (injOn_mobius hc' (hFmaps hz) (hFmaps hw) h1)
  set b := q a with hb_def
  have hb2 : b ^ 2 = -c := by rw [hb_def, hq a ha, hh, Function.comp_apply, hFa, mobius_zero_right]
  have hb : ‖b‖ < 1 := hqball a ha
  have hc0 : c ≠ 0 := fun h0 => hcF ⟨a, ha, by rw [hFa, h0]⟩
  have hb0 : b ≠ 0 := fun h0 => hc0 (by rw [h0] at hb2; linear_combination hb2)
  refine ⟨mobius b ∘ q, ⟨(differentiableOn_mobius hb).comp hqd hqm,
    (injOn_mobius hb).comp hqinj hqm, (mapsTo_mobius hb).comp hqm, show mobius b b = 0 from mobius_self b⟩, ?_⟩
  -- derivatives at `a`
  have hFder : HasDerivAt F (deriv F a) a := (hFd.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have hqder : HasDerivAt q (deriv q a) a := (hqd.differentiableAt (hU.mem_nhds ha)).hasDerivAt
  have hm : HasDerivAt (mobius c) (1 - conj c * c) (F a) := by rw [hFa]; exact deriv_mobius_zero c
  have hhder : HasDerivAt h ((1 - conj c * c) * deriv F a) a := hm.comp a hFder
  have hsqder : HasDerivAt h (deriv q a * b + b * deriv q a) a := by
    refine (hqder.mul hqder).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds ha] with z hz
    rw [← hq z hz, sq]; rfl
  have hrel : 2 * b * deriv q a = (1 - conj c * c) * deriv F a := by
    rw [hhder.unique hsqder]; ring
  have hGder : HasDerivAt (mobius b ∘ q) (1 / (1 - conj b * b) * deriv q a) a :=
    (deriv_mobius_self hb).comp a hqder
  rw [hGder.deriv]
  -- norm computation
  set t := ‖b‖ with ht
  have ht0 : 0 < t := norm_pos_iff.mpr hb0
  have hct : ‖c‖ = t ^ 2 := by rw [← norm_neg, ← hb2, norm_pow]
  have hA : 0 < ‖deriv F a‖ := norm_pos_iff.mpr hF'
  set A := ‖deriv F a‖
  set Q := ‖deriv q a‖
  have hkey : 2 * t * Q = (1 - t ^ 4) * A := by
    have := congrArg norm hrel
    simp only [norm_mul] at this
    rw [norm_one_sub_conj_mul_self hc', hct] at this
    have h2 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h2] at this
    linear_combination this
  have hnormG : ‖1 / (1 - conj b * b) * deriv q a‖ = Q / (1 - t ^ 2) := by
    rw [norm_mul, norm_div, norm_one, norm_one_sub_conj_mul_self hb]; ring
  rw [hnormG, lt_div_iff₀ (by nlinarith)]
  by_contra hcon
  push Not at hcon
  have h1 : 2 * t * Q ≤ 2 * t * (A * (1 - t ^ 2)) := by gcongr
  have h2 : 0 < A * (1 - t ^ 2) * (1 - t) ^ 2 := by
    have : 0 < 1 - t ^ 2 := by nlinarith
    have : 0 < (1 - t) ^ 2 := by nlinarith
    positivity
  nlinarith

end MLC.Foundations.Riem
