import Mlc.Foundations.FWindProps
/-!
# Brouwer's fixed point theorem in the plane and the no-retraction theorem

Proved through winding numbers:

* `brouwer_closedBall_unit`, `brouwer_closedBall`: every continuous map of a closed round disc of
  `ℂ` into itself has a fixed point (**Brouwer's fixed point theorem in dimension 2**);
* `brouwer_of_homeomorph`: the same for every space homeomorphic to the closed unit disc;
* `no_retraction`: there is no continuous retraction of the closed unit disc onto its boundary
  circle.

Proof of Brouwer (as in Fulton, *Algebraic topology*, §5a): if `f` had no fixed point, the loops
`t ↦ g(s e^{2πit})`, `g = id - f`, would give a homotopy in `ℂ ∖ {0}` from a constant loop
(winding `0`) to `g ∘ circle`, and the loops `t ↦ e^{2πit} - u f(e^{2πit})`, `u ∈ [0,1]`, a
homotopy in `ℂ ∖ {0}` from the circle (winding `1`) to `g ∘ circle`.

Mathlib (December 2026) has no Brouwer fixed point theorem in any dimension `≥ 2`.
-/

open Complex Set Topology Metric
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- The point `e^{2πit}` of the unit circle. -/
theorem circleLoop_unit_apply (t : 𝕀) :
    circleLoop 0 1 1 t = exp ((2 * π * t : ℝ) * I) := by
  simp [circleLoop_apply]

theorem norm_circleLoop_unit (t : 𝕀) : ‖circleLoop 0 1 1 t‖ = 1 := by
  have := norm_circleLoop_sub 0 1 1 t
  simpa using this

/-- **Brouwer's fixed point theorem** for the closed unit disc of `ℂ`. -/
theorem brouwer_closedBall_unit {f : ℂ → ℂ} (hf : ContinuousOn f (closedBall 0 1))
    (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ z ∈ closedBall (0 : ℂ) 1, f z = z := by
  by_contra hno
  push Not at hno
  obtain ⟨e, he⟩ : ∃ e, e = circleLoop 0 1 1 := ⟨_, rfl⟩
  have he_mem : ∀ t, e t ∈ closedBall (0 : ℂ) 1 := fun t => by
    rw [mem_closedBall, dist_zero_right, he, norm_circleLoop_unit]
  have hloop : e 0 = e 1 := by rw [he, circleLoop_zero, circleLoop_one]
  have he_norm : ∀ t, ‖e t‖ = 1 := fun t => by rw [he, norm_circleLoop_unit]
  -- the contracting homotopy `g (s e(t))`
  have hmem₁ : ∀ x : 𝕀 × 𝕀, (x.2 : ℂ) * e x.1 ∈ closedBall (0 : ℂ) 1 := fun x => by
    rw [mem_closedBall, dist_zero_right, norm_mul, he, norm_circleLoop_unit, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg x.2.2.1]
    exact x.2.2.2
  have hc₁ : Continuous fun x : 𝕀 × 𝕀 => f ((x.2 : ℂ) * e x.1) :=
    hf.comp_continuous (by fun_prop) hmem₁
  let H₁ : C(𝕀 × 𝕀, ℂ) := ⟨fun x => (x.2 : ℂ) * e x.1 - f ((x.2 : ℂ) * e x.1),
    (by fun_prop : Continuous fun x : 𝕀 × 𝕀 => (x.2 : ℂ) * e x.1).sub hc₁⟩
  have hH₁ : ∀ x, H₁ x ≠ 0 := fun x => sub_ne_zero.mpr (hno _ (hmem₁ x)).symm
  have hcf : Continuous fun t => f (e t) := hf.comp_continuous e.continuous he_mem
  let γ : C(𝕀, ℂ) := ⟨fun t => e t - f (e t), e.continuous.sub hcf⟩
  have w₁ : windingNumber (ContinuousMap.const 𝕀 (0 - f 0)) 0 = windingNumber γ 0 :=
    windingNumber_eq_of_homotopy H₁ hH₁ (fun s => by simp [H₁, hloop])
      (fun t => by simp [H₁]) (fun t => by simp [H₁, γ])
  -- the homotopy `e(t) - u f(e(t))`
  let H₂ : C(𝕀 × 𝕀, ℂ) := ⟨fun x => e x.1 - (x.2 : ℂ) * f (e x.1),
    (e.continuous.comp continuous_fst).sub
      ((by fun_prop : Continuous fun x : 𝕀 × 𝕀 => (x.2 : ℂ)).mul (hcf.comp continuous_fst))⟩
  have hH₂ : ∀ x, H₂ x ≠ 0 := by
    rintro ⟨t, u⟩ h
    have h' : e t = (u : ℂ) * f (e t) := sub_eq_zero.mp h
    have hn : ‖f (e t)‖ ≤ 1 := by
      have := hmaps (he_mem t); rwa [mem_closedBall, dist_zero_right] at this
    have h1 : (1 : ℝ) = u * ‖f (e t)‖ := by
      have := congrArg norm h'
      rwa [he_norm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg u.2.1] at this
    have hu : (u : ℝ) = 1 := by
      have := u.2.2
      nlinarith [norm_nonneg (f (e t)), u.2.1]
    rw [hu] at h'
    exact hno _ (he_mem t) (by simpa using h'.symm)
  have w₂ : windingNumber e 0 = windingNumber γ 0 :=
    windingNumber_eq_of_homotopy H₂ hH₂ (fun s => by simp [H₂, hloop])
      (fun t => by simp [H₂]) (fun t => by simp [H₂, γ])
  have : windingNumber e 0 = 1 := by
    rw [he]; exact windingNumber_circleLoop 0 one_ne_zero 1
  rw [windingNumber_const] at w₁
  omega

/-- **Brouwer's fixed point theorem** for closed round discs of `ℂ`. -/
theorem brouwer_closedBall {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ContinuousOn f (closedBall c r)) (hmaps : MapsTo f (closedBall c r) (closedBall c r)) :
    ∃ z ∈ closedBall c r, f z = z := by
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨c, mem_closedBall_self le_rfl, ?_⟩
    have := hmaps (mem_closedBall_self le_rfl)
    rwa [closedBall_zero, mem_singleton_iff] at this
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hA : ∀ z : ℂ, z ∈ closedBall (0 : ℂ) 1 ↔ c + r * z ∈ closedBall c r := fun z => by
    rw [mem_closedBall, mem_closedBall, dist_zero_right, dist_eq_norm, add_sub_cancel_left,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  obtain ⟨z, hz, hfz⟩ := brouwer_closedBall_unit (f := fun z => (f (c + r * z) - c) / r)
    (by
      refine ContinuousOn.div_const (ContinuousOn.sub ?_ continuousOn_const) _
      exact hf.comp (by fun_prop) (fun z hz => (hA z).mp hz))
    (fun z hz => by
      rw [hA]
      have := hmaps ((hA z).mp hz)
      convert this using 1
      field_simp; ring)
  refine ⟨c + r * z, (hA z).mp hz, ?_⟩
  have : f (c + r * z) - c = r * z := by
    rw [div_eq_iff hr'] at hfz; rw [hfz]; ring
  linear_combination this

/-- **Brouwer's fixed point theorem** for every space homeomorphic to the closed unit disc. -/
theorem brouwer_of_homeomorph {X : Type*} [TopologicalSpace X] (φ : X ≃ₜ closedBall (0 : ℂ) 1)
    (g : C(X, X)) : ∃ x, g x = x := by
  classical
  let F : ℂ → ℂ := fun z =>
    if h : z ∈ closedBall (0 : ℂ) 1 then (φ (g (φ.symm ⟨z, h⟩)) : ℂ) else 0
  have hFr : (closedBall (0 : ℂ) 1).domRestrict F = fun z => (φ (g (φ.symm z)) : ℂ) := by
    funext z; show F (z : ℂ) = _; simp only [F]; rw [dite_eq_left z.2]
  have hF : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict, hFr]; fun_prop
  obtain ⟨z, hz, hFz⟩ := brouwer_closedBall_unit hF (fun z hz => by
    simp only [F]; rw [dite_eq_left hz]; exact (φ (g (φ.symm ⟨z, hz⟩))).2)
  refine ⟨φ.symm ⟨z, hz⟩, φ.injective (Subtype.ext ?_)⟩
  simp only [F, dite_eq_left hz] at hFz; rw [Homeomorph.apply_symm_apply]; exact hFz

/-- **No-retraction theorem**: there is no continuous retraction of the closed unit disc onto
its boundary circle. -/
theorem no_retraction :
    ¬ ∃ ρ : ℂ → ℂ, ContinuousOn ρ (closedBall 0 1) ∧ MapsTo ρ (closedBall 0 1) (sphere 0 1) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, ρ z = z := by
  rintro ⟨ρ, hc, hm, hr⟩
  obtain ⟨z, hz, hfz⟩ := brouwer_closedBall_unit (f := fun z => -ρ z) hc.neg
    (fun z hz => by
      have := hm hz
      rw [mem_sphere, dist_zero_right] at this
      rw [mem_closedBall, dist_zero_right, norm_neg, this])
  have h1 : ‖z‖ = 1 := by
    have := hm hz
    rw [mem_sphere, dist_zero_right] at this
    rw [← hfz, norm_neg, this]
  have hzs : z ∈ sphere (0 : ℂ) 1 := by rw [mem_sphere, dist_zero_right, h1]
  have : -z = z := by simpa [hr z hzs] using hfz
  have hz0 : z = 0 := by linear_combination -this / 2
  rw [hz0, norm_zero] at h1
  exact zero_ne_one h1

end MLC.Foundations.Wind
