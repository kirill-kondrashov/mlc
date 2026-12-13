import Mlc.Foundations.FHypDisc
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# The Schwarz–Pick lemma

For a holomorphic map `f` of the unit disc `𝔻 = ball (0 : ℂ) 1` into itself
(Ahlfors, *Conformal invariants*, Theorem 1-1 and §1-3; Rudin, *Real and complex analysis*, 12.5;
Beardon–Minda, Theorem 6.4):

* `pseudoDist_le_of_mapsTo` and `hypDist_le_of_mapsTo`: `δ(f z, f w) ≤ δ(z, w)` and
  `d(f z, f w) ≤ d(z, w)`;
* `one_sub_sq_mul_norm_deriv_le`: `(1 - |z|²) |f'(z)| ≤ 1 - |f z|²`;
* `hypDensity_mul_norm_deriv_le`: `λ(f z) |f'(z)| ≤ λ(z)` for the density `λ(z) = 2 / (1 - |z|²)`;
* the **equality cases** `eq_mobius_of_pseudoDist_eq` and `eq_mobius_of_deriv_eq`: equality at one
  pair of distinct points, or in the infinitesimal form at one point, forces
  `f = mobius (-(f w)) ∘ (c • ·) ∘ mobius w` with `|c| = 1`, a disc automorphism;
* the Möbius maps and rotations preserve the density (`hypDensity_mobius`).

The input is the Schwarz lemma of Mathlib (`Complex.norm_le_norm_of_mapsTo_ball`,
`Complex.norm_deriv_le_one_of_mapsTo_ball`) and its equality case
(`Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'`).
-/

namespace MLC.Foundations.Hyp

open Complex Metric Set Real

noncomputable section

/-- The density `λ(z) = 2 / (1 - |z|²)` of the hyperbolic metric of curvature `-1` of `𝔻`. -/
def hypDensity (z : ℂ) : ℝ := 2 / (1 - ‖z‖ ^ 2)

theorem hypDensity_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < hypDensity z := by
  unfold hypDensity
  have : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  positivity

@[simp] theorem hypDensity_zero : hypDensity 0 = 2 := by simp [hypDensity]

/-! ### Derivatives of the Möbius maps -/

/-- The derivative of `mobius a` is `(1 - |a|²) / (1 - conj a z)²`. -/
theorem hasDerivAt_mobius {a z : ℂ} (hz : 1 - (starRingEnd ℂ) a * z ≠ 0) :
    HasDerivAt (mobius a) ((1 - (starRingEnd ℂ) a * a) / (1 - (starRingEnd ℂ) a * z) ^ 2) z := by
  have h1 : HasDerivAt (fun u : ℂ => u - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun u : ℂ => 1 - (starRingEnd ℂ) a * u) (-(starRingEnd ℂ) a) z := by
    simpa using ((hasDerivAt_id z).const_mul ((starRingEnd ℂ) a)).const_sub 1
  have h3 := h1.div h2 hz
  convert h3 using 1 <;> first | rfl | (unfold mobius; rfl) | ring

theorem differentiableOn_mobius {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (mobius a) (ball 0 1) := fun _ hz =>
  (hasDerivAt_mobius (one_sub_conj_mul_ne_zero ha (mem_ball_zero_iff.1 hz))).differentiableAt
    |>.differentiableWithinAt

theorem norm_deriv_mobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖deriv (mobius a) z‖ = (1 - ‖a‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := by
  rw [(hasDerivAt_mobius (one_sub_conj_mul_ne_zero ha hz)).deriv, norm_div, norm_pow,
    Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [norm_nonneg a])]

/-- `1 - |mobius a z|² = (1 - |a|²)(1 - |z|²) / |1 - conj a z|²`. -/
theorem one_sub_norm_mobius_sq {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - ‖mobius a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - (starRingEnd ℂ) a * z‖ ^ 2 := by
  rw [← pseudoDist_eq_norm_mobius, one_sub_pseudoDist_sq hz ha]
  ring

/-- **The Möbius maps are isometries of the density**: `λ(φ_a z) |φ_a'(z)| = λ(z)`. -/
theorem hypDensity_mobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    hypDensity (mobius a z) * ‖deriv (mobius a) z‖ = hypDensity z := by
  have hN := norm_one_sub_conj_mul_pos ha hz
  have h1 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [hypDensity, hypDensity, one_sub_norm_mobius_sq ha hz, norm_deriv_mobius ha hz]
  field_simp

/-- Rotations preserve the density. -/
theorem hypDensity_rotation {u z : ℂ} (hu : ‖u‖ = 1) :
    hypDensity (u * z) * ‖deriv (fun x => u * x) z‖ = hypDensity z := by
  have : deriv (fun x => u * x) z = u := by
    simpa using ((hasDerivAt_id z).const_mul u).deriv
  simp [hypDensity, this, hu]

/-! ### Schwarz–Pick, distance form -/

/-- The normalized map `φ_{f w} ∘ f ∘ φ_{-w}`, which fixes `0`. -/
def normalize (f : ℂ → ℂ) (w : ℂ) : ℂ → ℂ := mobius (f w) ∘ f ∘ mobius (-w)

section Normalize

variable {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
  (hf : MapsTo f (ball 0 1) (ball 0 1)) {w : ℂ} (hw : ‖w‖ < 1)
include hd hf hw

omit hd hf hw in
theorem normalize_zero : normalize f w 0 = 0 := by
  simp [normalize, Function.comp]

omit hd in
theorem mapsTo_normalize : MapsTo (normalize f w) (ball 0 1) (ball 0 1) := by
  have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hw))
  exact (mapsTo_mobius hfw).comp (hf.comp (mapsTo_mobius (by simpa using hw)))

theorem differentiableOn_normalize : DifferentiableOn ℂ (normalize f w) (ball 0 1) := by
  have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hw))
  have hnw : ‖-w‖ < 1 := by simpa using hw
  exact (differentiableOn_mobius hfw).comp ((hd.comp (differentiableOn_mobius hnw)
    (mapsTo_mobius hnw))) (hf.comp (mapsTo_mobius hnw))

omit hd hf in
theorem normalize_mobius {z : ℂ} (hz : ‖z‖ < 1) :
    normalize f w (mobius w z) = mobius (f w) (f z) := by
  simp only [normalize, Function.comp, mobius_neg_mobius hw hz]

omit hd in
theorem mapsTo_normalize_closedBall :
    MapsTo (normalize f w) (ball 0 1) (closedBall (normalize f w 0) 1) := by
  rw [(normalize_zero (f := f) (w := w))]
  exact fun u hu => ball_subset_closedBall (mapsTo_normalize hf hw hu)

end Normalize

/-- **The Schwarz–Pick lemma**: a holomorphic self-map of the disc does not increase the
pseudo-hyperbolic distance. -/
theorem pseudoDist_le_of_mapsTo {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pseudoDist (f z) (f w) ≤ pseudoDist z w := by
  have h := Complex.norm_le_norm_of_mapsTo_ball (differentiableOn_normalize hd hf hw)
    (fun u hu => ball_subset_closedBall (mapsTo_normalize hf hw hu))
    ((normalize_zero (f := f) (w := w))) (norm_mobius_lt_one hw hz)
  rwa [normalize_mobius hw hz, ← pseudoDist_eq_norm_mobius,
    ← pseudoDist_eq_norm_mobius] at h

/-- **The Schwarz–Pick lemma** for the hyperbolic distance. -/
theorem hypDist_le_of_mapsTo {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hypDist (f z) (f w) ≤ hypDist z w := by
  have hfz := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hz))
  have hfw := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hw))
  rw [hypDist_le_hypDist_iff hfz hfw hz hw]
  exact pseudoDist_le_of_mapsTo hd hf hz hw

/-! ### Rigidity in the Schwarz lemma -/

/-- **Rigidity in the Schwarz lemma.** A holomorphic self-map of the disc fixing `0` with
`|g u| = |u|` at one point `u ≠ 0`, or with `|g'(0)| = 1`, is a rotation. -/
theorem eq_rotation_of_norm_dslope_eq {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball 0 1))
    (hg : MapsTo g (ball 0 1) (ball 0 1)) (h0 : g 0 = 0) {u : ℂ} (hu : ‖u‖ < 1)
    (hgu : ‖dslope g 0 u‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z, ‖z‖ < 1 → g z = c * z := by
  have hmaps : MapsTo g (ball 0 1) (closedBall (g 0) 1) := by
    rw [h0]; exact fun x hx => ball_subset_closedBall (hg hx)
  obtain ⟨c, hc, heq⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div' hd hmaps
    ⟨u, mem_ball_zero_iff.2 hu, by rw [hgu, div_one]⟩
  refine ⟨c, by rw [hc, div_one], fun z hz => ?_⟩
  have := heq (mem_ball_zero_iff.2 hz)
  simp only [h0, sub_zero, zero_add, smul_eq_mul] at this
  rw [this, mul_comm]

theorem eq_rotation_of_norm_eq {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g (ball 0 1))
    (hg : MapsTo g (ball 0 1) (ball 0 1)) (h0 : g 0 = 0) {u : ℂ} (hu : ‖u‖ < 1) (hu0 : u ≠ 0)
    (hgu : ‖g u‖ = ‖u‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z, ‖z‖ < 1 → g z = c * z := by
  refine eq_rotation_of_norm_dslope_eq hd hg h0 hu ?_
  rw [dslope_of_ne _ hu0, slope_def_module, h0, sub_zero, sub_zero, norm_smul, norm_inv, hgu,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 hu0)]

/-- **Equality in Schwarz–Pick (distance form).** If a holomorphic self-map of the disc preserves
the pseudo-hyperbolic distance of one pair of distinct points, it is a disc automorphism
`z ↦ mobius (-(f w)) (c * mobius w z)` with `|c| = 1`. -/
theorem eq_mobius_of_pseudoDist_eq {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hzw : z ≠ w)
    (heq : pseudoDist (f z) (f w) = pseudoDist z w) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, ‖x‖ < 1 → f x = mobius (-(f w)) (c * mobius w x) := by
  have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hw))
  have hu0 : mobius w z ≠ 0 := by
    intro h
    apply hzw
    rw [← pseudoDist_eq_zero_iff hz hw, pseudoDist_eq_norm_mobius, h, norm_zero]
  obtain ⟨c, hc, hrot⟩ := eq_rotation_of_norm_eq (differentiableOn_normalize hd hf hw)
    (mapsTo_normalize hf hw) ((normalize_zero (f := f) (w := w))) (norm_mobius_lt_one hw hz) hu0
    (by rw [normalize_mobius hw hz, ← pseudoDist_eq_norm_mobius,
      ← pseudoDist_eq_norm_mobius, heq])
  refine ⟨c, hc, fun x hx => ?_⟩
  have h1 := hrot (mobius w x) (norm_mobius_lt_one hw hx)
  rw [normalize_mobius hw hx] at h1
  have hfx : ‖f x‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hx))
  rw [← h1, mobius_neg_mobius hfw hfx]

/-! ### Schwarz–Pick, infinitesimal form -/

/-- The derivative of the normalized map at `0`:
`(φ_{f w} ∘ f ∘ φ_{-w})'(0) = f'(w) (1 - |w|²) / (1 - |f w|²)`. -/
theorem norm_deriv_normalize_zero {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖deriv (normalize f w) 0‖ = (1 - ‖w‖ ^ 2) * ‖deriv f w‖ / (1 - ‖f w‖ ^ 2) := by
  have hw' : w ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hw
  have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hf hw')
  have hm0 : mobius (-w) 0 = w := by simp
  have hd1 : HasDerivAt (mobius (-w)) ((1 - (starRingEnd ℂ) (-w) * (-w)) /
      (1 - (starRingEnd ℂ) (-w) * 0) ^ 2) 0 := hasDerivAt_mobius (by simp)
  have hfd : HasDerivAt f (deriv f w) (mobius (-w) 0) := by
    rw [hm0]; exact (hd.differentiableAt (isOpen_ball.mem_nhds hw')).hasDerivAt
  have hne : 1 - (starRingEnd ℂ) (f w) * f w ≠ 0 := one_sub_conj_mul_ne_zero hfw hfw
  have hd2 : HasDerivAt (mobius (f w)) ((1 - (starRingEnd ℂ) (f w) * f w) /
      (1 - (starRingEnd ℂ) (f w) * f w) ^ 2) ((f ∘ mobius (-w)) 0) := by
    simpa [Function.comp, hm0] using hasDerivAt_mobius hne
  have hcomp := hd2.comp (0 : ℂ) (hfd.comp (0 : ℂ) hd1)
  have e : normalize f w = mobius (f w) ∘ (f ∘ mobius (-w)) := rfl
  rw [e, hcomp.deriv]
  have hc1 : (starRingEnd ℂ) (f w) * f w = ((‖f w‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul', Complex.ofReal_pow]
  have hc2 : (starRingEnd ℂ) (-w) * (-w) = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
    rw [map_neg, neg_mul_neg, Complex.conj_mul', Complex.ofReal_pow]
  have hp1 : 0 < 1 - ‖f w‖ ^ 2 := by nlinarith [norm_nonneg (f w)]
  have hp2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  rw [hc1, hc2]
  simp only [mul_zero, sub_zero, one_pow, div_one]
  have h1 : (1 - ((‖f w‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖f w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have h2 : (1 - ((‖w‖ ^ 2 : ℝ) : ℂ)) = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h1, h2, norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp1, abs_of_pos hp2]
  field_simp

/-- **Schwarz–Pick, infinitesimal form**: `(1 - |z|²) |f'(z)| ≤ 1 - |f z|²`. -/
theorem one_sub_sq_mul_norm_deriv_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv f z‖ ≤ 1 - ‖f z‖ ^ 2 := by
  have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hz))
  have hp : 0 < 1 - ‖f z‖ ^ 2 := by nlinarith [norm_nonneg (f z)]
  have h := Complex.norm_deriv_le_one_of_mapsTo_ball (differentiableOn_normalize hd hf hz)
    (mapsTo_normalize_closedBall hf hz) one_pos
  rw [norm_deriv_normalize_zero hd hf hz, div_le_one hp] at h
  exact h

/-- **Schwarz–Pick for the density**: `λ(f z) |f'(z)| ≤ λ(z)`. -/
theorem hypDensity_mul_norm_deriv_le {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z : ℂ} (hz : ‖z‖ < 1) :
    hypDensity (f z) * ‖deriv f z‖ ≤ hypDensity z := by
  have hfz : ‖f z‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hz))
  have hp1 : 0 < 1 - ‖f z‖ ^ 2 := by nlinarith [norm_nonneg (f z)]
  have hp2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h := one_sub_sq_mul_norm_deriv_le hd hf hz
  rw [hypDensity, hypDensity, div_mul_eq_mul_div, div_le_div_iff₀ hp1 hp2]
  nlinarith

/-- **Equality in Schwarz–Pick (infinitesimal form).** Equality
`(1 - |w|²) |f'(w)| = 1 - |f w|²` at one point forces `f` to be a disc automorphism. -/
theorem eq_mobius_of_deriv_eq {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {w : ℂ} (hw : ‖w‖ < 1)
    (heq : (1 - ‖w‖ ^ 2) * ‖deriv f w‖ = 1 - ‖f w‖ ^ 2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, ‖x‖ < 1 → f x = mobius (-(f w)) (c * mobius w x) := by
  have hfw : ‖f w‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hw))
  have hp : 0 < 1 - ‖f w‖ ^ 2 := by nlinarith [norm_nonneg (f w)]
  obtain ⟨c, hc, hrot⟩ := eq_rotation_of_norm_dslope_eq (differentiableOn_normalize hd hf hw)
    (mapsTo_normalize hf hw) ((normalize_zero (f := f) (w := w))) (u := 0) (by simp)
    (by rw [dslope_same, norm_deriv_normalize_zero hd hf hw, heq, div_self hp.ne'])
  refine ⟨c, hc, fun x hx => ?_⟩
  have h1 := hrot (mobius w x) (norm_mobius_lt_one hw hx)
  rw [normalize_mobius hw hx] at h1
  have hfx : ‖f x‖ < 1 := mem_ball_zero_iff.1 (hf (mem_ball_zero_iff.2 hx))
  rw [← h1, mobius_neg_mobius hfw hfx]

end

end MLC.Foundations.Hyp
