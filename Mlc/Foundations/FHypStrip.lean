import Mlc.Foundations.FHypDomain
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The hyperbolic metric of a vertical strip

For `L > 0` the strip `S_L = {0 < Re ζ < L}` is mapped biholomorphically onto the upper half plane
by `E(ζ) = exp (i π ζ / L)`, with inverse `w ↦ -i (L/π) log w`. Composing with the Cayley chart
gives a disc chart of `S_L` (`stripChart`). We prove:

* `DiscChart.comp`: a disc chart pulled back by a biholomorphism, with
  `DiscChart.comp_density` (`ρ_Ω(z) = ρ_{Ω'}(F z) |F'(z)|`);
* **`stripChart_density`**: the hyperbolic density of `S_L` is
  `ρ(ζ) = (π / L) / sin (π Re ζ / L)`;
* **`stripChart_dist_core`**: the core line `Re ζ = L/2` is a geodesic line:
  `d_S(L/2 + i s, L/2 + i t) = (π / L) |s - t|`;
* **`stripChart_dist_translate_ge`** and `stripChart_dist_translate_core`: the translation
  `ζ ↦ ζ + i τ` (`τ > 0`) moves every point by at least `π τ / L`, with equality exactly
  realized on the core line; for `τ = 2π` this is the translation length `2π² / L` of the deck
  transformation of the covering `exp : S_{log R} → {1 < |z| < R}` (see `FHypAnnulus.lean`).
-/

namespace MLC.Foundations.Hyp

open Complex Metric Set Real Filter Topology
open scoped UpperHalfPlane

noncomputable section

namespace DiscChart

variable {Ω Ω' : Set ℂ}

/-- The pull-back of a disc chart `ψ` of `Ω'` by a biholomorphism `F : Ω → Ω'` with holomorphic
inverse `G`. -/
def comp (ψ : DiscChart Ω') (hΩ : IsOpen Ω) {F G : ℂ → ℂ} (hFd : DifferentiableOn ℂ F Ω)
    (hGd : DifferentiableOn ℂ G Ω') (hF : MapsTo F Ω Ω') (hG : MapsTo G Ω' Ω)
    (hGF : LeftInvOn G F Ω) (hFG : RightInvOn G F Ω') : DiscChart Ω where
  toFun := ψ ∘ F
  invFun := G ∘ ψ.invFun
  isOpen := hΩ
  differentiableOn := ψ.differentiableOn.comp hFd hF
  differentiableOn_inv := hGd.comp ψ.differentiableOn_inv ψ.mapsTo_inv
  mapsTo := ψ.mapsTo.comp hF
  mapsTo_inv := hG.comp ψ.mapsTo_inv
  left_inv z hz := by simp [Function.comp, ψ.left_inv (hF hz), hGF hz]
  right_inv u hu := by simp [Function.comp, hFG (ψ.mapsTo_inv hu), ψ.right_inv hu]

section comp

variable (ψ : DiscChart Ω') (hΩ : IsOpen Ω) {F G : ℂ → ℂ} (hFd : DifferentiableOn ℂ F Ω)
    (hGd : DifferentiableOn ℂ G Ω') (hF : MapsTo F Ω Ω') (hG : MapsTo G Ω' Ω)
    (hGF : LeftInvOn G F Ω) (hFG : RightInvOn G F Ω')

theorem comp_apply (z : ℂ) : (ψ.comp hΩ hFd hGd hF hG hGF hFG) z = ψ (F z) := rfl

theorem comp_dist (z w : ℂ) : (ψ.comp hΩ hFd hGd hF hG hGF hFG).dist z w = ψ.dist (F z) (F w) :=
  rfl

theorem comp_density {z : ℂ} (hz : z ∈ Ω) :
    (ψ.comp hΩ hFd hGd hF hG hGF hFG).density z = ψ.density (F z) * ‖deriv F z‖ := by
  have hFz : DifferentiableAt ℂ F z := hFd.differentiableAt (hΩ.mem_nhds hz)
  have h := deriv_comp z (ψ.differentiableAt (hF hz)) hFz
  simp only [density]
  change hypDensity (ψ (F z)) * ‖deriv (ψ.toFun ∘ F) z‖ = _
  rw [h, norm_mul, mul_assoc]

end comp

end DiscChart

/-! ### The strip -/

/-- The vertical strip `{0 < Re ζ < L}`. -/
def strip (L : ℝ) : Set ℂ := {ζ | 0 < ζ.re ∧ ζ.re < L}

theorem isOpen_strip (L : ℝ) : IsOpen (strip L) := by
  have h : strip L = {ζ : ℂ | 0 < ζ.re} ∩ {ζ : ℂ | ζ.re < L} := rfl
  rw [h]
  exact (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

/-- `E(ζ) = exp (i (π / L) ζ)`, mapping the strip onto the upper half plane. -/
def stripExp (L : ℝ) (ζ : ℂ) : ℂ := Complex.exp (I * ((π / L : ℝ) : ℂ) * ζ)

/-- The inverse `w ↦ -i (L / π) log w` of `stripExp L`. -/
def stripLog (L : ℝ) (w : ℂ) : ℂ := -I * ((L / π : ℝ) : ℂ) * Complex.log w

theorem I_mul_re (k : ℝ) (ζ : ℂ) : (I * (k : ℂ) * ζ).re = -(k * ζ.im) := by
  simp [Complex.mul_re, Complex.mul_im]

theorem I_mul_im (k : ℝ) (ζ : ℂ) : (I * (k : ℂ) * ζ).im = k * ζ.re := by
  simp [Complex.mul_re, Complex.mul_im]

theorem stripExp_im (L : ℝ) (ζ : ℂ) :
    (stripExp L ζ).im = Real.exp (-(π / L * ζ.im)) * Real.sin (π / L * ζ.re) := by
  rw [stripExp, Complex.exp_im, I_mul_re, I_mul_im]

theorem norm_stripExp (L : ℝ) (ζ : ℂ) : ‖stripExp L ζ‖ = Real.exp (-(π / L * ζ.im)) := by
  rw [stripExp, Complex.norm_exp, I_mul_re]

section L

variable {L : ℝ} (hL : 0 < L)
include hL

theorem mul_re_mem_Ioo {ζ : ℂ} (hζ : ζ ∈ strip L) : 0 < π / L * ζ.re ∧ π / L * ζ.re < π := by
  obtain ⟨h1, h2⟩ := hζ
  refine ⟨by positivity, ?_⟩
  rw [div_mul_eq_mul_div, div_lt_iff₀ hL]
  exact mul_lt_mul_of_pos_left h2 Real.pi_pos

theorem stripExp_im_pos {ζ : ℂ} (hζ : ζ ∈ strip L) : 0 < (stripExp L ζ).im := by
  obtain ⟨h1, h2⟩ := mul_re_mem_Ioo hL hζ
  rw [stripExp_im]
  exact mul_pos (Real.exp_pos _) (Real.sin_pos_of_pos_of_lt_pi h1 h2)

theorem stripLog_mem {w : ℂ} (hw : 0 < w.im) : stripLog L w ∈ strip L := by
  have hre : (stripLog L w).re = L / π * Complex.arg w := by
    simp [stripLog, Complex.mul_re, Complex.mul_im, Complex.log_im]
  have harg0 : 0 < Complex.arg w := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 hw.le) (fun h => ?_)
    have := (Complex.arg_eq_zero_iff.1 h.symm).2
    linarith
  have hargπ : Complex.arg w < π := by
    refine lt_of_le_of_ne (Complex.arg_le_pi w) (fun h => ?_)
    have := (Complex.arg_eq_pi_iff.1 h).2
    linarith
  refine ⟨by rw [hre]; positivity, ?_⟩
  rw [hre, div_mul_eq_mul_div, div_lt_iff₀ Real.pi_pos]
  nlinarith

theorem stripLog_stripExp {ζ : ℂ} (hζ : ζ ∈ strip L) : stripLog L (stripExp L ζ) = ζ := by
  obtain ⟨h1, h2⟩ := mul_re_mem_Ioo hL hζ
  rw [stripLog, stripExp, Complex.log_exp (by rw [I_mul_im]; linarith)
    (by rw [I_mul_im]; linarith)]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp
  rw [Complex.I_sq]; ring

theorem stripExp_stripLog {w : ℂ} (hw : 0 < w.im) : stripExp L (stripLog L w) = w := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have e : I * ((π / L : ℝ) : ℂ) * stripLog L w = Complex.log w := by
    rw [stripLog]
    push_cast
    field_simp
    rw [Complex.I_sq]; ring
  rw [stripExp, e, Complex.exp_log hw0]

omit hL in
theorem hasDerivAt_stripExp (ζ : ℂ) :
    HasDerivAt (stripExp L) (I * ((π / L : ℝ) : ℂ) * stripExp L ζ) ζ := by
  have h := ((hasDerivAt_id ζ).const_mul (I * ((π / L : ℝ) : ℂ))).cexp
  simp only [id, mul_one] at h
  refine h.congr_deriv ?_
  simp only [stripExp]; ring

/-- The **disc chart of the strip** `S_L`: Cayley after `exp (i π ζ / L)`. -/
def stripChart : DiscChart (strip L) :=
  DiscChart.upperHalfPlane.comp (isOpen_strip L)
    (F := stripExp L) (G := stripLog L)
    (fun ζ _ => (hasDerivAt_stripExp (L := L) ζ).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      have hs : w ∈ slitPlane := Complex.mem_slitPlane_iff.2 (Or.inr (ne_of_gt hw))
      exact ((differentiableAt_log hs).const_mul _).differentiableWithinAt)
    (fun _ hζ => stripExp_im_pos hL hζ) (fun _ hw => stripLog_mem hL hw)
    (fun _ hζ => stripLog_stripExp hL hζ) (fun _ hw => stripExp_stripLog hL hw)

theorem stripChart_dist (ζ ω : ℂ) :
    (stripChart hL).dist ζ ω = DiscChart.upperHalfPlane.dist (stripExp L ζ) (stripExp L ω) :=
  rfl

/-- **The hyperbolic density of the strip**: `ρ(ζ) = (π / L) / sin (π Re ζ / L)`. -/
theorem stripChart_density {ζ : ℂ} (hζ : ζ ∈ strip L) :
    (stripChart hL).density ζ = (π / L) / Real.sin (π / L * ζ.re) := by
  obtain ⟨h1, h2⟩ := mul_re_mem_Ioo hL hζ
  have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
  rw [stripChart]
  erw [DiscChart.comp_density _ _ _ _ _ _ _ _ hζ]
  rw [
    DiscChart.upperHalfPlane_density (stripExp_im_pos hL hζ), (hasDerivAt_stripExp (L := L) ζ).deriv,
    norm_mul, norm_mul, norm_stripExp, stripExp_im, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity : 0 < π / L)]
  have he := Real.exp_pos (-(π / L * ζ.im))
  field_simp

/-- The point `L/2 + i t` of the core line. -/
def corePoint (L t : ℝ) : ℂ := ⟨L / 2, t⟩

theorem corePoint_mem (t : ℝ) : corePoint L t ∈ strip L :=
  ⟨by simp [corePoint]; linarith, by simp [corePoint]; linarith⟩

theorem stripExp_corePoint (t : ℝ) :
    stripExp L (corePoint L t) = ⟨0, Real.exp (-(π / L * t))⟩ := by
  apply Complex.ext
  · rw [stripExp, Complex.exp_re, I_mul_re, I_mul_im]
    simp only [corePoint]
    have : π / L * (L / 2) = π / 2 := by field_simp
    rw [this, Real.cos_pi_div_two, mul_zero]
  · rw [stripExp, Complex.exp_im, I_mul_re, I_mul_im]
    simp only [corePoint]
    have : π / L * (L / 2) = π / 2 := by field_simp
    rw [this, Real.sin_pi_div_two, mul_one]

theorem stripChart_dist_eq_dist (ζ ω : ℂ) (hζ : ζ ∈ strip L) (hω : ω ∈ strip L) :
    (stripChart hL).dist ζ ω = Dist.dist (UpperHalfPlane.mk _ (stripExp_im_pos hL hζ))
      (UpperHalfPlane.mk _ (stripExp_im_pos hL hω)) := by
  rw [stripChart_dist, ← DiscChart.upperHalfPlane_dist]

/-- **The core line is a geodesic**: `d_S(L/2 + i s, L/2 + i t) = (π / L) |s - t|`. -/
theorem stripChart_dist_core (s t : ℝ) :
    (stripChart hL).dist (corePoint L s) (corePoint L t) = π / L * |s - t| := by
  rw [stripChart_dist_eq_dist hL _ _ (corePoint_mem hL s) (corePoint_mem hL t),
    UpperHalfPlane.dist_of_re_eq]
  · simp only [UpperHalfPlane.im, stripExp_corePoint hL, Real.log_exp,
      Real.dist_eq]
    rw [show -(π / L * s) - -(π / L * t) = -(π / L * (s - t)) by ring, abs_neg, abs_mul,
      abs_of_pos (by positivity : 0 < π / L)]
  · simp [UpperHalfPlane.re, stripExp_corePoint hL]

omit hL in
theorem stripExp_add_I_mul (ζ : ℂ) (τ : ℝ) :
    stripExp L (ζ + I * τ) = Real.exp (-(π / L * τ)) * stripExp L ζ := by
  rw [stripExp, stripExp, mul_add, Complex.exp_add, mul_comm (Complex.exp _)]
  congr 1
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

omit hL in
theorem add_I_mul_mem {ζ : ℂ} (hζ : ζ ∈ strip L) (τ : ℝ) : ζ + I * τ ∈ strip L := by
  simpa [strip] using hζ

/-- **Every point is moved at least `π τ / L` by the translation `ζ ↦ ζ + i τ`.** -/
theorem stripChart_dist_translate_ge {ζ : ℂ} (hζ : ζ ∈ strip L) (τ : ℝ) :
    π / L * |τ| ≤ (stripChart hL).dist ζ (ζ + I * τ) := by
  rw [stripChart_dist_eq_dist hL _ _ hζ (add_I_mul_mem hζ τ)]
  refine le_trans (le_of_eq ?_) (UpperHalfPlane.dist_log_im_le _ _)
  simp only [UpperHalfPlane.im, stripExp_add_I_mul]
  have hpos := stripExp_im_pos hL hζ
  rw [show (((Real.exp (-(π / L * τ)) : ℝ) : ℂ) * stripExp L ζ).im =
      Real.exp (-(π / L * τ)) * (stripExp L ζ).im from Complex.im_ofReal_mul _ _,
    Real.log_mul (Real.exp_pos _).ne' hpos.ne', Real.log_exp, Real.dist_eq,
    show Real.log (stripExp L ζ).im - (-(π / L * τ) + Real.log (stripExp L ζ).im) = π / L * τ by
      ring, abs_mul, abs_of_pos (by positivity : 0 < π / L)]

/-- On the core line the translation length is attained. -/
theorem stripChart_dist_translate_core (s τ : ℝ) :
    (stripChart hL).dist (corePoint L s) (corePoint L s + I * τ) = π / L * |τ| := by
  have : corePoint L s + I * τ = corePoint L (s + τ) := by
    apply Complex.ext <;> simp [corePoint]
  rw [this, stripChart_dist_core, show s - (s + τ) = -τ by ring, abs_neg]

end L

end

end MLC.Foundations.Hyp
