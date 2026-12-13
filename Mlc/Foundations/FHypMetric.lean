import Mlc.Foundations.FHypAut
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UnitDisc.Basic

/-!
# The Poincaré disc as a metric space, and the Cayley map

* `cayley w = (w - i) / (w + i)` maps the upper half plane `ℍ` onto the unit disc, with inverse
  `cayleyInv z = i (1 + z) / (1 - z)` (`cayley_mem_ball`, `cayleyInv_im_pos`, `cayley_cayleyInv`,
  `cayleyInv_cayley`);
* `pseudoDist_cayley`: `δ(C z, C w) = |z - w| / |z - conj w|`, hence
  **`hypDist_cayley`**: `d_𝔻(C z, C w) = d_ℍ(z, w)`, where `d_ℍ` is the hyperbolic metric of
  Mathlib on `ℍ` (`Mathlib/Analysis/Complex/UpperHalfPlane/Metric.lean`). The Cayley map is an
  isometry, so `hypDist` is the standard hyperbolic metric of curvature `-1`;
* `PoincareDisc`: a type synonym of `Complex.UnitDisc` carrying the **hyperbolic metric**
  `dist z w = hypDist z w` (`PoincareDisc.dist_eq`), whose topology is the usual topology of the
  disc (the metric is transported from `ℍ` by the Cayley homeomorphism, and the topology replaced
  by the definitionally given one). The synonym avoids any clash with a future Euclidean metric on
  `Complex.UnitDisc`.
* `PoincareDisc.isometry_cayley`: `ℍ → PoincareDisc` is an isometry.
-/

namespace MLC.Foundations.Hyp

open Complex Metric Set Real
open scoped UpperHalfPlane ComplexConjugate

noncomputable section

/-- The **Cayley map** `w ↦ (w - i) / (w + i)` from the upper half plane onto the unit disc. -/
def cayley (w : ℂ) : ℂ := (w - I) / (w + I)

/-- The inverse Cayley map `z ↦ i (1 + z) / (1 - z)`. -/
def cayleyInv (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

theorem add_I_ne_zero {w : ℂ} (hw : 0 < w.im) : w + I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem conj_sub_I_ne_zero {w : ℂ} (hw : 0 < w.im) : conj w - I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  rw [sub_eq_zero] at h
  rw [← h] at hz
  simp at hz

theorem normSq_add_I_sub_normSq_sub_I (w : ℂ) :
    Complex.normSq (w + I) - Complex.normSq (w - I) = 4 * w.im := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.I_re, Complex.I_im]
  ring

theorem norm_cayley_lt_one {w : ℂ} (hw : 0 < w.im) : ‖cayley w‖ < 1 := by
  have hne := add_I_ne_zero hw
  rw [cayley, norm_div, div_lt_one (norm_pos_iff.2 hne)]
  have h := normSq_add_I_sub_normSq_sub_I w
  rw [← Complex.sq_norm, ← Complex.sq_norm] at h
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by nlinarith)

theorem cayley_mem_ball {w : ℂ} (hw : 0 < w.im) : cayley w ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (norm_cayley_lt_one hw)

/-- `Im (cayleyInv z) = (1 - |z|²) / |1 - z|²`. -/
theorem cayleyInv_im (z : ℂ) :
    (cayleyInv z).im = (1 - Complex.normSq z) / Complex.normSq (1 - z) := by
  rw [cayleyInv, mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_add, Complex.div_re]
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.normSq_apply]
  ring

theorem cayleyInv_im_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (cayleyInv z).im := by
  rw [cayleyInv_im]
  have h1 : Complex.normSq z < 1 := by
    rw [← Complex.sq_norm]; nlinarith [norm_nonneg z]
  have h2 : 0 < Complex.normSq (1 - z) :=
    Complex.normSq_pos.2 (one_sub_ne_zero_of_norm_lt_one hz)
  exact div_pos (by linarith) h2

theorem cayley_cayleyInv {z : ℂ} (hz : ‖z‖ < 1) : cayley (cayleyInv z) = z := by
  have h1 := one_sub_ne_zero_of_norm_lt_one hz
  rw [cayley, cayleyInv]
  rw [div_sub' h1, div_add' _ _ _ h1, div_div_div_cancel_right₀ h1]
  rw [div_eq_iff]
  · ring
  · intro h
    have : (2 : ℂ) * I = 0 := by linear_combination h
    simp at this

theorem cayleyInv_cayley {w : ℂ} (hw : 0 < w.im) : cayleyInv (cayley w) = w := by
  have h1 := add_I_ne_zero hw
  rw [cayley, cayleyInv, one_add_div h1, one_sub_div h1, mul_div_assoc',
    div_div_div_cancel_right₀ h1, div_eq_iff]
  · ring
  · intro h
    have : (2 : ℂ) * I = 0 := by linear_combination h
    simp at this

/-- **The Cayley map and the pseudo-hyperbolic distance**: `δ(C z, C w) = |z - w| / |z - conj w|`.
-/
theorem pseudoDist_cayley {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    pseudoDist (cayley z) (cayley w) = ‖z - w‖ / ‖z - conj w‖ := by
  have hz' := add_I_ne_zero hz
  have hw' := add_I_ne_zero hw
  have hw'' := conj_sub_I_ne_zero hw
  have e1 : cayley z - cayley w = 2 * I * (z - w) / ((z + I) * (w + I)) := by
    rw [cayley, cayley, div_sub_div _ _ hz' hw']
    congr 1; ring
  have e2 : 1 - conj (cayley w) * cayley z = 2 * I * (conj w - z) / ((conj w - I) * (z + I)) := by
    have hc : conj (cayley w) = (conj w + I) / (conj w - I) := by
      rw [cayley, map_div₀, map_sub, map_add, Complex.conj_I]
      congr 1
    rw [hc, cayley, div_mul_div_comm, one_sub_div (mul_ne_zero hw'' hz')]
    congr 1; ring
  have hn : ‖conj w - I‖ = ‖w + I‖ := by
    rw [← Complex.norm_conj (w + I), map_add, Complex.conj_I, sub_eq_add_neg]
  rw [pseudoDist, e1, e2]
  simp only [norm_div, norm_mul, hn]
  have h3 : 0 < ‖z + I‖ := norm_pos_iff.2 hz'
  have h4 : 0 < ‖w + I‖ := norm_pos_iff.2 hw'
  have h5 : 0 < ‖(2 : ℂ) * I‖ := by simp
  rw [norm_sub_rev (conj w) z]
  have h6 : ‖(2 : ℂ)‖ * ‖I‖ ≠ 0 := by simp
  field_simp

/-- **The Cayley map is an isometry from `ℍ` onto `𝔻`**: `d_𝔻(C z, C w) = d_ℍ(z, w)`. -/
theorem hypDist_cayley (z w : ℍ) : hypDist (cayley z) (cayley w) = dist z w := by
  have hz := z.im_pos
  have hw := w.im_pos
  have h := UpperHalfPlane.tanh_half_dist z w
  rw [Complex.dist_eq, Complex.dist_eq, ← pseudoDist_cayley (by simpa using hz)
    (by simpa using hw)] at h
  rw [hypDist, ← h, artanh_tanh]
  ring

/-! ### The Poincaré disc -/

/-- The **Poincaré disc**: a type synonym of `Complex.UnitDisc`, equipped with the hyperbolic
metric `hypDist`. -/
def PoincareDisc : Type := Complex.UnitDisc

namespace PoincareDisc

instance : TopologicalSpace PoincareDisc := inferInstanceAs (TopologicalSpace Complex.UnitDisc)

/-- The underlying complex number. -/
@[coe] def coe (z : PoincareDisc) : ℂ := Complex.UnitDisc.coe z

instance : Coe PoincareDisc ℂ := ⟨coe⟩

theorem norm_coe_lt_one (z : PoincareDisc) : ‖(z : ℂ)‖ < 1 := Complex.UnitDisc.norm_lt_one z

theorem coe_injective : Function.Injective ((↑) : PoincareDisc → ℂ) :=
  Complex.UnitDisc.coe_injective

theorem isEmbedding_coe : Topology.IsEmbedding ((↑) : PoincareDisc → ℂ) :=
  Complex.UnitDisc.isEmbedding_coe

/-- The point of the Poincaré disc given by a complex number of norm `< 1`. -/
def mk (z : ℂ) (hz : ‖z‖ < 1) : PoincareDisc := Complex.UnitDisc.mk z hz

@[simp] theorem coe_mk (z : ℂ) (hz : ‖z‖ < 1) : ((mk z hz : PoincareDisc) : ℂ) = z := rfl

/-- The Cayley homeomorphism from the Poincaré disc onto the upper half plane. -/
def toUHP : PoincareDisc ≃ₜ ℍ where
  toFun z := ⟨cayleyInv z, cayleyInv_im_pos (norm_coe_lt_one z)⟩
  invFun w := mk (cayley w) (norm_cayley_lt_one w.im_pos)
  left_inv z := coe_injective (cayley_cayleyInv (norm_coe_lt_one z))
  right_inv w := UpperHalfPlane.ext (cayleyInv_cayley w.im_pos)
  continuous_toFun := by
    have hc : Continuous ((↑) : PoincareDisc → ℂ) := isEmbedding_coe.continuous
    have hnum : Continuous fun z : PoincareDisc => I * (1 + (z : ℂ)) :=
      continuous_const.mul (continuous_const.add hc)
    have hden : Continuous fun z : PoincareDisc => 1 - (z : ℂ) := continuous_const.sub hc
    have hq : Continuous fun z : PoincareDisc => cayleyInv (z : ℂ) := by
      unfold cayleyInv
      exact Continuous.div (f := fun z : PoincareDisc => I * (1 + (z : ℂ)))
        (g := fun z : PoincareDisc => 1 - (z : ℂ)) hnum hden
        (fun z => one_sub_ne_zero_of_norm_lt_one (norm_coe_lt_one z))
    exact Continuous.upperHalfPlaneMk hq _
  continuous_invFun := by
    refine isEmbedding_coe.continuous_iff.2 ?_
    have hc : Continuous ((↑) : ℍ → ℂ) := UpperHalfPlane.continuous_coe
    have hnum : Continuous fun w : ℍ => (w : ℂ) - I := hc.sub continuous_const
    have hden : Continuous fun w : ℍ => (w : ℂ) + I := hc.add continuous_const
    have hq : Continuous fun w : ℍ => cayley (w : ℂ) := by
      unfold cayley
      exact Continuous.div (f := fun w : ℍ => (w : ℂ) - I) (g := fun w : ℍ => (w : ℂ) + I)
        hnum hden (fun w => add_I_ne_zero w.im_pos)
    exact hq

@[simp] theorem coe_toUHP (z : PoincareDisc) : ((toUHP z : ℍ) : ℂ) = cayleyInv z := rfl

@[simp] theorem coe_toUHP_symm (w : ℍ) : ((toUHP.symm w : PoincareDisc) : ℂ) = cayley w := rfl

/-- The **hyperbolic metric** of the Poincaré disc, transported from `ℍ` by the Cayley map, with
the topology of the disc. -/
instance : MetricSpace PoincareDisc :=
  (MetricSpace.induced toUHP toUHP.injective inferInstance).replaceTopology
    toUHP.induced_eq.symm

theorem dist_eq_dist_toUHP (z w : PoincareDisc) : dist z w = dist (toUHP z) (toUHP w) := rfl

/-- **The distance of the Poincaré disc is `hypDist = 2 artanh δ`.** -/
theorem dist_eq (z w : PoincareDisc) : dist z w = hypDist z w := by
  rw [dist_eq_dist_toUHP, ← hypDist_cayley, coe_toUHP, coe_toUHP,
    cayley_cayleyInv (norm_coe_lt_one z), cayley_cayleyInv (norm_coe_lt_one w)]

/-- The Cayley map `ℍ → PoincareDisc` is an isometry. -/
theorem isometry_cayley : Isometry (toUHP.symm : ℍ → PoincareDisc) := by
  refine Isometry.of_dist_eq fun z w => ?_
  rw [dist_eq_dist_toUHP, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]

/-- The topology of the metric is the topology of the disc (definitionally). -/
example : (inferInstance : TopologicalSpace PoincareDisc) =
    (inferInstance : MetricSpace PoincareDisc).toUniformSpace.toTopologicalSpace := rfl

end PoincareDisc

end

end MLC.Foundations.Hyp
