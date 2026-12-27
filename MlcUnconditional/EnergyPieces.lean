import MlcUnconditional.ParaRel
import Mlc.Research.YoccozCut
import Mlc.Research.YoccozTools
import Mlc.Research.YoccozEnergy

/-!
# Energy and families of parameter domains

The parts of the energy argument that do not speak about the small copies. Nothing of the external project is imported.

* **`log_le_energy`**: if every circle of the annulus `a < |z - c| < b` has a point with `u = 1` and one with `u = 0`, then `∫ |∇u|² ≥ log (b/a) / 2π`.
* `ParaFamily`, **`ParaFamily.exists_separator`**, `paraFamily_of_pieces`: separating functions with one energy bound for the parameter pieces of many centers.
* `exists_compact_of_avoid`: the graphs of `x ↦ f_x^t(x)` over many sets are in one compact set, if they stay away from the points of the graph of rays in the filled Julia sets.
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real ENNReal

namespace MLC.Necklace

open Quadratic

/-! ## The energy of a function that separates two continua -/

section energy
variable {u : ℂ → ℝ}

/-- One circle: the function takes the values `1` and `0` on it. -/
lemma circle_le (hu : ContDiff ℝ 1 u) {r : ℝ} (hr : 0 < r) {z w : ℂ} (hz : ‖z‖ = r) (hw : ‖w‖ = r) (h1 : u z = 1) (h0 : u w = 0) :
    1 / (2 * π * r) ≤ ∫ θ in Ioo (-π) π, r * ‖fderiv ℝ u (Complex.polarCoord.symm (r, θ))‖ ^ 2 := by
  let γ : ℝ → ℂ := fun θ => r * Complex.exp (θ * Complex.I)
  have hγ : ∀ θ, Complex.polarCoord.symm (r, θ) = γ θ := fun θ => by simp [γ, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
  have hγd : ∀ θ : ℝ, HasDerivAt γ (r * (Complex.exp (θ * Complex.I) * Complex.I)) θ := fun θ => by
    have := (((hasDerivAt_id θ).ofReal_comp.mul_const Complex.I).cexp).const_mul (r : ℂ)
    simpa using this
  have hγc : Continuous γ := by fun_prop
  set g : ℝ → ℝ := fun θ => ‖fderiv ℝ u (γ θ)‖ with hg
  have hgc : Continuous g := ((hu.continuous_fderiv one_ne_zero).comp hγc).norm
  have hd : ∀ θ, HasDerivAt (fun θ => u (γ θ)) (fderiv ℝ u (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))) θ := fun θ =>
    ((hu.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt θ (hγd θ)
  have hbd : ∀ θ, ‖fderiv ℝ u (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))‖ ≤ r * g θ := fun θ => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans (le_of_eq ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, Real.norm_of_nonneg hr.le]; ring
  have harg : ∀ {z : ℂ}, ‖z‖ = r → γ z.arg = z ∧ z.arg ∈ Icc (-π) π := fun {z} hz =>
    ⟨by simp only [γ]; rw [← hz]; exact Complex.norm_mul_exp_arg_mul_I z, (Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩
  obtain ⟨ez, mz⟩ := harg hz
  obtain ⟨ew, mw⟩ := harg hw
  -- the variation of `u` on the circle
  have hvar : 1 ≤ ∫ θ in Ioo (-π) π, r * g θ := by
    have hcont : Continuous fun θ => fderiv ℝ u (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I)) :=
      ((hu.continuous_fderiv one_ne_zero).comp hγc).clm_apply (by fun_prop)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := w.arg) (b := z.arg) (fun θ _ => hd θ) (hcont.intervalIntegrable _ _)
    rw [ez, ew, h1, h0, sub_zero] at hint
    have h2 : (1 : ℝ) ≤ |∫ θ in w.arg..z.arg, r * g θ| := by
      have h3 := intervalIntegral.norm_integral_le_abs_integral_norm (f := fun θ => fderiv ℝ u (γ θ) (r * (Complex.exp (θ * Complex.I) * Complex.I))) (a := w.arg) (b := z.arg) (μ := volume)
      rw [hint, norm_one] at h3
      refine h3.trans ?_
      rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc, intervalIntegral.abs_integral_eq_abs_integral_uIoc]
      rw [abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), abs_of_nonneg (integral_nonneg fun θ => mul_nonneg hr.le (norm_nonneg _))]
      refine integral_mono_ae (hcont.norm.integrableOn_uIoc) ((continuous_const.mul hgc).integrableOn_uIoc) (Eventually.of_forall hbd)
    refine h2.trans ?_
    rw [intervalIntegral.abs_integral_eq_abs_integral_uIoc, abs_of_nonneg (integral_nonneg fun θ => mul_nonneg hr.le (norm_nonneg _)), ← integral_Ioc_eq_integral_Ioo]
    refine setIntegral_mono_set ((continuous_const.mul hgc).integrableOn_Ioc) (Eventually.of_forall fun θ => mul_nonneg hr.le (norm_nonneg _)) (Eventually.of_forall fun θ hθ => ?_)
    have hθ : θ ∈ uIoc w.arg z.arg := hθ
    rw [uIoc, mem_Ioc] at hθ
    exact ⟨lt_of_le_of_lt (le_min mw.1 mz.1) hθ.1, hθ.2.trans (max_le mw.2 mz.2)⟩
  -- `r g ≤ π r² g² + 1/(4π)`
  have hI1 : IntegrableOn (fun θ => r * g θ) (Ioo (-π) π) := ((continuous_const.mul hgc).integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
  have hI2 : IntegrableOn (fun θ => r * g θ ^ 2) (Ioo (-π) π) := ((continuous_const.mul (hgc.pow 2)).integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
  have hle : ∫ θ in Ioo (-π) π, r * g θ ≤ ∫ θ in Ioo (-π) π, (π * r * (r * g θ ^ 2) + 1 / (4 * π)) := by
    refine setIntegral_mono hI1 ((hI2.const_mul _).add (integrableOn_const (by simp))) fun θ => ?_
    have hp := Real.pi_pos
    have h3 : 0 ≤ (2 * π * (r * g θ) - 1) ^ 2 / (4 * π) := by positivity
    have h4 : (2 * π * (r * g θ) - 1) ^ 2 / (4 * π) = π * r * (r * g θ ^ 2) + 1 / (4 * π) - r * g θ := by field_simp; ring
    show r * g θ ≤ π * r * (r * g θ ^ 2) + 1 / (4 * π)
    linarith
  have e1 : ∫ θ in Ioo (-π) π, π * r * (r * g θ ^ 2) = π * r * ∫ θ in Ioo (-π) π, r * g θ ^ 2 := integral_const_mul _ _
  rw [integral_add (hI2.const_mul _) (integrableOn_const (by simp)), e1, setIntegral_const, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hle
  have hp := Real.pi_pos
  have h5 : (π - -π) • (1 / (4 * π)) = 1 / 2 := by rw [smul_eq_mul]; field_simp; ring
  rw [h5] at hle
  simp only [hγ]
  rw [div_le_iff₀ (by positivity)]
  show 1 ≤ (∫ θ in Ioo (-π) π, r * g θ ^ 2) * (2 * π * r)
  nlinarith

/-- **The energy of a separating function.** If every circle `|z - c| = r`, `a < r < b`, has a point with `u = 1` and one with `u = 0`, then `∫ |∇u|² ≥ log (b/a) / 2π`. -/
theorem log_le_energy (hu : ContDiff ℝ 1 u) {a b : ℝ} (ha : 0 < a) (hab : a < b) {c : ℂ} (h1 : ∀ r ∈ Ioo a b, ∃ z, dist z c = r ∧ u z = 1)
    (h0 : ∀ r ∈ Ioo a b, ∃ z, dist z c = r ∧ u z = 0) : ENNReal.ofReal (Real.log (b / a) / (2 * π)) ≤ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) := by
  -- the center is `0`
  let v : ℂ → ℝ := fun z => u (z + c)
  have hv : ContDiff ℝ 1 v := hu.comp (contDiff_id.add contDiff_const)
  have hfd : ∀ z, fderiv ℝ v z = fderiv ℝ u (z + c) := fun z => fderiv_comp_add_right c
  have e1 : ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) = ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) := by
    simp only [hfd]
    exact (lintegral_add_right_eq_self (fun z => ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2)) c).symm
  rw [e1, ← Complex.lintegral_comp_polarCoord_symm]
  set f : ℝ × ℝ → ℝ≥0∞ := fun p => ENNReal.ofReal p.1 • ENNReal.ofReal (‖fderiv ℝ v (Complex.polarCoord.symm p)‖ ^ 2) with hf
  have hsym : Continuous fun p : ℝ × ℝ => Complex.polarCoord.symm p := by simp only [Complex.polarCoord_symm_apply]; fun_prop
  have hfc : Continuous fun p : ℝ × ℝ => ‖fderiv ℝ v (Complex.polarCoord.symm p)‖ := ((hv.continuous_fderiv one_ne_zero).comp hsym).norm
  have hfm : Measurable f := (measurable_fst.ennreal_ofReal).smul ((hfc.pow 2).measurable.ennreal_ofReal)
  have hsub : Ioo a b ×ˢ Ioo (-π) π ⊆ polarCoord.target := by
    rw [polarCoord_target]; exact prod_mono (fun r hr => ha.trans hr.1) subset_rfl
  refine le_trans ?_ (lintegral_mono_set hsub)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hfm.aemeasurable]
  have hcirc : ∀ r ∈ Ioo a b, ENNReal.ofReal (1 / (2 * π * r)) ≤ ∫⁻ θ in Ioo (-π) π, f (r, θ) := fun r hr => by
    have hr0 : 0 < r := ha.trans hr.1
    obtain ⟨z, hz, hz1⟩ := h1 r hr
    obtain ⟨w, hw, hw0⟩ := h0 r hr
    have hcθ : Continuous fun θ : ℝ => r * ‖fderiv ℝ v (Complex.polarCoord.symm (r, θ))‖ ^ 2 := continuous_const.mul ((hfc.comp (Continuous.prodMk_right r)).pow 2)
    have h := circle_le hv hr0 (z := z - c) (w := w - c) (by rw [← dist_eq_norm]; exact hz) (by rw [← dist_eq_norm]; exact hw) (by simp [v, hz1]) (by simp [v, hw0])
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    have hi : IntegrableOn (fun θ : ℝ => r * ‖fderiv ℝ v (Complex.polarCoord.symm (r, θ))‖ ^ 2) (Ioo (-π) π) := (hcθ.integrableOn_Icc (a := -π) (b := π)).mono_set Ioo_subset_Icc_self
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun θ => mul_nonneg hr0.le (sq_nonneg _))]
    refine le_of_eq (lintegral_congr fun θ => ?_)
    show ENNReal.ofReal (r * _) = ENNReal.ofReal r * _
    exact ENNReal.ofReal_mul hr0.le
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo hcirc)
  have hcr : ContinuousOn (fun r : ℝ => 1 / (2 * π * r)) (Icc a b) := by
    refine continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun r hr => ?_
    have h2 := ha.trans_le hr.1
    have h3 := Real.pi_pos
    exact (mul_pos (mul_pos two_pos h3) h2).ne'
  have hint : IntegrableOn (fun r : ℝ => 1 / (2 * π * r)) (Ioo a b) := hcr.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_mem measurableSet_Ioo).mono fun r hr => by
    have := ha.trans hr.1; have := Real.pi_pos; show 0 ≤ 1 / (2 * π * r); positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  have e2 : (fun r : ℝ => 1 / (2 * π * r)) = fun r => (1 / (2 * π)) * (1 / r) := by funext r; rw [one_div_mul_one_div]
  rw [e2, intervalIntegral.integral_const_mul, integral_one_div_of_pos ha (ha.trans hab)]; ring

end energy

noncomputable section

variable {ι : Type*} {𝒯 : Set (ℂ × ℂ)} {V : ι → Set ℂ} {τ : ι → ℕ} {D : ℕ}

/-- **A family of parameter domains** `V i` with the maps `F_i(x) = f_x^{τ i}(x)` to the moving region `𝒯`. -/
structure ParaFamily (𝒯 : Set (ℂ × ℂ)) (V : ι → Set ℂ) (τ : ι → ℕ) (D : ℕ) : Prop where
  open_region : IsOpen 𝒯
  open_domain : ∀ i, IsOpen (V i)
  closed : ∀ i, ∀ x ∈ closure (V i), (x, critF (τ i) x) ∈ 𝒯 → x ∈ V i
  one_le : 1 ≤ D
  count : ∀ i w, {x ∈ V i | x ∉ MandelbrotSet ∧ PhiMExt x ^ 2 ^ τ i = w}.encard ≤ D
  exterior : ∀ c z, c ∈ MandelbrotSet → (c, z) ∈ 𝒯 → ∃ z₁ ∈ connectedComponentIn {z | (c, z) ∈ 𝒯} z, 0 < green_function c z₁

namespace ParaFamily

variable (F : ParaFamily 𝒯 V τ D)
include F

lemma isOpen_region (i : ι) (x z : ℂ) (ε R : ℝ) : IsOpen (V i ∩ (ball x ε ∩ critF (τ i) ⁻¹' ball z R)) :=
  (F.open_domain i).inter (isOpen_ball.inter (isOpen_ball.preimage (differentiable_critF _).continuous))

/-- The energy near a point off the filled Julia set. -/
theorem energy_bound_exterior {c₁ z₁ : ℂ} (hc₁ : c₁ ∈ MandelbrotSet) (hz₁ : 0 < green_function c₁ z₁) :
    ∃ ε > 0, ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∫⁻ x in V i ∩ (ball c₁ ε ∩ critF (τ i) ⁻¹' ball z₁ R), ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C := by
  obtain ⟨ε, hε, R, hR, L, hL, T, HB⟩ := exists_deriv_bound hc₁ hz₁
  refine ⟨ε, hε, R, hR, ENNReal.ofReal (2 * L ^ 2) * (volume (ball c₁ ε) + D * volume (closedBall (0 : ℂ) T)), ?_, fun i => ?_⟩
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_closedBall_lt_top.ne⟩)
  set U := V i ∩ (ball c₁ ε ∩ critF (τ i) ⁻¹' ball z₁ R) with hU
  have hUo : IsOpen U := F.isOpen_region _ _ _ _ _
  set Hk : ℂ → ℂ := fun x => PhiMExt x ^ 2 ^ τ i with hHk
  have hHd : DifferentiableOn ℂ Hk U := fun x hx => ((phiMExt_differentiableAt (HB (τ i) x hx.2.1 hx.2.2).1).pow _).differentiableWithinAt
  have hsub : ∀ w, {x | x ∈ U ∧ Hk x = w} ⊆ {x ∈ V i | x ∉ MandelbrotSet ∧ PhiMExt x ^ 2 ^ τ i = w} := fun w x hx => ⟨hx.1.1, (HB (τ i) x hx.1.2.1 hx.1.2.2).1, hx.2⟩
  have harea := lintegral_deriv_sq_le hUo hHd (d := D) (fun w => (encard_le_encard (hsub w)).trans (F.count i w)) (T := closedBall 0 T) measurableSet_closedBall
    (fun x hx => by rw [mem_closedBall, dist_zero_right]; exact (HB (τ i) x hx.2.1 hx.2.2).2.1)
  have hUb : U ⊆ ball c₁ ε := fun x hx => hx.2.1
  calc ∫⁻ x in U, ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ ∫⁻ x in U, ENNReal.ofReal (2 * L ^ 2) * (1 + ENNReal.ofReal (‖deriv Hk x‖ ^ 2)) := by
        refine setLIntegral_mono' hUo.measurableSet fun x hx => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 : ‖deriv (critF (τ i)) x‖ ^ 2 ≤ (L * (1 + ‖deriv Hk x‖)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (HB (τ i) x hx.2.1 hx.2.2).2.2 2
        nlinarith [sq_nonneg (1 - ‖deriv Hk x‖), mul_nonneg (sq_nonneg L) (sq_nonneg (1 - ‖deriv Hk x‖))]
    _ = ENNReal.ofReal (2 * L ^ 2) * (volume U + ∫⁻ x in U, ENNReal.ofReal (‖deriv Hk x‖ ^ 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, setLIntegral_one]
    _ ≤ _ := by gcongr

/-- Condition (P) for a closed box in `𝒯`. -/
theorem boxProper {i : ι} {c₁ z : ℂ} {ε R : ℝ} (hbox : ∀ x ∈ closedBall c₁ ε, ∀ w ∈ closedBall z R, (x, w) ∈ 𝒯) : BoxProper (V i) (critF (τ i)) c₁ z ε R := by
  intro x hx hcl
  have h1 : critF (τ i) x ∈ closedBall z R := by
    have := closure_mono (inter_subset_right (s := V i)) hcl
    rwa [(isClosed_closedBall.preimage (differentiable_critF _).continuous).closure_eq] at this
  exact F.closed i x (closure_mono inter_subset_left hcl) (hbox x hx _ h1)

/-- **The energy near any point of `𝒯` over `M`**, with one constant for the family. -/
theorem energy_bound {c₁ z₀ : ℂ} (hc₁ : c₁ ∈ MandelbrotSet) (hz₀ : (c₁, z₀) ∈ 𝒯) :
    ∃ ε > 0, ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∫⁻ x in V i ∩ (ball c₁ ε ∩ critF (τ i) ⁻¹' ball z₀ R), ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C := by
  set G : Set ℂ := {z | ∃ ε > 0, ∃ R > 0, ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∫⁻ x in V i ∩ (ball c₁ ε ∩ critF (τ i) ⁻¹' ball z R), ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C} with hG
  have hGo : IsOpen G := by
    rw [Metric.isOpen_iff]
    rintro z ⟨ε, hε, R, hR, C, hC, hb⟩
    refine ⟨R / 2, half_pos hR, fun z' hz' => ⟨ε, hε, R / 2, half_pos hR, C, hC, fun i => le_trans (lintegral_mono_set ?_) (hb i)⟩⟩
    rintro x ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rw [mem_preimage, mem_ball] at h3 ⊢
    rw [mem_ball] at hz'
    linarith [dist_triangle (critF (τ i) x) z' z]
  obtain ⟨z₁, hz₁P, hz₁G⟩ := F.exterior c₁ z₀ hc₁ hz₀
  have hz₀' : z₀ ∈ {z | (c₁, z) ∈ 𝒯} := hz₀
  have hsub : connectedComponentIn {z | (c₁, z) ∈ 𝒯} z₀ ⊆ G := by
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hGo ⟨z₁, hz₁P, F.energy_bound_exterior hc₁ hz₁G⟩ ?_
    rintro z ⟨hzcl, hzP⟩
    have hzD : (c₁, z) ∈ 𝒯 := (connectedComponentIn_subset {z | (c₁, z) ∈ 𝒯} z₀) hzP
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 F.open_region _ hzD
    obtain ⟨z', ⟨ε, hε, R, hR, C, hC, hb⟩, hz'⟩ := Metric.mem_closure_iff.1 hzcl (δ / 8) (by linarith)
    set ε₁ := min (δ / 2) (ε / 2) with hε₁
    have hε₁0 : 0 < ε₁ := lt_min (by linarith) (by linarith)
    have hbox : ∀ x ∈ closedBall c₁ ε₁, ∀ w ∈ closedBall z' (δ / 2), (x, w) ∈ 𝒯 := by
      intro x hx w hw
      refine hball ?_
      have hx' : dist x c₁ < δ := (mem_closedBall.1 hx).trans_lt ((min_le_left _ _).trans_lt (by linarith))
      rw [mem_ball, Prod.dist_eq]
      refine max_lt hx' ?_
      have h1 := mem_closedBall.1 hw
      have h2 := dist_triangle w z' z
      rw [dist_comm z' z] at h2
      show dist w z < δ
      linarith
    obtain ⟨C', hC', HE⟩ := energy_box c₁ z' (ε := ε₁) (ε' := ε₁ / 2) (R := δ / 2) (R' := δ / 4) (δ := R) (by linarith) (by linarith) (by linarith) (by linarith) hR
    refine ⟨ε₁ / 2, by linarith, δ / 8, by linarith, ENNReal.ofReal C' * (1 + C), ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hC⟩), fun i => ?_⟩
    have h1 := HE (V i) (critF (τ i)) (F.open_domain i) (differentiable_critF _).differentiableOn (F.boxProper hbox)
    calc _ ≤ ∫⁻ x in V i ∩ (ball c₁ (ε₁ / 2) ∩ critF (τ i) ⁻¹' ball z' (δ / 4)), ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) := by
          refine lintegral_mono_set ?_
          rintro x ⟨q1, q2, q3⟩
          refine ⟨q1, q2, ?_⟩
          rw [mem_preimage, mem_ball] at q3 ⊢
          linarith [dist_triangle (critF (τ i) x) z z']
      _ ≤ _ := h1
      _ ≤ _ := by
          gcongr
          refine le_trans (lintegral_mono_set ?_) (hb i)
          rintro x ⟨q1, q2, q3⟩
          exact ⟨q1, ball_subset_ball ((min_le_right _ _).trans (by linarith)) q2, q3⟩
  exact hsub (mem_connectedComponentIn hz₀')

/-- The energy over a neighbourhood of a compact subset of `𝒯` over `M`. -/
theorem energy_bound_compact {A : Set (ℂ × ℂ)} (hA : IsCompact A) (hAD : ∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q ∈ 𝒯) :
    ∃ O : Set (ℂ × ℂ), IsOpen O ∧ A ⊆ O ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∫⁻ x in {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O}, ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C := by
  refine hA.induction_on (p := fun A => ∃ O : Set (ℂ × ℂ), IsOpen O ∧ A ⊆ O ∧ ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ i, ∫⁻ x in {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O}, ENNReal.ofReal (‖deriv (critF (τ i)) x‖ ^ 2) ≤ C) ⟨∅, isOpen_empty, subset_rfl, 0, ENNReal.zero_ne_top, fun i => by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨O, hO, htO, hC⟩
    exact ⟨O, hO, hst.trans htO, hC⟩
  · rintro s t ⟨O, hO, hsO, C, hC, h1⟩ ⟨O', hO', htO, C', hC', h2⟩
    refine ⟨O ∪ O', hO.union hO', union_subset_union hsO htO, C + C', ENNReal.add_ne_top.2 ⟨hC, hC'⟩, fun i => ?_⟩
    have e : {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O ∪ O'} = {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O} ∪ {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O'} := by
      ext x; simp only [mem_ofPred_eq, mem_union]; tauto
    rw [e]
    exact (lintegral_union_le _ _ _).trans (add_le_add (h1 i) (h2 i))
  · rintro ⟨c₁, z₀⟩ hq
    obtain ⟨q1, q3⟩ := hAD _ hq
    obtain ⟨ε, hε, R, hR, C, hC, hb⟩ := F.energy_bound q1 q3
    exact ⟨ball c₁ ε ×ˢ ball z₀ R, mem_nhdsWithin_of_mem_nhds ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨mem_ball_self hε, mem_ball_self hR⟩), _, isOpen_ball.prod isOpen_ball, subset_rfl, C, hC, hb⟩

/-- **Separating functions with one bound for the energy.** -/
theorem exists_separator {A : Set (ℂ × ℂ)} (hA : IsCompact A) (hAD : ∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q ∈ 𝒯) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i, ∃ u : ℂ → ℝ, ContDiff ℝ 1 u ∧ (∀ x ∈ V i, (x, critF (τ i) x) ∈ A → u x = 1) ∧ (∀ x ∉ V i, u x = 0) ∧ ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ≤ C := by
  obtain ⟨O, hO, hAO, C, hC, hb⟩ := F.energy_bound_compact hA hAD
  obtain ⟨K₂, hK₂, hK₁₂, hK₂O⟩ := exists_compact_between hA (hO.inter F.open_region) (subset_inter hAO fun q hq => (hAD q hq).2)
  obtain ⟨φ, hφ, hφr, hφs, hφ1⟩ := exists_contDiff_support_eq_eq_one_iff (n := 1) isOpen_interior hA.isClosed hK₁₂
  have hφt : tsupport φ ⊆ K₂ := closure_minimal (by rw [hφs]; exact interior_subset) hK₂.isClosed
  have hφc : HasCompactSupport φ := hK₂.of_isClosed_subset (isClosed_tsupport φ) hφt
  obtain ⟨K, hK⟩ := (hφc.fderiv (𝕜 := ℝ)).exists_bound_of_continuous (hφ.continuous_fderiv one_ne_zero)
  -- the parameters of the support are in a ball `T`; the function is cut to it
  obtain ⟨r, hr⟩ := (hK₂.image continuous_fst).isBounded.subset_ball 0
  have hbd : ∀ i, ∀ x ∈ closure (V i ∩ ball 0 r), (x, critF (τ i) x) ∈ tsupport φ → x ∈ V i ∩ ball 0 r := fun i x hx h =>
    ⟨F.closed i x (closure_mono inter_subset_left hx) (hK₂O (hφt h)).2, hr ⟨_, hφt h, rfl⟩⟩
  have hD : (D : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  refine ⟨ENNReal.ofReal (2 * K ^ 2) * (volume (ball (0 : ℂ) r) + C) * (1 : ℕ), ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨measure_ball_lt_top.ne, hC⟩)) (ENNReal.natCast_ne_top _),
    fun i => ⟨cutV φ (V i ∩ ball 0 r) (τ i), contDiff_cutV ((F.open_domain i).inter isOpen_ball) hφ (hbd i), fun x hx hxA => ?_, fun x hx => cutV_of_not_mem fun h => hx h.1, ?_⟩⟩
  · have hxr : x ∈ V i ∩ ball 0 r := ⟨hx, hr ⟨_, interior_subset (hK₁₂ hxA), rfl⟩⟩
    rw [cutV_of_mem hxr]
    exact (hφ1 _).1 hxA
  · refine lintegral_cutV_le ((F.open_domain i).inter isOpen_ball) hφ hK (hbd i) hO (fun q hq => (hK₂O (hφt hq)).1) inter_subset_right le_rfl ?_
    rw [Nat.cast_one, mul_one]
    have hsub : {x | x ∈ V i ∩ ball 0 r ∧ (x, critF (τ i) x) ∈ O} ⊆ {x | x ∈ V i ∧ (x, critF (τ i) x) ∈ O} := fun x hx => ⟨hx.1.1, hx.2⟩
    exact (lintegral_mono_set hsub).trans (hb i)

end ParaFamily

/-- **The parameter pieces of many centres are such a family**, if the numbers of critical returns (`critCount`) have one bound. With `critCount_le` of `ReturnCount.lean` this is a condition on the first time
after which the critical orbit of the centre leaves a periodic nest. -/
theorem paraFamily_of_pieces {W : Set ℂ} {Γ : ℂ → Set ℂ} {Θ : ℝ → Prop} (F : GraphFamily W Γ Θ) (hW : RayClosed W) {ρ : ℝ} (hρ : 0 < ρ) {N B : ℕ} {x : ι → ℂ} (hxM : ∀ i, x i ∈ MandelbrotSet)
    (hxW : ∀ i, x i ∈ W) (hx : ∀ i n, (x i, x i) ∈ famDom Γ ρ n) (hB : ∀ i, critCount (F.base (hxW i) hρ) N (τ i) (x i) ≤ B) :
    ParaFamily {q | q.1 ∈ W ∧ q ∈ famDom Γ ρ N} (fun i => famParaPiece Γ ρ W (N + τ i) (x i)) τ (2 ^ B) where
  open_region := isOpen_iff_mem_nhds.2 fun q hq =>
    ((continuous_fst.tendsto q).eventually (F.isOpen.mem_nhds hq.1)).and (F.mem_famDom_eventually hq.1 (z₀ := q.2) hq.2)
  open_domain i := F.isOpen_famParaPiece _
  closed i y hy h := F.mem_famParaPiece_of_closure hy ⟨h.1, critF_mem_famDom.1 h.2⟩
  one_le := Nat.one_le_two_pow
  count i w := (F.encard_famParaPiece_le_critCount hW hρ (hxM i) (hxW i) (hx i) N (τ i) w).trans (by exact_mod_cast Nat.pow_le_pow_right two_pos (hB i))
  exterior := by
    rintro c z hc ⟨hcW, hz⟩
    set P := F.base hcW hρ with hP
    have hzD : z ∈ P.domain N := hz
    have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
    obtain ⟨φ, s, hs, -, -, hmem⟩ := F.point c hcW ρ hρ (by rw [hG0]; exact hρ) ((fc c)^[N] z) hzD
    have hmem : dynRay c φ s ∈ P.piece 0 ((fc c)^[N] z) := hmem
    rw [← P.image_piece_iterate hzD] at hmem
    obtain ⟨y, hy, e⟩ := hmem
    have e2 : {z | (c, z) ∈ {q : ℂ × ℂ | q.1 ∈ W ∧ q ∈ famDom Γ ρ N}} = P.domain N := by ext u; exact ⟨fun h => h.2, fun h => ⟨hcW, h⟩⟩
    refine ⟨y, by rw [e2]; exact hy, ?_⟩
    have h1 := PuzzleBase.green_iterate (c := c) N y
    rw [e, green_dynRay hs] at h1
    have h2 := Real.log_pos ((one_le_eG c).trans_lt hs)
    rw [h1] at h2
    exact (mul_pos_iff_of_pos_left (by positivity)).1 h2

/-- **The graphs over the copies are in one compact set**, if they stay away from the points of the graph in the filled Julia sets. -/
theorem exists_compact_of_avoid {W : Set ℂ} {Γ : ℂ → Set ℂ} {ρ : ℝ} (hρ : 0 < ρ) {ι : Type*} {K : ι → Set ℂ} {t : ι → ℕ} {c : ℂ} {s : ℝ} (hKM : ∀ i, K i ⊆ MandelbrotSet)
    (hsW : closedBall c s ⊆ W) (hav : ∀ w ∈ closedBall c s, w ∈ MandelbrotSet → ∀ u ∈ Γ w, green_function w u = 0 → ∀ᶠ q : ℂ × ℂ in 𝓝 (w, u), ∀ i, ∀ w' ∈ K i, q ≠ (w', critF (t i) w')) :
    ∃ A : Set (ℂ × ℂ), IsCompact A ∧ (∀ q ∈ A, q.1 ∈ MandelbrotSet ∧ q ∈ {q : ℂ × ℂ | q.1 ∈ W ∧ q ∈ famDom Γ ρ 0}) ∧ ∀ i, ∀ w ∈ K i, dist w c < s → (w, critF (t i) w) ∈ A := by
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮 : Set (ℂ × ℂ), ∀ q, q ∈ 𝒮 ↔ ∃ i, ∃ w ∈ K i, dist w c < s ∧ q = (w, critF (t i) w) := ⟨{q | ∃ i, ∃ w ∈ K i, dist w c < s ∧ q = (w, critF (t i) w)}, fun q => Iff.rfl⟩
  have hG0 : ∀ q ∈ 𝒮, green_function q.1 q.2 = 0 := fun q hq => by
    obtain ⟨i, w, hw, -, rfl⟩ := (h𝒮 q).1 hq
    show green_function w ((fc w)^[t i] w) = 0
    rw [PuzzleBase.green_iterate, show green_function w w = 0 from greenM_eq_zero_iff.2 (hKM i hw), mul_zero]
  have hbdd : 𝒮 ⊆ closedBall c s ×ˢ closedBall (0 : ℂ) (max (48 * (1 + (‖c‖ + s))) (Real.exp 0 + 1)) := fun q hq' => by
    have h1 := hG0 q hq'
    obtain ⟨i, w, hw, hws, rfl⟩ := (h𝒮 q).1 hq'
    have h2 : w ∈ closedBall c s := mem_closedBall.2 hws.le
    refine ⟨h2, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    refine (norm_le_of_green_le w h1.le).trans (max_le_max ?_ le_rfl)
    have h3 := norm_le_of_mem_closedBall h2
    linarith
  have hclb := closure_minimal hbdd (isClosed_closedBall.prod isClosed_closedBall)
  have hclM : closure 𝒮 ⊆ Prod.fst ⁻¹' MandelbrotSet := closure_minimal (fun q hq => by obtain ⟨i, w, hw, -, rfl⟩ := (h𝒮 q).1 hq; exact hKM i hw) (isClosed_mandelbrot.preimage continuous_fst)
  have hclG : closure 𝒮 ⊆ {q | green_function q.1 q.2 = 0} := closure_minimal hG0 (isClosed_eq continuous_green_joint continuous_const)
  refine ⟨closure 𝒮, ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).of_isClosed_subset isClosed_closure hclb, ?_, fun i w hw hws => subset_closure ((h𝒮 _).2 ⟨i, w, hw, hws, rfl⟩)⟩
  intro q hwu
  have h1 : q.1 ∈ MandelbrotSet := mem_preimage.1 (hclM hwu)
  have h2 : q.1 ∈ closedBall c s := (mem_prod.1 (hclb hwu)).1
  have h4 : green_function q.1 q.2 = 0 := mem_ofPred_eq.mp (hclG hwu)
  refine ⟨h1, hsW h2, (mem_famDom_zero Γ ρ q).2 ⟨by rw [h4]; exact hρ, fun hΓ => ?_⟩⟩
  obtain ⟨q', h5, hq'⟩ := mem_closure_iff_nhds.1 hwu _ (hav _ h2 h1 _ hΓ h4)
  obtain ⟨i, w', hw', -, e⟩ := (h𝒮 q').1 hq'
  exact h5 i w' hw' e

end

end MLC.Necklace
