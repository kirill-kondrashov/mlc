import Mlc.Foundations.FQcDef
import Mlc.Research.QuasiInvariance

/-!
# `C¹` maps of bounded dilatation and conformal maps are quasiconformal

* `modulus_image_le_of_qcEmbedding`: if `g : V → U` is a `C¹` embedding with dilatation at most `K`
  in the sense of the repository (`QcEmbedding V g K`: `‖Dg‖² ≤ K |det Dg|`,
  `Mlc/Research/QuasiInvariance.lean`) and `g ∘ f = id` on `U`, then `M(f Γ) ≤ K M(Γ)` for every
  family `Γ` of curves in `U`. The length of a curve changes under `g` by at most the density
  `‖Dg‖` (`restrict_image_le_map_withDensity`, `FQcHausdorff.lean`), and the area by at most
  `K |det Dg|`; the repository's pullback law `extWidth_le_of_qcEmbedding` combines the two.
* **`IsQCOn.of_qcEmbedding`**: a `C¹` diffeomorphism `f : U → V` whose derivative and the derivative
  of its inverse have dilatation at most `K` is `K`-quasiconformal (Väisälä, Thm. 34.6 for the
  `C¹` case; Ahlfors, ch. I, §B–D).
* **`IsQCOn.of_holomorphic`**: a holomorphic bijection `f : U → V` with holomorphic inverse is
  `1`-quasiconformal; hence the modulus of curve families is a conformal invariant
  (`modulus_image_eq_of_holomorphic`).
* `isQCOn_affine`: the similarities `z ↦ a z + b`, `a ≠ 0`, are `1`-quasiconformal on the plane.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology NNReal MLC.Research

noncomputable section

/-- The piecewise extension of `g` by `0` outside the open set `V`: measurable on the plane, equal
to `g` near every point of `V`. -/
def extendByZero (V : Set ℂ) (g : ℂ → ℂ) : ℂ → ℂ :=
  fun z => by classical exact if z ∈ V then g z else 0

lemma extendByZero_eq {V : Set ℂ} {g : ℂ → ℂ} {z : ℂ} (hz : z ∈ V) : extendByZero V g z = g z := by
  simp [extendByZero, hz]

lemma measurable_extendByZero {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℂ} (hg : ContinuousOn g V) :
    Measurable (extendByZero V g) := by
  classical
  have : extendByZero V g = V.piecewise g 0 := by
    funext z; simp [extendByZero, Set.piecewise]
  rw [this]
  exact hg.measurable_piecewise continuousOn_const hV.measurableSet

lemma fderiv_extendByZero {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℂ} {z : ℂ} (hz : z ∈ V) :
    fderiv ℝ (extendByZero V g) z = fderiv ℝ g z :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hV.mem_nhds hz)
    fun _ hw => extendByZero_eq hw)

lemma qcEmbedding_extendByZero {V : Set ℂ} {g : ℂ → ℂ} {K : ℝ} (hg : QcEmbedding V g K) :
    QcEmbedding V (extendByZero V g) K where
  isOpen := hg.isOpen
  contDiffOn := hg.contDiffOn.congr fun _ hz => extendByZero_eq hz
  injOn := hg.injOn.congr fun _ hz => (extendByZero_eq hz).symm
  det_ne z hz := by rw [fderiv_extendByZero hg.isOpen hz]; exact hg.det_ne z hz
  dilatation z hz := by rw [fderiv_extendByZero hg.isOpen hz]; exact hg.dilatation z hz

/-- **The modulus under the inverse of a `C¹` embedding of bounded dilatation.** If
`g : V → U` is a `C¹` embedding with dilatation at most `K` and `g ∘ f = id` on `U`, then
`M(f Γ) ≤ K · M(Γ)` for every family `Γ` of curves in `U`. -/
theorem modulus_image_le_of_qcEmbedding {U V : Set ℂ} {f g : ℂ → ℂ} {K : ℝ≥0} (hK : 0 < K)
    (hg : QcEmbedding V g K) (hf : MapsTo f U V) (hgf : ∀ z ∈ U, g (f z) = z)
    {Γ : Set (ℝ → ℂ)} (hΓ : FamilyIn Γ U) :
    modulus (imageFamily f Γ) ≤ K * modulus Γ := by
  set g' := extendByZero V g with hg'
  have hg'q : QcEmbedding V g' K := qcEmbedding_extendByZero hg
  have hV := hg.isOpen
  have hg'm : Measurable g' := measurable_extendByZero hV hg.contDiffOn.continuousOn
  have hg'f : ∀ z ∈ U, g' (f z) = z := fun z hz => by
    rw [hg', extendByZero_eq (hf hz), hgf z hz]
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h := extWidth_le_of_qcEmbedding hg'q hK' hg'm
    (ΓX := curveMeasure '' {γ | γ ∈ imageFamily f Γ ∧ IsRectifiable γ})
    (ΓY := curveMeasure '' {γ | γ ∈ Γ ∧ IsRectifiable γ}) ?_ ?_
  · unfold modulus
    rw [ENNReal.ofReal_coe_nnreal] at h
    exact h
  · rintro _ ⟨_, ⟨⟨γ, hγ, rfl⟩, -⟩, rfl⟩
    rw [curveMeasure, Measure.restrict_apply hV.measurableSet.compl]
    have : (Vᶜ ∩ trace (f ∘ γ)) = ∅ := by
      rw [trace_comp]
      refine eq_empty_of_forall_notMem fun w ⟨hw, hw'⟩ => hw ?_
      obtain ⟨z, hz, rfl⟩ := hw'
      exact hf (hΓ γ hγ hz)
    show μH[1] (Vᶜ ∩ trace (f ∘ γ)) = 0
    rw [this, measure_empty]
  · rintro _ ⟨_, ⟨⟨γ, hγ, rfl⟩, hr⟩, rfl⟩
    have hT : trace (f ∘ γ) ⊆ V := (FamilyIn.image hΓ hf) _ ⟨γ, hγ, rfl⟩
    have hTm : MeasurableSet (trace (f ∘ γ)) := measurableSet_trace hr.1.1
    have himg : g' '' trace (f ∘ γ) = trace γ := by
      rw [trace_comp, image_image]
      refine (EqOn.image_eq (f₂ := id) fun z hz => hg'f z (hΓ γ hγ hz)).trans (image_id _)
    have hcore := restrict_image_le_map_withDensity hV hg'q.contDiffOn hg'm hTm hT hr.2
    rw [himg] at hcore
    refine ⟨curveMeasure γ, ⟨γ, ⟨hγ, ?_, ?_⟩, rfl⟩, hcore⟩
    · -- `γ` is a simple curve
      refine ⟨?_, hr.1.2.of_comp⟩
      have hc : ContinuousOn (g' ∘ (f ∘ γ)) (Icc 0 1) :=
        hg'q.contDiffOn.continuousOn.comp hr.1.1 fun t ht => hT ⟨t, ht, rfl⟩
      exact hc.congr fun t ht => (hg'f _ (hΓ γ hγ ⟨t, ht, rfl⟩)).symm
    · -- `γ` has finite length
      have hcont : ContinuousOn (fun z => ‖fderiv ℝ g' z‖) V :=
        (hg'q.contDiffOn.continuousOn_fderiv_of_isOpen hV le_rfl).norm
      obtain ⟨C, hC⟩ := (isCompact_trace hr.1.1).exists_bound_of_continuousOn (hcont.mono hT)
      have hb := hausdorffMeasure_image_le_lintegral hV hg'q.contDiffOn hTm hT hr.2
      rw [himg] at hb
      refine ne_top_of_le_ne_top ?_ hb
      refine ne_top_of_le_ne_top (b := ∫⁻ _ in trace (f ∘ γ), ENNReal.ofReal C ∂μH[1]) ?_ ?_
      · rw [setLIntegral_const]
        exact mul_ne_top ofReal_ne_top hr.2
      · refine setLIntegral_mono' hTm fun z hz => ENNReal.ofReal_le_ofReal ?_
        have := hC z hz
        rwa [Real.norm_eq_abs, abs_norm] at this

/-- **A `C¹` diffeomorphism of bounded dilatation is quasiconformal.** If `f : U → V` and its
inverse `g` are `C¹` embeddings with dilatation at most `K` (`‖Df‖² ≤ K |det Df|`, and the same for
`g`), then `f` is `K`-quasiconformal. -/
theorem IsQCOn.of_qcEmbedding {U V : Set ℂ} {f g : ℂ → ℂ} {K : ℝ≥0} (hK : 0 < K)
    (hf : QcEmbedding U f K) (hg : QcEmbedding V g K) (hfm : MapsTo f U V) (hgm : MapsTo g V U)
    (hgf : ∀ z ∈ U, g (f z) = z) (hfg : ∀ w ∈ V, f (g w) = w) : IsQCOn U V f g K where
  isOpen_source := hf.isOpen
  isOpen_target := hg.isOpen
  mapsTo := hfm
  mapsTo_inv := hgm
  left_inv := hgf
  right_inv := hfg
  continuousOn := hf.contDiffOn.continuousOn
  continuousOn_inv := hg.contDiffOn.continuousOn
  modulus_image_le _ hΓ := modulus_image_le_of_qcEmbedding hK hg hfm hgf hΓ
  modulus_image_inv_le _ hΔ := modulus_image_le_of_qcEmbedding hK hf hgm hfg hΔ

/-- The derivative of a holomorphic map with a holomorphic inverse does not vanish. -/
lemma deriv_ne_zero_of_inverse {U V : Set ℂ} {f g : ℂ → ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V) (hfm : MapsTo f U V)
    (hgf : ∀ z ∈ U, g (f z) = z) {z : ℂ} (hz : z ∈ U) : deriv f z ≠ 0 := by
  have h1 : HasDerivAt (g ∘ f) (deriv g (f z) * deriv f z) z :=
    ((hg.differentiableAt (hV.mem_nhds (hfm hz))).hasDerivAt).comp z
      (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  have h2 : HasDerivAt (g ∘ f) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => hgf w hw)
  have h3 := h1.unique h2
  intro h0
  rw [h0, mul_zero] at h3
  exact zero_ne_one h3

/-- **Conformal maps are `1`-quasiconformal**: a holomorphic bijection `f : U → V` of open sets with
holomorphic inverse `g`. -/
theorem IsQCOn.of_holomorphic {U V : Set ℂ} {f g : ℂ → ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V) (hfm : MapsTo f U V)
    (hgm : MapsTo g V U) (hgf : ∀ z ∈ U, g (f z) = z) (hfg : ∀ w ∈ V, f (g w) = w) :
    IsQCOn U V f g 1 := by
  refine IsQCOn.of_qcEmbedding one_pos ?_ ?_ hfm hgm hgf hfg
  · simpa using QcEmbedding.of_holomorphic hU hf
      (fun z hz w hw h => by rw [← hgf z hz, ← hgf w hw, h])
      (fun z hz => deriv_ne_zero_of_inverse hU hV hf hg hfm hgf hz)
  · simpa using QcEmbedding.of_holomorphic hV hg
      (fun z hz w hw h => by rw [← hfg z hz, ← hfg w hw, h])
      (fun z hz => deriv_ne_zero_of_inverse hV hU hg hf hgm hfg hz)

/-- **Conformal invariance of the modulus**: a holomorphic bijection with holomorphic inverse
preserves the modulus of every curve family of its domain. -/
theorem modulus_image_eq_of_holomorphic {U V : Set ℂ} {f g : ℂ → ℂ} (hU : IsOpen U)
    (hV : IsOpen V) (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g V)
    (hfm : MapsTo f U V) (hgm : MapsTo g V U) (hgf : ∀ z ∈ U, g (f z) = z)
    (hfg : ∀ w ∈ V, f (g w) = w) {Γ : Set (ℝ → ℂ)} (hΓ : FamilyIn Γ U) :
    modulus (imageFamily f Γ) = modulus Γ := by
  have h := IsQCOn.of_holomorphic hU hV hf hg hfm hgm hgf hfg
  refine le_antisymm ?_ ?_
  · simpa using h.modulus_image_le Γ hΓ
  · simpa using h.modulus_le_mul_modulus_image hΓ

/-- **The similarities `z ↦ a z + b` are `1`-quasiconformal** on the plane. -/
theorem isQCOn_affine {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsQCOn univ univ (fun z => a * z + b) (fun w => (w - b) / a) 1 :=
  IsQCOn.of_holomorphic isOpen_univ isOpen_univ (by fun_prop) (by fun_prop)
    (mapsTo_univ _ _) (mapsTo_univ _ _) (fun z _ => by field_simp; ring)
    (fun w _ => by field_simp; ring)

end

end MLC.Foundations.Qc
