import Mlc.Foundations.FQcSubarc
import Mlc.Foundations.FQcDef
import Mlc.Foundations.FFormArea
import Mlc.Research.QuasiInvariance

/-!
# Transport of joining arcs under holomorphic maps

Extracting a simple subarc from the image gives a target joining curve whose length
measure is dominated by the weighted source pushforward. Together with finite area
multiplicity this bounds the extremal length of the target joining family.
-/

namespace MLC.Foundations.Qc

open MeasureTheory ENNReal Set Metric Topology MLC.Research

/-- The image of a rectifiable joining curve contains a rectifiable simple joining
arc, with its length measure bounded by the pushforward weighted by the norm of the complex derivative. -/
theorem exists_rectifiable_joinCurve_image {U G E F : Set ℂ} {f : ℂ → ℂ} {γ : ℝ → ℂ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfm : Measurable f)
    (hGU : G ⊆ U) (hEF : Disjoint (f '' E) (f '' F))
    (hγ : γ ∈ joinFamily G E F) (hrect : IsRectifiable γ) :
    ∃ δ ∈ joinFamily (f '' G) (f '' E) (f '' F), IsRectifiable δ ∧
      InjOn δ (Icc 0 1) ∧ δ 0 ∈ f '' E ∧ δ 1 ∈ f '' F ∧ trace δ ⊆ f '' trace γ ∧
      curveMeasure δ ≤ ((curveMeasure γ).withDensity (fun z => ENNReal.ofReal ‖deriv f z‖)).map f := by
  have hT := hγ.2.1.trans hGU
  have hC : ContDiffOn ℝ 1 f U := (hf.contDiffOn hU).restrict_scalars ℝ
  have hm := measurableSet_trace hrect.1.1
  have hloc : LocallyLipschitzOn (trace γ) f := by
    intro z hz
    obtain ⟨K, s, hs, hK⟩ := ((hC z (hT hz)).contDiffAt (hU.mem_nhds (hT hz))).exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hK⟩
  obtain ⟨K, hK⟩ := hloc.exists_lipschitzOnWith_of_compact (isCompact_trace hrect.1.1)
  have hfin : μH[1] (trace (f ∘ γ)) ≠ ⊤ := by
    rw [trace_comp]
    refine ne_top_of_le_ne_top ?_ (hK.hausdorffMeasure_image_le (d := 1) zero_le_one)
    rw [ENNReal.rpow_one]
    exact mul_ne_top ENNReal.coe_ne_top hrect.2
  obtain ⟨x, hx, hxE⟩ := hγ.2.2.1
  obtain ⟨y, hy, hyF⟩ := hγ.2.2.2
  have hne : f x ≠ f y := fun he => disjoint_left.mp hEF (mem_image_of_mem _ hxE) ⟨y, hyF, he.symm⟩
  have hcomp := hf.continuousOn.comp hrect.1.1 (fun t ht => hT ⟨t, ht, rfl⟩)
  obtain ⟨δ, hr, hinj, h0, h1, hδ⟩ := exists_rectifiable_simple_subarc hcomp hfin
    (by rw [trace_comp]; exact mem_image_of_mem _ hx) (by rw [trace_comp]; exact mem_image_of_mem _ hy) hne
  rw [trace_comp] at hδ
  have he : δ 0 ∈ f '' E := h0 ▸ mem_image_of_mem _ hxE
  have hf' : δ 1 ∈ f '' F := h1 ▸ mem_image_of_mem _ hyF
  refine ⟨δ, ⟨hr.1, hδ.trans (image_mono hγ.2.1),
    ⟨δ 0, ⟨0, by simp, rfl⟩, he⟩, ⟨δ 1, ⟨1, by simp, rfl⟩, hf'⟩⟩, hr, hinj, he, hf', hδ, ?_⟩
  have hbound := restrict_image_le_map_withDensity hU hC hfm hm hT hrect.2
  have hd : (fun z => ENNReal.ofReal ‖fderiv ℝ f z‖) =ᵐ[curveMeasure γ]
      (fun z => ENNReal.ofReal ‖deriv f z‖) := by
    filter_upwards [ae_restrict_mem (μ := μH[1]) hm] with z hz
    rw [fderiv_eq_mulCLM (hf.differentiableAt (hU.mem_nhds (hT hz))), norm_mulCLM]
  rw [← withDensity_congr_ae hd]
  exact (Measure.restrict_mono_set _ hδ).trans hbound

/-- Length measures of the rectifiable members of the joining family. -/
noncomputable def joinFamilyMeasures (G E F : Set ℂ) : Set (Measure ℂ) :=
  curveMeasure '' {γ | γ ∈ joinFamily G E F ∧ IsRectifiable γ}

/-- The extremal length of the target joining arcs is at most `d` times the source
extremal length when the holomorphic map has at most `d` distinct preimages in `U`. -/
theorem extLength_joinFamily_image_le {U G E F : Set ℂ} {f : ℂ → ℂ} {d : ℕ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (hfm : Measurable f)
    (hGU : G ⊆ U) (hEF : Disjoint (f '' E) (f '' F)) (hd : 0 < d)
    (hcard : ∀ w : ℂ, {z ∈ U | f z = w}.encard ≤ d) :
    extLength volume (joinFamilyMeasures (f '' G) (f '' E) (f '' F)) ≤
      d * extLength volume (joinFamilyMeasures G E F) := by
  let Y := joinFamilyMeasures (f '' G) (f '' E) (f '' F)
  let Y' : Set (Measure ℂ) := {ν' | ∃ ν ∈ Y, ν ≤ ν'}
  have harea := Form.areaMultiplicity_of_fibre_bound hU hf hcard
  have htransport (μ) (hμ : μ ∈ joinFamilyMeasures G E F) :
      (μ.withDensity (fun z => ENNReal.ofReal ‖deriv f z‖)).map f ∈ Y' := by
    obtain ⟨γ, ⟨hγ, hr⟩, rfl⟩ := hμ
    obtain ⟨δ, hδ, hrδ, _, _, _, _, hle⟩ := exists_rectifiable_joinCurve_image hU hf hfm hGU hEF hγ hr
    exact ⟨curveMeasure δ, ⟨δ, ⟨hδ, hrδ⟩, rfl⟩, hle⟩
  have hrestrict : extLength (volume.restrict U) (joinFamilyMeasures G E F) ≤
      extLength volume (joinFamilyMeasures G E F) := by
    apply extLength_restrict_le hU.measurableSet
    rintro _ ⟨γ, ⟨hγ, _⟩, rfl⟩
    rw [curveMeasure, Measure.restrict_apply hU.measurableSet.compl,
      Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_right (hγ.2.1.trans hGU)), measure_empty]
  calc extLength volume Y ≤ extLength volume Y' := extLength_mono fun _ hμ => hμ
    _ ≤ d * extLength (volume.restrict U) (joinFamilyMeasures G E F) :=
      extLength_pullback_le hfm (measurable_deriv f).norm.ennreal_ofReal
        (by exact_mod_cast hd.ne') (by simp) harea htransport
    _ ≤ _ := by gcongr

end MLC.Foundations.Qc
