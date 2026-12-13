import Mlc.Foundations.FDynPuzzleNested

/-!
# The frontiers of the puzzle pieces have zero area

Over a ray datum, the frontier of every puzzle piece is a Lebesgue-null set. The rays and the
equipotentials are images of a line under maps that are differentiable on it (through the inverse
Böttcher coordinate), so they are null; the frontier of the depth-`0` domain lies in their union; the
preimage of a null set under `z ↦ z² + c` is null (area formula with multiplicity two); and the
frontier of a component of an open set lies in the frontier of the set.

This is what allows the comparison of moduli along a univalent branch with the compact containment
of the inner rings only (`FDynPuzzleSingle`).
-/

open Complex Filter Topology Set MeasureTheory
open scoped ENNReal Real

namespace MLC.Quadratic

noncomputable section

/-- The real line has zero area in the plane. -/
lemma volume_range_ofReal : volume (Set.range ((↑) : ℝ → ℂ)) = 0 := by
  set S : Submodule ℝ ℂ := LinearMap.ker Complex.imLm with hS
  have hne : S ≠ ⊤ := by
    intro htop
    have : (I : ℂ) ∈ S := htop ▸ Submodule.mem_top
    simp [hS] at this
  refine measure_mono_null ?_ (Measure.addHaar_submodule volume S hne)
  rintro _ ⟨x, rfl⟩
  simp [hS]

/-- The image of a subset of the real line under a map differentiable on it has zero area. -/
lemma volume_image_of_subset_real {T : Set ℂ} (hT : T ⊆ Set.range ((↑) : ℝ → ℂ)) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℝ φ T) : volume (φ '' T) = 0 :=
  MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume hφ
    (measure_mono_null hT volume_range_ofReal)

/-- An external ray has zero area. -/
lemma volume_extRay_null {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (θ : ℝ) :
    volume (extRay ψ θ '' Ioi 0) = 0 := by
  set φ : ℂ → ℂ := fun z => ψ (Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + z)) with hφ
  have himg : extRay ψ θ '' Ioi 0 = φ '' (((↑) : ℝ → ℂ) '' Ioi 0) := by
    rw [Set.image_image]
    rfl
  rw [himg]
  refine volume_image_of_subset_real (image_subset_range _ _) ?_
  rintro _ ⟨s, hs, rfl⟩
  have hw : 1 < ‖Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ))‖ := by
    rw [norm_exp_ray]
    exact Real.one_lt_exp_iff.2 hs
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hψ : DifferentiableAt ℂ ψ (Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + (s : ℂ))) :=
    h.diff.differentiableAt (hopen.mem_nhds hw)
  have hexp : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (((2 * π * θ : ℝ) : ℂ) * I + z))
      (s : ℂ) := (differentiableAt_const _).add differentiableAt_id |>.cexp
  exact ((hψ.comp (s : ℂ) hexp).restrictScalars ℝ).differentiableWithinAt

/-- An equipotential `{G = t}`, `t > 0`, has zero area. -/
lemma volume_equipotential_null {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) {t : ℝ} (ht : 0 < t) :
    volume {z : ℂ | green_function c z = t} = 0 := by
  set φ : ℂ → ℂ := fun z => ψ ((Real.exp t : ℂ) * Complex.exp (z * I)) with hφ
  have hnorm : ∀ s : ℝ, ‖(Real.exp t : ℂ) * Complex.exp ((s : ℂ) * I)‖ = Real.exp t := fun s => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos t)]
  have hsub : {z : ℂ | green_function c z = t} ⊆ φ '' Set.range ((↑) : ℝ → ℂ) := by
    intro z hz
    have hzK : z ∉ K c := (green_function_pos_iff_not_mem_K c z).1 (by rw [hz]; exact ht)
    obtain ⟨w, hw1, rfl⟩ := h.surj z hzK
    have hlog : Real.log ‖w‖ = t := by rw [← h.green w hw1]; exact hz
    have hw : ‖w‖ = Real.exp t := by
      rw [← hlog, Real.exp_log (by linarith)]
    refine ⟨(Complex.arg w : ℂ), ⟨Complex.arg w, rfl⟩, ?_⟩
    simp only [hφ]
    rw [← hw, Complex.norm_mul_exp_arg_mul_I]
  refine measure_mono_null hsub (volume_image_of_subset_real subset_rfl ?_)
  rintro _ ⟨s, rfl⟩
  have hw : 1 < ‖(Real.exp t : ℂ) * Complex.exp ((s : ℂ) * I)‖ := by
    rw [hnorm]; exact Real.one_lt_exp_iff.2 ht
  have hopen : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hψ := h.diff.differentiableAt (hopen.mem_nhds hw)
  have hin : DifferentiableAt ℂ (fun z : ℂ => (Real.exp t : ℂ) * Complex.exp (z * I)) (s : ℂ) :=
    (differentiableAt_const _).mul ((differentiableAt_id.mul (differentiableAt_const _)).cexp)
  exact ((hψ.comp (s : ℂ) hin).restrictScalars ℝ).differentiableWithinAt

/-- The rays at `α` have zero area. -/
lemma RayData.volume_Γ {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ) :
    volume d.Γ = 0 := by
  unfold RayData.Γ
  refine measure_union_null (measure_singleton _) (measure_iUnion_null fun θ =>
    measure_iUnion_null fun _ => ?_)
  refine measure_mono_null ?_ (measure_union_null (measure_singleton d.α)
    (volume_extRay_null h (θ : ℝ)))
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_or_lt_of_le (show (0 : ℝ) ≤ s from hs) with h0 | hpos
  · left; rw [← h0, rayG_zero]; rfl
  · right; exact ⟨s, hpos, (rayG_of_ne ψ d.α (θ : ℝ) hpos.ne').symm⟩

/-- The preimage of a measurable null set under `z ↦ z² + c` is null. -/
lemma volume_preimage_fc_null (c : ℂ) {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0) :
    volume (fc c ⁻¹' N) = 0 := by
  have hcard : ∀ w : ℂ, {z : ℂ | z ∈ (univ : Set ℂ) ∧ fc c z = w}.encard ≤ ((2 : ℕ) : ℕ∞) :=
    fun w => by exact_mod_cast encard_fc_fibre_le c w
  have harea := MLC.Foundations.Form.areaMultiplicity_of_fibre_bound isOpen_univ
    (differentiable_fc c).differentiableOn hcard
  set J : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal ‖deriv (fc c) z‖ with hJ
  have hJm : Measurable fun z => J z ^ 2 :=
    ((measurable_deriv (fc c)).norm.ennreal_ofReal).pow_const 2
  have hmeas : Measurable (fc c) := (differentiable_fc c).continuous.measurable
  have hle := harea N
  rw [Measure.map_apply hmeas hN, Measure.smul_apply, h0, smul_zero, Measure.restrict_univ] at hle
  have hz : (volume.withDensity fun z => J z ^ 2) (fc c ⁻¹' N) = 0 := le_antisymm hle zero_le
  rw [withDensity_apply_eq_zero hJm] at hz
  refine measure_mono_null (t := ({z | J z ^ 2 ≠ 0} ∩ fc c ⁻¹' N) ∪ {0}) ?_
    (measure_union_null hz (measure_singleton 0))
  intro z hzN
  by_cases hz0 : z = 0
  · right; exact hz0
  · left
    refine ⟨?_, hzN⟩
    have hd : deriv (fc c) z = 2 * z := by
      have : HasDerivAt (fc c) (2 * z) z := by
        have := ((hasDerivAt_id z).fun_pow 2).add_const c
        refine this.congr_deriv ?_
        simp
      exact this.deriv
    simp only [hJ, Set.mem_setOf_eq, hd]
    refine pow_ne_zero 2 ?_
    rw [Ne, ENNReal.ofReal_eq_zero, not_le, norm_pos_iff]
    exact mul_ne_zero two_ne_zero hz0

namespace PuzzleBase

variable {c : ℂ} (B : PuzzleBase c)

/-- The frontier of a component of an open set lies in the frontier of the set. -/
lemma frontier_connectedComponentIn_subset {U : Set ℂ} (hU : IsOpen U) (x : ℂ) :
    frontier (connectedComponentIn U x) ⊆ frontier U := by
  intro z hz
  have hCo : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
  rw [hCo.frontier_eq] at hz
  obtain ⟨hzcl, hzC⟩ := hz
  rw [hU.frontier_eq]
  refine ⟨closure_mono (connectedComponentIn_subset U x) hzcl, fun hzU => hzC ?_⟩
  have hZo : IsOpen (connectedComponentIn U z) := hU.connectedComponentIn
  obtain ⟨w, hwZ, hwC⟩ := mem_closure_iff.1 hzcl _ hZo (mem_connectedComponentIn hzU)
  rw [connectedComponentIn_eq hwC, ← connectedComponentIn_eq hwZ]
  exact mem_connectedComponentIn hzU

/-- The frontier of the depth-`0` domain lies on the equipotential `{G = ρ}` or on the rays. -/
lemma frontier_base0_subset : frontier B.base0 ⊆ {z | green_function c z = B.ρ} ∪ B.Γ := by
  intro z hz
  rw [B.isOpen_base0.frontier_eq] at hz
  obtain ⟨hzcl, hzb⟩ := hz
  have hle : green_function c z ≤ B.ρ := by
    have : closure B.base0 ⊆ {w | green_function c w ≤ B.ρ} :=
      closure_minimal (fun w hw => show green_function c w ≤ B.ρ from le_of_lt hw.1)
        (isClosed_le (continuous_green_function c) continuous_const)
    exact this hzcl
  by_cases hzΓ : z ∈ B.Γ
  · exact Or.inr hzΓ
  · left
    refine le_antisymm hle (not_lt.1 fun hlt => hzb ⟨hlt, hzΓ⟩)

end PuzzleBase

/-- **The frontiers of the puzzle pieces have zero area.** -/
theorem volume_frontier_piece {c : ℂ} {ψ : ℂ → ℂ} (h : IsInvBottcher c ψ) (d : RayData c ψ)
    {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) (x : ℂ) :
    volume (frontier ((d.toBase h hρ).piece n x)) = 0 := by
  set B := d.toBase h hρ with hB
  have h0 : volume (frontier B.base0) = 0 :=
    measure_mono_null B.frontier_base0_subset
      (measure_union_null (volume_equipotential_null h hρ) (d.volume_Γ h))
  have hpre : ∀ k, volume ((fc c)^[k] ⁻¹' frontier B.base0) = 0 := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [Function.iterate_succ, Set.preimage_comp]
      exact volume_preimage_fc_null c
        ((isClosed_frontier.preimage (continuous_iterate_fc c k)).measurableSet) ih
  exact measure_mono_null ((PuzzleBase.frontier_connectedComponentIn_subset (B.isOpen_domain n) x).trans
    ( (continuous_iterate_fc c n).frontier_preimage_subset _)) (hpre n)

end

end MLC.Quadratic
