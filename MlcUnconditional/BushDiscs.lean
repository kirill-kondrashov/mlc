import MlcUnconditional.HalfDiscs
import MlcUnconditional.LinearClasses
import Mlc.Foundations.FThickening
import Mlc.Foundations.FRiemEquiv

/-!
# The disc around a bush

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "`B_a` is a disc". No code of Kurik, no result of Jaswal.

* `bushDisc R C θ`: the hole `C` and the image of the sector `arg z < θ` under the annular covering `R` at `C`.
* `isOpen_bushDisc`, `isConnected_bushDisc`.
* **`isSimplyConnected_bushDisc`**: for `θ = π / 2` this is a simply connected domain, if the covering is injective modulo dilations in the quarter plane. The proof constructs square roots.
-/

open Set Filter Topology Metric Complex MeasureTheory

namespace MLC.Waves

open MLC.Tiles

noncomputable section

/-- The sector `arg z < θ` in the half plane. -/
def low (θ : ℝ) : Set ℂ := {z | z ∈ upper ∧ arg z < θ}

lemma isOpen_low' (θ : ℝ) : IsOpen (low θ) := isOpen_low θ

lemma low_mono {θ θ' : ℝ} (h : θ ≤ θ') : low θ ⊆ low θ' := fun _ hz => ⟨hz.1, hz.2.trans_le h⟩

lemma dil_low {c : ℝ} (hc : 0 < c) {θ : ℝ} {z : ℂ} (hz : z ∈ low θ) : (c : ℂ) * z ∈ low θ := ⟨dil_mem hc hz.1, by rw [arg_real_mul _ hc]; exact hz.2⟩

/-- The hole `C` with the image of a sector. -/
def bushDisc (R : ℂ → ℂ) (C : Set ℂ) (θ : ℝ) : Set ℂ := C ∪ R '' low θ

lemma bushDisc_mono {R : ℂ → ℂ} {C : Set ℂ} {θ θ' : ℝ} (h : θ ≤ θ') : bushDisc R C θ ⊆ bushDisc R C θ' := union_subset_union_right _ (image_mono (low_mono h))

/-- Images of open sets under the covering are open. -/
lemma isOpen_cover_image {P₁ : ℂ → ℂ} {Y : Set ℂ} (hP : IsDiscCov P₁ (ball 0 1) Y) {U : Set ℂ} (hU : IsOpen U) (hUu : U ⊆ upper) : IsOpen ((P₁ ∘ uncayley) '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  have h1 := (((hP.halfPlane.1).analyticOnNhd isOpen_upper) z (hUu hz)).hasStrictDerivAt
  rw [← h1.map_nhds_eq (hP.halfPlane.2.2.1 z (hUu hz))]
  exact image_mem_map (hU.mem_nhds hz)

variable {P₁ : ℂ → ℂ} {Y C : Set ℂ} {l : ℝ}

theorem isOpen_bushDisc (hP : IsDiscCov P₁ (ball 0 1) Y) (hl : RingEnd (P₁ ∘ uncayley) Y C l) (hO : IsOpen (C ∪ Y)) {θ : ℝ} (hθ : 0 < θ) : IsOpen (bushDisc (P₁ ∘ uncayley) C θ) := by
  have h1 : IsOpen ((P₁ ∘ uncayley) '' low θ) := isOpen_cover_image hP (isOpen_low' θ) fun z hz => hz.1
  rw [isOpen_iff_mem_nhds]
  rintro x (hx | hx)
  · obtain ⟨ε, hε, h2⟩ := hl.near θ hθ
    filter_upwards [hO.mem_nhds (.inl hx), ball_mem_nhds x hε] with y hy hyx
    rcases hy with hy | hy
    · exact .inl hy
    · obtain ⟨z, hz, hza, e⟩ := h2 y hy ((infDist_le_dist_of_mem hx).trans_lt hyx)
      exact .inr ⟨z, ⟨hz, hza⟩, e⟩
  · exact mem_of_superset (h1.mem_nhds hx) subset_union_right

theorem isConnected_bushDisc (hP : IsDiscCov P₁ (ball 0 1) Y) (hl : RingEnd (P₁ ∘ uncayley) Y C l) (hC : IsCompact C) (hCc : IsPreconnected C) (hCn : C.Nonempty) {θ : ℝ} (hθ : 0 < θ) : IsConnected (bushDisc (P₁ ∘ uncayley) C θ) := by
  refine ⟨hCn.mono subset_union_left, ?_⟩
  have h1 : IsPreconnected ((P₁ ∘ uncayley) '' low θ) := low_preconnected.image _ (hP.halfPlane.1.continuousOn.mono fun z hz => hz.1)
  rw [bushDisc, union_comm]
  refine MLC.Plane.union_touch h1 hCc ?_
  by_contra hno
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at hno
  obtain ⟨δ, hδ, hd⟩ := hno.symm.exists_thickenings hC isClosed_closure
  obtain ⟨θ', hθ', h2⟩ := exists_low_near hl hδ
  obtain ⟨z, hz, hza⟩ := low_nonempty (lt_min hθ hθ')
  refine disjoint_left.1 hd ((mem_thickening_iff_infDist_lt hCn).2 (h2 z hz (hza.trans_le (min_le_right _ _)))) (self_subset_thickening hδ _ (subset_closure ⟨z, ⟨hz, hza.trans_le (min_le_left _ _)⟩, rfl⟩))

/-- **The disc around a bush.** -/
theorem isSimplyConnected_bushDisc (hP : IsDiscCov P₁ (ball 0 1) Y) (hl : RingEnd (P₁ ∘ uncayley) Y C l) (hO : IsOpen (C ∪ Y)) (hCY : Disjoint C Y) (hC : IsCompact C) (hCc : IsPreconnected C) (hCf : IsPreconnected Cᶜ) (hCn : C.Nonempty)
    (hinj : ∀ z ∈ quad, ∀ w ∈ quad, (P₁ ∘ uncayley) z = (P₁ ∘ uncayley) w → ∃ c : ℝ, 0 < c ∧ w = c * z ∧ ∀ y ∈ upper, (P₁ ∘ uncayley) (c * y) = (P₁ ∘ uncayley) y) : IsSimplyConnected (bushDisc (P₁ ∘ uncayley) C (Real.pi / 2)) := by
  classical
  have hpi : 0 < Real.pi / 2 := by positivity
  set R := P₁ ∘ uncayley with hR
  have hRd : DifferentiableOn ℂ R upper := hP.halfPlane.1
  have hRm : MapsTo R upper Y := hP.halfPlane.2.1
  have hql : quad = low (Real.pi / 2) := quad_eq
  set B := bushDisc R C (Real.pi / 2) with hB
  have hBo : IsOpen B := isOpen_bushDisc hP hl hO hpi
  rw [MLC.Foundations.Riem.isSimplyConnected_iff_hasSqrtProperty hBo (isConnected_bushDisc hP hl hC hCc hCn hpi)]
  intro u hu hu0
  have hRB : ∀ z ∈ quad, R z ∈ B := fun z hz => .inr ⟨z, hql ▸ hz, rfl⟩
  have hqu : quad ⊆ upper := fun z hz => hz.1
  -- the root in the quarter plane
  obtain ⟨q, q1, q2⟩ := MLC.Foundations.Riem.hasSqrtProperty_of_convex convex_quad isOpen_quad (fun z => u (R z)) (hu.comp (hRd.mono hqu) hRB) fun z hz => hu0 _ (hRB z hz)
  have q0 : ∀ z ∈ quad, q z ≠ 0 := fun z hz h => hu0 _ (hRB z hz) (by rw [← q2 z hz, h]; ring)
  -- the root near the hole
  obtain ⟨δ, hδ, hUB⟩ := MLC.Foundations.Thick.exists_filledHull_subset hC hCf hBo subset_union_left
  obtain ⟨s, s1, s2⟩ : ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (thickening δ C) ∧ ∀ y ∈ thickening δ C, s y ^ 2 = u y := by
    have hTc : IsConnected (thickening δ C) := by
      have e : thickening δ C = MLC.Foundations.Thick.thick C (fun _ => 1) δ := by
        ext z; simp [MLC.Foundations.Thick.thick, mem_thickening_iff, dist_eq_norm]
      rw [e]; exact MLC.Foundations.Thick.isConnected_thick ⟨hCn, hCc⟩ (fun _ => one_pos) hδ
    have hTo : IsOpen (thickening δ C) := isOpen_thickening
    have hTb : Bornology.IsBounded (thickening δ C) := hC.isBounded.thickening
    have hsub := TauCeti.subset_filledHull (K := thickening δ C)
    obtain ⟨s, s1, s2⟩ := MLC.Foundations.Riem.exists_sqrt_of_isSimplyConnected (MLC.Foundations.Thick.isOpen_filledHull hTo hTb) (MLC.Foundations.Thick.isSimplyConnected_filledHull hTo hTb hTc) (hu.mono hUB) fun z hz => hu0 z (hUB hz)
    exact ⟨s, s1.mono hsub, fun y hy => s2 y (hsub hy)⟩
  have hTB : thickening δ C ⊆ B := (TauCeti.subset_filledHull (K := thickening δ C)).trans hUB
  have s0 : ∀ y ∈ thickening δ C, s y ≠ 0 := fun y hy h => hu0 y (hTB hy) (by rw [← s2 y hy, h]; ring)
  obtain ⟨θ₁, hθ₁, h1⟩ := exists_low_near hl hδ
  set θ := min θ₁ (Real.pi / 2) with hθ
  have hθ0 : 0 < θ := lt_min hθ₁ hpi
  have hlowq : low θ ⊆ quad := hql ▸ low_mono (min_le_right _ _)
  have hlowT : ∀ z ∈ low θ, R z ∈ thickening δ C := fun z hz => (mem_thickening_iff_infDist_lt hCn).2 (h1 z hz.1 (hz.2.trans_le (min_le_left _ _)))
  have hlowu : low θ ⊆ upper := fun z hz => hz.1
  -- the two roots agree near the hole, after a change of the sign
  obtain ⟨s, s1, s2, s3⟩ : ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (thickening δ C) ∧ (∀ y ∈ thickening δ C, s y ^ 2 = u y) ∧ ∀ z ∈ low θ, q z = s (R z) := by
    rcases (low_preconnected (θ := θ)).eq_or_eq_neg_of_sq_eq (f := q) (g := fun z => s (R z)) (q1.continuousOn.mono hlowq) (s1.continuousOn.comp (hRd.continuousOn.mono hlowu) hlowT) (fun z hz => by
      show q z ^ 2 = s (R z) ^ 2
      rw [q2 z (hlowq hz), s2 _ (hlowT z hz)]) (fun {z} hz => s0 _ (hlowT z hz)) with h | h
    · exact ⟨s, s1, s2, h⟩
    · exact ⟨fun y => -s y, s1.neg, fun y hy => by rw [neg_sq]; exact s2 y hy, h⟩
  -- the root in the quarter plane is invariant under the dilations
  have hdil : ∀ c : ℝ, 0 < c → (∀ y ∈ upper, R (c * y) = R y) → ∀ z ∈ quad, q (c * z) = q z := fun c hc hcR => by
    have hsign := convex_quad.isPreconnected.eq_or_eq_neg_of_sq_eq (f := fun z => q (c * z)) (g := q) (q1.continuousOn.comp (by fun_prop) fun z hz => dil_quad hc hz) q1.continuousOn (fun z hz => by
      show q (c * z) ^ 2 = q z ^ 2
      rw [q2 _ (dil_quad hc hz), q2 z hz]; exact congrArg u (hcR z hz.1)) fun {z} hz => q0 z hz
    refine hsign.resolve_right fun h => ?_
    obtain ⟨z, hz, hza⟩ := low_nonempty hθ0
    have h2 : q (c * z) = -q z := h (hlowq ⟨hz, hza⟩)
    rw [s3 _ (dil_low hc ⟨hz, hza⟩), hcR z hz, ← s3 z ⟨hz, hza⟩] at h2
    have h3 : (2 : ℂ) * q z = 0 := by linear_combination h2
    exact q0 z (hlowq ⟨hz, hza⟩) ((mul_eq_zero.1 h3).resolve_left two_ne_zero)
  -- the root on the disc
  set r : ℂ → ℂ := fun y => if h : ∃ z ∈ quad, R z = y then q h.choose else s y with hr
  have r1 : ∀ z ∈ quad, r (R z) = q z := fun z hz => by
    have h : ∃ w ∈ quad, R w = R z := ⟨z, hz, rfl⟩
    have h2 : r (R z) = q h.choose := by simp only [hr]; rw [dite_eq_left h]
    obtain ⟨c, hc, e, hcR⟩ := hinj z hz _ h.choose_spec.1 h.choose_spec.2.symm
    rw [h2, e]; exact hdil c hc hcR z hz
  have r2 : ∀ y ∈ bushDisc R C θ, r y = s y := by
    rintro y (hy | ⟨z, hz, rfl⟩)
    · have h : ¬ ∃ z ∈ quad, R z = y := by
        rintro ⟨z, hz, rfl⟩; exact disjoint_left.1 hCY hy (hRm hz.1)
      simp only [hr]; rw [dite_eq_right h]
    · rw [r1 z (hlowq hz)]; exact s3 z hz
  have hWo : IsOpen (bushDisc R C θ) := isOpen_bushDisc hP hl hO hθ0
  have hWT : bushDisc R C θ ⊆ thickening δ C := union_subset (self_subset_thickening hδ _) (by rintro _ ⟨z, hz, rfl⟩; exact hlowT z hz)
  refine ⟨r, fun y hy => ?_, fun y hy => ?_⟩
  · rcases hy with hy | ⟨z, hz, rfl⟩
    · have hyW : y ∈ bushDisc R C θ := .inl hy
      have h2 : DifferentiableAt ℂ s y := s1.differentiableAt (isOpen_thickening.mem_nhds (hWT hyW))
      refine (h2.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hWo.mem_nhds hyW] with w hw using r2 w hw
    · have hz' : z ∈ quad := hql ▸ hz
      have h2 := ((hRd.analyticOnNhd isOpen_upper) z hz.1).hasStrictDerivAt
      have h0 : deriv R z ≠ 0 := hP.halfPlane.2.2.1 z hz.1
      have h3 := (h2.to_localInverse h0).hasDerivAt.differentiableAt
      have h4 := h2.eventually_right_inverse h0
      have h5 : h2.localInverse R _ z h0 (R z) = z := (h2.eventually_left_inverse h0).self_of_nhds
      have h6 : ∀ᶠ w in 𝓝 (R z), h2.localInverse R _ z h0 w ∈ quad := h3.continuousAt.eventually (by rw [h5]; exact isOpen_quad.mem_nhds hz')
      have h7 : DifferentiableAt ℂ q (h2.localInverse R _ z h0 (R z)) := by rw [h5]; exact q1.differentiableAt (isOpen_quad.mem_nhds hz')
      refine ((h7.comp _ h3).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [h4, h6] with w hw hw'
      show r w = q (h2.localInverse R _ z h0 w)
      rw [← r1 _ hw', hw]
  · rcases hy with hy | ⟨z, hz, rfl⟩
    · have hyW : y ∈ bushDisc R C θ := .inl hy
      rw [r2 y hyW]; exact s2 y (hWT hyW)
    · have hz' : z ∈ quad := hql ▸ hz
      rw [r1 z hz']; exact q2 z hz'

end

end MLC.Waves
