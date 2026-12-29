import MlcUnconditional.ExteriorMap
import MlcUnconditional.Preimages
import MlcUnconditional.LiftedArcs
import MlcUnconditional.SmallLoops
import MlcUnconditional.SteadySides

/-!
# A path that encloses nothing is trivial

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Paths that enclose nothing". No code of Kurik, no result of Jaswal.

* `isSimplyConnected_off`: a component of the half plane without the preimages of finitely many closed connected sets that are not compact is simply connected.
* `exists_lift_simply`: a map from a simply connected domain lifts to the covering.
* **`trivial_of_enclosing`**: let `σ` be a path in `Y` from the hole `K` to itself, and let finitely many closed connected sets `H j`, not compact, disjoint from `K` and from the image of `σ`, cover the rest of the complement of `Y`. Then `σ` is trivial.
* **`trivial_of_small`**: so the paths of small diameter from a bush to itself are trivial, if the loops of this bush around the others are not small.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Foundations MLC.Foundations.Riem MLC.Covering MLC.Tiles

noncomputable section

/-- **The component is simply connected.** -/
theorem isSimplyConnected_off {E : ℂ → ℂ} (hEc : ContinuousOn E upper) (hEo : ∀ U ⊆ upper, IsOpen U → IsOpen (E '' U)) {m : ℕ} {H : Fin m → Set ℂ} (hH : ∀ j, IsClosed (H j)) (hHc : ∀ j, IsPreconnected (H j)) (hHn : ∀ j, ¬ IsCompact (H j)) {z₀ : ℂ} (hz₀ : z₀ ∈ upper ∩ E ⁻¹' (⋃ j, H j)ᶜ) :
    IsOpen (connectedComponentIn (upper ∩ E ⁻¹' (⋃ j, H j)ᶜ) z₀) ∧ IsSimplyConnected (connectedComponentIn (upper ∩ E ⁻¹' (⋃ j, H j)ᶜ) z₀) := by
  set O := upper ∩ E ⁻¹' (⋃ j, H j)ᶜ with hO
  set X := connectedComponentIn O z₀ with hX
  have hHU : IsClosed (⋃ j, H j) := isClosed_iUnion_of_finite hH
  have hOo : IsOpen O := hEc.isOpen_inter_preimage isOpen_upper hHU.isOpen_compl
  have hXo : IsOpen X := hOo.connectedComponentIn
  have hXu : X ⊆ upper := (connectedComponentIn_subset _ _).trans inter_subset_left
  refine ⟨hXo, TauCeti.isSimplyConnected_of_filledHull_subset hXo (isConnected_connectedComponentIn_iff.2 hz₀) fun z hz => ?_⟩
  by_contra hzX
  set B := connectedComponentIn Xᶜ z with hB
  have hBb : Bornology.IsBounded B := hz
  have hzB : z ∈ B := mem_connectedComponentIn hzX
  have hBcl : IsClosed B := hXo.isClosed_compl.connectedComponentIn
  have hBc : IsCompact B := isCompact_of_isClosed_isBounded hBcl hBb
  have hBX : ∀ {S : Set ℂ}, IsPreconnected S → Disjoint S X → (S ∩ B).Nonempty → S ⊆ B := fun {S} hS hd ⟨w, hw, hwB⟩ => by
    rw [hB, connectedComponentIn_eq hwB]
    exact hS.subset_connectedComponentIn hw fun a ha => disjoint_left.1 hd ha
  -- the hole is in the half plane
  have hBu : B ⊆ upper := fun w hw => by
    by_contra hwu
    have h1 : {z : ℂ | z.im ≤ 0} ⊆ B := hBX (convex_halfSpace_im_le 0).isPreconnected (disjoint_left.2 fun a (ha : a.im ≤ 0) haX => absurd (hXu haX : 0 < a.im) (not_lt.2 ha)) ⟨w, (not_lt.1 hwu : w.im ≤ 0), hw⟩
    obtain ⟨R, hR⟩ := hBb.exists_norm_le
    have h2 := hR ((|R| + 1 : ℝ) : ℂ) (h1 (by simp))
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
    linarith [le_abs_self R]
  -- a point of the hole over one of the sets
  obtain ⟨w, hwB, hwH⟩ : ∃ w ∈ B, E w ∈ ⋃ j, H j := by
    by_cases hzY : E z ∈ ⋃ j, H j
    · exact ⟨z, hzB, hzY⟩
    set X' := connectedComponentIn O z with hX'
    have hzO : z ∈ O := ⟨hBu hzB, hzY⟩
    have hX'B : X' ⊆ B := hBX isPreconnected_connectedComponentIn (disjoint_left.2 fun a ha haX => hzX (by
      have e : X' = X := (connectedComponentIn_eq ha).trans (connectedComponentIn_eq haX).symm
      rw [← e]; exact mem_connectedComponentIn hzO)) ⟨z, mem_connectedComponentIn hzO, hzB⟩
    have hX'o : IsOpen X' := hOo.connectedComponentIn
    have hne : (frontier X').Nonempty := by
      rw [nonempty_frontier_iff]
      refine ⟨⟨z, mem_connectedComponentIn hzO⟩, fun e => ?_⟩
      exact NormedSpace.unbounded_univ ℝ ℂ (e ▸ hBb.subset hX'B)
    obtain ⟨w, hw⟩ := hne
    have hwB : w ∈ B := closure_minimal hX'B hBcl (frontier_subset_closure hw)
    refine ⟨w, hwB, ?_⟩
    by_contra hwY
    refine hw.2 ?_
    rw [hX'o.interior_eq]
    have hwO : w ∈ O := ⟨hBu hwB, hwY⟩
    obtain ⟨a, ha, haX'⟩ := mem_closure_iff.1 (frontier_subset_closure hw) _ hOo.connectedComponentIn (mem_connectedComponentIn hwO)
    rw [hX', connectedComponentIn_eq haX', ← connectedComponentIn_eq ha]
    exact mem_connectedComponentIn hwO
  obtain ⟨j, hj⟩ := mem_iUnion.1 hwH
  have hwS : w ∈ upper ∩ E ⁻¹' H j := ⟨hBu hwB, hj⟩
  set Z := connectedComponentIn (upper ∩ E ⁻¹' H j) w with hZ
  have hZB : Z ⊆ B := hBX isPreconnected_connectedComponentIn (disjoint_left.2 fun a ha haX => (connectedComponentIn_subset _ _ haX).2 (mem_iUnion.2 ⟨j, (connectedComponentIn_subset _ _ ha).2⟩)) ⟨w, mem_connectedComponentIn hwS, hwB⟩
  -- it is compact
  have hBS : IsClosed (B ∩ E ⁻¹' H j) := (hEc.mono hBu).preimage_isClosed_of_isClosed hBcl (hH j)
  have hZe : Z = connectedComponentIn (B ∩ E ⁻¹' H j) w := Subset.antisymm (isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hwS) fun a ha => ⟨hZB ha, (connectedComponentIn_subset _ _ ha).2⟩) (connectedComponentIn_mono w (inter_subset_inter_left _ hBu))
  refine no_compact_component isOpen_upper hEc hEo (hH j) (hHc j) (hHn j) hwS ?_
  change IsCompact Z
  rw [hZe]
  exact hBc.of_isClosed_subset hBS.connectedComponentIn ((connectedComponentIn_subset _ _).trans inter_subset_left)

/-- **Lifts of maps from simply connected domains.** -/
theorem exists_lift_simply {P E : ℂ → ℂ} {Y X : Set ℂ} (hP : Dom Y P) (hXo : IsOpen X) (hXs : IsSimplyConnected X) (hXn : X ≠ univ) (hX0 : X.Nonempty) (hE : DifferentiableOn ℂ E X) (hEY : MapsTo E X Y) : ∃ Θ : ℂ → ℂ, ContinuousOn Θ X ∧ MapsTo Θ X upper ∧ ∀ z ∈ X, (P ∘ uncayley) (Θ z) = E z := by
  obtain ⟨a, ha⟩ := hX0
  obtain ⟨F, hF, -, hFim, -, -, G, hG, hGm, hGl, -⟩ := riemann_mapping hXo hXs hXn ha
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨w, hw, hwe⟩ := hP.cov.surjOn hP.isOpen hP.conn ⟨0, h0⟩ (hEY (hGm h0))
  obtain ⟨L, L1, L2, L3, -⟩ := hP.cov.lift (E ∘ G) (hE.comp hG hGm) (hEY.comp hGm) 0 h0 w hw hwe
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  have hFm : MapsTo F X (ball 0 1) := fun z hz => hFim ▸ mem_image_of_mem F hz
  refine ⟨cayley 1 ∘ L ∘ F, (differentiableOn_cayley norm_one).continuousOn.comp (L1.continuousOn.comp hF.continuousOn hFm) (L2.comp hFm), fun z hz => hC.mapsTo (L2 (hFm hz)), fun z hz => ?_⟩
  show P (uncayley (cayley 1 (L (F z)))) = E z
  rw [uncayley_cayley (L2 (hFm hz)), L3 _ (hFm hz)]
  show E (G (F z)) = E z
  rw [hGl hz]

lemma im_pos_of_norm_qexp {w : ℂ} (h : ‖qexp w‖ < 1) : 0 < w.im := by
  rw [norm_qexp, Real.exp_lt_one_iff] at h
  by_contra h1
  have := mul_nonneg (mul_pos two_pos Real.pi_pos).le (sub_nonneg.2 (not_lt.1 h1))
  linarith

lemma im_lt_of_norm_qexp {w : ℂ} {δ : ℝ} (h : Real.exp (-(2 * Real.pi * δ)) < ‖qexp w‖) : w.im < δ := by
  rw [norm_qexp, Real.exp_lt_exp] at h
  have h1 : 2 * Real.pi * w.im < 2 * Real.pi * δ := by linarith
  exact lt_of_mul_lt_mul_left h1 (by positivity)

/-- **A path that encloses nothing is trivial.** -/
theorem trivial_of_enclosing {Y K : Set ℂ} {P P₁ : ℂ → ℂ} {σ : ℝ → ℂ} (hP : Dom Y P) (hR : RingCov Y K P₁) (hK : IsCompact K) (hKc : IsPreconnected K) (hKf : IsPreconnected Kᶜ) (hnt : K.Nontrivial) (hKY : Disjoint K Y) (hσ : IsPath Y K K σ)
    {m : ℕ} {H : Fin m → Set ℂ} (hH : ∀ j, IsClosed (H j)) (hHc : ∀ j, IsPreconnected (H j)) (hHn : ∀ j, ¬ IsCompact (H j)) (hHK : ∀ j, Disjoint (H j) K) (hHσ : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∉ H j) (hcov : ∀ z ∉ Y, z ∈ K ∨ ∃ j, z ∈ H j) : Trivial Y K σ := by
  obtain ⟨E, φ, X⟩ := exists_exterior hK hKc hKf hnt
  have hKn := hnt.nonempty
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  have hHU : IsClosed (⋃ j, H j) := isClosed_iUnion_of_finite hH
  -- the points near `K` are not in the sets `H j`
  obtain ⟨ε₀, hε₀, hnear⟩ : ∃ ε > 0, ∀ z, infDist z K < ε → z ∉ ⋃ j, H j := by
    obtain ⟨ε, hε, h1⟩ := (disjoint_iUnion_right.2 fun j => (hHK j).symm : Disjoint K (⋃ j, H j)).exists_thickenings hK hHU
    exact ⟨ε, hε, fun z hz hzH => disjoint_left.1 h1 ((mem_thickening_iff_infDist_lt hKn).2 hz) (self_subset_thickening hε _ hzH)⟩
  obtain ⟨δ, hδ, hstrip⟩ := X.near ε₀ hε₀
  set O := upper ∩ E ⁻¹' (⋃ j, H j)ᶜ with hO
  have hconv : ∀ δ', IsPreconnected {w : ℂ | 0 < w.im ∧ w.im < δ'} := fun δ' => ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt δ')).isPreconnected
  have hstrO : {w : ℂ | 0 < w.im ∧ w.im < δ} ⊆ O := fun w hw => ⟨hw.1, hnear _ (hstrip w hw.1 hw.2)⟩
  set z₀ : ℂ := ((δ / 2 : ℝ) : ℂ) * I with hz₀
  have hz₀i : z₀.im = δ / 2 := by simp [hz₀]
  have hz₀s : z₀ ∈ {w : ℂ | 0 < w.im ∧ w.im < δ} := ⟨by rw [hz₀i]; linarith, by rw [hz₀i]; linarith⟩
  have hz₀O := hstrO hz₀s
  obtain ⟨hCo, hCs⟩ := isSimplyConnected_off X.holo.continuousOn (fun U hU hUo => X.isOpen_image hK.isClosed hUo hU) hH hHc hHn hz₀O
  set C := connectedComponentIn O z₀ with hC
  have hCO : C ⊆ O := connectedComponentIn_subset _ _
  have hstrC : {w : ℂ | 0 < w.im ∧ w.im < δ} ⊆ C := (hconv δ).subset_connectedComponentIn hz₀s hstrO
  have hCY : MapsTo E C Y := fun w hw => by
    by_contra h
    rcases hcov _ h with h1 | ⟨j, h1⟩
    · exact X.maps (hCO hw).1 h1
    · exact (hCO hw).2 (mem_iUnion.2 ⟨j, h1⟩)
  have hCn : C ≠ univ := fun e => by
    have h1 : (0 : ℂ) ∈ C := e ▸ mem_univ _
    have h2 : (0 : ℝ) < (0 : ℂ).im := (hCO h1).1
    simp at h2
  obtain ⟨Θ, T1, T2, T3⟩ := exists_lift_simply hP hCo hCs hCn ⟨z₀, mem_connectedComponentIn hz₀O⟩ (X.holo.mono fun w hw => (hCO hw).1) hCY
  -- the lift of the path to the exterior coordinate
  obtain ⟨-, -, σ', l, -, -, -, -⟩ := exists_hasMarks hP hR hR hσ
  have hQY := hP.cov.halfPlane.2.1
  have hQK : ∀ z ∈ upper, (P ∘ uncayley) z ∉ K := fun z hz h => disjoint_left.1 hKY h (hQY hz)
  have hsc : IsSimplyConnected upper := isSimplyConnected_of_convex (convex_halfSpace_im_gt 0) ⟨I, by simp [upper]⟩
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_log_of_isSimplyConnected isOpen_upper hsc (X.diff.comp hP.cov.halfPlane.1 hQK) fun z hz => (X.mem _ (hQK z hz)).2
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  set τ : ℝ → ℂ := fun t => Λ (σ' t) / (2 * Real.pi * I) with hτ
  have hτc : ContinuousOn τ (Ioo 0 1) := (hΛ.continuousOn.comp l.cont l.maps).div_const _
  have hσK : ∀ t ∈ Ioo (0 : ℝ) 1, σ t ∉ K := fun t ht h => disjoint_left.1 hKY h (hσ.maps ht)
  have hτq : ∀ t ∈ Ioo (0 : ℝ) 1, qexp (τ t) = φ (σ t) := fun t ht => by
    rw [qexp, hτ]
    show exp (2 * Real.pi * I * (Λ (σ' t) / (2 * Real.pi * I))) = _
    rw [mul_div_cancel₀ _ hpi, hΛe _ (l.maps ht)]
    show φ ((P ∘ uncayley) (σ' t)) = _
    rw [l.eq t ht]
  have hτu : ∀ t ∈ Ioo (0 : ℝ) 1, τ t ∈ upper := fun t ht => im_pos_of_norm_qexp (by rw [hτq t ht]; exact mem_ball_zero_iff.1 (X.mem _ (hσK t ht)).1)
  have hτE : ∀ t ∈ Ioo (0 : ℝ) 1, E (τ t) = σ t := fun t ht => X.right _ (hσK t ht) _ (hτu t ht) (hτq t ht)
  -- near its ends the imaginary part is small
  have hsmall : ∀ δ' > 0, (∀ᶠ t in 𝓝[>] (0 : ℝ), (τ t).im < δ') ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), (τ (1 - t)).im < δ' := fun δ' hδ' => by
    obtain ⟨ε, hε, h1⟩ := X.conv (Real.exp (-(2 * Real.pi * δ'))) (by rw [Real.exp_lt_one_iff]; have := mul_pos (mul_pos two_pos Real.pi_pos) hδ'; linarith)
    constructor
    · filter_upwards [hσ.first.eventually (gt_mem_nhds hε), hI] with t ht ht1
      exact im_lt_of_norm_qexp (by rw [hτq t ht1]; exact h1 _ (hσK t ht1) ht)
    · filter_upwards [hσ.last.eventually (gt_mem_nhds hε), hI] with t ht ht1
      exact im_lt_of_norm_qexp (by rw [hτq _ (mem_rev ht1)]; exact h1 _ (hσK _ (mem_rev ht1)) ht)
  have hτC : ∀ t ∈ Ioo (0 : ℝ) 1, τ t ∈ C := by
    obtain ⟨t₁, h1, h2⟩ := ((hsmall δ hδ).1.and hI).exists
    have h3 : τ t₁ ∈ C := hstrC ⟨hτu t₁ h2, h1⟩
    have h4 : τ '' Ioo 0 1 ⊆ C := by
      rw [hC, connectedComponentIn_eq h3]
      refine (isPreconnected_Ioo.image _ hτc).subset_connectedComponentIn ⟨t₁, h2, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨hτu t ht, fun h => ?_⟩
      rw [hτE t ht] at h
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hHσ j t ht hj
    exact fun t ht => h4 ⟨t, ht, rfl⟩
  have l' : IsLift P σ (Θ ∘ τ) := ⟨T1.comp hτc hτC, fun t ht => T2 (hτC t ht), fun t ht => (T3 _ (hτC t ht)).trans (hτE t ht)⟩
  obtain ⟨m', n', hm, hn, b1, b2⟩ := l'.exists_marks hP hR hR hσ
  -- its beginning and its end are in one collar
  obtain ⟨r, hr⟩ := hR.ring
  obtain ⟨θ₀, hθ₀, hsec⟩ := MLC.Waves.exists_sector hP.cov hR.cov hP.isOpen hP.conn hr
  have hsame : ∀ θ ∈ Ioc 0 θ₀, sector m' θ = sector n' θ := fun θ hθ => by
    obtain ⟨ε, hε, g1⟩ := hsec θ hθ
    obtain ⟨δ₁, hδ₁, h1⟩ := X.near ε hε
    set δ₂ := min δ δ₁ with hδ₂
    have hδ₂0 : 0 < δ₂ := lt_min hδ hδ₁
    have hsub : {w : ℂ | 0 < w.im ∧ w.im < δ₂} ⊆ C := fun w hw => hstrC ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
    have hne : ({w : ℂ | 0 < w.im ∧ w.im < δ₂}).Nonempty := ⟨((δ₂ / 2 : ℝ) : ℂ) * I, by
      have h2 : (((δ₂ / 2 : ℝ) : ℂ) * I).im = δ₂ / 2 := by simp
      show 0 < (((δ₂ / 2 : ℝ) : ℂ) * I).im ∧ (((δ₂ / 2 : ℝ) : ℂ) * I).im < δ₂
      rw [h2]; constructor <;> linarith⟩
    obtain ⟨q, -, -, g2⟩ := g1 (Θ '' {w : ℂ | 0 < w.im ∧ w.im < δ₂}) (by rintro _ ⟨w, hw, rfl⟩; exact T2 (hsub hw)) ((hconv δ₂).image _ (T1.mono hsub)) (hne.image _) (by
      rintro _ ⟨w, hw, rfl⟩
      rw [T3 w (hsub hw)]; exact h1 w hw.1 (hw.2.trans_le (min_le_right _ _)))
    obtain ⟨t, ⟨t1, t2⟩, t3⟩ := (((hsmall δ₂ hδ₂0).1.and (b1 θ hθ.1)).and hI).exists
    obtain ⟨u, ⟨u1, u2⟩, u3⟩ := (((hsmall δ₂ hδ₂0).2.and (b2 θ hθ.1)).and hI).exists
    exact (g2 m' hm ⟨_, ⟨τ t, ⟨hτu t t3, t1⟩, rfl⟩, t2⟩).trans (g2 n' hn ⟨_, ⟨τ (1 - u), ⟨hτu _ (mem_rev u3), u1⟩, rfl⟩, u2⟩).symm
  refine ⟨P, P₁, m', n', hP, hR, ⟨_, l', hm, hn, b1, b2⟩, fun ζ => ⟨fun h θ hθ => ?_, fun h θ hθ => ?_⟩⟩
  · have h1 : min θ θ₀ ∈ Ioc 0 θ₀ := ⟨lt_min hθ hθ₀, min_le_right _ _⟩
    filter_upwards [h _ h1.1] with t ht
    rw [hsame _ h1] at ht; exact sector_mono n' (min_le_left _ _) ht
  · have h1 : min θ θ₀ ∈ Ioc 0 θ₀ := ⟨lt_min hθ hθ₀, min_le_right _ _⟩
    filter_upwards [h _ h1.1] with t ht
    rw [← hsame _ h1] at ht; exact sector_mono m' (min_le_left _ _) ht

/-- The closure of a path between holes adds only points of the holes at its ends. -/
lemma closure_path_disjoint {Y K A : Set ℂ} {σ : ℝ → ℂ} (hσ : IsPath Y K K σ) (hK : IsCompact K) (hKn : K.Nonempty) (hA : IsClosed A) (hAK : Disjoint A K) (hAY : Disjoint A Y) : Disjoint A (closure (σ '' Ioo 0 1)) := by
  obtain ⟨ε, hε, h1⟩ := hAK.symm.exists_thickenings hK hA
  have key : ∀ {τ : ℝ → ℂ}, Tendsto (fun t => infDist (τ t) K) (𝓝[>] 0) (𝓝 0) → ∃ a ∈ Ioo (0 : ℝ) (1 / 2), ∀ t ∈ Ioo 0 a, infDist (τ t) K < ε / 2 := fun {τ} h => by
    obtain ⟨u, hu, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h.eventually (gt_mem_nhds (half_pos hε)))
    have hu' : 0 < u := hu
    exact ⟨min u (1 / 4), ⟨lt_min hu' (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, fun t ht => h2 ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
  obtain ⟨a, ha, ha1⟩ := key hσ.first
  obtain ⟨b, hb, hb1⟩ := key hσ.last
  have hsub : σ '' Ioo 0 1 ⊆ σ '' Icc a (1 - b) ∪ {z | infDist z K ≤ ε / 2} := by
    rintro _ ⟨t, ht, rfl⟩
    rcases lt_or_ge t a with h2 | h2
    · exact .inr (ha1 t ⟨ht.1, h2⟩).le
    rcases lt_or_ge (1 - b) t with h3 | h3
    · have := hb1 (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rw [rev, sub_sub_cancel] at this
      exact .inr this.le
    · exact .inl ⟨t, ⟨h2, h3⟩, rfl⟩
  have hI : Icc a (1 - b) ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt (by linarith [hb.1])⟩
  have hcl : IsClosed (σ '' Icc a (1 - b) ∪ {z | infDist z K ≤ ε / 2}) := (isCompact_Icc.image_of_continuousOn (hσ.cont.mono hI)).isClosed.union (isClosed_le (continuous_infDist_pt _) continuous_const)
  refine disjoint_left.2 fun z hz hz' => ?_
  rcases closure_minimal hsub hcl hz' with ⟨t, ht, rfl⟩ | h2
  · exact disjoint_left.1 hAY hz (hσ.maps (hI ht))
  · have h3 : infDist z K ≤ ε / 2 := h2
    exact disjoint_left.1 h1 ((mem_thickening_iff_infDist_lt hKn).2 (by linarith)) (self_subset_thickening hε _ hz)

/-- **Small paths from a bush to itself are trivial**, if the loops of the bush around the others are not small. -/
theorem trivial_of_small {k : ℕ} {Y E₀ : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ} {P : ℂ → ℂ} (H : HoledDomain Y E₀ K z₀ Pa) (hE₀ : IsClosed E₀) (hP : Dom Y P) {i : Fin k} (hnt : (K i).Nontrivial)
    (hloop : ∀ (T : Set ℂ) (j : Fin k), IsCompact T → Disjoint (K j) (K i ∪ T) → Disjoint (K j) (Tiles.outer (K i ∪ T)) → diam (K i) ≤ k * diam T) {σ : ℝ → ℂ} (hσ : IsPath Y (K i) (K i) σ) (hs : k * diam (σ '' Ioo 0 1) < diam (K i)) : Trivial Y (K i) σ := by
  classical
  have hKi := H.compact i
  have hσY : σ '' Ioo 0 1 ⊆ Y := by rintro _ ⟨t, ht, rfl⟩; exact hσ.maps ht
  have hb : Bornology.IsBounded (σ '' Ioo 0 1) := H.pieces.bounded.subset hσY
  set T := closure (σ '' Ioo 0 1) with hT
  have hTc : IsCompact T := isCompact_of_isClosed_isBounded isClosed_closure hb.closure
  have hKT := hKi.union hTc
  have hTd : ∀ j, j ≠ i → Disjoint (K j) (K i ∪ T) := fun j hj => (H.disj j i hj).union_right (closure_path_disjoint hσ hKi hnt.nonempty (H.compact j).isClosed (H.disj j i hj) (H.off j))
  have hTE : Disjoint E₀ (K i ∪ T) := (H.pieces.offK i).union_right (closure_path_disjoint hσ hKi hnt.nonempty hE₀ (H.pieces.offK i) H.pieces.offY)
  set U := Tiles.outer (K i ∪ T) with hU
  have hUo : IsOpen U := isOpen_outer hKT
  have hUc : IsPreconnected U := isPreconnected_outer hKT
  have hUd : ∀ {A : Set ℂ}, A ⊆ U → Disjoint A (K i ∪ T) := fun {A} h => disjoint_left.2 fun z hz => outer_subset _ (h hz)
  -- the other bushes are in the outer component
  have hKU : ∀ j, j ≠ i → K j ⊆ U := fun j hj => by
    have h1 : ¬ Disjoint (K j) U := fun h => absurd (hloop T j hTc (hTd j hj) h) (not_le.2 (by rw [hT, diam_closure]; exact hs))
    obtain ⟨y, hy, hyU⟩ := not_disjoint_iff.1 h1
    rw [hU, ← outer_eq hKT hyU]
    exact (H.pieces.conn j).subset_connectedComponentIn hy (subset_compl_iff_disjoint_right.2 (hTd j hj))
  -- the points far away
  obtain ⟨R, hR⟩ := hKT.isBounded.subset_closedBall 0
  set R' := max R 0 with hR'
  have hR'0 : 0 ≤ R' := le_max_right _ _
  set Far : Set ℂ := closure (closedBall (0 : ℂ) (R' + 1))ᶜ with hFar
  have hFarc : IsPreconnected Far := (TauCeti.isPathConnected_compl_closedBall (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) 0 (R' + 1)).isConnected.isPreconnected.closure
  have hFarn : ∀ z ∈ Far, R' + 1 ≤ ‖z‖ := fun z hz => by
    have h1 : (closedBall (0 : ℂ) (R' + 1))ᶜ ⊆ {z | R' + 1 ≤ ‖z‖} := fun z hz => by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz; exact hz.le
    exact closure_minimal h1 (isClosed_le continuous_const continuous_norm) hz
  have hFarU : Far ⊆ U := fun z hz => mem_outer_of_far hR (by have := hFarn z hz; have := le_max_left R 0; linarith)
  set q : ℂ := ((R' + 2 : ℝ) : ℂ) with hq
  have hqn : ‖q‖ = R' + 2 := by rw [hq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hqF : q ∈ Far := subset_closure (by rw [mem_compl_iff, mem_closedBall_zero_iff, hqn]; linarith)
  have hFarb : ¬ Bornology.IsBounded Far := fun h => by
    obtain ⟨R₁, hR₁⟩ := h.subset_closedBall 0
    have h1 : (((max R' R₁ + 2 : ℝ)) : ℂ) ∈ Far := subset_closure (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by have := le_max_left R' R₁; linarith)]
      have := le_max_left R' R₁; linarith)
    have h2 := mem_closedBall_zero_iff.1 (hR₁ h1)
    rw [Complex.norm_real, Real.norm_of_nonneg (by have := le_max_left R' R₁; linarith)] at h2
    have := le_max_right R' R₁; linarith
  have hlink : ∀ j, ∃ W : Set ℂ, j ≠ i → IsCompact W ∧ IsPreconnected W ∧ K j ⊆ W ∧ q ∈ W ∧ W ⊆ U := fun j => by
    by_cases hj : j = i
    · exact ⟨∅, fun h => absurd hj h⟩
    obtain ⟨W, h1, h2, h3, h4, h5⟩ := exists_compact_link hUo hUc (H.compact j) (isCompact_singleton (x := q)) (H.pieces.conn j) isPreconnected_singleton (H.nonempty j) (singleton_nonempty q) (hKU j hj) (singleton_subset_iff.2 (hFarU hqF))
    exact ⟨W, fun _ => ⟨h1, h2, h3, h4 rfl, h5⟩⟩
  choose W hW using hlink
  have hE₀n : ¬ IsCompact E₀ := fun h => by
    have h1 : (univ : Set ℂ) ⊆ Y ∪ (E₀ ∪ ⋃ j, K j) := fun z _ => by
      by_cases hz : z ∈ Y
      · exact .inl hz
      · rcases H.pieces.cover z hz with h2 | ⟨j, h2⟩
        exacts [.inr (.inl h2), .inr (.inr (mem_iUnion.2 ⟨j, h2⟩))]
    exact NormedSpace.unbounded_univ ℝ ℂ ((H.pieces.bounded.union (h.isBounded.union (isCompact_iUnion H.compact).isBounded)).subset h1)
  set F : Fin k → Set ℂ := fun j => if j = i then E₀ else W j ∪ Far with hF
  have hFi : ∀ j, (F j = E₀) ∨ (j ≠ i ∧ F j = W j ∪ Far) := fun j => by
    by_cases hj : j = i
    · left; simp [hF, hj]
    · right; exact ⟨hj, by simp [hF, hj]⟩
  have hFd : ∀ j, Disjoint (F j) (K i ∪ T) := fun j => by
    rcases hFi j with h | ⟨hj, h⟩ <;> rw [h]
    · exact hTE
    · exact hUd (union_subset (hW j hj).2.2.2.2 hFarU)
  refine trivial_of_enclosing (H := F) hP (H.ringCov i) hKi (H.pieces.conn i) (H.pieces.full i) hnt (H.off i) hσ (fun j => ?_) (fun j => ?_) (fun j => ?_) (fun j => (hFd j).mono_right subset_union_left) (fun j t ht h => disjoint_left.1 (hFd j) h (.inr (subset_closure ⟨t, ht, rfl⟩))) fun z hz => ?_
  · rcases hFi j with h | ⟨hj, h⟩ <;> rw [h]
    exacts [hE₀, (hW j hj).1.isClosed.union isClosed_closure]
  · rcases hFi j with h | ⟨hj, h⟩ <;> rw [h]
    exacts [H.pieces.outer, (hW j hj).2.1.union q (hW j hj).2.2.2.1 hqF hFarc]
  · rcases hFi j with h | ⟨hj, h⟩ <;> rw [h]
    exacts [hE₀n, fun h1 => hFarb (h1.isBounded.subset subset_union_right)]
  · rcases H.pieces.cover z hz with h | ⟨j, h⟩
    · exact .inr ⟨i, by simp only [hF, ite_true]; exact h⟩
    · by_cases hj : j = i
      · left; rw [← hj]; exact h
      · exact .inr ⟨j, by simp only [hF, hj, ite_false]; exact .inl ((hW j hj).2.2.1 h)⟩

end

end MLC.Waves
