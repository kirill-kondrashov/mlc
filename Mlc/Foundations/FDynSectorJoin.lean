import Mlc.Foundations.FDynSideStable
import Mlc.Foundations.FDynRotationFixed

/-!
# Every point off two landing rays is joined to a sector

Let `ψ` be an inverse Böttcher coordinate of `f_c` and let the rays `θ₁ < θ₂ < θ₁ + 1` land together at `z`.
`rays_separate` says that the two sectors are not joined off `Γ`, the two rays and `z`. Here is the converse
half: **every point `x ∉ Γ` is joined off `Γ` to a point of one of the two sectors** (`exists_joinedOff_sector`),
and the points of one sector are joined to each other (`joinedOff_sector`). So `ℂ ∖ Γ` has exactly two
sides.

* `isClosed_rayGraph`: `Γ` is closed (its part below any potential is compact: the two rays completed by `z`);
* `exists_joinedOff_not_mem`: if `Γ` is closed and `Γ ∩ K ⊆ {z}` with `K` compact, every `x ∉ Γ` is joined
  off `Γ` to a point outside `K`. A component `C` of `ℂ ∖ Γ` inside `K` would have its frontier in `Γ ∩ K ⊆ {z}`,
  so `C` would be open and closed in the connected set `ℂ ∖ {z}`, hence all of it, which is unbounded.

No improvement on the literature.
-/

open Complex Filter Topology Metric Set
open scoped Real

local notation "𝕀" => unitInterval

namespace MLC.Quadratic

noncomputable section

variable {G : ℂ → ℝ} {ψ : ℂ → ℂ}

/-- The potential at the landing point of a ray is `0`. -/
lemma IsExtCoord.green_landing {θ : ℝ} {z : ℂ} (h : IsExtCoord G ψ)
    (hz : Tendsto (extRay ψ θ) (𝓝[>] 0) (𝓝 z)) : G z = 0 := by
  have h1 : Tendsto (fun s => G (extRay ψ θ s)) (𝓝[>] 0) (𝓝 (G z)) := (h.cont.tendsto z).comp hz
  have h2 : Tendsto (fun s : ℝ => G (extRay ψ θ s)) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (h.green_extRay θ hs).symm
  exact tendsto_nhds_unique h1 h2

/-- **The two rays and their landing point form a closed set.** -/
theorem IsExtCoord.isClosed_rayGraph (h : IsExtCoord G ψ) {θ₁ θ₂ : ℝ} {z : ℂ}
    (hz₁ : Tendsto (extRay ψ θ₁) (𝓝[>] 0) (𝓝 z)) (hz₂ : Tendsto (extRay ψ θ₂) (𝓝[>] 0) (𝓝 z)) :
    IsClosed (rayGraph ψ θ₁ θ₂ z) := by
  have hc₁ := h.continuousOn_rayG hz₁
  have hc₂ := h.continuousOn_rayG hz₂
  set Kt : ℝ → Set ℂ := fun t => rayG ψ z θ₁ '' Icc 0 t ∪ rayG ψ z θ₂ '' Icc 0 t with hKt
  have hKc : ∀ t, IsCompact (Kt t) := fun t =>
    (isCompact_Icc.image_of_continuousOn (hc₁.mono Icc_subset_Ici_self)).union
      (isCompact_Icc.image_of_continuousOn (hc₂.mono Icc_subset_Ici_self))
  have hsub : ∀ t, Kt t ⊆ rayGraph ψ θ₁ θ₂ z := by
    rintro t x (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · by_cases h0 : s = 0
      · left; rw [h0, rayG_zero]
      · right
        exact ⟨s, lt_of_le_of_ne hs.1 (Ne.symm h0), Or.inl (rayG_of_ne ψ z θ₁ h0)⟩
    · by_cases h0 : s = 0
      · left; rw [h0, rayG_zero]
      · right
        exact ⟨s, lt_of_le_of_ne hs.1 (Ne.symm h0), Or.inr (rayG_of_ne ψ z θ₂ h0)⟩
  have hsup : ∀ t, 0 < t → ∀ x ∈ rayGraph ψ θ₁ θ₂ z, G x < t → x ∈ Kt t := by
    intro t ht x hx hxt
    rcases hx with hx | ⟨s, hs, hx | hx⟩
    · left; exact ⟨0, ⟨le_rfl, ht.le⟩, by rw [rayG_zero, hx]⟩
    · have : s < t := by rwa [hx, h.green_extRay θ₁ hs] at hxt
      left; exact ⟨s, ⟨hs.le, this.le⟩, by rw [rayG_of_ne ψ z θ₁ hs.ne', hx]⟩
    · have : s < t := by rwa [hx, h.green_extRay θ₂ hs] at hxt
      right; exact ⟨s, ⟨hs.le, this.le⟩, by rw [rayG_of_ne ψ z θ₂ hs.ne', hx]⟩
  rw [← closure_subset_iff_isClosed]
  intro x hx
  set t : ℝ := max (G x) 0 + 1 with ht
  have ht0 : 0 < t := by linarith [le_max_right (G x) 0]
  have hxU : x ∈ {y : ℂ | G y < t} := by
    show G x < t; linarith [le_max_left (G x) 0]
  have hU : IsOpen {y : ℂ | G y < t} := isOpen_lt h.cont continuous_const
  have h1 : x ∈ closure ({y : ℂ | G y < t} ∩ rayGraph ψ θ₁ θ₂ z) := hU.inter_closure ⟨hxU, hx⟩
  have h2 : closure ({y : ℂ | G y < t} ∩ rayGraph ψ θ₁ θ₂ z) ⊆ Kt t :=
    closure_minimal (fun y hy => hsup t ht0 y hy.2 hy.1) (hKc t).isClosed
  exact hsub t (h2 h1)

/-! ## Components of the complement -/

/-- **A component of the complement of a closed set `Γ` with `Γ ∩ K` countable is not inside the compact `K`**:
every `x ∉ Γ` is joined off `Γ` to a point outside `K`. -/
theorem exists_joinedOff_not_mem_of_countable {Γ K : Set ℂ} (hΓ : IsClosed Γ) (hK : IsCompact K) {F : Set ℂ}
    (hF : F.Countable)
    (hΓK : Γ ∩ K ⊆ F) {x : ℂ} (hx : x ∉ Γ) : ∃ y : ℂ, y ∉ K ∧ JoinedOff Γ x y := by
  set C := connectedComponentIn Γᶜ x with hC
  have hCo : IsOpen C := hΓ.isOpen_compl.connectedComponentIn
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hxC : x ∈ C := mem_connectedComponentIn hx
  by_contra hcon
  push Not at hcon
  have hCK : ∀ y ∈ C, y ∈ K := by
    intro y hy
    by_contra hyK
    obtain ⟨γ, hγ⟩ := ((hCo.isConnected_iff_isPathConnected).1 ⟨⟨x, hxC⟩, hCp⟩).joinedIn x hxC y hy
    refine hcon y hyK ⟨γ.toContinuousMap, γ.source, γ.target, fun t => ?_⟩
    exact connectedComponentIn_subset _ _ (hγ t)
  -- the frontier of `C` lies in `Γ`
  have hfrΓ : frontier C ⊆ Γ := by
    intro y hy
    by_contra hyΓ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΓ.isOpen_compl y hyΓ
    obtain ⟨y', hyB, hyC⟩ := mem_closure_iff_nhds.1 hy.1 _ (ball_mem_nhds y hε)
    have h1 : ball y ε ⊆ connectedComponentIn Γᶜ y' :=
      isPreconnected_ball.subset_connectedComponentIn (by simpa [dist_comm] using hyB) hball
    have h2 : connectedComponentIn Γᶜ y' = C := connectedComponentIn_eq hyC |>.symm
    rw [h2] at h1
    exact hy.2 (hCo.interior_eq ▸ (isOpen_ball.subset_interior_iff.2 h1) (mem_ball_self hε))
  have hclK : closure C ⊆ K := closure_minimal hCK hK.isClosed
  have hfr : frontier C ⊆ F := fun y hy => hΓK ⟨hfrΓ hy, hclK hy.1⟩
  have hD : IsPreconnected (Fᶜ : Set ℂ) :=
    (hF.isConnected_compl_of_one_lt_rank (by simp)).isPreconnected
  have hcover : (Fᶜ : Set ℂ) ⊆ C ∪ (closure C)ᶜ := by
    intro y hy
    by_cases hyc : y ∈ closure C
    · left
      by_contra hyC
      exact hy (hfr ⟨hyc, by rwa [hCo.interior_eq]⟩)
    · right; exact hyc
  rcases hD.subset_or_subset hCo isClosed_closure.isOpen_compl
    (Set.disjoint_compl_right_iff_subset.2 subset_closure) hcover with h | h
  · -- `C ⊇ ℂ ∖ F` is unbounded, but `C ⊆ K`
    have hdense : closure ((Fᶜ : Set ℂ)) = univ := (hF.dense_compl ℝ).closure_eq
    have : (univ : Set ℂ) ⊆ K := by
      rw [← hdense]
      exact closure_minimal (fun y hy => hCK y (h hy)) hK.isClosed
    exact noncompact_univ ℂ (by
      have : K = univ := eq_univ_of_univ_subset this
      rw [← this]; exact hK)
  · -- `C ⊆ F`
    have hCz : C ⊆ F := by
      intro y hy
      by_contra hyz
      exact h hyz (subset_closure hy)
    have : C ⊆ interior F := hCo.subset_interior_iff.2 hCz
    rw [interior_eq_empty_iff_dense_compl.2 (hF.dense_compl ℝ)] at this
    exact this hxC

/-- The case of one common point, `Γ ∩ K ⊆ {z}`. -/
theorem exists_joinedOff_not_mem {Γ K : Set ℂ} (hΓ : IsClosed Γ) (hK : IsCompact K) {z : ℂ}
    (hΓK : Γ ∩ K ⊆ {z}) {x : ℂ} (hx : x ∉ Γ) : ∃ y : ℂ, y ∉ K ∧ JoinedOff Γ x y :=
  exists_joinedOff_not_mem_of_countable hΓ hK (countable_singleton z) hΓK hx

/-! ## Sectors -/

/-- **A point off the two rays and their landing point is joined to a point of one of the sectors.** -/
theorem IsInvBottcher.exists_joinedOff_sector {c : ℂ} (h : IsInvBottcher c ψ) {θ₁ θ₂ : ℝ}
    (h12 : θ₁ < θ₂) (h21 : θ₂ < θ₁ + 1) {z : ℂ}
    (hz₁ : Tendsto (extRay ψ θ₁) (𝓝[>] 0) (𝓝 z)) (hz₂ : Tendsto (extRay ψ θ₂) (𝓝[>] 0) (𝓝 z))
    {x : ℂ} (hx : x ∉ rayGraph ψ θ₁ θ₂ z) :
    ∃ φ s : ℝ, 0 < s ∧ ((θ₁ < φ ∧ φ < θ₂) ∨ (θ₂ < φ ∧ φ < θ₁ + 1)) ∧
      JoinedOff (rayGraph ψ θ₁ θ₂ z) x (extRay ψ φ s) := by
  have hcl := h.toExt.isClosed_rayGraph hz₁ hz₂
  have hΓK : rayGraph ψ θ₁ θ₂ z ∩ K c ⊆ {z} := by
    rintro y ⟨hy | ⟨s, hs, hy | hy⟩, hyK⟩
    · exact hy
    · exact absurd hyK (hy ▸ h.extRay_not_mem θ₁ hs)
    · exact absurd hyK (hy ▸ h.extRay_not_mem θ₂ hs)
  obtain ⟨y, hyK, hxy⟩ := exists_joinedOff_not_mem hcl (filled_julia_set_compact c) hΓK hx
  obtain ⟨u, hu, rfl⟩ := h.surj y hyK
  -- the point `ψ u` is on a ray
  set s : ℝ := Real.log ‖u‖ with hs
  have hs0 : 0 < s := Real.log_pos hu
  set φ' : ℝ := Complex.arg u / (2 * π) with hφ'
  have hu' : Complex.exp (((2 * π * φ' : ℝ) : ℂ) * I + (s : ℂ)) = u := by
    have h2 : (((2 * π * φ' : ℝ)) : ℂ) = (Complex.arg u : ℂ) := by
      rw [hφ']; push_cast; field_simp
    rw [h2, Complex.exp_add, ← Complex.ofReal_exp, hs, Real.exp_log (by linarith : 0 < ‖u‖),
      mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I u
  have hψu : ψ u = extRay ψ φ' s := by unfold extRay; rw [hu']
  -- reduce the angle to `[θ₁, θ₁ + 1)`
  set m : ℤ := ⌊φ' - θ₁⌋ with hm
  set φ : ℝ := φ' - m with hφ
  have hφ1 : θ₁ ≤ φ := by have := Int.floor_le (φ' - θ₁); rw [hφ]; linarith
  have hφ2 : φ < θ₁ + 1 := by have := Int.lt_floor_add_one (φ' - θ₁); rw [hφ]; linarith
  have hrep : extRay ψ φ s = ψ u := by
    rw [hψu, ← extRay_add_int ψ φ m s]; congr 1; rw [hφ]; ring
  have hyΓ : ψ u ∉ rayGraph ψ θ₁ θ₂ z := by
    intro hΓ
    obtain ⟨q, -, h1, hq⟩ := hxy
    exact hq 1 (h1 ▸ hΓ)
  refine ⟨φ, s, hs0, ?_, by rwa [← hrep] at hxy⟩
  rcases hφ1.eq_or_lt with e | e
  · exact absurd (Or.inr ⟨s, hs0, Or.inl (by rw [← hrep, e])⟩) hyΓ
  rcases lt_trichotomy φ θ₂ with e' | e' | e'
  · exact Or.inl ⟨e, e'⟩
  · exact absurd (Or.inr ⟨s, hs0, Or.inr (by rw [← hrep, e'])⟩) hyΓ
  · exact Or.inr ⟨e', hφ2⟩

/-- **The points of one sector are joined to each other off the rays.** -/
theorem IsExtCoord.joinedOff_sector (h : IsExtCoord G ψ) {θ₁ θ₂ : ℝ} {z : ℂ} (hGz : G z = 0) {a b : ℝ}
    (hab : ∀ ξ ∈ Ioo a b, ∀ m : ℤ, ξ ≠ θ₁ + m ∧ ξ ≠ θ₂ + m) {φ φ' s s' : ℝ} (hφ : φ ∈ Ioo a b)
    (hφ' : φ' ∈ Ioo a b) (hs : 0 < s) (hs' : 0 < s') :
    JoinedOff (rayGraph ψ θ₁ θ₂ z) (extRay ψ φ s) (extRay ψ φ' s') := by
  set D : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioi 0 with hD
  have hDc : IsPathConnected D :=
    ((convex_Ioo a b).prod (convex_Ioi 0)).isPathConnected ⟨(φ, s), hφ, hs⟩
  have hcont : ContinuousOn (fun p : ℝ × ℝ => extRay ψ p.1 p.2) D :=
    h.continuousOn_extRay2.mono (fun p hp => hp.2)
  have himg := hDc.image' hcont
  obtain ⟨γ, hγ⟩ := himg.joinedIn _ ⟨(φ, s), ⟨hφ, hs⟩, rfl⟩ _ ⟨(φ', s'), ⟨hφ', hs'⟩, rfl⟩
  refine ⟨γ.toContinuousMap, γ.source, γ.target, fun t => ?_⟩
  obtain ⟨⟨ξ, r⟩, ⟨hξ, hr⟩, hpt⟩ := hγ t
  show γ t ∉ _
  rw [← hpt]
  have hr' : 0 < r := hr
  rintro (hz | ⟨s'', hs'', hz | hz⟩)
  · have := h.green_extRay ξ hr'
    simp only at hz
    rw [hz, hGz] at this
    exact hr'.ne this
  · exact h.extRay_ne_of_angle hr' hs'' (fun m => (hab ξ hξ m).1) hz
  · exact h.extRay_ne_of_angle hr' hs'' (fun m => (hab ξ hξ m).2) hz

end

end MLC.Quadratic
