import MlcUnconditional.HoleMarks
import MlcUnconditional.PlanarLoops

/-!
# Polar charts at a hole

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

In the coordinate in which a mark is `(0, ∞)`, the perpendiculars that end on it are the half circles around `0`. `PolarChart Q A B ρ ρ'` collects what is used of two disjoint sets `A`, `B` in the surface (two perpendiculars) with the radii `ρ`, `ρ'`.

* `PolarChart.exists_gap`: factors `l > 1` with `Q (l z) = Q z` are bounded away from `1`.
* **`PolarChart.next_above`**, **`PolarChart.next_below`**: next to the half circle of radius `ρ` over `A` there is, on both sides, a half circle over `B`, and the part of the ring between them in the right quadrant is free of `A ∪ B`.
* `PolarChart.free_side`: next to a compact part of a half circle there is a free polar rectangle on both sides.
* **`eq_of_connected`**: a connected set in the half plane over a simply connected part of the surface contains no two different points with the same image.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

/-- `Q` is invariant under the dilation by `l`. -/
def Dil (Q : ℂ → ℂ) (l : ℝ) : Prop := 0 < l ∧ ∀ v ∈ upper, Q (l * v) = Q v

variable {Q : ℂ → ℂ} {A B : Set ℂ} {ρ ρ' l l' : ℝ}

lemma Dil.mul (h : Dil Q l) (h' : Dil Q l') : Dil Q (l * l') := ⟨mul_pos h.1 h'.1, fun v hv => by
  rw [ofReal_mul, mul_assoc, h.2 _ (mul_mem_upper h'.1 hv), h'.2 v hv]⟩

lemma Dil.inv (h : Dil Q l) : Dil Q l⁻¹ := ⟨inv_pos.2 h.1, fun v hv => by
  have h1 := h.2 _ (mul_mem_upper (inv_pos.2 h.1) hv)
  have h2 : (l : ℂ) ≠ 0 := by exact_mod_cast h.1.ne'
  rw [← h1]; congr 1
  rw [ofReal_inv, mul_inv_cancel_left₀ h2]⟩

lemma Dil.pow (h : Dil Q l) (n : ℕ) : Dil Q (l ^ n) := by
  induction n with
  | zero => exact ⟨by simp, fun v _ => by simp⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

/-- Two disjoint sets in the surface, seen from a hole. -/
structure PolarChart (Q : ℂ → ℂ) (A B : Set ℂ) (ρ ρ' : ℝ) : Prop where
  holo : DifferentiableOn ℂ Q upper
  ne : ∀ v ∈ upper, deriv Q v ≠ 0
  pos : 0 < ρ
  pos' : 0 < ρ'
  disj : Disjoint A B
  arc : ∀ v ∈ upper, ‖v‖ = ρ → Q v ∈ A
  arc' : ∀ v ∈ upper, ‖v‖ = ρ' → Q v ∈ B
  land : ∀ v ∈ upper, 0 < v.re → Q v ∈ A → ∃ l, Dil Q l ∧ ‖v‖ = l * ρ
  land' : ∀ v ∈ upper, 0 < v.re → Q v ∈ B → ∃ l, Dil Q l ∧ ‖v‖ = l * ρ'
  dil : ∃ l, 1 < l ∧ Dil Q l
  isolated : ∀ v ∈ upper, ‖v‖ = ρ → ∀ᶠ u in 𝓝 v, u ∈ upper → Q u ∈ A ∪ B → ‖u‖ = ρ
  isolated' : ∀ v ∈ upper, ‖v‖ = ρ' → ∀ᶠ u in 𝓝 v, u ∈ upper → Q u ∈ A ∪ B → ‖u‖ = ρ'

/-- Local injectivity. -/
lemma eventually_inj (hQ : DifferentiableOn ℂ Q upper) (hd : ∀ v ∈ upper, deriv Q v ≠ 0) {v : ℂ} (hv : v ∈ upper) : ∃ O ∈ 𝓝 v, InjOn Q O := by
  have h2 := ((hQ.analyticOnNhd isOpen_upper) v hv).hasStrictDerivAt.eventually_left_inverse (hd v hv)
  refine ⟨_, h2, fun x hx y hy e => ?_⟩
  rw [← (show _ = x from hx), ← (show _ = y from hy), e]

namespace PolarChart

/-- The same for the two sets in the other order. -/
lemma swap (h : PolarChart Q A B ρ ρ') : PolarChart Q B A ρ' ρ :=
  ⟨h.holo, h.ne, h.pos', h.pos, h.disj.symm, h.arc', h.arc, h.land', h.land, h.dil, by rw [union_comm]; exact h.isolated', by rw [union_comm]; exact h.isolated⟩

/-- The dilations are bounded away from `1`. -/
lemma exists_gap (h : PolarChart Q A B ρ ρ') : ∃ δ > 1, ∀ l, Dil Q l → 1 < l → δ ≤ l := by
  obtain ⟨O, hO, hinj⟩ := eventually_inj h.holo h.ne I_mem_upper
  have hc : Continuous fun t : ℝ => (t : ℂ) * I := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 (1 : ℝ), ((t : ℝ) : ℂ) * I ∈ O := hc.continuousAt.eventually (by simpa using hO)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨1 + ε, by linarith, fun l hl hl1 => ?_⟩
  by_contra hlt
  have h2 : (l : ℂ) * I ∈ O := hb l (by rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  have h3 := hinj h2 (mem_of_mem_nhds hO) (hl.2 I I_mem_upper)
  have h4 := congrArg im h3
  simp at h4
  linarith

/-- **The next half circle outside.** -/
theorem next_above (h : PolarChart Q A B ρ ρ') : ∃ l, Dil Q l ∧ ρ < l * ρ' ∧ ∀ v ∈ upper, 0 < v.re → ρ < ‖v‖ → ‖v‖ < l * ρ' → Q v ∉ A ∪ B := by
  obtain ⟨δ, hδ, hgap⟩ := h.exists_gap
  obtain ⟨l₀, hl₀, hd₀⟩ := h.dil
  set S : Set ℝ := {l | Dil Q l ∧ ρ < l * ρ'} with hS
  have hne : S.Nonempty := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ρ / ρ') hl₀
    exact ⟨_, hd₀.pow n, (div_lt_iff₀ h.pos').1 hn⟩
  have hbd : ∀ l ∈ S, ρ / ρ' ≤ l := fun l hl => ((div_lt_iff₀ h.pos').2 hl.2).le
  have hm : 0 < sInf S := (div_pos h.pos h.pos').trans_le (le_csInf hne hbd)
  obtain ⟨l₁, hl₁, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S * δ by nlinarith)
  -- `l₁` is the smallest one
  have hmin : ∀ l ∈ S, l₁ ≤ l := by
    intro l hl
    by_contra hlt'
    push Not at hlt'
    have h1 := hgap (l₁ * l⁻¹) (hl₁.1.mul hl.1.inv) (by rw [← div_eq_mul_inv, one_lt_div hl.1.1]; exact hlt')
    rw [← div_eq_mul_inv, le_div_iff₀ hl.1.1] at h1
    have h2 : sInf S ≤ l := csInf_le ⟨_, hbd⟩ hl
    have h3 : sInf S * δ ≤ δ * l := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  refine ⟨l₁, hl₁.1, hl₁.2, fun v hv hvr h1 h2 hAB => ?_⟩
  rcases hAB with hA | hB
  · obtain ⟨k, hk, e⟩ := h.land v hv hvr hA
    rw [e] at h1 h2
    have hk1 : 1 < k := by
      by_contra h3
      have := mul_le_mul_of_nonneg_right (not_lt.1 h3) h.pos.le
      linarith
    have h4 : l₁ * k⁻¹ ∈ S := ⟨hl₁.1.mul hk.inv, by
      have h5 : l₁ * k⁻¹ * ρ' = l₁ * ρ' / k := by field_simp
      rw [h5, lt_div_iff₀ hk.1]; linarith⟩
    have h5 := hmin _ h4
    rw [← div_eq_mul_inv, le_div_iff₀ hk.1] at h5
    nlinarith [hl₁.1.1]
  · obtain ⟨k, hk, e⟩ := h.land' v hv hvr hB
    rw [e] at h1 h2
    have h3 := hmin k ⟨hk, h1⟩
    have := mul_le_mul_of_nonneg_right h3 h.pos'.le
    linarith

/-- **The next half circle inside.** -/
theorem next_below (h : PolarChart Q A B ρ ρ') : ∃ l, Dil Q l ∧ l * ρ' < ρ ∧ ∀ v ∈ upper, 0 < v.re → l * ρ' < ‖v‖ → ‖v‖ < ρ → Q v ∉ A ∪ B := by
  obtain ⟨δ, hδ, hgap⟩ := h.exists_gap
  obtain ⟨l₀, hl₀, hd₀⟩ := h.dil
  -- the inverse factors
  set S : Set ℝ := {l | Dil Q l ∧ ρ' < l * ρ} with hS
  have hne : S.Nonempty := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (ρ' / ρ) hl₀
    exact ⟨_, hd₀.pow n, (div_lt_iff₀ h.pos).1 hn⟩
  have hbd : ∀ l ∈ S, ρ' / ρ ≤ l := fun l hl => ((div_lt_iff₀ h.pos).2 hl.2).le
  have hm : 0 < sInf S := (div_pos h.pos' h.pos).trans_le (le_csInf hne hbd)
  obtain ⟨l₁, hl₁, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S * δ by nlinarith)
  have hmin : ∀ l ∈ S, l₁ ≤ l := by
    intro l hl
    by_contra hlt'
    push Not at hlt'
    have h1 := hgap (l₁ * l⁻¹) (hl₁.1.mul hl.1.inv) (by rw [← div_eq_mul_inv, one_lt_div hl.1.1]; exact hlt')
    rw [← div_eq_mul_inv, le_div_iff₀ hl.1.1] at h1
    have h2 : sInf S ≤ l := csInf_le ⟨_, hbd⟩ hl
    have h3 : sInf S * δ ≤ δ * l := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  have hl0 := hl₁.1.1
  refine ⟨l₁⁻¹, hl₁.1.inv, by rw [inv_mul_lt_iff₀ hl0]; exact hl₁.2, fun v hv hvr h1 h2 hAB => ?_⟩
  rw [inv_mul_lt_iff₀ hl0] at h1
  rcases hAB with hA | hB
  · obtain ⟨k, hk, e⟩ := h.land v hv hvr hA
    rw [e] at h1 h2
    have hk1 : k < 1 := by
      by_contra h3
      have := mul_le_mul_of_nonneg_right (not_lt.1 h3) h.pos.le
      linarith
    have h5 := hmin (l₁ * k) ⟨hl₁.1.mul hk, by linarith⟩
    nlinarith
  · obtain ⟨k, hk, e⟩ := h.land' v hv hvr hB
    rw [e] at h1 h2
    have hk0 := hk.1
    have h3 := hmin k⁻¹ ⟨hk.inv, by rw [lt_inv_mul_iff₀ hk0]; exact h2⟩
    have h4 : l₁ * k ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h3 hk0.le
      rwa [inv_mul_cancel₀ hk0.ne'] at this
    have := mul_le_mul_of_nonneg_right h4 h.pos'.le
    linarith

/-- The point with polar coordinates. -/
def pt (r θ : ℝ) : ℂ := r * exp (θ * I)

lemma continuous_pt : Continuous fun p : ℝ × ℝ => pt p.1 p.2 := by unfold pt; fun_prop

lemma pt_mem {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioo 0 Real.pi) : pt r θ ∈ upper := by
  change 0 < (pt r θ).im
  rw [pt, im_ofReal_mul, exp_ofReal_mul_I_im]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)

lemma norm_pt {r θ : ℝ} (hr : 0 < r) : ‖pt r θ‖ = r := by
  rw [pt, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_pos hr]

/-- **A free polar rectangle on both sides of a compact part of a half circle.** -/
theorem free_side (h : PolarChart Q A B ρ ρ') {θ₀ θ₁ : ℝ} (h0 : 0 < θ₀) (h1 : θ₁ < Real.pi) : ∃ ε > 0, ε < ρ ∧ ∀ r, |r - ρ| < ε → r ≠ ρ → ∀ θ ∈ Icc θ₀ θ₁, Q (pt r θ) ∉ A ∪ B := by
  have hev : ∀ θ ∈ Icc θ₀ θ₁, ∀ᶠ p in 𝓝 ((ρ, θ) : ℝ × ℝ), pt p.1 p.2 ∈ upper → Q (pt p.1 p.2) ∈ A ∪ B → ‖pt p.1 p.2‖ = ρ := by
    intro θ hθ
    have hθ' : θ ∈ Ioo 0 Real.pi := ⟨h0.trans_le hθ.1, hθ.2.trans_lt h1⟩
    exact (continuous_pt.continuousAt (x := (ρ, θ))).eventually (h.isolated _ (pt_mem h.pos hθ') (norm_pt h.pos))
  have h2 : ∀ᶠ r in 𝓝 ρ, ∀ θ ∈ Icc θ₀ θ₁, pt r θ ∈ upper → Q (pt r θ) ∈ A ∪ B → ‖pt r θ‖ = ρ :=
    isCompact_Icc.eventually_forall_of_forall_eventually hev
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨min ε (ρ / 2), lt_min hε (half_pos h.pos), (min_le_right _ _).trans_lt (by linarith [h.pos]), fun r hr hne θ hθ hAB => hne ?_⟩
  have hr0 : 0 < r := by
    have := (abs_lt.1 (hr.trans_le (min_le_right _ _))).1; linarith [h.pos]
  have h4 := h3 r (by rw [mem_ball, Real.dist_eq]; exact hr.trans_le (min_le_left _ _)) θ hθ (pt_mem hr0 ⟨h0.trans_le hθ.1, hθ.2.trans_lt h1⟩) hAB
  rwa [norm_pt hr0] at h4

/-- The second radius can be multiplied by a dilation. -/
lemma scale (h : PolarChart Q A B ρ ρ') (hl : Dil Q l) : PolarChart Q A B ρ (l * ρ') := by
  have hl0 := hl.1
  have hlc : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
  have hn : ∀ v : ℂ, ‖((l⁻¹ : ℝ) : ℂ) * v‖ = l⁻¹ * ‖v‖ := fun v => by rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hl0)]
  have hr : ∀ v : ℂ, ‖v‖ = l * ρ' ↔ ‖((l⁻¹ : ℝ) : ℂ) * v‖ = ρ' := fun v => by rw [hn, inv_mul_eq_iff_eq_mul₀ hl0.ne']
  refine ⟨h.holo, h.ne, h.pos, mul_pos hl0 h.pos', h.disj, h.arc, fun v hv e => ?_, h.land, fun v hv hvr hB => ?_, h.dil, h.isolated, fun v hv e => ?_⟩
  · rw [← hl.inv.2 v hv]; exact h.arc' _ (mul_mem_upper (inv_pos.2 hl0) hv) ((hr v).1 e)
  · obtain ⟨k, hk, e⟩ := h.land' v hv hvr hB
    exact ⟨k * l⁻¹, hk.mul hl.inv, by rw [e]; field_simp⟩
  · have hc : Continuous fun u : ℂ => ((l⁻¹ : ℝ) : ℂ) * u := by fun_prop
    have h1 := hc.continuousAt.eventually (h.isolated' _ (mul_mem_upper (inv_pos.2 hl0) hv) ((hr v).1 e))
    filter_upwards [h1] with u hu huu hAB
    exact (hr u).2 (hu (mul_mem_upper (inv_pos.2 hl0) huu) (by rw [hl.inv.2 u huu]; exact hAB))

end PolarChart

/-- A component of the complement of a compact connected set that is bounded is simply connected. -/
lemma isSimplyConnected_component {C : Set ℂ} (hC : IsCompact C) (hCc : IsPreconnected C) (hCne : C.Nonempty) {y : ℂ} (hy : y ∉ C) (hb : Bornology.IsBounded (connectedComponentIn Cᶜ y)) : IsSimplyConnected (connectedComponentIn Cᶜ y) := by
  set D := connectedComponentIn Cᶜ y with hD
  have hDo : IsOpen D := hC.isClosed.isOpen_compl.connectedComponentIn
  refine TauCeti.isSimplyConnected_of_filledHull_subset hDo ⟨⟨y, mem_connectedComponentIn hy⟩, isPreconnected_connectedComponentIn⟩ fun z hz => ?_
  by_contra hzD
  -- the complement of `D` is connected and unbounded
  have hconn : IsPreconnected Dᶜ := by
    obtain ⟨c, hc⟩ := hCne
    have hcD : c ∈ Dᶜ := fun h => connectedComponentIn_subset _ _ h hc
    refine isPreconnected_of_forall c fun w hw => ?_
    by_cases hwC : w ∈ C
    · exact ⟨C, fun v hv h => connectedComponentIn_subset _ _ h hv, hc, hwC, hCc⟩
    · refine ⟨connectedComponentIn Cᶜ w ∪ C, ?_, .inr hc, .inl (mem_connectedComponentIn hwC), Plane.isPreconnected_union_component hC.isClosed ⟨c, hc⟩ hCc hwC⟩
      rintro v (hv | hv) hvD
      · apply hw
        rw [hD, connectedComponentIn_eq hvD, ← connectedComponentIn_eq hv]
        exact mem_connectedComponentIn hwC
      · exact connectedComponentIn_subset _ _ hvD hv
  rw [TauCeti.mem_filledHull_iff] at hz
  have h1 : Dᶜ ⊆ connectedComponentIn Dᶜ z := hconn.subset_connectedComponentIn hzD Subset.rfl
  have h2 : Bornology.IsBounded (univ : Set ℂ) := by
    rw [← union_compl_self D]; exact hb.union (hz.subset h1)
  exact NormedSpace.unbounded_univ ℝ ℂ h2

/-- **A connected set over a simply connected part of the surface** contains no two different points with the same image. -/
theorem eq_of_connected {P₀ : ℂ → ℂ} {Y D F : Set ℂ} (hP : IsDiscCov P₀ (ball 0 1) Y) (hY : IsOpen Y) (hDo : IsOpen D) (hDs : IsSimplyConnected D) (hDY : D ⊆ Y) (hF : IsPreconnected F) (hFu : F ⊆ upper) (hFD : ∀ v ∈ F, (P₀ ∘ uncayley) v ∈ D) {v w : ℂ} (hv : v ∈ F) (hw : w ∈ F) (e : (P₀ ∘ uncayley) v = (P₀ ∘ uncayley) w) : v = w := by
  classical
  have hcov := hP.isCoveringMap hY
  have hsc : SimplyConnectedSpace D := hDs
  have hlpc : LocallyPathConnectedSpace D := hDo.locallyPathConnectedSpace
  -- the section over `D` through `v`
  obtain ⟨s, ⟨hs1, hs2⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (⟨fun x : D => ⟨x, hDY x.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(D, Y)) ⟨_, hFD v hv⟩ ⟨uncayley v, uncayley_mem (hFu hv)⟩ (Subtype.ext rfl)
  -- two lifts on `F`
  have hFc : PreconnectedSpace F := isPreconnected_iff_preconnectedSpace.1 hF
  have huc : ContinuousOn uncayley upper := fun z hz => by
    have h2 : ContinuousAt (fun w : ℂ => (2 * I * w + 1) / (2 * I * w - 1)) z := by fun_prop (disch := exact uncayley_den hz)
    exact h2.continuousWithinAt
  have hQc : ContinuousOn (P₀ ∘ uncayley) upper := hP.halfPlane.1.continuousOn
  set f₁ : F → ball (0 : ℂ) 1 := fun z => ⟨uncayley z, uncayley_mem (hFu z.2)⟩ with hf₁
  set f₂ : F → ball (0 : ℂ) 1 := fun z => s ⟨(P₀ ∘ uncayley) z, hFD z z.2⟩ with hf₂
  have c1 : Continuous f₁ := (continuousOn_iff_continuous_domRestrict.1 (huc.mono hFu)).subtype_mk _
  have c2 : Continuous f₂ := s.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 (hQc.mono hFu)).subtype_mk _)
  have h3 : f₁ = f₂ := by
    refine hcov.eq_of_comp_eq c1 c2 (funext fun z => ?_) ⟨v, hv⟩ hs1.symm
    exact (congrFun hs2 ⟨(P₀ ∘ uncayley) z, hFD z z.2⟩).symm
  have h4 : f₁ ⟨v, hv⟩ = f₁ ⟨w, hw⟩ := by
    rw [h3]; simp only [hf₂]; congr 1; exact Subtype.ext e
  have h5 : uncayley v = uncayley w := congrArg Subtype.val h4
  rw [← cayley_uncayley (hFu hv), h5, cayley_uncayley (hFu hw)]

end

end MLC.Waves
