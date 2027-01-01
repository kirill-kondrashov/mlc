import MlcUnconditional.ContinuumRing

/-!
# The exterior of a continuum, covered by the half plane

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, primitive levels. No code of Kurik, no result of Jaswal.

* `Exterior K E φ`: `φ` maps the complement of `K` into the disc without `0`, and `E ζ` is the point with `φ (E ζ) = exp (2 π i ζ)`; so `E` covers the complement of `K` by the half plane, and small imaginary parts correspond to points near `K`.
* **`exists_exterior`**: it exists for every full continuum that is not a point.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Foundations MLC.Foundations.Riem MLC.Covering

noncomputable section

/-- The exponential coordinate of the half plane. -/
def qexp (w : ℂ) : ℂ := exp (2 * Real.pi * I * w)

lemma norm_qexp (w : ℂ) : ‖qexp w‖ = Real.exp (-(2 * Real.pi * w.im)) := by
  simp only [qexp, norm_exp]; congr 1; simp [mul_re, mul_im]

lemma qexp_ne_zero (w : ℂ) : qexp w ≠ 0 := exp_ne_zero _

lemma continuous_qexp : Continuous qexp := by unfold qexp; fun_prop

lemma qexp_mem {w : ℂ} (hw : w ∈ upper) : qexp w ∈ ball (0 : ℂ) 1 := by
  have hw' : 0 < w.im := hw
  rw [mem_ball_zero_iff, norm_qexp, Real.exp_lt_one_iff]
  have := mul_pos (mul_pos two_pos Real.pi_pos) hw'; linarith

lemma isOpenMap_qexp : IsOpenMap qexp := by
  have h : IsOpenMap fun w : ℂ => 2 * Real.pi * I * w := (Homeomorph.mulLeft₀ (2 * Real.pi * I : ℂ) (by simp [Real.pi_ne_zero])).isOpenMap
  exact isOpenMap_exp.comp h

/-- The exterior of `K` in the exponential coordinate. -/
structure Exterior (K : Set ℂ) (E φ : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ E upper
  maps : MapsTo E upper Kᶜ
  diff : DifferentiableOn ℂ φ Kᶜ
  mem : ∀ z ∉ K, φ z ∈ ball (0 : ℂ) 1 ∧ φ z ≠ 0
  left : ∀ w ∈ upper, φ (E w) = qexp w
  right : ∀ z ∉ K, ∀ w ∈ upper, qexp w = φ z → E w = z
  near : ∀ ε > 0, ∃ δ > 0, ∀ w ∈ upper, w.im < δ → infDist (E w) K < ε
  conv : ∀ r < 1, ∃ ε > 0, ∀ z ∉ K, infDist z K < ε → r < ‖φ z‖

/-- The map `E` is open. -/
lemma Exterior.isOpen_image {K : Set ℂ} {E φ : ℂ → ℂ} (h : Exterior K E φ) (hK : IsClosed K) {U : Set ℂ} (hU : IsOpen U) (hUu : U ⊆ upper) : IsOpen (E '' U) := by
  have e : E '' U = Kᶜ ∩ φ ⁻¹' (qexp '' U) := by
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨h.maps (hUu hw), w, hw, (h.left w (hUu hw)).symm⟩
    · rintro ⟨hz, w, hw, hwz⟩; exact ⟨w, hw, h.right z hz w (hUu hw) hwz⟩
  rw [e]; exact h.diff.continuousOn.isOpen_inter_preimage hK.isOpen_compl (isOpenMap_qexp U hU)

/-- Every point of the exterior is covered. -/
lemma Exterior.exists_eq {K : Set ℂ} {E φ : ℂ → ℂ} (h : Exterior K E φ) {z : ℂ} (hz : z ∉ K) : ∃ w ∈ upper, E w = z := by
  obtain ⟨h1, h2⟩ := h.mem z hz
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  set w : ℂ := log (φ z) / (2 * Real.pi * I) with hw
  have hq : qexp w = φ z := by rw [qexp, hw, mul_div_cancel₀ _ hpi, exp_log h2]
  have hwu : w ∈ upper := by
    show 0 < w.im
    have h3 := norm_qexp w
    rw [hq] at h3
    have h4 : ‖φ z‖ < 1 := mem_ball_zero_iff.1 h1
    rw [h3, Real.exp_lt_one_iff] at h4
    by_contra h5
    have := mul_nonneg (mul_pos two_pos Real.pi_pos).le (sub_nonneg.2 (not_lt.1 h5))
    linarith
  exact ⟨w, hwu, h.right z hz w hwu hq⟩

/-- **The exterior of a continuum.** -/
theorem exists_exterior {K : Set ℂ} (hK : IsCompact K) (hKc : IsPreconnected K) (hKf : IsPreconnected Kᶜ) (hnt : K.Nontrivial) : ∃ E φ, Exterior K E φ := by
  obtain ⟨a, ha, b, hb, hab⟩ := hnt
  have hKn : K.Nonempty := ⟨a, ha⟩
  -- the translated set
  set T : Set ℂ := (fun z => z - a) '' K with hT
  have hTm : ∀ v, v ∈ T ↔ a + v ∈ K := fun v => ⟨by rintro ⟨y, hy, rfl⟩; simpa using hy, fun h => ⟨a + v, h, by simp⟩⟩
  have hTc : IsCompact T := hK.image (by fun_prop)
  have hTp : IsPreconnected T := hKc.image _ (by fun_prop)
  have hTf : IsPreconnected Tᶜ := by
    have : Tᶜ = (fun z => z - a) '' Kᶜ := by
      ext v; rw [mem_compl_iff, hTm]
      exact ⟨fun h => ⟨a + v, h, by simp⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    rw [this]; exact hKf.image _ (by fun_prop)
  have h0T : (0 : ℂ) ∈ T := ⟨a, ha, sub_self a⟩
  have hΩo := isOpen_outside hTc
  have hbO : (b - a)⁻¹ ∉ outside T := by
    rintro (h | h)
    · exact hab (sub_eq_zero.1 (inv_eq_zero.1 h)).symm
    · rw [inv_inv, hTm] at h; exact h (by simpa using hb)
  obtain ⟨F, hF, hFi, hFim, hF0, -, G, hG, hGm, hGl, hGr⟩ := Riem.riemann_mapping hΩo (isSimplyConnected_outside hTc hTp hTf h0T) (fun h => hbO (h ▸ mem_univ _)) (zero_mem_outside T)
  have hG0 : G 0 = 0 := by have := hGl (zero_mem_outside T); rwa [hF0] at this
  have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hGne : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → G ζ ≠ 0 := fun ζ hζ h h' => h (by rw [← hGr hζ, h', hF0])
  have hGi : InjOn G (ball 0 1) := hGr.injOn
  -- the map to the complement of `K`
  set E : ℂ → ℂ := fun ζ => a + (G ζ)⁻¹ with hE
  have hEK : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → E ζ ∉ K := fun ζ hζ h => by
    have := (hGm hζ).resolve_left (hGne ζ hζ h); rwa [hTm] at this
  have hEd : DifferentiableOn ℂ E (ball 0 1 \ {0}) := (hG.mono sdiff_subset).inv (fun ζ hζ => hGne ζ hζ.1 hζ.2) |>.const_add a
  have hEi : ∀ ζ ∈ ball (0 : ℂ) 1, ∀ ξ ∈ ball (0 : ℂ) 1, E ζ = E ξ → ζ = ξ := fun ζ hζ ξ hξ h => hGi hζ hξ (inv_injective (add_left_cancel h))
  -- points of modulus near `1` go near `K`
  have hprop : ∀ ε > 0, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ ζ ∈ ball (0 : ℂ) 1, ρ < ‖ζ‖ → infDist (E ζ) K < ε := by
    intro ε hε
    set A : Set ℂ := {v | v = 0 ∨ ε ≤ infDist (a + v⁻¹) K} with hA
    have hAcl : IsClosed A := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro v hv
      have hv0 : v ≠ 0 := fun h => hv (.inl h)
      have hv1 : infDist (a + v⁻¹) K < ε := not_le.1 fun h => hv (.inr h)
      have hc : ContinuousAt (fun v : ℂ => infDist (a + v⁻¹) K) v := (continuous_infDist_pt K).continuousAt.comp (continuousAt_const.add (continuousAt_inv₀ hv0))
      filter_upwards [hc.eventually (gt_mem_nhds hv1), isOpen_ne.mem_nhds hv0] with w h1 h2 h3
      exact h3.elim h2 fun h => absurd h1 (not_lt.2 h)
    have hAb : A ⊆ closedBall 0 ε⁻¹ := by
      rintro v (rfl | hv)
      · exact mem_closedBall_self (by positivity)
      · rw [mem_closedBall_zero_iff]
        have h1 : infDist (a + v⁻¹) K ≤ ‖v‖⁻¹ := by
          have := infDist_le_dist_of_mem (x := a + v⁻¹) ha
          rwa [dist_eq_norm, add_sub_cancel_left, norm_inv] at this
        exact (le_inv_comm₀ hε (by
          by_contra h
          have : v = 0 := norm_eq_zero.1 (le_antisymm (not_lt.1 h) (norm_nonneg _))
          rw [this, norm_zero, inv_zero] at h1; rw [this, inv_zero, add_zero, infDist_zero_of_mem ha] at hv; linarith)).1 (hv.trans h1)
    have hAc : IsCompact A := (isCompact_closedBall 0 _).of_isClosed_subset hAcl hAb
    have hAO : A ⊆ outside T := by
      rintro v (h | h)
      · exact .inl h
      · right; rw [hTm]; intro h'; rw [infDist_zero_of_mem h'] at h; linarith
    obtain ⟨ζ₀, hζ₀, hmax⟩ := (hAc.image_of_continuousOn (hF.continuousOn.mono hAO)).exists_isMaxOn ⟨_, 0, .inl rfl, rfl⟩ continuous_norm.continuousOn
    have hζ₀1 : ‖ζ₀‖ < 1 := by
      obtain ⟨v, hv, rfl⟩ := hζ₀
      have : F v ∈ ball (0 : ℂ) 1 := hFim ▸ mem_image_of_mem F (hAO hv)
      exact mem_ball_zero_iff.1 this
    refine ⟨max ‖ζ₀‖ (1 / 2), by positivity, max_lt hζ₀1 (by norm_num), fun ζ hζ hlt => ?_⟩
    by_contra h
    have h1 : G ζ ∈ A := .inr (not_lt.1 h)
    have h2 : ‖F (G ζ)‖ ≤ ‖ζ₀‖ := hmax ⟨_, h1, rfl⟩
    rw [hGr hζ] at h2
    linarith [le_max_left ‖ζ₀‖ (1 / 2 : ℝ)]
  have hpi := Real.pi_pos
  -- the coordinate
  set φ : ℂ → ℂ := fun z => F (z - a)⁻¹ with hφ
  have hinO : ∀ z ∉ K, (z - a)⁻¹ ∈ outside T := fun z hz => .inr (by rw [inv_inv, hTm, add_sub_cancel]; exact hz)
  have hza : ∀ z ∉ K, z - a ≠ 0 := fun z hz h => hz (by rw [sub_eq_zero.1 h]; exact ha)
  have hEφ : ∀ z ∉ K, E (φ z) = z := fun z hz => by
    show a + (G (F (z - a)⁻¹))⁻¹ = z
    rw [hGl (hinO z hz), inv_inv, add_sub_cancel]
  have hφb : ∀ z ∉ K, φ z ∈ ball (0 : ℂ) 1 := fun z hz => hFim ▸ mem_image_of_mem F (hinO z hz)
  have hφ0 : ∀ z ∉ K, φ z ≠ 0 := fun z hz h => by
    have h1 : (z - a)⁻¹ = 0 := by rw [← hGl (hinO z hz), show F (z - a)⁻¹ = 0 from h, hG0]
    exact hza z hz (inv_eq_zero.1 h1)
  have hφE : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → φ (E ζ) = ζ := fun ζ hζ h0 => by
    show F (a + (G ζ)⁻¹ - a)⁻¹ = ζ
    rw [add_sub_cancel_left, inv_inv, hGr hζ]
  refine ⟨E ∘ qexp, φ, ?_, fun w hw => hEK _ (qexp_mem hw) (qexp_ne_zero w), ?_, fun z hz => ⟨hφb z hz, hφ0 z hz⟩, fun w hw => hφE _ (qexp_mem hw) (qexp_ne_zero w), fun z hz w hw h => by show E (qexp w) = z; rw [h, hEφ z hz], fun ε hε => ?_, fun r hr => ?_⟩
  · exact hEd.comp (by unfold qexp; fun_prop) fun w hw => ⟨qexp_mem hw, qexp_ne_zero w⟩
  · exact hF.comp ((differentiableOn_id.sub_const a).inv hza) hinO
  · obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hprop ε hε
    have hl := Real.log_neg hρ0 hρ1
    refine ⟨-Real.log ρ / (2 * Real.pi), div_pos (neg_pos.2 hl) (by positivity), fun w hw hwd => hρ _ (qexp_mem hw) ?_⟩
    rw [norm_qexp, ← Real.log_lt_iff_lt_exp hρ0]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 hwd; linarith
  · -- the points of small modulus are away from `K`
    set r' := max r 0 with hr'
    have hr'1 : r' < 1 := max_lt hr one_pos
    have hC : IsCompact (G '' closedBall 0 r') := (isCompact_closedBall 0 r').image_of_continuousOn (hG.continuousOn.mono (closedBall_subset_ball hr'1))
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
    set R' := max R 1 with hR'
    have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
    set A : Set ℂ := {z | R'⁻¹ ≤ ‖z - a‖} with hA
    have hAcl : IsClosed A := isClosed_le continuous_const (by fun_prop)
    have hinv : ContinuousOn (fun z : ℂ => (z - a)⁻¹) A := (continuousOn_id.sub continuousOn_const).inv₀ fun z hz h => by
      have h1 : R'⁻¹ ≤ ‖z - a‖ := hz
      rw [show z - a = 0 from h, norm_zero] at h1
      exact absurd h1 (not_le.2 (inv_pos.2 hR'0))
    have hS : IsCompact (cthickening 1 K ∩ (A ∩ (fun z : ℂ => (z - a)⁻¹) ⁻¹' (G '' closedBall 0 r'))) := hK.cthickening.inter_right (hinv.preimage_isClosed_of_isClosed hAcl hC.isClosed)
    have hSK : Disjoint (cthickening 1 K ∩ (A ∩ (fun z : ℂ => (z - a)⁻¹) ⁻¹' (G '' closedBall 0 r'))) K := by
      refine disjoint_left.2 ?_
      rintro z ⟨-, hA', ζ, hζ, hζz⟩ hzK
      have h1 : G ζ ∈ outside T := hGm (closedBall_subset_ball hr'1 hζ)
      rw [hζz] at h1
      rcases h1 with h1 | h1
      · have h2 : z = a := sub_eq_zero.1 (inv_eq_zero.1 h1)
        have h4 : R'⁻¹ ≤ ‖z - a‖ := hA'
        rw [h2, sub_self, norm_zero] at h4
        exact absurd h4 (not_le.2 (inv_pos.2 hR'0))
      · rw [inv_inv, hTm, add_sub_cancel] at h1; exact h1 hzK
    obtain ⟨δ, hδ, hdis⟩ := hSK.exists_thickenings hS hK.isClosed
    refine ⟨min δ 1, lt_min hδ one_pos, fun z hz hzd => ?_⟩
    by_contra hlt
    have h1 : ‖φ z‖ ≤ r' := (not_lt.1 hlt).trans (le_max_left _ _)
    have h2 : (z - a)⁻¹ ∈ G '' closedBall 0 r' := ⟨φ z, mem_closedBall_zero_iff.2 h1, hGl (hinO z hz)⟩
    have h3 : z ∈ A := by
      have h4 : ‖(z - a)⁻¹‖ ≤ R' := (mem_closedBall_zero_iff.1 (hR h2)).trans (le_max_left _ _)
      rw [norm_inv] at h4
      exact inv_le_of_inv_le₀ (norm_pos_iff.2 (hza z hz)) h4
    have h5 : z ∈ cthickening 1 K := by
      exact thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt hKn).2 (hzd.trans_le (min_le_right _ _)))
    exact disjoint_left.1 hdis (self_subset_thickening hδ _ ⟨h5, h3, h2⟩) ((mem_thickening_iff_infDist_lt hKn).2 (hzd.trans_le (min_le_left _ _)))

end

end MLC.Waves
