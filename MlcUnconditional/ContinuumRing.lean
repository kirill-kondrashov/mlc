import MlcUnconditional.RingMarks
import MlcUnconditional.PathClasses
import MlcUnconditional.WavePlane

/-!
# Every full continuum has a ring around it

For stages 4 and 7 of `docs/plans/bounded_satellites.md`; the hypotheses on the holes in `docs/independent`, Sections 4 and 11. No code of Kurik's own, no result of Jaswal.

Let `K` be a compact connected set with connected complement and more than one point, and `Y` a bounded domain that contains all points near `K` that are not in `K`.

* `exists_ringCov_of_ring`: if there is a ring around `K`, the annular cover of `Y` around `K` is a strip and not a half plane, because `K` is not a point.
* **`exists_ringCov`**: there is a ring, from the conformal map of the complement of `K` and infinity to the disc (`isSimplyConnected_outside`); so `K` is a hole with an annular covering in the sense of `RingCov`.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Foundations MLC.Foundations.Riem MLC.Covering

noncomputable section

variable {Y K : Set ℂ}

/-- Two continuous logarithms differ by a constant. -/
lemma log_unique_on {S : Set ℂ} (hS : IsPreconnected S) {L₁ L₂ : ℂ → ℂ} (h₁ : ContinuousOn L₁ S) (h₂ : ContinuousOn L₂ S) (h : ∀ x ∈ S, exp (L₁ x) = exp (L₂ x)) : ∃ n : ℤ, ∀ x ∈ S, L₁ x = L₂ x + n * (2 * Real.pi * I) := by
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  obtain ⟨n, hn⟩ := Wind.continuous_log_unique (continuousOn_iff_continuous_domRestrict.1 h₁) (continuousOn_iff_continuous_domRestrict.1 h₂) fun x : S => h x x.2
  exact ⟨n, fun x hx => hn ⟨x, hx⟩⟩

lemma isPreconnected_strip (a : ℝ) : IsPreconnected (strip a) := by
  have : strip a = Complex.im ⁻¹' Ioo 0 a := rfl
  rw [this]
  exact ((convex_Ioo 0 a).is_linear_preimage Complex.imLm.isLinear).isPreconnected

/-- **A ring at a hole `K`** that goes around the points of a set `Z` off the domain, not a point. For a full hole `Z = K`; for the outer boundary `Z` is an inner hole. -/
theorem exists_ringCov_of_ring (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) (hK : IsCompact K) (hKn : K.Nonempty) (hKY : Disjoint K Y) {Z : Set ℂ} (hnt : Z.Nontrivial) (hZY : Disjoint Z Y) {a : ℝ} (ha : 0 < a) {P : ℂ → ℂ} (hP : DifferentiableOn ℂ P (strip a)) (hPm : MapsTo P (strip a) Y)
    (hP1 : ∀ w ∈ strip a, P (w + 1) = P w) (hPi : ∀ w ∈ strip a, ∀ v ∈ strip a, P w = P v → ∃ n : ℤ, v = w + n) (hPK : ∀ ε > 0, ∃ η > 0, ∀ w ∈ strip a, w.im < η → infDist (P w) K < ε) (hcov : ∀ η > 0, ∃ ε > 0, ∀ y ∈ Y, infDist y K < ε → ∃ w ∈ strip a, w.im < η ∧ P w = y)
    {n : ℤ} (hn : n ≠ 0) (hlog : ∀ c ∈ Z, ∃ ℓ : ℂ → ℂ, ContinuousOn ℓ (strip a) ∧ (∀ w ∈ strip a, exp (ℓ w) = P w - c) ∧ ∀ w ∈ strip a, ℓ (w + 1) = ℓ w + n * (2 * Real.pi * I)) : ∃ Q, RingCov Y K Q := by
  obtain ⟨c₀, hc₀⟩ := hnt.nonempty
  have hoff : ∀ c ∈ Z, c ∉ Y := fun c hc => disjoint_left.1 hZY hc
  obtain ⟨ℓ₀, l1, l2, l3⟩ := hlog c₀ hc₀
  rcases exists_ringEnd_of_ring hY hYb hK hKn hKY ha hP hPm hP1 hPi hPK hcov (hoff c₀ hc₀) l1 l2 hn l3 with ⟨Q, l, h1, h2⟩ | ⟨p, f, hp, hp1, hf, hfm, hpf, hf1⟩
  · exact ⟨Q, h1, l, h2⟩
  exfalso
  -- the covering has a limit at the end of the half plane
  classical
  set p' : ℂ → ℂ := fun w => if w ∈ upper then p w else 0 with hp'
  have hpv : ∀ w ∈ upper, p' w = p w := fun w hw => by simp only [hp', hw, ite_true]
  have hu1 : ∀ w : ℂ, w + 1 ∈ upper ↔ w ∈ upper := fun w => by simp [upper]
  have hper : Function.Periodic p' ((1 : ℝ) : ℂ) := fun w => by
    rw [ofReal_one]
    by_cases hw : w ∈ upper
    · rw [hpv w hw, hpv _ ((hu1 w).2 hw), hp1 w hw]
    · have : w + 1 ∉ upper := fun h => hw ((hu1 w).1 h)
      simp only [hp', hw, this, ite_false]
  have hev : ∀ᶠ w in comap im atTop, w ∈ upper := (eventually_gt_atTop (0 : ℝ)).comap im
  obtain ⟨R, hR⟩ := hYb.exists_norm_le
  have hlim : ∃ y₀, Tendsto p' (comap im atTop) (𝓝 y₀) := by
    refine ⟨_, Function.Periodic.tendsto_at_I_inf one_pos hper ?_ ?_⟩
    · filter_upwards [hev] with w hw
      have h1 : p' =ᶠ[𝓝 w] p := by filter_upwards [isOpen_upper.mem_nhds hw] with v hv using hpv v hv
      exact h1.differentiableAt_iff.2 (hp.holo.differentiableAt (isOpen_upper.mem_nhds hw))
    · refine Asymptotics.isBigO_iff.2 ⟨R, ?_⟩
      filter_upwards [hev] with w hw
      rw [hpv w hw]; simpa using hR _ (hp.maps hw)
  obtain ⟨y₀, hy₀⟩ := hlim
  -- every point of `Z` is this limit
  have key : ∀ c ∈ Z, y₀ = c := by
    intro c hc
    by_contra hne
    obtain ⟨ℓ, l1, l2, l3⟩ := hlog c hc
    have hup : IsPreconnected upper := (convex_halfSpace_im_gt 0).isPreconnected
    have hsc : IsSimplyConnected upper := isSimplyConnected_of_convex (convex_halfSpace_im_gt 0) ⟨I, by simp [upper]⟩
    obtain ⟨L, hL, hLe⟩ := exists_log_of_isSimplyConnected isOpen_upper hsc (hp.holo.sub_const c) fun z hz h => hoff c hc (sub_eq_zero.1 h ▸ hp.maps hz)
    obtain ⟨m, hm⟩ := log_unique_on hup (L₁ := fun w => L (w + 1)) (L₂ := L) (hL.continuousOn.comp (by fun_prop) fun w hw => (hu1 w).2 hw) hL.continuousOn fun w hw => by rw [hLe _ ((hu1 w).2 hw), hLe w hw, hp1 w hw]
    obtain ⟨r, hr⟩ := log_unique_on (isPreconnected_strip a) (L₁ := fun w => L (f w)) (L₂ := ℓ) (hL.continuousOn.comp hf.continuousOn hfm) l1 fun w hw => by rw [hLe _ (hfm hw), hpf w hw, l2 w hw]
    set w₀ : ℂ := ((a / 2 : ℝ) : ℂ) * I with hw₀
    have hw₀s : w₀ ∈ strip a := by constructor <;> simp [hw₀] <;> linarith
    have hw₁s : w₀ + 1 ∈ strip a := by constructor <;> simp [hw₀] <;> linarith
    have h2pi : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
    have hm0 : m ≠ 0 := by
      have e1 := hr w₀ hw₀s
      have e2 := hr _ hw₁s
      rw [l3 w₀ hw₀s] at e2
      have hd : L (f (w₀ + 1)) - L (f w₀) = n * (2 * Real.pi * I) := by rw [e1, e2]; ring
      intro h0
      rw [h0] at hm
      have hm' : ∀ w ∈ upper, L (w + 1) = L w := fun w hw => by have := hm w hw; simpa using this
      have h3 : L (f (w₀ + 1)) = L (f w₀) := by
        rcases hf1 with h | h
        · rw [h w₀ hw₀s]; exact hm' _ (hfm hw₀s)
        · rw [h w₀ hw₀s]
          have h4 := hm' (f w₀ - 1) ((hu1 _).1 (by rw [sub_add_cancel]; exact hfm hw₀s))
          rw [sub_add_cancel] at h4; exact h4.symm
      rw [h3, sub_self] at hd
      exact hn (by exact_mod_cast (mul_eq_zero.1 hd.symm).resolve_right h2pi)
    -- a loop near the end does not go around `c`
    have hpos : 0 < ‖y₀ - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have hE : ∀ᶠ w in comap im atTop, ‖p' w - y₀‖ < ‖y₀ - c‖ := by
      have := hy₀.eventually (ball_mem_nhds y₀ hpos)
      filter_upwards [this] with w hw; rwa [← dist_eq_norm]
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (Filter.eventually_comap.1 hE)
    set H := max T 1 with hH
    have hH0 : 0 < H := lt_of_lt_of_le one_pos (le_max_right _ _)
    set s : unitInterval → ℂ := fun t => ((t : ℝ) : ℂ) + (H : ℂ) * I with hs
    have hsc : Continuous s := by fun_prop
    have hsim : ∀ t, (s t).im = H := fun t => by simp [hs]
    have hsu : ∀ t, s t ∈ upper := fun t => by show 0 < (s t).im; rw [hsim]; exact hH0
    have hs1 : s 1 = s 0 + 1 := by simp [hs]; ring
    set γ : C(unitInterval, ℂ) := ⟨fun t => p (s t), hp.holo.continuousOn.comp_continuous hsc hsu⟩ with hγ
    have w1 : Wind.windingNumber γ c = m := Wind.windingNumber_eq_of_lift γ c (L := fun t => L (s t)) (hL.continuousOn.comp_continuous hsc hsu) (fun t => hLe _ (hsu t)) m (by
      have := hm (s 0) (hsu 0)
      rw [hs1, this]; ring)
    have w2 : Wind.windingNumber γ c = 0 := Wind.windingNumber_eq_zero_of_norm_lt γ (w := y₀) (by show p (s 0) = p (s 1); rw [hs1, hp1 _ (hsu 0)]) fun t => by
      have := hT H (le_max_left _ _) (s t) (hsim t)
      rwa [hpv _ (hsu t)] at this
    exact hm0 (w1.symm.trans w2)
  obtain ⟨x, hx, y, hy, hxy⟩ := hnt
  exact hxy ((key x hx).symm.trans (key y hy))

/-! ### The ring from the conformal map of the outside -/

/-- **Every full continuum is a hole with an annular covering.** -/
theorem exists_ringCov (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) (hK : IsCompact K) (hKc : IsPreconnected K) (hKf : IsPreconnected Kᶜ) (hnt : K.Nontrivial) (hKY : Disjoint K Y) {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hnear : ∀ y ∉ K, infDist y K < ε₀ → y ∈ Y) : ∃ Q, RingCov Y K Q := by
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
  -- the strip
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := hprop ε₀ hε₀
  have hpi := Real.pi_pos
  set q : ℂ → ℂ := fun w => exp (2 * Real.pi * I * w) with hq
  have hqn : ∀ w, ‖q w‖ = Real.exp (-(2 * Real.pi * w.im)) := fun w => by
    simp only [hq, norm_exp]; congr 1; simp [mul_re, mul_im]
  have hq1 : ∀ w, q (w + 1) = q w := fun w => by simp only [hq]; rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  have hq0 : ∀ w, q w ≠ 0 := fun w => exp_ne_zero _
  have hqd : Differentiable ℂ q := by fun_prop
  -- modulus and height
  set h' : ℝ → ℝ := fun r => -Real.log r / (2 * Real.pi) with hh'
  have hh0 : ∀ r, 0 < r → r < 1 → 0 < h' r := fun r h0 h1 => div_pos (neg_pos.2 (Real.log_neg h0 h1)) (by positivity)
  have hhr : ∀ r w, 0 < r → w.im < h' r → r < ‖q w‖ := fun r w h0 h1 => by
    rw [hqn, ← Real.log_lt_iff_lt_exp h0]
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).1 h1; linarith
  set d := h' ρ with hd
  have hd0 : 0 < d := hh0 ρ hρ0 hρ1
  have hqb : ∀ w ∈ strip d, q w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff, hqn, Real.exp_lt_one_iff]; have : 0 < w.im := hw.1; nlinarith
  set P : ℂ → ℂ := E ∘ q with hP
  have hPK : ∀ w ∈ strip d, P w ∉ K := fun w hw => hEK _ (hqb w hw) (hq0 w)
  have hPY : MapsTo P (strip d) Y := fun w hw => hnear _ (hPK w hw) (hρ _ (hqb w hw) (hhr ρ w hρ0 hw.2))
  have hPd : DifferentiableOn ℂ P (strip d) := hEd.comp hqd.differentiableOn fun w hw => ⟨hqb w hw, hq0 w⟩
  -- the logarithm
  have hG' : DifferentiableOn ℂ (dslope G 0) (ball 0 1) := (differentiableOn_dslope (isOpen_ball.mem_nhds h0b)).2 hG
  have hds : ∀ ζ ∈ ball (0 : ℂ) 1, G ζ = ζ * dslope G 0 ζ := fun ζ hζ => by
    have := sub_smul_dslope G 0 ζ; rw [sub_zero, hG0, sub_zero, smul_eq_mul] at this; exact this.symm
  have hds0 : ∀ ζ ∈ ball (0 : ℂ) 1, dslope G 0 ζ ≠ 0 := fun ζ hζ h => by
    by_cases h0 : ζ = 0
    · rw [h0, dslope_same] at h; exact TauCeti.deriv_ne_zero_of_injOn hG isOpen_ball hGi h0b h
    · exact hGne ζ hζ h0 (by rw [hds ζ hζ, h, mul_zero])
  refine exists_ringCov_of_ring hY hYb hK hKn hKY ⟨a, ha, b, hb, hab⟩ hKY hd0 hPd hPY (fun w _ => by simp only [hP, Function.comp_apply, hq1]) (fun w hw v hv h => ?_) (fun ε hε => ?_) (fun η hη => ?_) (n := -1) (by norm_num) fun c hc => ?_
  · -- injective up to translations
    have h1 : q w = q v := hEi _ (hqb w hw) _ (hqb v hv) h
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1.symm
    refine ⟨n, mul_left_cancel₀ two_pi_I_ne_zero ?_⟩
    rw [hn]; ring
  · obtain ⟨r, r0, r1, hr⟩ := hprop ε hε
    exact ⟨h' r, hh0 r r0 r1, fun w hw h => hr _ (hqb w hw) (hhr r w r0 h)⟩
  · -- the points near `K` are covered
    set r := Real.exp (-(2 * Real.pi * min η d)) with hr
    have hm : 0 < min η d := lt_min hη hd0
    have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; nlinarith
    have hBc : IsCompact (closedBall (0 : ℂ) r) := isCompact_closedBall _ _
    have hBs : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
    -- the points of small modulus are far from `K`
    obtain ⟨ε, hε, h1⟩ : ∃ ε > 0, ∀ ζ ∈ closedBall (0 : ℂ) r, ζ ≠ 0 → ε ≤ infDist (E ζ) K := by
      by_contra hno
      push Not at hno
      choose ζ hζ hζ0 hlt using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) (by positivity)
      obtain ⟨ζ₀, hζ₀, φ, hφ, hlim⟩ := hBc.tendsto_subseq hζ
      have hGc : Tendsto (fun n => G (ζ (φ n))) atTop (𝓝 (G ζ₀)) := ((hG.continuousOn.continuousAt (isOpen_ball.mem_nhds (hBs hζ₀))).tendsto).comp hlim
      have h2 : Tendsto (fun n => infDist (E (ζ (φ n))) K) atTop (𝓝 0) := squeeze_zero (fun _ => infDist_nonneg) (fun n => (hlt (φ n)).le) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
      by_cases h0 : ζ₀ = 0
      · -- then the points tend to infinity
        obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
        rw [h0, hG0] at hGc
        have h3 : Tendsto (fun n => ‖(G (ζ (φ n)))⁻¹‖) atTop atTop := by
          have h4 : Tendsto (fun n => G (ζ (φ n))) atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hGc, .of_forall fun n => hGne _ (hBs (hζ _)) (hζ0 _)⟩
          exact tendsto_norm_inv_nhdsNE_zero_atTop.comp h4
        obtain ⟨n, hn1, hn2⟩ := ((h2.eventually (gt_mem_nhds one_pos)).and (h3.eventually (eventually_gt_atTop (R + ‖a‖ + 1)))).exists
        obtain ⟨y, hy, hyd⟩ := (infDist_lt_iff hKn).1 hn1
        have h5 := hR y hy
        have h6 : ‖(G (ζ (φ n)))⁻¹‖ ≤ ‖E (ζ (φ n)) - y‖ + ‖y‖ + ‖a‖ := by
          have e : (G (ζ (φ n)))⁻¹ = (E (ζ (φ n)) - y) + y - a := by simp only [hE]; ring
          rw [e]; exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
        rw [dist_eq_norm] at hyd; linarith
      · have hEc : ContinuousAt E ζ₀ := (hEd.differentiableAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hBs hζ₀, h0⟩)).continuousAt
        have h3 : Tendsto (fun n => infDist (E (ζ (φ n))) K) atTop (𝓝 (infDist (E ζ₀) K)) := ((continuous_infDist_pt K).tendsto _).comp (hEc.tendsto.comp hlim)
        exact hEK ζ₀ (hBs hζ₀) h0 ((hK.isClosed.mem_iff_infDist_zero hKn).2 (tendsto_nhds_unique h3 h2))
    refine ⟨ε, hε, fun y hy hlt => ?_⟩
    have hyK : y ∉ K := fun h => disjoint_left.1 hKY h hy
    have hya : y - a ≠ 0 := fun h => hyK (sub_eq_zero.1 h ▸ ha)
    have hvO : (y - a)⁻¹ ∈ outside T := by right; rw [inv_inv, hTm]; simpa using hyK
    set ζ := F (y - a)⁻¹ with hζ
    have hζb : ζ ∈ ball (0 : ℂ) 1 := hFim ▸ mem_image_of_mem F hvO
    have hGζ : G ζ = (y - a)⁻¹ := hGl hvO
    have hζ0 : ζ ≠ 0 := fun h => inv_ne_zero hya (by rw [← hGζ, h, hG0])
    have hEζ : E ζ = y := by simp only [hE]; rw [hGζ, inv_inv]; ring
    have hζr : r < ‖ζ‖ := by
      by_contra h
      have := h1 ζ (mem_closedBall_zero_iff.2 (not_lt.1 h)) hζ0
      rw [hEζ] at this; linarith
    set w : ℂ := log ζ / (2 * Real.pi * I) with hw
    have hqw : q w = ζ := by simp only [hq, hw]; rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hζ0]
    have hwi : ‖ζ‖ = Real.exp (-(2 * Real.pi * w.im)) := by rw [← hqw, hqn]
    have hw0 : 0 < w.im := by
      have := mem_ball_zero_iff.1 hζb; rw [hwi, Real.exp_lt_one_iff] at this
      by_contra h; nlinarith [not_lt.1 h]
    have hw1 : w.im < min η d := by
      rw [hwi, hr, Real.exp_lt_exp] at hζr
      by_contra h; nlinarith [not_lt.1 h]
    exact ⟨w, ⟨hw0, hw1.trans_le (min_le_right _ _)⟩, hw1.trans_le (min_le_left _ _), by simp only [hP, Function.comp_apply]; rw [hqw, hEζ]⟩
  · -- the logarithm of `P - c`
    set k : ℂ → ℂ := fun ζ => (1 + (a - c) * G ζ) / dslope G 0 ζ with hk
    have hkd : DifferentiableOn ℂ k (ball 0 1) := ((hG.const_mul (a - c)).const_add 1).div hG' hds0
    have hkE : ∀ ζ ∈ ball (0 : ℂ) 1, ζ ≠ 0 → k ζ = ζ * (E ζ - c) := fun ζ hζ h => by
      have h1 := hds0 ζ hζ
      have h2 := hGne ζ hζ h
      simp only [hk, hE]
      rw [div_eq_iff h1]
      have h3 : ζ * (a + (G ζ)⁻¹ - c) * dslope G 0 ζ = (a + (G ζ)⁻¹ - c) * (ζ * dslope G 0 ζ) := by ring
      rw [h3, ← hds ζ hζ]; field_simp; ring
    have hk0 : ∀ ζ ∈ ball (0 : ℂ) 1, k ζ ≠ 0 := fun ζ hζ h => by
      by_cases h0 : ζ = 0
      · rw [h0] at h; simp only [hk, hG0, mul_zero, add_zero] at h
        exact (div_ne_zero one_ne_zero (hds0 0 h0b)) h
      · rw [hkE ζ hζ h0] at h
        exact hEK ζ hζ h0 (sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left h0) ▸ hc)
    obtain ⟨Λ, hΛ, hΛe⟩ := exists_log_of_isSimplyConnected isOpen_ball (isSimplyConnected_of_convex (convex_ball 0 1) ⟨0, h0b⟩) hkd hk0
    refine ⟨fun w => Λ (q w) - 2 * Real.pi * I * w, (hΛ.continuousOn.comp hqd.continuous.continuousOn hqb).sub (by fun_prop), fun w hw => ?_, fun w _ => ?_⟩
    · rw [exp_sub, hΛe _ (hqb w hw), hkE _ (hqb w hw) (hq0 w)]
      exact mul_div_cancel_left₀ _ (hq0 w)
    · simp only [hq1]; push_cast; ring

end

end MLC.Waves
