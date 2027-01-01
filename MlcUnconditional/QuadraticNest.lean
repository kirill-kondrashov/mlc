import MlcUnconditional.TowerCovers
import MlcUnconditional.QuadraticModel

/-!
# A primitive cycle of a quadratic-like map in round coordinates

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Primitive levels inside a bush". No code of Kurik, no result of Jaswal.

* `full_conformal`: a conformal map of a disc onto the unit disc takes full continua to full continua.
* `exists_fold_coordinate`: a quadratic-like map is a fold `ω ^ 2` in the coordinate of a Riemann map of a slightly smaller range.
* **`exists_nest`**: so a primitive cycle of bushes of a quadratic-like map gives a `Nest` with the unit disc as range.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Foundations.Riem MLC.Research.WDY MLC.Covering MLC.Qc

noncomputable section

/-- **Full continua under conformal maps.** -/
lemma full_conformal {W A : Set ℂ} {φ : ℂ → ℂ} (hW : IsOpen W) (hWc : IsPreconnected W) (hφ : IsConformalOntoDisc W φ) (hA : IsCompact A) (hAf : IsPreconnected Aᶜ) (hAW : A ⊆ W) : IsPreconnected (φ '' A)ᶜ := by
  obtain ⟨h1, h2, h3⟩ := hφ
  have hAc : IsCompact (φ '' A) := hA.image_of_continuousOn (h1.continuousOn.mono hAW)
  have hAB : φ '' A ⊆ ball 0 1 := by rw [← h3]; exact image_mono hAW
  -- the part in the disc
  have hin : IsPreconnected (ball 0 1 \ φ '' A) := by
    have e : W \ A = (Wᶜ ∪ A)ᶜ := by ext z; simp
    have h4 : IsPreconnected (W \ A) := by
      rw [e]
      exact MLC.Plane.isPreconnected_compl_union hW.isClosed_compl hA.isClosed (disjoint_left.2 fun z hz hz' => hz (hAW hz')) (by rw [compl_compl]; exact hWc) hAf
    have h5 := h4.image φ (h1.continuousOn.mono sdiff_subset)
    rwa [image_sdiff_of_injOn h2 hAW, h3] at h5
  -- a smaller disc that contains the image
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ φ '' A ⊆ ball 0 ρ := by
    obtain ⟨δ, hδ, h4⟩ := exists_lt_subset_ball hAc.isClosed hAB
    exact ⟨max δ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hδ (by norm_num), h4.trans (ball_subset_ball (le_max_left _ _))⟩
  have hout : IsPreconnected (ball (0 : ℂ) ρ)ᶜ := (isPreconnected_compl_disc isOpen_ball (isSimplyConnected_of_convex (convex_ball 0 ρ) ⟨0, mem_ball_self hρ0⟩) isBounded_ball).1
  have e : (φ '' A)ᶜ = (ball 0 1 \ φ '' A) ∪ (ball 0 ρ)ᶜ := by
    ext z; constructor
    · intro hz
      by_cases h : z ∈ ball (0 : ℂ) 1
      · exact .inl ⟨h, hz⟩
      · exact .inr fun h' => h (ball_subset_ball hρ1.le h')
    · rintro (hz | hz)
      · exact hz.2
      · exact fun h => hz (hρ h)
  have hp : ((ρ : ℝ) : ℂ) ∉ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact lt_irrefl _
  rw [e]
  refine hin.union (ρ : ℂ) ⟨?_, fun h => hp (hρ h)⟩ hp hout
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0.le]; exact hρ1

/-- A diffeomorphism as a homeomorphism. -/
lemma exists_homeo {Ω : ℂ → ℂ} {k : ℝ} (h : IsDiffeo Ω k) : ∃ e : ℂ ≃ₜ ℂ, ∀ z, e z = Ω z := by
  obtain ⟨e, he⟩ := isHomeomorph_iff_exists_homeomorph.1 h.homeo
  exact ⟨e, fun z => congrFun he z⟩

/-- **A quadratic-like map is a fold** in the coordinate `φ` of a slightly smaller range `W`, which contains a given compact set `C`. -/
theorem exists_fold_coordinate (F : QuadraticLike) (hne : F.cod ≠ univ) {p : ℂ} (hp : p ∈ F.dom) (hd : deriv F.toFun p = 0) {C : Set ℂ} (hC : IsCompact C) (hCc : C ⊆ F.cod) :
    ∃ (W : Set ℂ) (φ : ℂ → ℂ) (ω : ℂ ≃ₜ ℂ), IsOpen W ∧ IsPreconnected W ∧ W ⊆ F.cod ∧ C ⊆ W ∧ closure F.dom ⊆ W ∧ IsConformalOntoDisc W φ ∧ φ (F.toFun p) = 0 ∧
      DifferentiableOn ℂ ω (fold ω 0 ⁻¹' ball 0 1) ∧ closure (fold ω 0 ⁻¹' ball 0 1) ⊆ ball 0 1 ∧ (fold ω 0 ⁻¹' ball 0 1 ⊆ φ '' (F.dom ∩ F.toFun ⁻¹' W)) ∧ ∀ z ∈ F.dom, F.toFun z ∈ W → fold ω 0 (φ z) = φ (F.toFun z) := by
  have hco : IsOpen F.cod := F.isOpen_cod
  have hcs : IsSimplyConnected F.cod := F.simplyConnected_cod
  obtain ⟨u, ud, ui, uB, u0, -⟩ := riemann_mapping hco hcs hne (F.mapsTo hp)
  obtain ⟨h, ⟨hd', hi, hB⟩, hh0, hsq⟩ := exists_square_root F hp hd ⟨ud, ui, uB⟩ u0
  -- the two radii
  have hdc : F.dom ⊆ F.cod := F.dom_subset_cod
  have hKc : IsCompact (C ∪ closure F.dom) := hC.union F.isCompact_closure_dom
  have hKs : C ∪ closure F.dom ⊆ F.cod := union_subset hCc F.closure_dom_subset
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ z ∈ C ∪ closure F.dom, ‖u z‖ < ρ := by
    obtain ⟨δ, hδ, h4⟩ := exists_lt_subset_ball (hKc.image_of_continuousOn (ud.continuousOn.mono hKs)).isClosed (show u '' (C ∪ closure F.dom) ⊆ ball 0 1 by rw [← uB]; exact image_mono hKs)
    exact ⟨max δ (1 / 2), lt_max_of_lt_right (by norm_num), max_lt hδ (by norm_num), fun z hz => (mem_ball_zero_iff.1 (h4 ⟨z, hz, rfl⟩)).trans_le (le_max_left _ _)⟩
  obtain ⟨r, hr0, hρr, hr1⟩ : ∃ r : ℝ, 0 < r ∧ ρ < r ∧ r < 1 := ⟨(ρ + 1) / 2, by linarith, by linarith, by linarith⟩
  obtain ⟨s, hs0, hs1, hs2⟩ : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s ^ 2 = r := ⟨√r, Real.sqrt_pos.2 hr0, by rw [Real.sqrt_lt' one_pos]; linarith, Real.sq_sqrt hr0.le⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  -- the coordinate of the smaller range
  set W : Set ℂ := F.cod ∩ u ⁻¹' ball 0 r with hW
  set φ : ℂ → ℂ := fun z => u z / r with hφ
  have hWo : IsOpen W := ud.continuousOn.isOpen_inter_preimage hco isOpen_ball
  have hφn : ∀ z, ‖φ z‖ = ‖u z‖ / r := fun z => by rw [hφ]; simp only [norm_div, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hconf : IsConformalOntoDisc W φ := by
    refine ⟨(ud.mono inter_subset_left).div_const _, fun a ha b hb e => ui ha.1 hb.1 ((div_left_inj₀ hrc).1 e), Subset.antisymm ?_ fun w hw => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [mem_ball_zero_iff, hφn, div_lt_one hr0]; exact mem_ball_zero_iff.1 hz.2
    · have h1 : ‖(r : ℂ) * w‖ < r := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have := mem_ball_zero_iff.1 hw; nlinarith
      obtain ⟨z, hz, e⟩ : (r : ℂ) * w ∈ u '' F.cod := by rw [uB, mem_ball_zero_iff]; linarith
      exact ⟨z, ⟨hz, by show u z ∈ ball 0 r; rw [e, mem_ball_zero_iff]; exact h1⟩, by show u z / r = w; rw [e, mul_div_cancel_left₀ _ hrc]⟩
  have hWc : IsPreconnected W := by
    have h1 : ContinuousOn (Function.invFunOn u F.cod) (ball 0 r) := ((ud.invFunOn hco ui).continuousOn).mono (by rw [uB]; exact ball_subset_ball hr1.le)
    have e : W = Function.invFunOn u F.cod '' ball 0 r := by
      refine Subset.antisymm (fun z hz => ⟨u z, hz.2, ui.leftInvOn_invFunOn hz.1⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      have h2 : w ∈ u '' F.cod := by rw [uB]; exact ball_subset_ball hr1.le hw
      exact ⟨Function.invFunOn_mem h2, by show u (Function.invFunOn u F.cod w) ∈ ball 0 r; rw [Function.invFunOn_eq h2]; exact hw⟩
    rw [e]; exact (convex_ball (0 : ℂ) r).isPreconnected.image _ h1
  -- the map `m` and its extension
  set ψ := Function.invFunOn h F.dom with hψ
  have hψd : DifferentiableOn ℂ ψ (ball 0 1) := by rw [← hB]; exact hd'.invFunOn F.isOpen_dom hi
  have hψm : MapsTo ψ (ball 0 1) F.dom := fun t ht => Function.invFunOn_mem (hB.symm ▸ ht : t ∈ h '' F.dom)
  have hhψ : ∀ t ∈ ball (0 : ℂ) 1, h (ψ t) = t := fun t ht => Function.invFunOn_eq (hB.symm ▸ ht : t ∈ h '' F.dom)
  have hst : MapsTo (fun t : ℂ => (s : ℂ) * t) (ball 0 (1 / s)) (ball 0 1) := fun t ht => by
    have h1 := mem_ball_zero_iff.1 ht
    rw [lt_div_iff₀ hs0] at h1
    show (s : ℂ) * t ∈ ball 0 1
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]; linarith
  set m : ℂ → ℂ := fun t => φ (ψ (s * t)) with hm
  have hφd : DifferentiableOn ℂ φ F.cod := ud.div_const _
  have hmd : DifferentiableOn ℂ m (ball 0 (1 / s)) := (hφd.mono hdc).comp (hψd.comp (by fun_prop) hst) fun t ht => hψm (hst ht)
  have hmi : InjOn m (ball 0 (1 / s)) := fun a ha b hb e => by
    have h1 := ui (hdc (hψm (hst ha))) (hdc (hψm (hst hb))) ((div_left_inj₀ hrc).1 e)
    have h2 := congrArg h h1
    rw [hhψ _ (hst ha), hhψ _ (hst hb)] at h2
    exact mul_left_cancel₀ hsc h2
  obtain ⟨κ, -, -, hext⟩ := exists_extension (R := 1 / s) (by rw [lt_div_iff₀ hs0]; linarith)
  obtain ⟨Ω, hΩ, hΩm, -⟩ := hext m hmd hmi
  obtain ⟨e, he⟩ := exists_homeo hΩ
  have h1s : ball (0 : ℂ) 1 ⊆ ball 0 (1 / s) := ball_subset_ball (by rw [le_div_iff₀ hs0]; linarith)
  -- the preimage of the disc
  have hpre : ∀ z, fold e.symm 0 z ∈ ball (0 : ℂ) 1 → e.symm z ∈ ball (0 : ℂ) 1 ∧ z = m (e.symm z) := fun z hz => by
    have h1 : ‖(e.symm z) ^ 2 + 0‖ < 1 := mem_ball_zero_iff.1 hz
    rw [add_zero, norm_pow] at h1
    have h2 : ‖e.symm z‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    refine ⟨mem_ball_zero_iff.2 h2, ?_⟩
    rw [← hΩm _ h2.le, ← he, e.apply_symm_apply]
  have hsubd : fold e.symm 0 ⁻¹' ball 0 1 ⊆ φ '' (F.dom ∩ F.toFun ⁻¹' W) := fun z hz => by
    obtain ⟨h1, h2⟩ := hpre z hz
    have h3 := hψm (hst (h1s h1))
    refine ⟨_, ⟨h3, F.mapsTo h3, ?_⟩, h2.symm⟩
    show u (F.toFun (ψ (s * e.symm z))) ∈ ball 0 r
    rw [← hsq _ h3, hhψ _ (hst (h1s h1)), mem_ball_zero_iff, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le, mul_pow, hs2]
    have h4 : ‖e.symm z‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 h1) two_ne_zero
    nlinarith
  refine ⟨W, φ, e.symm, hWo, hWc, inter_subset_left, fun z hz => ⟨hCc hz, mem_ball_zero_iff.2 ((hρ z (.inl hz)).trans hρr)⟩, fun z hz => ⟨F.closure_dom_subset hz, mem_ball_zero_iff.2 ((hρ z (.inr hz)).trans hρr)⟩, hconf, by show u _ / r = 0; rw [u0, zero_div], fun z hz => ?_, ?_, hsubd, fun z hz hzW => ?_⟩
  · -- the inverse is holomorphic
    obtain ⟨h1, h2⟩ := hpre z hz
    have h3 : HasDerivAt m (deriv m (e.symm z)) (e.symm z) := (hmd.differentiableAt (isOpen_ball.mem_nhds (h1s h1))).hasDerivAt
    have h4 : HasDerivAt e (deriv m (e.symm z)) (e.symm z) := h3.congr_of_eventuallyEq (by
      filter_upwards [isOpen_ball.mem_nhds h1] with t ht
      rw [he]; exact hΩm t (mem_ball_zero_iff.1 ht).le)
    exact (HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt h4 (TauCeti.deriv_ne_zero_of_injOn hmd isOpen_ball hmi (h1s h1)) (.of_forall fun y => e.apply_symm_apply y)).differentiableAt.differentiableWithinAt
  · -- the closure
    have h1 : closure (fold e.symm 0 ⁻¹' ball 0 1) ⊆ closedBall 0 (ρ / r) := by
      refine closure_minimal (hsubd.trans ?_) isClosed_closedBall
      rintro _ ⟨z, ⟨hz, -⟩, rfl⟩
      rw [mem_closedBall_zero_iff, hφn]
      exact div_le_div_of_nonneg_right (hρ z (.inr (subset_closure hz))).le hr0.le
    exact h1.trans (closedBall_subset_ball ((div_lt_one hr0).2 hρr))
  · -- the conjugacy
    have h1 : ‖h z‖ < s := by
      have h2 : ‖h z ^ 2‖ < r := by rw [hsq z hz]; exact mem_ball_zero_iff.1 hzW.2
      rw [norm_pow, ← hs2] at h2
      exact lt_of_pow_lt_pow_left₀ 2 hs0.le h2
    have h3 : ‖h z / s‖ < 1 := by rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le, div_lt_one hs0]; exact h1
    have h4 : e (h z / s) = φ z := by
      rw [he, hΩm _ h3.le]
      show φ (ψ (s * (h z / s))) = φ z
      rw [mul_div_cancel₀ _ hsc, hψ, hi.leftInvOn_invFunOn hz]
    show (e.symm (φ z)) ^ 2 + 0 = u (F.toFun z) / r
    rw [← h4, e.symm_apply_apply, add_zero, div_pow, hsq z hz, ← hs2]; push_cast; rfl

/-- **A primitive cycle of a quadratic-like map** gives a `Nest` in round coordinates. -/
theorem exists_nest (F : QuadraticLike) (hne : F.cod ≠ univ) {p : ℂ} (hp : p ∈ F.dom) (hd : deriv F.toFun p = 0) {n : ℕ} (h3 : 3 ≤ n) {K : Fin n → Set ℂ} {next : Fin n → Fin n} (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hKF : ∀ i, K i ⊆ F.dom) (himg : ∀ i, F.toFun '' K i = K (next i)) (hcrit : F.toFun p ∈ ⋃ i, K i) (hprim : ∀ i, F.toFun p ∈ K (next i) → ∀ z ∈ F.dom, F.toFun z ∈ K (next i) → z ∈ K i) (horb : ∀ i j, ∃ m, next^[m] i = j) {C : Set ℂ} (hC : IsCompact C) (hCc : C ⊆ F.cod) :
    ∃ (W : Set ℂ) (φ : ℂ → ℂ) (ω : ℂ ≃ₜ ℂ), IsOpen W ∧ IsPreconnected W ∧ W ⊆ F.cod ∧ C ⊆ W ∧ (∀ i, K i ⊆ W) ∧ IsConformalOntoDisc W φ ∧ Nest ω 0 (ball 0 1) (sphere 0 1) (fun i => φ '' K i) next := by
  obtain ⟨W, φ, ω, w1, w2, w3, w4, w5, hφ, w6, w7, w8, w9, w10⟩ := exists_fold_coordinate F hne hp hd hC hCc
  obtain ⟨h1, h2, h4⟩ := id hφ
  have hKW : ∀ i, K i ⊆ W := fun i => (hKF i).trans (subset_closure.trans w5)
  have hKB : ∀ i, φ '' K i ⊆ ball 0 1 := fun i => by rw [← h4]; exact image_mono (hKW i)
  have hFK : ∀ i, ∀ z ∈ K i, F.toFun z ∈ K (next i) := fun i z hz => himg i ▸ mem_image_of_mem _ hz
  have hconj : ∀ i, ∀ z ∈ K i, fold ω 0 (φ z) = φ (F.toFun z) := fun i z hz => w10 z (hKF i hz) (hKW _ (hFK i z hz))
  have himg' : ∀ i, fold ω 0 '' (φ '' K i) = φ '' K (next i) := fun i => by
    rw [image_image, ← himg i, image_image]; exact image_congr fun z hz => hconj i z hz
  have h0 : (0 : ℂ) ∈ ⋃ i, φ '' K i := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hcrit
    exact mem_iUnion.2 ⟨i, F.toFun p, hi, w6⟩
  have hinv : MapsTo (fold ω 0) (⋃ i, φ '' K i) (⋃ i, φ '' K i) := fun z hz => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨next i, himg' i ▸ mem_image_of_mem _ hi⟩
  have hcpt : ∀ i, IsCompact (φ '' K i) := fun i => (hK i).image_of_continuousOn (h1.continuousOn.mono (hKW i))
  have hnt : ∀ i, (φ '' K i).Nontrivial := fun i => (hKn i).image_of_injOn (h2.mono (hKW i))
  have hT : FoldTower ω 0 (ball 0 1) := ⟨isOpen_ball, isSimplyConnected_of_convex (convex_ball 0 1) ⟨0, mem_ball_self one_pos⟩, isBounded_ball, subset_closure.trans w8, w7, fun m => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hinv.iterate m h0); exact hKB i hi⟩
  refine ⟨W, φ, ω, w1, w2, w3, w4, hKW, hφ, hT, ⟨hcpt, fun i => (hKc i).image _ (h1.continuousOn.mono (hKW i)), fun i => full_conformal w1 w2 hφ (hK i) (hKf i) (hKW i), hnt, fun i j hij => ?_, himg', h0, fun i hi z hz => ?_⟩, h3, hKB, horb, isCompact_sphere 0 1, ⟨1, by simp⟩, disjoint_left.2 fun z hz h => ?_, ?_, w8⟩
  · rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    exact disjoint_left.1 (hKd i j hij) ha (h2 (hKW j hb) (hKW i ha) e ▸ hb)
  · -- the bush over the critical value has only one preimage
    obtain ⟨y, hy, hy0⟩ := hi
    have h5 : F.toFun p ∈ W := w5 |> fun _ => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hcrit; exact hKW j hj
    have h6 : y = F.toFun p := h2 (hKW _ hy) h5 (hy0.trans w6.symm)
    obtain ⟨w, ⟨hw, hwW⟩, rfl⟩ := w9 (show fold ω 0 z ∈ ball 0 1 from hKB _ hz)
    obtain ⟨y', hy', e⟩ : fold ω 0 (φ w) ∈ φ '' K (next i) := hz
    rw [w10 w hw hwW] at e
    have h7 : y' = F.toFun w := h2 (hKW _ hy') hwW e
    exact ⟨w, hprim i (h6 ▸ hy) w hw (h7 ▸ hy'), rfl⟩
  · rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ball_zero_iff, hz] at h; exact lt_irrefl _ h
  · exact exists_ringCov_circle (by omega) hcpt hnt hKB

end

end MLC.Waves
