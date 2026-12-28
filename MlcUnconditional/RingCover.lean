import MlcUnconditional.WaveDisc
import MlcUnconditional.WavePlane
import MlcUnconditional.DiscTranslation

/-!
# The universal cover of a ring is a strip

Stage 3 of `docs/plans/bounded_satellites.md`: the uniformization of rings, in the form that the Wave Lemma needs. Nothing of the external project is imported. In Mathlib, Tau Ceti and `Mlc` the uniformization of doubly connected domains is missing (searched on 2026-12-27).

Let `H` be a compact connected set in the unit disc, around a disc about `0`, with connected complement `𝔻 ∖ H`. In the application `𝔻 ∖ H` is `V ∖ T` in the coordinate of the complement of `T`, so `T` is at the unit circle and `H` is the complement of `V`. Its cover by `z ↦ exp (2πi z)` is `cover H`, a domain in the upper half plane, invariant under `z ↦ z + 1`.

* `exists_isolating`: a bounded component of a closed set of the plane has a bounded open neighbourhood whose frontier misses the set.
* **`isSimplyConnected_cover`**: the cover is simply connected.
* **`exists_strip`**: there is a conformal map `ψ` of the cover onto a strip `0 < im w < h` with `ψ (z + 1) = ψ z + 1`. The half plane does not occur, because `H` contains a disc.
-/

open Set Filter Topology Complex Metric
open scoped Real

namespace MLC.Waves

open MLC.Foundations

noncomputable section

/-- **A bounded component can be isolated.** -/
theorem exists_isolating {K : Set ℂ} (hK : IsClosed K) {z : ℂ} (hz : z ∈ K) (hb : Bornology.IsBounded (connectedComponentIn K z)) : ∃ O : Set ℂ, IsOpen O ∧ Bornology.IsBounded O ∧ z ∈ O ∧ Disjoint (frontier O) K := by
  obtain ⟨R, hR0, hR⟩ := hb.subset_ball_lt 0 0
  set L := K ∩ closedBall 0 R with hL
  have hLc : IsCompact L := (isCompact_closedBall 0 R).inter_left hK
  have hzL : z ∈ L := ⟨hz, ball_subset_closedBall (hR (mem_connectedComponentIn hz))⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hLc
  -- a clopen part of `L` around `z` that misses the sphere
  obtain ⟨s, hs, hzs, hsS⟩ : ∃ s : Set L, IsClopen s ∧ (⟨z, hzL⟩ : L) ∈ s ∧ ∀ w ∈ s, (w : ℂ) ∉ sphere (0 : ℂ) R := by
    have hT : IsCompact ((↑) ⁻¹' sphere (0 : ℂ) R : Set L) := (isClosed_sphere.preimage continuous_subtype_val).isCompact
    have hne : Nonempty {s : Set L // IsClopen s ∧ (⟨z, hzL⟩ : L) ∈ s} := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
    obtain ⟨⟨s, hs, hzs⟩, hd⟩ := hT.elim_directed_family_closed (fun s : {s : Set L // IsClopen s ∧ (⟨z, hzL⟩ : L) ∈ s} => (s : Set L)) (fun s => s.2.1.isClosed) (by
        rw [← connectedComponent_eq_iInter_isClopen, disjoint_left]
        intro w hw1 hw2
        have h1 : (w : ℂ) ∈ connectedComponentIn K z := by
          have h2 : IsPreconnected ((↑) '' connectedComponent (⟨z, hzL⟩ : L) : Set ℂ) := isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
          refine h2.subset_connectedComponentIn ⟨⟨z, hzL⟩, mem_connectedComponent, rfl⟩ ?_ ⟨w, hw2, rfl⟩
          rintro _ ⟨x, -, rfl⟩
          exact x.2.1
        exact (mem_ball_zero_iff.1 (hR h1)).ne (mem_sphere_zero_iff_norm.1 hw1))
      (fun s t => ⟨⟨s ∩ t, s.2.1.inter t.2.1, s.2.2, t.2.2⟩, inter_subset_left, inter_subset_right⟩)
    exact ⟨s, hs, hzs, fun w hw hw' => disjoint_left.1 hd (show w ∈ ((↑) ⁻¹' sphere (0 : ℂ) R : Set L) from hw') hw⟩
  set F : Set ℂ := (↑) '' s with hF
  have hFc : IsCompact F := hs.isClosed.isCompact.image continuous_subtype_val
  have hFb : F ⊆ ball 0 R := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 w.2.2) fun h => hsS w hw (mem_sphere_zero_iff_norm.2 h))
  -- the rest of `K` is closed
  set N : Set ℂ := (↑) '' sᶜ ∪ K \ ball 0 R with hN
  have hNc : IsClosed N := ((hs.compl.isClosed.isCompact.image continuous_subtype_val).isClosed).union (hK.sdiff isOpen_ball)
  have hKN : K ⊆ F ∪ N := fun w hw => by
    by_cases h1 : w ∈ ball (0 : ℂ) R
    · by_cases h2 : (⟨w, hw, ball_subset_closedBall h1⟩ : L) ∈ s
      · exact .inl ⟨_, h2, rfl⟩
      · exact .inr (.inl ⟨_, h2, rfl⟩)
    · exact .inr (.inr ⟨hw, h1⟩)
  have hFN : F ⊆ ball 0 R ∩ Nᶜ := fun w hw => ⟨hFb hw, by
    rintro (⟨x, hx, rfl⟩ | h)
    · obtain ⟨y, hy, hyx⟩ := hw
      exact hx (Subtype.ext hyx ▸ hy)
    · exact h.2 (hFb hw)⟩
  obtain ⟨O, hO, hFO, hOc, -⟩ := exists_open_between_and_isCompact_closure hFc (isOpen_ball.inter hNc.isOpen_compl) hFN
  refine ⟨O, hO, isBounded_ball.subset ((subset_closure.trans hOc).trans inter_subset_left), hFO ⟨⟨z, hzL⟩, hzs, rfl⟩, disjoint_left.2 fun w hw hwK => ?_⟩
  have h1 := hOc (frontier_subset_closure hw)
  have h2 : w ∉ O := by have := hw.2; rwa [hO.interior_eq] at this
  exact (hKN hwK).elim (fun h => h2 (hFO h)) h1.2

/-- The cover of `𝔻 ∖ H` by `z ↦ exp (2πi z)`. -/
def cover (H : Set ℂ) : Set ℂ := {z | exp (2 * π * I * z) ∈ ball (0 : ℂ) 1 \ H}

/-- The inner set of a ring in the unit disc. -/
structure InnerSet (r : ℝ) (H : Set ℂ) : Prop where
  pos : 0 < r
  ball : closedBall (0 : ℂ) r ⊆ H
  sub : H ⊆ Metric.ball 0 1
  closed : IsClosed H
  conn : IsPreconnected H
  compl : IsPreconnected (Metric.ball (0 : ℂ) 1 \ H)

section Cover

variable {r : ℝ} {H : Set ℂ} (N : InnerSet r H)

lemma continuous_exp_two_pi : Continuous fun z : ℂ => exp (2 * π * I * z) := by fun_prop

lemma cover_im_pos {z : ℂ} (hz : z ∈ cover H) : 0 < z.im := by
  have h1 : ‖exp (2 * π * I * z)‖ < 1 := mem_ball_zero_iff.1 hz.1
  rw [norm_exp_two_pi, Real.exp_lt_one_iff, neg_lt_zero] at h1
  exact (pos_iff_pos_of_mul_pos h1).1 Real.two_pi_pos

lemma cover_add {z : ℂ} : z + 1 ∈ cover H ↔ z ∈ cover H := by
  have : exp (2 * π * I * (z + 1)) = exp (2 * π * I * z) := by rw [mul_add, exp_add, mul_one, exp_two_pi_mul_I, mul_one]
  change exp (2 * π * I * (z + 1)) ∈ ball (0 : ℂ) 1 \ H ↔ exp (2 * π * I * z) ∈ ball (0 : ℂ) 1 \ H
  rw [this]

include N

lemma isOpen_cover : IsOpen (cover H) := (isOpen_ball.sdiff N.closed).preimage continuous_exp_two_pi

/-- The points near the line are in the cover. -/
lemma exists_low_strip : ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℂ, 0 < z.im → z.im ≤ ε → z ∈ cover H := by
  have hHc : IsCompact H := Metric.isCompact_of_isClosed_isBounded N.closed (isBounded_ball.subset N.sub)
  obtain ⟨t, ht, hmax⟩ := hHc.exists_isMaxOn ⟨0, N.ball (mem_closedBall_self N.pos.le)⟩ continuous_norm.continuousOn
  have h1 : ‖t‖ < 1 := mem_ball_zero_iff.1 (N.sub ht)
  obtain ⟨m, hm1, hm2⟩ := exists_between h1
  have hm0 : 0 < m := (norm_nonneg t).trans_lt hm1
  have hpi := Real.two_pi_pos
  refine ⟨-Real.log m / (2 * π), div_pos (neg_pos.2 (Real.log_neg hm0 hm2)) hpi, fun z hz0 hz => ⟨mem_ball_zero_iff.2 (norm_exp_lt_one hz0), fun hzH => ?_⟩⟩
  have h2 : ‖exp (2 * π * I * z)‖ ≤ ‖t‖ := hmax hzH
  have h3 : m ≤ ‖exp (2 * π * I * z)‖ := by
    rw [norm_exp_two_pi, ← Real.log_le_iff_le_exp hm0]
    rw [le_div_iff₀ hpi] at hz
    linarith
  linarith

lemma isPreconnected_cover : IsPreconnected (cover H) := by
  obtain ⟨ε, hε, hlow⟩ := exists_low_strip N
  have hx₀ : 0 < (((ε : ℝ) : ℂ) * I).im ∧ (((ε : ℝ) : ℂ) * I).im ≤ ε := by simp [hε]
  refine isPreconnected_exp_preimage_of (isOpen_ball.sdiff N.closed) N.compl (fun h => h.2 (N.ball (mem_closedBall_self N.pos.le))) (Q := {z | 0 < z.im ∧ z.im ≤ ε}) (((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_le ε)).isPreconnected) hx₀
    (fun z hz => hlow z hz.1 hz.2) fun z hz => ?_
  have h1 := congrArg norm hz
  rw [norm_exp_two_pi, norm_exp_two_pi, Real.exp_eq_exp] at h1
  have h2 : z.im = (((ε : ℝ) : ℂ) * I).im := by
    have := mul_left_cancel₀ Real.two_pi_pos.ne' (neg_injective h1)
    exact this
  rw [mem_ofPred_eq, h2]
  exact hx₀

/-- The neighbourhoods of `H` are connected. -/
lemma isPreconnected_thickening {δ : ℝ} (hδ : 0 < δ) : IsPreconnected (thickening δ H) := by
  have hne : H.Nonempty := ⟨0, N.ball (mem_closedBall_self N.pos.le)⟩
  have h1 : thickening δ H = ⋃ x : H, ball (x : ℂ) δ := by ext w; simp [mem_thickening_iff]
  have h2 : thickening δ H = ⋃ x : H, (H ∪ ball (x : ℂ) δ) := by
    rw [h1]
    refine Subset.antisymm (iUnion_mono fun x => subset_union_right) (iUnion_subset fun x => union_subset (fun w hw => mem_iUnion.2 ⟨⟨w, hw⟩, mem_ball_self hδ⟩) (subset_iUnion (fun x : H => ball (x : ℂ) δ) x))
  rw [h2]
  exact isPreconnected_iUnion (by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, mem_iInter.2 fun _ => .inl hx⟩) fun x => IsPreconnected.union (x : ℂ) x.2 (mem_ball_self hδ) N.conn (convex_ball _ _).isPreconnected

/-- **The cover is simply connected**: a bounded hole would be a bounded part of the preimage of `H`, but the preimages of the neighbourhoods of `H` are connected and unbounded. -/
theorem isSimplyConnected_cover : IsSimplyConnected (cover H) := by
  obtain ⟨ε, hε, hlow⟩ := exists_low_strip N
  have hopen := isOpen_cover N
  refine TauCeti.isSimplyConnected_of_filledHull_subset hopen ⟨⟨(ε : ℂ) * I, hlow _ (by simpa using hε) (by simp)⟩, isPreconnected_cover N⟩ fun z hz => ?_
  by_contra hzc
  rw [TauCeti.mem_filledHull_iff] at hz
  have hKc : IsClosed (cover H)ᶜ := hopen.isClosed_compl
  obtain ⟨O, hO, hOb, hzO, hOK⟩ := exists_isolating hKc hzc hz
  -- the lower half plane is in the complement
  have hlower : {w : ℂ | w.im ≤ 0} ⊆ (cover H)ᶜ := fun w hw h => absurd (cover_im_pos h) (not_lt.2 hw)
  obtain ⟨R, hR0, hR⟩ := hOb.subset_ball_lt 0 0
  -- a connected set that meets `O` and leaves it meets the frontier
  have hcross : ∀ S : Set ℂ, IsPreconnected S → (S ∩ O).Nonempty → (S \ O).Nonempty → (S ∩ frontier O).Nonempty := fun S hS h1 h2 => hS.inter_frontier_nonempty h1 h2
  have hzim : 0 < z.im := by
    by_contra h0
    obtain ⟨w, hw1, hw2⟩ := hcross _ (convex_halfSpace_im_le 0).isPreconnected ⟨z, not_lt.1 h0, hzO⟩ ⟨((-R : ℝ) : ℂ) * I, by simp [hR0.le], fun h => by
      have := mem_ball_zero_iff.1 (hR h)
      rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hR0] at this
      exact lt_irrefl _ this⟩
    exact disjoint_left.1 hOK hw2 (hlower hw1)
  have hzH : exp (2 * π * I * z) ∈ H := by
    by_contra h
    exact hzc ⟨mem_ball_zero_iff.2 (norm_exp_lt_one hzim), h⟩
  -- the preimages of the neighbourhoods of `H` meet the frontier of `O`
  have hmeet : ∀ δ : ℝ, 0 < δ → ∃ w ∈ frontier O, infDist (exp (2 * π * I * w)) H < δ := by
    intro δ hδ
    have hne : H.Nonempty := ⟨_, hzH⟩
    have hTc := isPreconnected_thickening N hδ
    have h1 := isPreconnected_exp_preimage isOpen_thickening hTc N.pos (N.ball.trans (self_subset_thickening hδ H))
    set y : ℝ := max R (-(Real.log r / (2 * π))) with hy
    have him : ((y : ℂ) * I).im = y := by simp
    obtain ⟨w, hw1, hw2⟩ := hcross _ h1 ⟨z, self_subset_thickening hδ H hzH, hzO⟩ ⟨(y : ℂ) * I, by
        refine self_subset_thickening hδ H (N.ball (mem_closedBall_zero_iff.2 ?_))
        rw [norm_exp_two_pi, ← Real.le_log_iff_exp_le N.pos, him]
        have h2 : -(Real.log r / (2 * π)) * (2 * π) ≤ y * (2 * π) := mul_le_mul_of_nonneg_right (le_max_right _ _) Real.two_pi_pos.le
        have h3 : -(Real.log r / (2 * π)) * (2 * π) = -Real.log r := by field_simp
        linarith, fun h => by
        have h2 := mem_ball_zero_iff.1 (hR h)
        rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs] at h2
        exact absurd ((le_max_left R _).trans (le_abs_self y)) (not_le.2 h2)⟩
    exact ⟨w, hw2, (mem_thickening_iff_infDist_lt hne).1 hw1⟩
  -- so the preimage of `H` meets it
  have hfc : IsCompact (frontier O) := Metric.isCompact_of_isClosed_isBounded isClosed_frontier (hOb.closure.subset frontier_subset_closure)
  obtain ⟨w₁, hw₁, -⟩ := hmeet 1 one_pos
  obtain ⟨w, hw, hmin⟩ := hfc.exists_isMinOn ⟨w₁, hw₁⟩ ((continuous_infDist_pt H).comp continuous_exp_two_pi).continuousOn
  have h0 : infDist (exp (2 * π * I * w)) H = 0 := by
    by_contra hne
    obtain ⟨w', hw', hlt⟩ := hmeet _ (lt_of_le_of_ne infDist_nonneg (Ne.symm hne))
    exact absurd (hmin hw') (not_le.2 hlt)
  have hwH : exp (2 * π * I * w) ∈ H := (N.closed.mem_iff_infDist_zero ⟨_, hzH⟩).2 h0
  exact disjoint_left.1 hOK hw fun h => h.2 hwH

/-- The cover is a strip or a half plane. -/
theorem exists_strip_or :
    (∃ h : ℝ, 0 < h ∧ ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (cover H) ∧ BijOn ψ (cover H) (strip h) ∧ ∀ z ∈ cover H, ψ (z + 1) = ψ z + 1) ∨
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (cover H) ∧ BijOn ψ (cover H) upper ∧ ((∀ z ∈ cover H, ψ (z + 1) = ψ z + 1) ∨ ∀ z ∈ cover H, ψ (z + 1) = ψ z - 1) := by
  obtain ⟨ε, hε, hlow⟩ := exists_low_strip N
  have hz₀ : (ε : ℂ) * I ∈ cover H := hlow _ (by simpa using hε) (by simp)
  have hu : cover H ≠ univ := fun h => by
    have := cover_im_pos (H := H) (h ▸ mem_univ (0 : ℂ))
    simp at this
  obtain ⟨F, hF, hFi, hFim, -, -, G, hG, hGm, hGl, hGr⟩ := Riem.riemann_mapping (isOpen_cover N) (isSimplyConnected_cover N) hu hz₀
  have hFm : MapsTo F (cover H) (ball 0 1) := fun z hz => hFim ▸ mem_image_of_mem F hz
  have hFb : BijOn F (cover H) (ball 0 1) := ⟨hFm, hFi, hFim.ge⟩
  -- the translation in the coordinate of the disc
  have hsub : ∀ {z : ℂ}, z ∈ cover H → z - 1 ∈ cover H := fun {z} hz => cover_add.1 (by rwa [sub_add_cancel])
  have hg : Hyp.IsDiscAut fun s => F (G s + 1) := by
    refine ⟨hF.comp (hG.add_const 1) fun s hs => cover_add.2 (hGm hs), fun s hs => hFm (cover_add.2 (hGm hs)), fun s => F (G s - 1), hF.comp (hG.sub_const 1) fun s hs => hsub (hGm hs), fun s hs => hFm (hsub (hGm hs)), fun s hs => ?_, fun s hs => ?_⟩
    · change F (G (F (G s + 1)) - 1) = s
      rw [hGl (cover_add.2 (hGm hs)), add_sub_cancel_right, hGr hs]
    · change F (G (F (G s - 1)) + 1) = s
      rw [hGl (hsub (hGm hs)), sub_add_cancel, hGr hs]
  have hfix : ∀ s ∈ ball (0 : ℂ) 1, F (G s + 1) ≠ s := fun s hs h => by
    have h1 := hGl (cover_add.2 (hGm hs))
    rw [h] at h1
    simp at h1
  have hconj : ∀ z ∈ cover H, F (G (F z) + 1) = F (z + 1) := fun z hz => by rw [hGl hz]
  rcases exists_translation hg hfix with ⟨h, hh, Φ, hΦ, hΦb, hΦg⟩ | ⟨Φ, hΦ, hΦb, hΦg⟩
  · refine .inl ⟨h, hh, Φ ∘ F, hΦ.comp hF hFm, hΦb.comp hFb, fun z hz => ?_⟩
    have := hΦg (F z) (hFm hz)
    simp only [hconj z hz] at this
    exact this
  · refine .inr ⟨Φ ∘ F, hΦ.comp hF hFm, hΦb.comp hFb, hΦg.imp (fun h1 z hz => ?_) fun h1 z hz => ?_⟩
    all_goals
      have := h1 (F z) (hFm hz)
      simp only [hconj z hz] at this
      exact this

/-- The second case does not occur. The inverse map would have a bounded height, so far from the line it would move the points `w`, `w + 1` close together; but their images differ by `1`. -/
theorem not_exists_upper {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (cover H)) (hψb : BijOn ψ (cover H) upper) (hψ1 : (∀ z ∈ cover H, ψ (z + 1) = ψ z + 1) ∨ ∀ z ∈ cover H, ψ (z + 1) = ψ z - 1) : False := by
  have hpi := Real.two_pi_pos
  set χ : ℂ → ℂ := Function.invFunOn ψ (cover H) with hχ
  have hχd : DifferentiableOn ℂ χ upper := by
    have := hψ.invFunOn (isOpen_cover N) hψb.injOn
    rwa [hψb.image_eq] at this
  have hχm : ∀ w ∈ upper, χ w ∈ cover H := fun w hw => Function.invFunOn_mem (hψb.surjOn hw)
  have hψχ : ∀ w ∈ upper, ψ (χ w) = w := fun w hw => Function.invFunOn_eq (hψb.surjOn hw)
  have hχψ : ∀ z ∈ cover H, χ (ψ z) = z := fun z hz => hψb.injOn.leftInvOn_invFunOn hz
  -- the height is bounded
  set y₀ : ℝ := -(Real.log r / (2 * π)) with hy₀
  have hbd : ∀ z ∈ cover H, z.im < y₀ := fun z hz => by
    by_contra h
    refine hz.2 (N.ball (mem_closedBall_zero_iff.2 ?_))
    rw [norm_exp_two_pi, ← Real.le_log_iff_exp_le N.pos]
    have h2 : y₀ * (2 * π) ≤ z.im * (2 * π) := mul_le_mul_of_nonneg_right (not_lt.1 h) hpi.le
    have h3 : y₀ * (2 * π) = -Real.log r := by rw [hy₀]; field_simp
    linarith
  -- the derivative at large height
  have hder : ∀ w ∈ upper, ‖deriv χ w‖ ≤ 2 * Real.exp y₀ / w.im := fun w hw => by
    have hw0 : 0 < w.im := hw
    have hsub : ball w w.im ⊆ upper := fun x hx => by
      have h1 := (abs_im_le_norm (x - w)).trans_lt (mem_ball_iff_norm.1 hx)
      rw [sub_im, abs_lt] at h1
      change 0 < x.im
      linarith [h1.1]
    have hE : DifferentiableOn ℂ (fun x => exp (I * χ x)) (ball w w.im) := ((hχd.mono hsub).const_mul I).cexp
    have hmaps : MapsTo (fun x => exp (I * χ x)) (ball w w.im) (closedBall (exp (I * χ w)) 2) := fun x hx => by
      have h1 : ∀ y ∈ upper, ‖exp (I * χ y)‖ ≤ 1 := fun y hy => by
        rw [norm_exp, I_mul_re, Real.exp_le_one_iff, neg_nonpos]
        exact (cover_im_pos (hχm y hy)).le
      rw [mem_closedBall_iff_norm]
      exact (norm_sub_le _ _).trans (by linarith [h1 x (hsub hx), h1 w hw])
    have h1 := Complex.norm_deriv_le_div_of_mapsTo_ball hE hmaps hw0
    have h2 : HasDerivAt (fun x => exp (I * χ x)) (exp (I * χ w) * (I * deriv χ w)) w :=
      (((hχd.differentiableAt (isOpen_upper.mem_nhds hw)).hasDerivAt).const_mul I).cexp
    rw [h2.deriv, norm_mul, norm_mul, norm_I, one_mul, norm_exp, I_mul_re] at h1
    have h3 : Real.exp (-y₀) ≤ Real.exp (-(χ w).im) := Real.exp_le_exp.2 (by linarith [hbd _ (hχm w hw)])
    have h4 : Real.exp (-y₀) * ‖deriv χ w‖ ≤ 2 / w.im := (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans h1
    calc ‖deriv χ w‖ = Real.exp y₀ * (Real.exp (-y₀) * ‖deriv χ w‖) := by rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp y₀ * (2 / w.im) := by gcongr
      _ = _ := by ring
  -- two points at large height
  set Y : ℝ := 2 * Real.exp y₀ + 1 with hY
  have hY0 : 0 < Y := by positivity
  set w₀ : ℂ := (Y : ℂ) * I with hw₀
  have him : w₀.im = Y := by simp [hw₀]
  have hs : ∀ w ∈ {w : ℂ | Y ≤ w.im}, w ∈ upper := fun w hw => hY0.trans_le hw
  have hdist : ∀ w ∈ {w : ℂ | Y ≤ w.im}, ‖w - w₀‖ = 1 → ‖χ w - χ w₀‖ < 1 := fun w hw h1 => by
    have h2 := (convex_halfSpace_im_ge Y).norm_image_sub_le_of_norm_deriv_le (f := χ) (C := 2 * Real.exp y₀ / Y) (fun x hx => hχd.differentiableAt (isOpen_upper.mem_nhds (hs x hx))) (fun x hx => (hder x (hs x hx)).trans (by
      have : Y ≤ x.im := hx
      gcongr)) (show w₀ ∈ {w : ℂ | Y ≤ w.im} from him.ge) hw
    rw [h1, mul_one] at h2
    exact h2.trans_lt ((div_lt_one hY0).2 (by rw [hY]; linarith))
  have hw₀u : w₀ ∈ upper := hs _ him.ge
  rcases hψ1 with h1 | h1
  · have h2 := h1 _ (hχm w₀ hw₀u)
    rw [hψχ w₀ hw₀u] at h2
    have h3 : χ (w₀ + 1) = χ w₀ + 1 := by rw [← h2]; exact hχψ _ (cover_add.2 (hχm w₀ hw₀u))
    have h4 := hdist (w₀ + 1) (by simp [him]) (by simp)
    rw [h3] at h4
    simp at h4
  · have h2 := h1 _ (hχm w₀ hw₀u)
    rw [hψχ w₀ hw₀u] at h2
    have h3 : χ (w₀ - 1) = χ w₀ + 1 := by rw [← h2]; exact hχψ _ (cover_add.2 (hχm w₀ hw₀u))
    have h4 := hdist (w₀ - 1) (by simp [him]) (by simp)
    rw [h3] at h4
    simp at h4

/-- **The universal cover of a ring is a strip**, and the deck transformation is `w ↦ w + 1`. -/
theorem exists_strip : ∃ h : ℝ, 0 < h ∧ ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (cover H) ∧ BijOn ψ (cover H) (strip h) ∧ ∀ z ∈ cover H, ψ (z + 1) = ψ z + 1 := by
  rcases exists_strip_or N with h | ⟨ψ, h1, h2, h3⟩
  · exact h
  · exact (not_exists_upper N h1 h2 h3).elim

end Cover

end

end MLC.Waves
