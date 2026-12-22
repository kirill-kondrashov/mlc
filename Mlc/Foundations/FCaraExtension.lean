import Mlc.Foundations.FWindSep
import TauCeti.Analysis.Complex.Conformal.Caratheodory

/-!
# Carathéodory's continuity theorem from the complement

Let `f` be holomorphic and injective on a disc, with bounded image `Ω`. Tau Ceti proves that `f`
extends continuously to the closed disc exactly when `∂Ω` is locally connected
(`TauCeti.exists_continuousOn_closedBall_eqOn_iff_locallyConnectedSpace_frontier`). This file proves
the extension from the local connectivity of the *complement* of `Ω`, the condition (iv) of
Pommerenke, *Boundary behaviour of conformal maps*, Theorem 2.1:

* `exists_continuousOn_closedBall_of_compl_joined`: if near points of `∂Ω` are joined by small
  connected subsets of `ℂ ∖ Ω`, then `f` extends continuously to the closed disc;
* `locallyConnectedSpace_of_frontier`: a closed plane set with a compact locally connected boundary
  is locally connected (the elementary half of the passage between a set and its boundary).

Proof of the first statement. The length–area method (Tau Ceti) gives at every boundary point a
crosscut of small radius `ρ` whose image is a short arc `γ` with ends `u, v ∈ ∂Ω`. Join `u` to `v` by
a small connected `C ⊆ ℂ ∖ Ω` and put `K = γ ∪ C̄`. The two sides of the crosscut have images that
`K ∪ (ℂ ∖ Ω)` separates; `ℂ ∖ Ω` does not separate them, because `Ω` is connected, and
`K ∩ (ℂ ∖ Ω) = C̄` is connected, so `K` separates them by Janiszewski's theorem (`janiszewski`). So one
of the sides lies in a bounded component of `ℂ ∖ K` and has diameter at most `diam K`; the far side is
too wide, so it is the near side.
-/

open Bornology Complex Filter Metric Set Topology

namespace MLC.Foundations.Cara

/-- The two sides of a crosscut: if `K` contains the image of the crosscut and meets `ℂ ∖ Ω` in a
connected set, then `K` separates the images of the two sides. -/
theorem not_mem_component_of_crosscut {Ω A B S K : Set ℂ} (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (hΩb : IsBounded Ω) (hAo : IsOpen A) (hBo : IsOpen B) (hAB : Disjoint A B)
    (hΩ : Ω ⊆ A ∪ B ∪ S) (hAΩ : A ⊆ Ω) (hBΩ : B ⊆ Ω) (hSK : S ⊆ K)
    (hK : IsCompact K) (hKc : IsPreconnected (K ∩ Ωᶜ)) {a b : ℂ} (ha : a ∈ A) (hb : b ∈ B)
    (haK : a ∉ K) (hbK : b ∉ K) : b ∉ connectedComponentIn Kᶜ a := by
  intro hab
  obtain ⟨R, hR⟩ := (hΩb.union hK.isBounded).subset_closedBall 0
  set L : Set ℂ := Ωᶜ ∩ closedBall 0 R with hL
  have hLc : IsCompact L := (isCompact_closedBall 0 R).inter_left hΩo.isClosed_compl
  have hKL : K ∩ L = K ∩ Ωᶜ := by
    ext z
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hR (Or.inr h.1)⟩⟩
  have haL : a ∉ L := fun h => h.1 (hAΩ ha)
  have hbL : b ∉ L := fun h => h.1 (hBΩ hb)
  have hLab : b ∈ connectedComponentIn Lᶜ a :=
    hΩc.subset_connectedComponentIn (hAΩ ha) (show Ω ⊆ Lᶜ from fun _ hz h => h.1 hz) (hBΩ hb)
  have key := MLC.Foundations.Wind.janiszewski hK hLc (hKL ▸ hKc) haK haL hbK hbL hab hLab
  -- the complement of `K ∪ L` splits into `A` and the rest
  have hsub : connectedComponentIn (K ∪ L)ᶜ a ⊆ A ∪ (B ∪ (closedBall 0 R)ᶜ) := by
    intro z hz
    have hz' := connectedComponentIn_subset _ _ hz
    by_cases hzΩ : z ∈ Ω
    · rcases hΩ hzΩ with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact absurd (Or.inl (hSK h)) hz'
    · exact Or.inr (Or.inr fun hzR => hz' (Or.inr ⟨hzΩ, hzR⟩))
  have hdisj : Disjoint A (B ∪ (closedBall (0 : ℂ) R)ᶜ) :=
    disjoint_union_right.2 ⟨hAB, disjoint_left.2 fun z hz h => h (hR (Or.inl (hAΩ hz)))⟩
  have haM : a ∈ connectedComponentIn (K ∪ L)ᶜ a :=
    mem_connectedComponentIn fun h => h.elim haK haL
  have := isPreconnected_connectedComponentIn.subset_left_of_subset_union hAo
    (hBo.union isClosed_closedBall.isOpen_compl) hdisj hsub ⟨a, haM, ha⟩ key
  exact disjoint_left.1 hAB this hb

/-- Of two points separated by a bounded set `K`, one lies in the filled hull of `K`. -/
theorem mem_filledHull_or_of_separated {K : Set ℂ} (hK : IsBounded K) {a b : ℂ}
    (h : b ∉ connectedComponentIn Kᶜ a) :
    a ∈ TauCeti.filledHull K ∨ b ∈ TauCeti.filledHull K := by
  by_contra! hcon
  have hrank : (1 : Cardinal) < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
  exact h (TauCeti.compl_filledHull_eq_connectedComponentIn hrank hK hcon.1 ▸ hcon.2)

variable {f : ℂ → ℂ} {c ζ : ℂ} {r : ℝ}

/-- **Small crosscut neighbourhoods from the complement.** -/
theorem exists_diam_image_le_of_compl_joined (hr : 0 < r) (hf : DifferentiableOn ℂ f (ball c r))
    (hinj : InjOn f (ball c r)) (hb : IsBounded (f '' ball c r))
    (hjoin : ∀ ε > 0, ∃ δ > 0, ∀ u ∈ frontier (f '' ball c r), ∀ v ∈ frontier (f '' ball c r),
      dist u v < δ → ∃ C ⊆ (f '' ball c r)ᶜ, IsConnected C ∧ u ∈ C ∧ v ∈ C ∧ IsBounded C ∧
        diam C ≤ ε)
    (hζ : dist ζ c = r) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, diam (f '' (ball c r ∩ ball ζ ρ)) ≤ ε := by
  set Ω : Set ℂ := f '' ball c r with hΩdef
  have hΩo : IsOpen Ω := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hf hinj
  have hΩc : IsPreconnected Ω := (convex_ball c r).isPreconnected.image f hf.continuousOn
  -- the far side stays wide
  have hc : c ∈ ball c r := mem_ball_self hr
  have hc' : c + ((r / 2 : ℝ) : ℂ) ∈ ball c r := by
    simp only [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr)]
    linarith
  have hne : c ≠ c + ((r / 2 : ℝ) : ℂ) := by simp [hr.ne']
  have hζball : ζ ∉ ball c r := by simp [mem_ball, hζ]
  have hnontriv : (f '' (ball c r \ closedBall ζ 0)).Nontrivial := by
    rw [closedBall_zero, sdiff_singleton_eq_self hζball]
    exact ⟨_, mem_image_of_mem f hc, _, mem_image_of_mem f hc', fun h => hne (hinj hc hc' h)⟩
  obtain ⟨d, hd, ρ₀, hρ₀, hfar⟩ :=
    TauCeti.exists_pos_forall_le_diam_image_sdiff_closedBall hnontriv hb
  -- a short crosscut with ends joined in the complement
  set η : ℝ := min ε (d / 2) with hη
  have hηpos : 0 < η := lt_min hε (half_pos hd)
  obtain ⟨δ, hδ, hjoinδ⟩ := hjoin (η / 2) (half_pos hηpos)
  set κ : ℝ := min (η / 2) (δ / 2) with hκdef
  have hκ : 0 < κ := lt_min (half_pos hηpos) (half_pos hδ)
  obtain ⟨ρ, hρmem, hlen, hcross, -⟩ :=
    TauCeti.exists_diam_image_ball_inter_sphere_le_and_circleImageLength_ne_top (ζ := ζ) hf
      (TauCeti.lintegral_enorm_deriv_sq_ne_top_of_isBounded
        (fun _ hz => hf.differentiableAt (isOpen_ball.mem_nhds hz))
        measurableSet_ball.nullMeasurableSet hinj hb) hκ
      (lt_min hρ₀ (by linarith : (0 : ℝ) < 2 * r))
  have hρ : 0 < ρ := hρmem.1
  have hρρ₀ : ρ ≤ ρ₀ := hρmem.2.le.trans (min_le_left _ _)
  have hρr : ρ < 2 * r := hρmem.2.trans_le (min_le_right _ _)
  obtain ⟨u, v, γ, hγ, -, -, hu, hv, -, hγt⟩ :=
    TauCeti.exists_path_range_eq_closure_image_ball_inter_sphere_of_injOn hζ hρ hρr hf hinj hlen
  set S : Set ℂ := f '' (ball c r ∩ sphere ζ ρ) with hS
  have hdγ : diam (range γ) ≤ κ := by rwa [hγ, diam_closure]
  have hγb : IsBounded (range γ) := (isCompact_range γ.continuous).isBounded
  obtain ⟨C, hCs, hCc, huC, hvC, hCb, hCd⟩ := hjoinδ u hu v hv
    ((dist_le_diam_of_mem hγb ⟨0, γ.source⟩ ⟨1, γ.target⟩).trans_lt
      (hdγ.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hδ))))
  have hClC : closure C ⊆ Ωᶜ := hΩo.isClosed_compl.closure_subset_iff.2 hCs
  set K : Set ℂ := range γ ∪ closure C with hKdef
  have hKcpt : IsCompact K := (isCompact_range γ.continuous).union hCb.isCompact_closure
  have hSK : S ⊆ K := (subset_closure.trans hγ.ge).trans subset_union_left
  have hKd : diam K ≤ η := by
    calc diam K ≤ diam (range γ) + diam (closure C) :=
          diam_union' ⟨u, ⟨0, γ.source⟩, subset_closure huC⟩
      _ ≤ η / 2 + η / 2 := by
          rw [diam_closure]; exact add_le_add (hdγ.trans (min_le_left _ _)) hCd
      _ = η := add_halves η
  -- `K` meets the complement of `Ω` in `closure C`
  have hφ := TauCeti.arccos_div_two_mul_pos hr hρr
  have hγΩ : ∀ t, γ t ∈ closure C ∨ γ t ∈ S := by
    intro t
    rcases eq_or_ne t 0 with rfl | h0
    · left; rw [γ.source]; exact subset_closure huC
    rcases eq_or_ne t 1 with rfl | h1
    · left; rw [γ.target]; exact subset_closure hvC
    right
    have ht0 : (0 : ℝ) < t := unitInterval.pos_iff_ne_zero.2 h0
    have ht1 : (t : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h1
    rw [hγt t ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩]
    refine mem_image_of_mem f ?_
    rw [TauCeti.ball_inter_sphere_eq_circleMap_image_Ioo hζ hρ hρr]
    refine mem_image_of_mem _ ?_
    rw [AffineMap.lineMap_apply_ring']
    constructor <;> nlinarith
  have hSΩ : S ⊆ Ω := image_mono inter_subset_left
  have hKΩ : K ∩ Ωᶜ = closure C := by
    refine Subset.antisymm ?_ fun z hz => ⟨Or.inr hz, hClC hz⟩
    rintro z ⟨⟨t, rfl⟩ | hz, hzΩ⟩
    · exact (hγΩ t).resolve_right fun h => hzΩ (hSΩ h)
    · exact hz
  -- the two sides
  set A : Set ℂ := f '' (ball c r ∩ ball ζ ρ) with hA
  set B : Set ℂ := f '' (ball c r \ closedBall ζ ρ) with hB
  have hAo : IsOpen A := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (isOpen_ball.inter isOpen_ball) (hf.mono inter_subset_left) (hinj.mono inter_subset_left)
  have hBo : IsOpen B := TauCeti.isOpen_image_of_differentiableOn_of_injOn
    (isOpen_ball.sdiff isClosed_closedBall) (hf.mono sdiff_subset) (hinj.mono sdiff_subset)
  have hAc : IsConnected A := (TauCeti.isConnected_ball_inter_ball hr hρ
    (by rw [dist_comm, hζ]; linarith)).image f (hf.continuousOn.mono inter_subset_left)
  have hBc : IsConnected B := (TauCeti.isConnected_ball_diff_closedBall hζ hρ hρr).image f
    (hf.continuousOn.mono sdiff_subset)
  have hAΩ : A ⊆ Ω := image_mono inter_subset_left
  have hBΩ : B ⊆ Ω := image_mono sdiff_subset
  have hABd : Disjoint A B := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    have := hinj hw.1 hz.1 hwz
    subst this
    exact hw.2 (ball_subset_closedBall hz.2)
  have hKdisj : ∀ T ⊆ ball c r, Disjoint T (sphere ζ ρ) → Disjoint (f '' T) K := by
    intro T hT hTS
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzK
    have hzS : f z ∈ S := by
      rcases hzK with ⟨t, ht⟩ | h
      · exact ht ▸ (hγΩ t).resolve_left fun h => hClC h (ht ▸ mem_image_of_mem f (hT hz))
      · exact absurd (mem_image_of_mem f (hT hz)) (hClC h)
    obtain ⟨w, hw, hwz⟩ := hzS
    have := hinj hw.1 (hT hz) hwz
    subst this
    exact disjoint_left.1 hTS hz hw.2
  have hAK : Disjoint A K := hKdisj _ inter_subset_left
    (disjoint_left.2 fun z hz h => (mem_ball.1 hz.2).ne (mem_sphere.1 h))
  have hBK : Disjoint B K := hKdisj _ sdiff_subset
    (disjoint_left.2 fun z hz h => hz.2 (sphere_subset_closedBall h))
  have hcover : Ω ⊆ A ∪ B ∪ S := by
    rintro _ ⟨z, hz, rfl⟩
    rcases lt_trichotomy (dist z ζ) ρ with h | h | h
    · exact Or.inl (Or.inl ⟨z, ⟨hz, h⟩, rfl⟩)
    · exact Or.inr ⟨z, ⟨hz, h⟩, rfl⟩
    · exact Or.inl (Or.inr ⟨z, ⟨hz, fun h' => (mem_closedBall.1 h').not_gt h⟩, rfl⟩)
  obtain ⟨a, ha⟩ := hAc.nonempty
  obtain ⟨b, hbB⟩ := hBc.nonempty
  have haK := disjoint_left.1 hAK ha
  have hbK := disjoint_left.1 hBK hbB
  have hsep := not_mem_component_of_crosscut hΩo hΩc hb hAo hBo hABd hcover hAΩ hBΩ hSK hKcpt
    (hKΩ ▸ hCc.isPreconnected.closure) ha hbB haK hbK
  refine ⟨ρ, hρ, ?_⟩
  rcases mem_filledHull_or_of_separated hKcpt.isBounded hsep with h | h
  · exact (hAc.isPreconnected.diam_le_diam_of_disjoint hAK ⟨a, ha, h⟩ hKcpt.isBounded).trans
      (hKd.trans (min_le_left _ _))
  · have h1 := hBc.isPreconnected.diam_le_diam_of_disjoint hBK ⟨b, hbB, h⟩ hKcpt.isBounded
    have h2 := hfar ρ hρρ₀
    have h3 : η ≤ d / 2 := min_le_right _ _
    linarith

/-- **Carathéodory's continuity theorem from the complement** (Pommerenke, Theorem 2.1,
(iv) ⇒ (i)): a holomorphic injection of a disc onto a bounded domain `Ω`, such that near points of
`∂Ω` are joined by small connected subsets of `ℂ ∖ Ω`, extends continuously to the closed disc. -/
theorem exists_continuousOn_closedBall_of_compl_joined (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hinj : InjOn f (ball c r))
    (hb : IsBounded (f '' ball c r))
    (hjoin : ∀ ε > 0, ∃ δ > 0, ∀ u ∈ frontier (f '' ball c r), ∀ v ∈ frontier (f '' ball c r),
      dist u v < δ → ∃ C ⊆ (f '' ball c r)ᶜ, IsConnected C ∧ u ∈ C ∧ v ∈ C ∧ IsBounded C ∧
        diam C ≤ ε) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall c r) ∧ EqOn F f (ball c r) := by
  have h := TauCeti.exists_continuousOn_closure_eqOn_of_isBounded hf.continuousOn hb
    fun w hw => TauCeti.subsingleton_clusterSetOn_of_forall_exists fun ε hε => by
      rw [frontier_ball c hr.ne'] at hw
      obtain ⟨ρ, hρ, hdiam⟩ := exists_diam_image_le_of_compl_joined hr hf hinj hb hjoin
        (mem_sphere.1 hw) hε
      exact ⟨ρ, hρ, fun _ hx _ hy => (dist_le_diam_of_mem (hb.subset (image_mono inter_subset_left))
        (mem_image_of_mem f hx) (mem_image_of_mem f hy)).trans hdiam⟩
  rwa [closure_ball c hr.ne'] at h

/-! ### A closed set and its boundary -/

/-- Walking from a point of a closed set along a segment that leaves it, one meets the boundary, and
the segment up to there lies in the set. -/
theorem exists_first_exit {K : Set ℂ} (hK : IsClosed K) {a b : ℂ} (ha : a ∈ K)
    (hab : ¬ segment ℝ a b ⊆ K) :
    ∃ p ∈ segment ℝ a b, p ∈ frontier K ∧ segment ℝ a p ⊆ K := by
  let g : ℝ → ℂ := fun t => AffineMap.lineMap a b t
  have hg : Continuous g := AffineMap.lineMap_continuous
  obtain ⟨y, hy, hyK⟩ := not_subset.1 hab
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  set T : Set ℝ := Icc 0 1 ∩ {t | g t ∉ K} with hT
  have hTne : T.Nonempty := ⟨s, hs, hyK⟩
  have hTb : BddBelow T := ⟨0, fun t ht => ht.1.1⟩
  set τ := sInf T with hτ
  have hτ0 : 0 ≤ τ := le_csInf hTne fun t ht => ht.1.1
  have hτ1 : τ ≤ 1 := (csInf_le hTb ⟨hs, hyK⟩).trans hs.2
  have hlt : ∀ t, 0 ≤ t → t < τ → g t ∈ K := fun t h0 ht => by
    by_contra h
    exact (notMem_of_lt_csInf ht hTb) ⟨⟨h0, ht.le.trans hτ1⟩, h⟩
  have hτK : g τ ∈ K := by
    rcases hτ0.eq_or_lt with h | h
    · rw [← h]; simpa [g] using ha
    · refine hK.closure_subset_iff.2 (fun _ hz => hz) (?_ : g τ ∈ closure K)
      have : τ ∈ closure (Ico 0 τ) := by
        rw [closure_Ico h.ne]; exact right_mem_Icc.2 h.le
      exact map_mem_closure hg this fun t ht => hlt t ht.1 ht.2
  have hτc : g τ ∈ closure Kᶜ :=
    map_mem_closure hg (csInf_mem_closure hTne hTb) fun t ht => ht.2
  refine ⟨g τ, ?_, ?_, ?_⟩
  · rw [segment_eq_image_lineMap]; exact ⟨τ, ⟨hτ0, hτ1⟩, rfl⟩
  · rw [frontier_eq_closure_inter_closure]; exact ⟨subset_closure hτK, hτc⟩
  · rw [segment_eq_image_lineMap]
    rintro _ ⟨t, ht, rfl⟩
    have he : AffineMap.lineMap a (g τ) t = g (t * τ) := by
      simp only [g, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right,
        Complex.real_smul]
      push_cast; ring
    show AffineMap.lineMap a (g τ) t ∈ K
    rw [he]
    rcases (mul_le_of_le_one_left hτ0 ht.2).eq_or_lt with h | h
    · rw [h]; exact hτK
    · exact hlt _ (mul_nonneg ht.1 hτ0) h

/-- **A closed plane set with a compact, locally connected boundary is locally connected.** -/
theorem locallyConnectedSpace_of_frontier {K : Set ℂ} (hK : IsClosed K)
    (hc : IsCompact (frontier K)) [LocallyConnectedSpace (frontier K)] :
    LocallyConnectedSpace K := by
  refine TauCeti.IsUniformlyLocallyConnected.locallyConnectedSpace
    (TauCeti.isUniformlyLocallyConnected_def.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, hjoin⟩ := hc.isUniformlyLocallyConnected.exists_isConnected
    (by positivity : (0 : ℝ) < ε / 4)
  refine ⟨min δ (ε / 8), lt_min hδ (by positivity), fun a ha b hb hab => ?_⟩
  have habδ : dist a b < δ := hab.trans_le (min_le_left _ _)
  have habε : dist a b < ε / 8 := hab.trans_le (min_le_right _ _)
  have hnear : ∀ x ∈ segment ℝ a b, dist x a ≤ dist a b := fun x hx => by
    have h := mem_closedBall.1 (segment_subset_closedBall_left a b hx)
    linarith [dist_comm a b]
  by_cases hseg : segment ℝ a b ⊆ K
  · refine ⟨segment ℝ a b, hseg, (convex_segment a b).isConnected ⟨a, left_mem_segment ℝ a b⟩,
      left_mem_segment ℝ a b, right_mem_segment ℝ a b, fun x hx y hy => ?_⟩
    linarith [dist_triangle_right x y a, hnear x hx, hnear y hy]
  have hseg' : ¬ segment ℝ b a ⊆ K := by rwa [segment_symm]
  obtain ⟨p, hp, hpK, hap⟩ := exists_first_exit hK ha hseg
  obtain ⟨q, hq, hqK, hbq⟩ := exists_first_exit hK hb hseg'
  rw [segment_symm] at hq
  have hpq : dist p q < δ := by
    refine lt_of_le_of_lt ?_ habδ
    calc dist p q ≤ diam (segment ℝ a b) := dist_le_diam_of_mem
          (isBounded_closedBall.subset (segment_subset_closedBall_left a b)) hp hq
      _ = dist a b := by
          rw [← convexHull_pair, convexHull_diam, diam_pair]
  obtain ⟨C, hCs, hCc, hpC, hqC, hCd⟩ := hjoin p hpK q hqK hpq
  have hapS : segment ℝ a p ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hp
  have hbqS : segment ℝ b q ⊆ segment ℝ a b :=
    (convex_segment a b).segment_subset (right_mem_segment ℝ a b) hq
  have hcp : IsConnected (segment ℝ a p) :=
    (convex_segment a p).isConnected ⟨a, left_mem_segment ℝ a p⟩
  have hcq : IsConnected (segment ℝ b q) :=
    (convex_segment b q).isConnected ⟨b, left_mem_segment ℝ b q⟩
  have hfin : ∀ x ∈ segment ℝ a p ∪ C ∪ segment ℝ b q, dist x a ≤ ε / 2 := by
    rintro x ((hx | hx) | hx)
    · linarith [hnear x (hapS hx)]
    · linarith [dist_triangle x p a, hCd x hx p hpC, hnear p hp]
    · linarith [hnear x (hbqS hx)]
  refine ⟨segment ℝ a p ∪ C ∪ segment ℝ b q, ?_, ?_, ?_, ?_, fun x hx y hy => ?_⟩
  · exact union_subset (union_subset hap (hCs.trans hK.frontier_subset)) hbq
  · exact (hcp.union ⟨p, right_mem_segment ℝ a p, hpC⟩ hCc).union
      ⟨q, Or.inr hqC, right_mem_segment ℝ b q⟩ hcq
  · exact Or.inl (Or.inl (left_mem_segment ℝ a p))
  · exact Or.inr (left_mem_segment ℝ b q)
  · linarith [dist_triangle_right x y a, hfin x hx, hfin y hy]

end MLC.Foundations.Cara
