import MlcUnconditional.OuterRays
import MlcUnconditional.FoldMap

/-!
# Lifts of rays under a quadratic polynomial and under a fold

For stage 7 of `docs/plans/bounded_satellites.md`; the vertical arcs of `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal.

* `exists_path_sqrt`: a path that avoids the critical value lifts under `f = z² + c`.
* **`RayTo.lift`**: a ray from `A` to infinity in `U` that avoids the critical value has a lift from `B`, if `f B = A` and the preimage of `A` is `B`, or `B` and `-B`, disjoint.
* **`RayTo.lift_fold`**: the same for a fold `f_c ∘ ω`.
* **`exists_ray_iterate`**: at a primitive level of a fold, for every time `n` there are rays from all `K i` in the preimage of `U` under `f^n`.
* `rayEnd`: the bush `K 1` with such a ray; it is closed, connected and unbounded and contains the critical value; `disjoint_rayEnd`: it does not meet what `f^n` maps into the system.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {c : ℂ}

/-- **Lifts of paths** that avoid the critical value. -/
theorem exists_path_sqrt {R : ℝ → ℂ} (hR : ContinuousOn R (Ioo 0 1)) (hc : ∀ t ∈ Ioo (0 : ℝ) 1, R t ≠ c) : ∃ R' : ℝ → ℂ, ContinuousOn R' (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1, fc c (R' t) = R t := by
  classical
  have hcov : IsCoveringMapOn (fc c) ({c}ᶜ : Set ℂ) := by
    have h1 := isCoveringMapOn_iterate c 1 (isOpen_compl_singleton (x := c)) fun j hj hj1 h => by
      have : j = 1 := by omega
      subst this
      have h2 : fc c 0 = c := by rw [fc_eq]; ring
      rw [Function.iterate_one, h2] at h; exact h rfl
    rwa [Function.iterate_one] at h1
  have hc' : IsCoveringMap (({c}ᶜ : Set ℂ).restrictPreimage (fc c)) := hcov.isCoveringMap_restrictPreimage
  have hconv : Convex ℝ (Ioo (0 : ℝ) 1) := convex_Ioo 0 1
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have : ContractibleSpace (Ioo (0 : ℝ) 1) := hconv.contractibleSpace ⟨_, hhalf⟩
  have : LocallyPathConnectedSpace (Ioo (0 : ℝ) 1) := isOpen_Ioo.locallyPathConnectedSpace
  set p : C(Ioo (0 : ℝ) 1, ({c}ᶜ : Set ℂ)) := ⟨fun t => ⟨R t, hc t t.2⟩, (continuousOn_iff_continuous_domRestrict.1 hR).subtype_mk _⟩ with hp
  obtain ⟨w, hw⟩ := exists_fc_eq c (R (1 / 2))
  have hwm : w ∈ fc c ⁻¹' ({c}ᶜ : Set ℂ) := by show fc c w ≠ c; rw [hw]; exact hc _ hhalf
  obtain ⟨F, ⟨-, hF2⟩, -⟩ := hc'.existsUnique_continuousMap_lifts p ⟨_, hhalf⟩ ⟨w, hwm⟩ (Subtype.ext hw)
  refine ⟨fun t => if h : t ∈ Ioo (0 : ℝ) 1 then F ⟨t, h⟩ else 0, ?_, fun t ht => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have e : (Ioo (0 : ℝ) 1).domRestrict (fun t => if h : t ∈ Ioo (0 : ℝ) 1 then (F ⟨t, h⟩ : ℂ) else 0) = fun t => (F t : ℂ) := funext fun t => by
      have ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := t.2
      show (if h : (t : ℝ) ∈ Ioo (0 : ℝ) 1 then (F ⟨t, h⟩ : ℂ) else 0) = F t
      rw [dite_eq_left ht]
    rw [e]; exact continuous_subtype_val.comp F.continuous
  · simp only [ht, dite_true]
    exact congrArg Subtype.val (congrFun hF2 ⟨t, ht⟩)

lemma fc_neg (z : ℂ) : fc c (-z) = fc c z := by rw [fc_eq, fc_eq]; ring

/-- What `f` maps near `A` is near the preimage of `A`. -/
lemma exists_near_preimage {A : Set ℂ} (hA : IsCompact A) (hAn : A.Nonempty) {ε : ℝ} : ∃ η > 0, ∀ y, infDist (fc c y) A < η → infDist y (fc c ⁻¹' A) < ε ∨ ε ≤ 0 := by
  rcases le_or_gt ε 0 with hε | hε
  · exact ⟨1, one_pos, fun _ _ => Or.inr hε⟩
  have hN : IsCompact (fc c ⁻¹' cthickening 1 A) := isCompact_preimage_fc hA.cthickening
  have hWc : IsCompact (fc c ⁻¹' cthickening 1 A ∩ {y | ε ≤ infDist y (fc c ⁻¹' A)}) := hN.inter_right (isClosed_le continuous_const (continuous_infDist_pt _))
  generalize hW : fc c ⁻¹' cthickening 1 A ∩ {y | ε ≤ infDist y (fc c ⁻¹' A)} = W at hWc
  have hmem : ∀ y, infDist (fc c y) A < 1 → ε ≤ infDist y (fc c ⁻¹' A) → y ∈ W := fun y h1 h2 => by
    have h3 : fc c y ∈ thickening 1 A := (mem_thickening_iff_infDist_lt hAn).2 h1
    have h4 : fc c y ∈ cthickening 1 A := thickening_subset_cthickening 1 A h3
    have h5 : y ∈ fc c ⁻¹' cthickening 1 A := mem_preimage.2 h4
    rw [← hW]; exact mem_inter h5 h2
  rcases W.eq_empty_or_nonempty with h0 | h0
  · refine ⟨1, one_pos, fun y hy => Or.inl ?_⟩
    by_contra hno
    have := hmem y hy (not_lt.1 hno)
    rw [h0] at this; exact this
  · obtain ⟨y₀, hy₀, hmin⟩ := hWc.exists_isMinOn h0 ((continuous_infDist_pt A).comp (continuous_fc' c)).continuousOn
    have hpos : 0 < infDist (fc c y₀) A := (hA.isClosed.notMem_iff_infDist_pos hAn).1 fun h' => by
      have h4 : ε ≤ infDist y₀ (fc c ⁻¹' A) := by rw [← hW] at hy₀; exact hy₀.2
      have h5 : infDist y₀ (fc c ⁻¹' A) = 0 := infDist_zero_of_mem h'
      linarith
    refine ⟨min 1 (infDist (fc c y₀) A), lt_min one_pos hpos, fun y hy => Or.inl ?_⟩
    by_contra hno
    have h6 : infDist (fc c y₀) A ≤ infDist (fc c y) A := hmin (hmem y (hy.trans_le (min_le_left _ _)) (not_lt.1 hno))
    linarith [hy.trans_le (min_le_right 1 (infDist (fc c y₀) A))]

/-- The lift of a path that comes near `A` comes near the preimage of `A`. -/
lemma eventually_near_preimage {A : Set ℂ} (hA : IsCompact A) (hAn : A.Nonempty) {R R' : ℝ → ℂ} (h : Tendsto (fun t => infDist (R t) A) (𝓝[>] 0) (𝓝 0)) (hR' : ∀ t ∈ Ioo (0 : ℝ) 1, fc c (R' t) = R t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), infDist (R' t) (fc c ⁻¹' A) < ε := by
  obtain ⟨η, hη, h3⟩ := exists_near_preimage (c := c) hA hAn (ε := ε)
  filter_upwards [h.eventually (gt_mem_nhds hη), Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht ht1
  exact (h3 _ (by rw [hR' t ht1]; exact ht)).resolve_right (not_le.2 hε)

/-- **The lift of a ray.** -/
theorem RayTo.lift {A B U : Set ℂ} {R : ℝ → ℂ} (h : RayTo A U R) (hcU : c ∉ U) (hA : IsCompact A) (hAn : A.Nonempty) (hB : IsCompact B) (hBn : B.Nonempty) (hpre : fc c ⁻¹' A = B ∪ (fun z => -z) '' B) (hd : (fun z => -z) '' B = B ∨ Disjoint B ((fun z => -z) '' B)) : ∃ R', RayTo B (fc c ⁻¹' U) R' ∧ ∀ t ∈ Ioo (0 : ℝ) 1, fc c (R' t) = R t := by
  obtain ⟨R₁, h1, h2⟩ := exists_path_sqrt (c := c) h.cont fun t ht e => hcU (by have := h.maps ht; rwa [e] at this)
  have hnB : IsCompact ((fun z : ℂ => -z) '' B) := hB.image continuous_neg
  have hSn : (fc c ⁻¹' A).Nonempty := by rw [hpre]; exact hBn.mono subset_union_left
  have hlim : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), infDist (R₁ t) (fc c ⁻¹' A) < ε := fun ε hε => eventually_near_preimage hA hAn h.first h2 hε
  -- one of the lift and its negative comes near `B`
  obtain ⟨R', h3, h4, h5⟩ : ∃ R' : ℝ → ℂ, ContinuousOn R' (Ioo 0 1) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, fc c (R' t) = R t) ∧ Tendsto (fun t => infDist (R' t) B) (𝓝[>] 0) (𝓝 0) := by
    rcases hd with hd | hd
    · refine ⟨R₁, h1, h2, ?_⟩
      rw [hd, union_self] at hpre
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hlim ε hε] with t ht
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg, ← hpre]; exact ht
    -- two disjoint pieces: the end of the path is near one of them
    obtain ⟨δ, hδ, hdδ⟩ := hd.exists_thickenings hB hnB.isClosed
    obtain ⟨τ, hτ, hτδ⟩ : ∃ τ ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) τ, infDist (R₁ t) (fc c ⁻¹' A) < δ := by
      obtain ⟨u, hu, h6⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 (hlim δ hδ)
      have hu' : 0 < u := hu
      refine ⟨min (u / 2) (1 / 2), ⟨lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩, fun t ht => h6 ⟨ht.1, ht.2.trans_lt ((min_le_left _ _).trans_lt (by linarith))⟩⟩
    have hsub : Ioc 0 τ ⊆ Ioo (0 : ℝ) 1 := fun t ht => ⟨ht.1, ht.2.trans_lt hτ.2⟩
    have hnear : ∀ {y : ℂ} {ε : ℝ}, infDist y (fc c ⁻¹' A) < ε → y ∈ thickening ε B ∨ y ∈ thickening ε ((fun z => -z) '' B) := fun {y ε} hy => by
      have h6 : y ∈ thickening ε (fc c ⁻¹' A) := (mem_thickening_iff_infDist_lt hSn).2 hy
      rw [hpre, thickening_union] at h6; exact h6
    have hcon : IsPreconnected (R₁ '' Ioc 0 τ) := isPreconnected_Ioc.image _ (h1.mono hsub)
    have hor := hcon.subset_or_subset isOpen_thickening isOpen_thickening hdδ (by rintro _ ⟨t, ht, rfl⟩; exact hnear (hτδ t ht))
    have hfin : ∀ {R' : ℝ → ℂ} {B : Set ℂ}, B.Nonempty → (∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ε ≤ δ, infDist (R₁ t) (fc c ⁻¹' A) < ε → infDist (R' t) B < ε) → Tendsto (fun t => infDist (R' t) B) (𝓝[>] 0) (𝓝 0) := by
      intro R' B _ h7
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hlim (min ε δ) (lt_min hε hδ), h7] with t ht h8
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
      exact (h8 _ (min_le_right _ _) ht).trans_le (min_le_left _ _)
    rcases hor with hor | hor
    · refine ⟨R₁, h1, h2, hfin hBn ?_⟩
      filter_upwards [Ioc_mem_nhdsGT hτ.1] with t ht ε hε h7
      refine (mem_thickening_iff_infDist_lt hBn).1 ((hnear h7).resolve_right fun h8 => ?_)
      exact disjoint_left.1 hdδ (hor ⟨t, ht, rfl⟩) (thickening_mono hε _ h8)
    · refine ⟨fun t => -R₁ t, h1.neg, fun t ht => by rw [fc_neg]; exact h2 t ht, hfin hBn ?_⟩
      filter_upwards [Ioc_mem_nhdsGT hτ.1] with t ht ε hε h7
      have h8 := (hnear h7).resolve_left fun h8 => disjoint_left.1 hdδ (thickening_mono hε _ h8) (hor ⟨t, ht, rfl⟩)
      obtain ⟨_, ⟨z, hz, rfl⟩, hzd⟩ := mem_thickening_iff.1 h8
      refine (infDist_le_dist_of_mem hz).trans_lt ?_
      rwa [← dist_neg_neg, neg_neg]
  refine ⟨R', ⟨h3, fun t ht => by show fc c (R' t) ∈ U; rw [h4 t ht]; exact h.maps ht, h5, ?_⟩, h4⟩
  -- it tends to infinity
  rw [Filter.tendsto_atTop]
  intro b
  filter_upwards [h.last.eventually (eventually_ge_atTop ((max b 0) ^ 2 + ‖c‖)), Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht ht1
  have h6 : ‖R t‖ ≤ ‖R' t‖ ^ 2 + ‖c‖ := by rw [← h4 t ht1, fc_eq, ← norm_pow]; exact norm_add_le _ _
  have h7 : (max b 0) ^ 2 ≤ ‖R' t‖ ^ 2 := by linarith
  exact (le_max_left b 0).trans ((sq_le_sq₀ (le_max_right b 0) (norm_nonneg _)).1 h7)

/-- **The lift of a ray under a fold.** -/
theorem RayTo.lift_fold {ω : ℂ ≃ₜ ℂ} {A B U : Set ℂ} {R : ℝ → ℂ} (h : RayTo A U R) (hcU : c ∉ U) (hA : IsCompact A) (hAn : A.Nonempty) (hB : IsCompact B) (hBn : B.Nonempty) (hpre : fold ω c ⁻¹' A = B ∪ foldNeg ω '' B) (hd : foldNeg ω '' B = B ∨ Disjoint B (foldNeg ω '' B)) :
    ∃ R', RayTo B (fold ω c ⁻¹' U) R' ∧ ∀ t ∈ Ioo (0 : ℝ) 1, fold ω c (R' t) = R t := by
  have hneg : (fun z : ℂ => -z) '' (ω '' B) = ω '' (foldNeg ω '' B) := by
    rw [image_image, image_image]; exact image_congr fun z _ => by rw [foldNeg, ω.apply_symm_apply]
  have hpre' : fc c ⁻¹' A = ω '' B ∪ (fun z => -z) '' (ω '' B) := by
    rw [hneg, ← image_union, ← hpre]
    ext z; constructor
    · exact fun hz => ⟨ω.symm z, by show fc c (ω (ω.symm z)) ∈ A; rw [ω.apply_symm_apply]; exact hz, ω.apply_symm_apply z⟩
    · rintro ⟨w, hw, rfl⟩; exact hw
  obtain ⟨R', h1, h2⟩ := h.lift (B := ω '' B) (c := c) hcU hA hAn (hB.image ω.continuous) (hBn.image _) hpre' (hd.imp (fun h => by rw [hneg, h]) fun h => by rw [hneg]; exact (disjoint_image_iff ω.injective).2 h)
  refine ⟨fun t => ω.symm (R' t), ⟨ω.symm.continuous.comp_continuousOn h1.cont, fun t ht => ?_, ?_, ?_⟩, fun t ht => ?_⟩
  · show fc c (ω (ω.symm (R' t))) ∈ U
    rw [ω.apply_symm_apply]; exact h1.maps ht
  · -- near the bush
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h3⟩ := (hB.image ω.continuous).exists_thickening_subset_open ((isOpen_thickening (δ := ε) (E := B)).preimage ω.symm.continuous) (by
      rintro _ ⟨z, hz, rfl⟩; show ω.symm (ω z) ∈ thickening ε B; rw [ω.symm_apply_apply]; exact self_subset_thickening hε _ hz)
    filter_upwards [h1.first.eventually (gt_mem_nhds hδ)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]
    exact (mem_thickening_iff_infDist_lt hBn).1 (h3 ((mem_thickening_iff_infDist_lt (hBn.image _)).2 ht))
  · -- to infinity
    have h3 : Tendsto R' (𝓝[<] 1) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]; exact h1.last
    exact tendsto_norm_cocompact_atTop.comp (ω.symm.isClosedEmbedding.tendsto_cocompact.comp h3)
  · show fc c (ω (ω.symm (R' t))) = R t
    rw [ω.apply_symm_apply]; exact h2 t ht

variable {ω : ℂ ≃ₜ ℂ} {k : ℕ} {K : Fin k → Set ℂ} {F : Set ℂ}

/-- **Rays of all orders at a primitive level.** `F` is a compact set that contains the `K i`. -/
theorem exists_ray_iterate (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) {next : Fin k → Fin k} (hpre : ∀ i, fold ω c ⁻¹' K (next i) = K i ∪ foldNeg ω '' K i) (hd : ∀ i, foldNeg ω '' K i = K i ∨ Disjoint (K i) (foldNeg ω '' K i))
    (himg : ∀ i, fold ω c '' K i = K (next i)) (hcF : c ∈ ⋃ i, K i) (hKF : ⋃ i, K i ⊆ F) (h0 : ∀ i, ∃ R, RayTo (K i) (outer F) R) (n : ℕ) : ∀ i, ∃ R, RayTo (K i) ((fold ω c)^[n] ⁻¹' outer F) R := by
  have hinv : ∀ m : ℕ, ∀ z ∈ ⋃ i, K i, (fold ω c)^[m] z ∈ ⋃ i, K i := fun m z hz => by
    induction m with
    | zero => exact hz
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨i, hi⟩ := mem_iUnion.1 ih
      exact mem_iUnion.2 ⟨next i, himg i ▸ mem_image_of_mem _ hi⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro i
    obtain ⟨R, hR⟩ := ih (next i)
    obtain ⟨R', hR', -⟩ := hR.lift_fold (B := K i) (ω := ω) (c := c) (fun h => (outer_subset F h) (hKF (hinv n c hcF))) (hK _) (hKn _) (hK i) (hKn i) (hpre i) (hd i)
    exact ⟨R', by rw [Function.iterate_succ, preimage_comp]; exact hR'⟩

/-- A bush with a ray. -/
def rayEnd (A : Set ℂ) (R : ℝ → ℂ) : Set ℂ := A ∪ R '' Ioo 0 1

/-- **What is mapped into the system does not meet the rays.** -/
lemma disjoint_rayEnd {A W : Set ℂ} {R : ℝ → ℂ} {n : ℕ} (h : RayTo A ((fold ω c)^[n] ⁻¹' outer F) R) (hW : (fold ω c)^[n] '' W ⊆ F) (hAW : Disjoint W A) : Disjoint W (rayEnd A R) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  rcases hz' with h1 | ⟨t, ht, rfl⟩
  · exact disjoint_left.1 hAW hz h1
  · exact outer_subset F (h.maps ht) (hW ⟨_, hz, rfl⟩)

end

end MLC.Waves
