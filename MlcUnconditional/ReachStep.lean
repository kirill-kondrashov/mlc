import MlcUnconditional.LiftedArcs
import MlcUnconditional.FoldMap

/-!
# If the image of a bush can be reached from outside, so can the bush

For stage 7 of `docs/plans/bounded_satellites.md`; the vertical arcs of `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal; that an invariant system lets vertical arcs be lifted is Kahn's idea, the proof is another one.

`f = fold ω c` is a quadratic-like map in the form `f_c ∘ ω`; for `ω = id` it is `z² + c`. `F` is the union of the bushes `K i` and of the perpendiculars of a system of classes. The system is *invariant*: every class of it contains a simple arc whose pieces between the islands are trivial, or have images in classes of the system.

* `Invariant`: this property, for the arcs that do not end at the bush `K t`.
* **`reach_step`**: if `f (K t) = K u`, the bush `K t` is an island, and `K u` can be reached, then `K t` can be reached.

The outer component of the complement of `F` has as preimage the outer component of the complement of `f⁻¹ F`. So `K t` can be reached off the lifts of the arcs of the system. The logarithm of `z - x`, `x ∈ K t`, compares the chains of these lifts with the arcs themselves. No arc is lifted along a bush, and no geodesics are compared.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {P P' : ℂ → ℂ} {Y Y' : Set ℂ} {k k' : ℕ} {E' : Set ℂ} {z' : ℂ} {K : Fin k → Set ℂ} {I : Fin k' → Set ℂ} {Pa : Fin k → ℂ → ℂ} {Pa' : Fin k' → ℂ → ℂ} {b : Fin k' → Fin k} {α : Type*} {L M : α → Seg} {xs ys : α → ℝ} {h h' : α → Fin k} {t u : Fin k} {c₀ : Fin k'}

/-- The arc of the class `a` as a path. -/
def arcPath (P : ℂ → ℂ) (xs ys : α → ℝ) (a : α) : ℝ → ℂ := (P ∘ uncayley) ∘ geodPath (xs a) (ys a)

/-- **The system is invariant**, for the arcs that do not end at `K t`: each class contains a simple closed arc all whose pieces between the islands are trivial, or have images in classes of the system, in one of the two directions. -/
def Invariant (g : ℂ → ℂ) (P : ℂ → ℂ) (Y Y' : Set ℂ) (K : Fin k → Set ℂ) (I : Fin k' → Set ℂ) (Pa : Fin k → ℂ → ℂ) (b : Fin k' → Fin k) (xs ys : α → ℝ) (h h' : α → Fin k) (t : Fin k) : Prop :=
  ∀ a, h a ≠ t → h' a ≠ t → ∃ γ, Bridge Y (K (h a)) (K (h' a)) γ ∧ SameLifts P (Pa (h a)) (Pa (h' a)) γ (arcPath P xs ys a) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, γ x ∉ ⋃ d, I d → γ x ∈ Y') ∧
    ∀ (s v : ℝ) (d d' : Fin k'), 0 ≤ s → s < v → v ≤ 1 → γ s ∈ I d → γ v ∈ I d' → MapsTo γ (Ioo s v) Y' → (d = d' ∧ Trivial Y' (I d) (piece γ s v)) ∨
      ∃ a', (h a' = b d ∧ h' a' = b d' ∧ SameLifts P (Pa (b d)) (Pa (b d')) (g ∘ piece γ s v) (arcPath P xs ys a')) ∨ (h' a' = b d ∧ h a' = b d' ∧ SameLifts P (Pa (b d)) (Pa (b d')) (g ∘ piece γ s v) (rev (arcPath P xs ys a')))

/-- The end of an arc of the system is an inner point of a mark. -/
def InMark (P P₁ : ℂ → ℂ) (x : ℝ) : Prop := ∃ m : Moebius, Coord P P₁ m ∧ 0 < m.r * m.s ∧ x ∈ Ioo (m.onLine 0) (m.p / m.r)

/-- A connected set in finitely many disjoint closed sets is in one of them. -/
lemma subset_one {κ : Type*} [Finite κ] {I : κ → Set ℂ} (hI : ∀ d, IsClosed (I d)) (hd : ∀ d d', d ≠ d' → Disjoint (I d) (I d')) {A : Set ℂ} (hA : IsPreconnected A) (h : A ⊆ ⋃ d, I d) {d : κ} (hne : (A ∩ I d).Nonempty) : A ⊆ I d := by
  obtain ⟨w, hw, hwd⟩ := hne
  have hB : IsClosed (⋃ e ∈ {e | e ≠ d}, I e) := (toFinite _).isClosed_biUnion fun e _ => hI e
  have hdis : I d ∩ (⋃ e ∈ {e | e ≠ d}, I e) = ∅ := by
    rw [← disjoint_iff_inter_eq_empty, disjoint_left]
    intro z hz hz'
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz'
    exact disjoint_left.1 (hd e d he) hze hz
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA _ _ (hI d) hB (fun z hz => by
    obtain ⟨e, he⟩ := mem_iUnion.1 (h hz)
    by_cases hed : e = d
    · exact .inl (hed ▸ he)
    · exact .inr (mem_iUnion₂.2 ⟨e, hed, he⟩)) (by rw [hdis, inter_empty]) with h1 | h1
  · exact h1
  · have h2 : w ∈ I d ∩ ⋃ e ∈ {e | e ≠ d}, I e := ⟨hwd, h1 hw⟩
    rw [hdis] at h2; exact absurd h2 (notMem_empty w)

/-! ### Invariant systems without the islands -/

/-- **The system is invariant**: each class contains a simple closed arc such that the image of each piece between visits of the preimages of the bushes is trivial, or is in a class of the system, in one of the two directions. -/
def InvariantSystem (ω : ℂ ≃ₜ ℂ) (c : ℂ) (Y : Set ℂ) (P : ℂ → ℂ) (K : Fin k → Set ℂ) (Pa : Fin k → ℂ → ℂ) (xs ys : α → ℝ) (h h' : α → Fin k) : Prop :=
  ∀ a, ∃ γ, Bridge Y (K (h a)) (K (h' a)) γ ∧ SameLifts P (Pa (h a)) (Pa (h' a)) γ (arcPath P xs ys a) ∧ (∀ x ∈ Ioo (0 : ℝ) 1, fold ω c (γ x) ∉ ⋃ i, K i → fold ω c (γ x) ∈ Y) ∧
    ∀ (s v : ℝ) (i j : Fin k), 0 ≤ s → s < v → v ≤ 1 → fold ω c (γ s) ∈ K i → fold ω c (γ v) ∈ K j → MapsTo (fold ω c ∘ γ) (Ioo s v) Y → (i = j ∧ Trivial Y (K i) (fold ω c ∘ piece γ s v)) ∨
      ∃ a', (h a' = i ∧ h' a' = j ∧ SameLifts P (Pa i) (Pa j) (fold ω c ∘ piece γ s v) (arcPath P xs ys a')) ∨ (h' a' = i ∧ h a' = j ∧ SameLifts P (Pa i) (Pa j) (fold ω c ∘ piece γ s v) (rev (arcPath P xs ys a')))

/-- The path `γ` from `K i` to `K j` is in the class `a` of the system, in one of the two directions. -/
def SysClass (P : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (xs ys : α → ℝ) (h h' : α → Fin k) (a : α) (i j : Fin k) (γ : ℝ → ℂ) : Prop :=
  (h a = i ∧ h' a = j ∧ SameLifts P (Pa i) (Pa j) γ (arcPath P xs ys a)) ∨ (h' a = i ∧ h a = j ∧ SameLifts P (Pa i) (Pa j) γ (rev (arcPath P xs ys a)))

/-! ### The step -/

/-- Two lifts of one path under a fold differ by the involution. -/
lemma eq_or_foldNeg_of_lifts {β e : ℝ → ℂ} (h1 : ContinuousOn β (Ioo 0 1)) (h2 : ContinuousOn e (Ioo 0 1)) (h0 : ∀ t ∈ Ioo (0 : ℝ) 1, e t ≠ ω.symm 0) (h : ∀ t ∈ Ioo (0 : ℝ) 1, fold ω c (β t) = fold ω c (e t)) : (∀ t ∈ Ioo (0 : ℝ) 1, β t = e t) ∨ ∀ t ∈ Ioo (0 : ℝ) 1, β t = foldNeg ω (e t) := by
  have h3 := eq_or_neg_of_lifts (c := c) (β := fun t => ω (β t)) (e := fun t => ω (e t)) (ω.continuous.comp_continuousOn h1) (ω.continuous.comp_continuousOn h2) (fun t ht h4 => h0 t ht (by rw [← h4, ω.symm_apply_apply])) h
  refine h3.imp (fun h4 t ht => ω.injective (h4 t ht)) fun h4 t ht => ?_
  rw [foldNeg, ← h4 t ht, ω.symm_apply_apply]

/-- **The step.** -/
theorem reach_step [Finite α] (hP : Dom Y P) (hYb : Bornology.IsBounded Y) (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hR : ∀ i, RingCov Y (K i) (Pa i)) (he : ∀ z ∈ ball (0 : ℂ) 1, fold ω c (P' z) = P z)
    (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hKc : ∀ i, IsPreconnected (K i)) (hKY : ∀ i, Disjoint (K i) Y) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hfI : ∀ d, MapsTo (fold ω c) (I d) (K (b d))) (hfib : ∀ i y, fold ω c y ∈ K i → ∃ d, b d = i ∧ y ∈ I d) (hKI : ∀ i, K i ⊆ ⋃ d, I d) (hcrit : ∃ i, fold ω c (ω.symm 0) ∈ K i)
    (S : ArcSystem (P ∘ uncayley) K L M xs ys h h') (hx : ∀ a, InMark P (Pa (h a)) (xs a)) (hy : ∀ a, InMark P (Pa (h' a)) (ys a)) (hinv : Invariant (fold ω c) P Y Y' K I Pa b xs ys h h' t)
    (hisl : I c₀ = K t) (himg : fold ω c '' K t = K u) (hu : (closure (outer (sysSet (P ∘ uncayley) K xs ys)) ∩ K u).Nonempty) : (closure (outer (sysSet (P ∘ uncayley) K xs ys)) ∩ K t).Nonempty := by
  classical
  obtain ⟨q1, q2, q3, -⟩ := hP.cov.halfPlane
  obtain ⟨q1', q2', -, -⟩ := hP'.cov.halfPlane
  have hfc : Continuous (fold ω c) := continuous_fold
  have hle : ∀ z ∈ upper, fold ω c ((P' ∘ uncayley) z) = (P ∘ uncayley) z := fun z hz => he _ (uncayley_mem hz)
  have hneg : ∀ z, fold ω c (foldNeg ω z) = fold ω c z := fold_foldNeg
  have hY'Y : ∀ y ∈ Y', fold ω c y ∈ Y := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := hP'.cov.surjOn hP'.isOpen hP'.conn ⟨0, mem_ball_self one_pos⟩ hy
    rw [he w hw]; exact hP.cov.maps hw
  have hY'0 : ∀ y ∈ Y', y ≠ ω.symm 0 := fun y hy h0 => by
    obtain ⟨i, hi⟩ := hcrit
    exact disjoint_left.1 (hKY i) hi (h0 ▸ hY'Y y hy)
  have hxy : ∀ a, xs a ≠ ys a := fun a => (S.perp a).ne
  set F := sysSet (P ∘ uncayley) K xs ys with hF
  have hFc : IsCompact F := S.isCompact q1 hK hKn
  have hKF : ∀ i, K i ⊆ F := fun i => (subset_iUnion K i).trans subset_union_left
  -- the bush comes near the outer component upstairs
  obtain ⟨x₀, hx₀, hx₀t⟩ := touches_preimage_fold (ω := ω) (c := c) hFc himg hu
  -- the lifts of the arcs
  set e : α → ℝ → ℂ := fun a => (P' ∘ uncayley) ∘ geodPath (xs a) (ys a) with hedef
  have hef : ∀ a, ∀ s ∈ Ioo (0 : ℝ) 1, fold ω c (e a s) = arcPath P xs ys a s := fun a s hs => hle _ (geodPath_upper (hxy a) hs)
  have hend : ∀ {x : ℝ} {i : Fin k}, InMark P (Pa i) x → ∃ d, b d = i ∧ x ∈ limitSet (P' ∘ uncayley) (I d) := by
    rintro x i ⟨m, hm, hrs, hxm⟩
    obtain ⟨d, hd, h1⟩ := exists_island_of_mark (b := b) H' hP' hR hK hKn hfc he hfib hm
    refine ⟨d, hd, ?_⟩
    show Tendsto (fun z => infDist ((P' ∘ uncayley) z) (I d)) (𝓝[upper] (x : ℂ)) (𝓝 0)
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨θ, hθ, h2⟩ := h1 ε hε
    filter_upwards [eventually_sector hrs hxm hθ] with z hz
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg]; exact h2 z hz
  choose d₁ hd₁ hl₁ using fun a => hend (hx a)
  choose d₂ hd₂ hl₂ using fun a => hend (hy a)
  have hepath : ∀ a, IsPath Y' (I (d₁ a)) (I (d₂ a)) (e a) := fun a => isPath_geodPath q1'.continuousOn q2' (hxy a) (hl₁ a) (hl₂ a)
  set C : α → Set ℂ := fun a => (P' ∘ uncayley) '' geod (xs a) (ys a) ∪ (I (d₁ a) ∪ I (d₂ a)) with hC
  have hCc : ∀ a, IsCompact (C a) := fun a => isCompact_arc_union q1'.continuousOn (H'.compact _) (H'.compact _) (H'.nonempty _) (H'.nonempty _) (hl₁ a) (hl₂ a)
  have heC : ∀ a, ∀ s ∈ Ioo (0 : ℝ) 1, e a s ∈ C a := fun a s hs => .inl ⟨_, geodPath_mem (hxy a) hs, rfl⟩
  -- the two signs
  set sg : Bool → ℂ → ℂ := fun σ z => bif σ then z else foldNeg ω z with hsg
  have hsgc : ∀ σ, Continuous (sg σ) := fun σ => by cases σ; exacts [continuous_foldNeg, continuous_id]
  have hsgf : ∀ σ z, fold ω c (sg σ z) = fold ω c z := fun σ z => by cases σ; exacts [hneg z, rfl]
  -- the compact set of the islands and lifts that do not come near the bush
  set V := ⋃ d ∈ {d | d ≠ c₀}, I d with hV
  set good : Set (α × Bool) := {q | Disjoint (K t) (sg q.2 '' (I (d₁ q.1) ∪ I (d₂ q.1)))} with hgood
  set T := V ∪ ⋃ q ∈ good, sg q.2 '' C q.1 with hT
  have hVc : IsCompact V := (toFinite _).isCompact_biUnion fun d _ => H'.compact d
  have hTc : IsCompact T := hVc.union ((toFinite _).isCompact_biUnion fun q _ => (hCc q.1).image (hsgc q.2))
  have hTF : T ⊆ fold ω c ⁻¹' F := by
    rintro z (hz | hz)
    · obtain ⟨d, -, hd⟩ := mem_iUnion₂.1 hz; exact hKF _ (hfI d hd)
    · obtain ⟨q, -, w, hw, rfl⟩ := mem_iUnion₂.1 hz
      show fold ω c (sg q.2 w) ∈ F
      rw [hsgf]
      rcases hw with ⟨v, hv, rfl⟩ | hw | hw
      · rw [hle v hv.1]; exact .inr (mem_iUnion.2 ⟨q.1, v, hv, rfl⟩)
      · exact hKF _ (hfI _ hw)
      · exact hKF _ (hfI _ hw)
  have hTt : Disjoint (K t) T := by
    rw [disjoint_left]
    rintro z hz (hz' | hz')
    · obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 hz'
      exact disjoint_left.1 (H'.disj d c₀ hd) hzd (hisl ▸ hz)
    · obtain ⟨q, hq, w, hw, rfl⟩ := mem_iUnion₂.1 hz'
      rcases hw with ⟨v, hv, rfl⟩ | hw
      · have h1 : fold ω c (sg q.2 ((P' ∘ uncayley) v)) ∈ K u := himg ▸ mem_image_of_mem _ hz
        rw [hsgf, hle v hv.1] at h1
        exact disjoint_left.1 (hKY u) h1 (q2 hv.1)
      · exact disjoint_left.1 hq hz ⟨w, hw, rfl⟩
  have hx₀T : x₀ ∈ outer T := by
    have h1 : outer (fold ω c ⁻¹' F) ⊆ outer T := outer_anti hTF
    have hF1 : IsCompact (fold ω c ⁻¹' F) := isCompact_preimage_fold hFc
    obtain ⟨w, hw⟩ := outer_nonempty hF1
    have h2 : IsPreconnected (insert x₀ (outer (fold ω c ⁻¹' F))) := (isPreconnected_outer hF1).subset_closure (subset_insert _ _) (insert_subset hx₀ subset_closure)
    rw [← outer_eq hTc (h1 hw)]
    refine h2.subset_connectedComponentIn (mem_insert_of_mem _ hw) (insert_subset (fun h => disjoint_left.1 hTt hx₀t h) (h1.trans (outer_subset T))) (mem_insert _ _)
  obtain ⟨O, ℓ, hO, hTO, hℓc, hℓe⟩ := exists_log_near hTc hx₀T
  have hbr : ∀ {A : Set ℂ}, A ⊆ T → LogBranch x₀ A ℓ := fun hA => ⟨O, hO, hA.trans hTO, hℓc, hℓe⟩
  have hId : ∀ d, d ≠ c₀ → I d ⊆ T := fun d hd => (subset_biUnion_of_mem (u := I) (show d ∈ {d | d ≠ c₀} from hd)).trans subset_union_left
  have hx₀Y' : x₀ ∉ Y' := fun h1 => by
    have h2 : fold ω c x₀ ∈ K u := himg ▸ mem_image_of_mem _ hx₀t
    exact disjoint_left.1 (hKY u) h2 (hY'Y _ h1)
  have hKV : ∀ i, i ≠ t → K i ⊆ V := fun i hi z hz => by
    obtain ⟨d, hd⟩ := mem_iUnion.1 (hKI i hz)
    refine mem_iUnion₂.2 ⟨d, fun hdc => ?_, hd⟩
    have hdc' : d = c₀ := hdc
    rw [hdc', hisl] at hd
    exact disjoint_left.1 (hKd i t hi) hz hd
  have hlimpt : ∀ {β : ℝ → ℂ} {A : Set ℂ} {B : Set ℂ}, IsPath Y' A B β → IsCompact A → A.Nonempty → ∃ w ∈ A, ∃ v : ℕ → ℝ, (∀ n, v n ∈ Ioo (0 : ℝ) 1) ∧ Tendsto v atTop (𝓝[>] 0) ∧ Tendsto (fun n => β (v n)) atTop (𝓝 w) := by
    intro β A B hβ hA hAn
    obtain ⟨v, hv, hv0⟩ := exists_seq_zero
    have hv0' : Tendsto v atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hv0, .of_forall fun n => (hv n).1⟩
    obtain ⟨w, -, φ, hφ, hw⟩ := tendsto_subseq_of_bounded H'.pieces.bounded (x := fun n => β (v n)) fun n => hβ.maps (hv n)
    refine ⟨w, (hA.isClosed.mem_iff_infDist_zero hAn).2 (tendsto_nhds_unique (((continuous_infDist_pt A).tendsto w).comp hw) ((hβ.first.comp hv0').comp hφ.tendsto_atTop)), v ∘ φ, fun n => hv _, hv0'.comp hφ.tendsto_atTop, hw⟩
  -- a lift of an arc between islands that are not the bush does not turn
  have hlift : ∀ {β δ : ℝ → ℂ} {d d' : Fin k'} (a : α), d ≠ c₀ → d' ≠ c₀ → IsPath Y' (I d) (I d') β → (δ = e a ∨ δ = rev (e a)) → (∀ s ∈ Ioo (0 : ℝ) 1, fold ω c (β s) = fold ω c (δ s)) → NoTurn x₀ ℓ ℓ β := by
    intro β δ d d' a hd hd' hβ hδ hfβ
    -- `δ` is a path between islands
    obtain ⟨g, g', hδp, hgg⟩ : ∃ g g' : Fin k', IsPath Y' (I g) (I g') δ ∧ I (d₁ a) ∪ I (d₂ a) = I g ∪ I g' := by
      rcases hδ with rfl | rfl
      · exact ⟨_, _, hepath a, rfl⟩
      · exact ⟨_, _, ⟨(hepath a).cont.comp (by fun_prop) fun _ hs => mem_rev hs, fun _ hs => (hepath a).maps (mem_rev hs), (hepath a).last, by rw [rev_rev]; exact (hepath a).first⟩, union_comm _ _⟩
    have hδC : ∀ s ∈ Ioo (0 : ℝ) 1, δ s ∈ C a := fun s hs => by
      rcases hδ with rfl | rfl
      exacts [heC a s hs, heC a _ (mem_rev hs)]
    obtain ⟨σ, hσ⟩ : ∃ σ, ∀ s ∈ Ioo (0 : ℝ) 1, β s = sg σ (δ s) := by
      rcases eq_or_foldNeg_of_lifts (ω := ω) (c := c) hβ.cont hδp.cont (fun s hs => hY'0 _ (hδp.maps hs)) hfβ with h1 | h1
      · exact ⟨true, h1⟩
      · exact ⟨false, h1⟩
    -- the image of an end island is an island that is not the bush
    have hsgI : ∀ {β δ : ℝ → ℂ} {g g' d d' : Fin k'}, IsPath Y' (I d) (I d') β → IsPath Y' (I g) (I g') δ → (∀ s ∈ Ioo (0 : ℝ) 1, β s = sg σ (δ s)) → sg σ '' I g ⊆ I d := by
      intro β δ g g' d d' hβ hδ hσ
      obtain ⟨w, hw, v, hv, hv0, hvw⟩ := hlimpt hδ (H'.compact g) (H'.nonempty g)
      refine subset_one (fun d => (H'.compact d).isClosed) H'.disj ((H'.pieces.conn g).image _ (hsgc σ).continuousOn) ?_ ⟨sg σ w, ⟨w, hw, rfl⟩, ?_⟩
      · rintro _ ⟨z, hz, rfl⟩
        obtain ⟨d, -, hd⟩ := hfib (b g) (sg σ z) (by rw [hsgf]; exact hfI g hz)
        exact mem_iUnion.2 ⟨d, hd⟩
      · have h1 : Tendsto (fun n => β (v n)) atTop (𝓝 (sg σ w)) := (((hsgc σ).tendsto w).comp hvw).congr fun n => (hσ _ (hv n)).symm
        exact ((H'.compact d).isClosed.mem_iff_infDist_zero (H'.nonempty d)).2 (tendsto_nhds_unique (((continuous_infDist_pt (I d)).tendsto _).comp h1) (hβ.first.comp hv0))
    have hrevp : ∀ {β : ℝ → ℂ} {A B : Set ℂ}, IsPath Y' A B β → IsPath Y' B A (rev β) := fun {β A B} h => ⟨h.cont.comp (by fun_prop) fun _ hs => mem_rev hs, fun _ hs => h.maps (mem_rev hs), h.last, by rw [rev_rev]; exact h.first⟩
    have i1 := hsgI hβ hδp hσ
    have i2 := hsgI (hrevp hβ) (hrevp hδp) fun s hs => hσ _ (mem_rev hs)
    have hoff : ∀ d, d ≠ c₀ → Disjoint (K t) (I d) := fun d hd => by rw [← hisl]; exact H'.disj c₀ d (Ne.symm hd)
    have hg : (a, σ) ∈ good := by
      show Disjoint (K t) (sg σ '' (I (d₁ a) ∪ I (d₂ a)))
      rw [hgg, image_union]
      exact ((hoff d hd).mono_right i1).union_right ((hoff d' hd').mono_right i2)
    have hβT : MapsTo β (Ioo 0 1) O := fun s hs => hTO (.inr (mem_iUnion₂.2 ⟨(a, σ), hg, δ s, hδC s hs, (hσ s hs).symm⟩))
    exact ⟨fun s => ℓ (β s), hℓc.comp hβ.cont hβT, fun s hs => hℓe _ (hβT hs), .of_forall fun _ => rfl, .of_forall fun _ => rfl⟩
  -- the arcs of the system that do not end at the bush do not turn
  have hturn : ∀ a, h a ≠ t → h' a ≠ t → NoTurn x₀ ℓ ℓ ((P ∘ uncayley) ∘ geodPath (xs a) (ys a)) := by
    intro a ha ha'
    obtain ⟨γ, g1, g2, g3, g4⟩ := hinv a ha ha'
    have hx₀Y : x₀ ∉ Y := fun h1 => disjoint_left.1 (hKY t) hx₀t h1
    refine NoTurn.of_sameLifts hP (hR _) (hR _) (hK _) (hKn _) (hK _) (hKn _) hx₀Y (hbr ((hKV _ ha).trans subset_union_left)) (hbr ((hKV _ ha').trans subset_union_left)) g2 ?_
    refine noTurn_of_pieces g1.cont (fun s hs => ?_) hVc (hbr subset_union_left) (hKV _ ha g1.first) (hKV _ ha' g1.last) fun s v h0 hsv hv1 hs hv hgap => ?_
    · rcases eq_or_lt_of_le hs.1 with h1 | h1
      · rw [← h1]; exact fun h2 => disjoint_left.1 (hKd _ _ ha) g1.first (h2 ▸ hx₀t)
      rcases eq_or_lt_of_le hs.2 with h2 | h2
      · rw [h2]; exact fun h3 => disjoint_left.1 (hKd _ _ ha') g1.last (h3 ▸ hx₀t)
      · exact fun h3 => hx₀Y (h3 ▸ g1.maps ⟨h1, h2⟩)
    · obtain ⟨d, hd, hsd⟩ := mem_iUnion₂.1 hs
      obtain ⟨d', hd', hvd⟩ := mem_iUnion₂.1 hv
      have hmap : MapsTo γ (Ioo s v) Y' := fun x hx => by
        have hx1 : x ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans_lt hx.1, hx.2.trans_le hv1⟩
        refine g3 x hx1 fun h1 => ?_
        obtain ⟨g, hg⟩ := mem_iUnion.1 h1
        by_cases hgc : g = c₀
        · rw [hgc, hisl] at hg; exact disjoint_left.1 (hKY t) hg (g1.maps hx1)
        · exact hgap x hx (mem_iUnion₂.2 ⟨g, hgc, hg⟩)
      have hb : Bridge Y' (I d) (I d') (piece γ s v) := g1.piece h0 hsv hv1 hsd hvd hmap
      have hfb : IsPath Y (K (b d)) (K (b d')) (fold ω c ∘ piece γ s v) := by
        have key : ∀ {β : ℝ → ℂ} {A : Fin k'} {B : Set ℂ}, Bridge Y' (I A) B β → Tendsto (fun x => infDist ((fold ω c ∘ β) x) (K (b A))) (𝓝[>] 0) (𝓝 0) := by
          intro β A B hβ
          have h5 : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) := (hβ.cont 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
            rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos : (0 : ℝ) < 1)]; exact nhdsWithin_mono _ Ioo_subset_Icc_self)
          have h6 := (((continuous_infDist_pt (K (b A))).comp hfc).tendsto (β 0)).comp h5
          rwa [Function.comp_apply, infDist_zero_of_mem (hfI A hβ.first)] at h6
        exact ⟨hfc.comp_continuousOn hb.isPath.cont, fun x hx => hY'Y _ (hb.maps hx), key hb, key hb.reverse⟩
      rcases g4 s v d d' h0 hsv hv1 hsd hvd hmap with ⟨e1, htr⟩ | ⟨a', ⟨e1, e2, hs'⟩ | ⟨e1, e2, hs'⟩⟩
      · subst e1
        exact noTurn_of_trivial hP' (H'.ringCov d) (H'.compact d) (H'.nonempty d) hx₀Y' (hbr (hId d hd)) hb.isPath htr
      all_goals
        obtain ⟨β', p1, p2, p3⟩ := exists_lifted_path (b := b) hP H' hP' hR hK hKn hfc he hfib hb.isPath hfb hs'
        refine NoTurn.of_sameLifts hP' (H'.ringCov d) (H'.ringCov d') (H'.compact d) (H'.nonempty d) (H'.compact d') (H'.nonempty d') hx₀Y' (hbr (hId d hd)) (hbr (hId d' hd')) p2 ?_
      · exact hlift a' hd hd' p1 (.inl rfl) fun x hx => (p3 x hx).trans (hef a' x hx).symm
      · exact hlift a' hd hd' p1 (.inr rfl) fun x hx => (p3 x hx).trans (hef a' _ (mem_rev hx)).symm
  -- so the bush can be reached
  obtain ⟨hoc, ho⟩ := mem_outer_of_noTurn (b := t) q1.continuousOn q2 hYb S hK hKn hKY (hbr ((iUnion₂_subset fun i hi => hKV i hi).trans subset_union_left)) hturn
  exact reach_of_outer q1 q3 q2 S hK hKn hKc hKY hKd hoc hx₀t ho

/-- **Some bush can be reached.** -/
theorem exists_reach [Finite α] (hk : 0 < k) (hP : Dom Y P) (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hKY : ∀ i, Disjoint (K i) Y) (S : ArcSystem (P ∘ uncayley) K L M xs ys h h') : ∃ i, (closure (outer (sysSet (P ∘ uncayley) K xs ys)) ∩ K i).Nonempty := by
  obtain ⟨q1, q2, q3, -⟩ := hP.cov.halfPlane
  have hF : IsCompact (sysSet (P ∘ uncayley) K xs ys) := S.isCompact q1 hK hKn
  obtain ⟨w, hw⟩ := outer_nonempty hF
  have h1 := exists_near_hole (w := w) q1 q3 S hK hKn (fun v hv i hi => disjoint_left.1 (hKY i) hi (q2 hv)) ⟨0, hk⟩ hw.1
  change ∃ i, (closure (connectedComponentIn (sysSet (P ∘ uncayley) K xs ys)ᶜ w) ∩ K i).Nonempty at h1
  rwa [outer_eq hF hw] at h1

/-- **Every bush can be reached from outside** without crossing the arcs of an invariant system, if all bushes are islands: this is so at a primitive level. `next` is the action of `f` on the bushes. -/
theorem reach_all [Finite α] (hk : 0 < k) (hP : Dom Y P) (hYb : Bornology.IsBounded Y) (H' : HoledDomain Y' E' I z' Pa') (hP' : Dom Y' P') (hR : ∀ i, RingCov Y (K i) (Pa i)) (he : ∀ z ∈ ball (0 : ℂ) 1, fold ω c (P' z) = P z)
    (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hKc : ∀ i, IsPreconnected (K i)) (hKY : ∀ i, Disjoint (K i) Y) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hfI : ∀ d, MapsTo (fold ω c) (I d) (K (b d))) (hfib : ∀ i y, fold ω c y ∈ K i → ∃ d, b d = i ∧ y ∈ I d) (hKI : ∀ i, K i ⊆ ⋃ d, I d) (hcrit : ∃ i, fold ω c (ω.symm 0) ∈ K i)
    (S : ArcSystem (P ∘ uncayley) K L M xs ys h h') (hx : ∀ a, InMark P (Pa (h a)) (xs a)) (hy : ∀ a, InMark P (Pa (h' a)) (ys a)) (hinv : ∀ t, Invariant (fold ω c) P Y Y' K I Pa b xs ys h h' t)
    (hisl : ∀ t, ∃ c₀, I c₀ = K t) {next : Fin k → Fin k} (himg : ∀ t, fold ω c '' K t = K (next t)) (horb : ∀ i j, ∃ n, next^[n] i = j) (t : Fin k) : (closure (outer (sysSet (P ∘ uncayley) K xs ys)) ∩ K t).Nonempty := by
  obtain ⟨κ, hκ⟩ := exists_reach hk hP hK hKn hKY S
  obtain ⟨n, hn⟩ := horb t κ
  induction n generalizing t with
  | zero => rw [show t = κ from hn]; exact hκ
  | succ n ih =>
    obtain ⟨c₀, hc₀⟩ := hisl t
    exact reach_step hP hYb H' hP' hR he hK hKn hKc hKY hKd hfI hfib hKI hcrit S hx hy (hinv t) hc₀ (himg t) (ih (next t) (by rw [← Function.iterate_succ_apply]; exact hn))

end

end MLC.Waves
