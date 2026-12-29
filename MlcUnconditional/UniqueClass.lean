import MlcUnconditional.StableReach
import MlcUnconditional.OuterRays
import MlcUnconditional.LoopCount

/-!
# One class for two bushes, and no loops

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 10, primitive levels. No code of Kurik, no result of Jaswal.

If every hole can be reached from outside without crossing the arcs of a system, a component of the complement of some of these arcs with their holes that is not outside contains no hole. So
* **`same_of_reach`**: two disjoint arcs of the system between the same two holes are of one class;
* **`no_loop_of_reach`**: the system contains no arc from a hole to itself;
* **`IsWideSystem.no_loops`, `IsWideSystem.unique`**: the system of the wide classes of a primitive level contains no loops, and at most one class for every pair of bushes.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

variable {k : ℕ} {Y E₀ F B : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {P₀ P₁ : ℂ → ℂ} {Pa : Fin k → ℂ → ℂ} {l : Fin (k + 1) → ℝ}

/-- The two marks of a perpendicular are different. -/
lemma Perp.marks_ne {L M : Seg} {x y : ℝ} (h : Perp L M x y) : L ≠ M := by
  rintro rfl
  have h1 := mul_neg_of_pos_of_neg (sub_pos.2 h.mem.1) (sub_neg.2 h.mem'.2)
  have h2 := mul_neg_of_neg_of_pos (sub_neg.2 h.mem.2) (sub_pos.2 h.mem'.1)
  linarith [h.harm]

/-- A ray shows that the hole can be reached. -/
lemma RayTo.touches {A U : Set ℂ} {R : ℝ → ℂ} (h : RayTo A U R) (hA : IsCompact A) (hAn : A.Nonempty) : (closure U ∩ A).Nonempty := by
  by_contra hno
  obtain ⟨δ, hδ, h1⟩ := (disjoint_iff_inter_eq_empty.2 (by rw [inter_comm]; exact not_nonempty_iff_eq_empty.1 hno)).exists_thickenings hA isClosed_closure
  obtain ⟨t, t1, t2⟩ := ((h.first.eventually (gt_mem_nhds hδ)).and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
  exact disjoint_left.1 h1 ((mem_thickening_iff_infDist_lt hAn).2 t1) (self_subset_thickening hδ _ (subset_closure (h.maps t2)))

/-- **A component off the outer piece contains no hole**, if all holes can be reached. -/
theorem component_subset (H : HoledDomain Y E₀ K z₀ Pa) (hF : IsCompact F) (hr : ∀ i, (closure (outer F) ∩ K i).Nonempty) {C : Set ℂ} (hC : IsClosed C) (hCF : C ⊆ F) (hCK : ∀ i, K i ⊆ C ∨ Disjoint (K i) C) {w : ℂ} (hd : Disjoint E₀ (connectedComponentIn Cᶜ w)) : connectedComponentIn Cᶜ w ⊆ Y := by
  intro z hz
  by_contra hzY
  rcases H.pieces.cover z hzY with h | ⟨i, hi⟩
  · exact disjoint_left.1 hd h hz
  have hio : Disjoint (K i) C := (hCK i).resolve_left fun h => connectedComponentIn_subset _ _ hz (h hi)
  have h1 : K i ⊆ connectedComponentIn Cᶜ w := Plane.subset_of_meets (H.pieces.conn i) hio ⟨z, hi, hz⟩
  -- the outer component comes near this hole
  obtain ⟨y, hy, hyi⟩ := hr i
  obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hy _ hC.isOpen_compl.connectedComponentIn (h1 hyi)
  have h2 : outer F ⊆ connectedComponentIn Cᶜ w := Plane.subset_of_meets (isPreconnected_outer hF) (disjoint_left.2 fun x hx hxC => outer_subset F hx (hCF hxC)) ⟨x, hx2, hx1⟩
  -- and it is unbounded
  have h3 : Bornology.IsBounded (Y ∪ ⋃ i, K i) := H.pieces.bounded.union (isCompact_iUnion H.compact).isBounded
  obtain ⟨v, hv, hvn⟩ := not_subset.1 fun h => not_isBounded_outer hF (h3.subset h)
  rcases H.pieces.cover v fun h => hvn (.inl h) with h4 | ⟨i, h4⟩
  · exact disjoint_left.1 hd h4 (h2 hv)
  · exact hvn (.inr (mem_iUnion.2 ⟨i, h4⟩))

/-- **Two disjoint arcs of the system between the same holes are of one class.** -/
theorem same_of_reach (S : HoleSystem Y (Fin.cons B K : Fin (k + 1) → Set ℂ) (Fin.cons P₁ Pa) l 0 P₀) (H : HoledDomain Y E₀ K z₀ Pa) (hF : IsCompact F) (hr : ∀ i, (closure (outer F) ∩ K i).Nonempty) (hKF : ∀ i, K i ⊆ F) {i j : Fin k} (hij : i ≠ j)
    (r r' : Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) i.succ) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) j.succ)) (h1 : r.arc ⊆ F) (h2 : r'.arc ⊆ F) (hdis : Disjoint r.arc r'.arc) : r.Same r' := by
  have hP : Dom Y P₀ := S.dom
  have h := S.twoHoles (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) fun e => hij (Fin.succ_injective _ e)
  change TwoHoles _ _ _ _ (K i) (K j) at h
  have hmaps := hP.cov.halfPlane.2.1
  have hQc := hP.cov.halfPlane.1.continuousOn
  have harcY : ∀ r : Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) i.succ) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) j.succ), r.arc ⊆ Y := by rintro r _ ⟨z, hz, rfl⟩; exact hmaps hz.1
  have hoffK : ∀ (r : Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) i.succ) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) j.succ)) (x : Fin k), Disjoint r.arc (K x) := fun r x => ((H.off x).mono_right (harcY r)).symm
  have hcomp : ∀ r : Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) i.succ) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) j.succ), IsCompact (r.arc ∪ (K i ∪ K j)) := fun r => isCompact_arc_union hQc (H.compact i) (H.compact j) (H.nonempty i) (H.nonempty j) (h.over₁ _ r.memL r.perp.mem) (h.over₂ _ r.memM r.perp.mem')
  have hconn : ∀ r : Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) i.succ) (over₁ (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) j.succ), IsPreconnected (r.arc ∪ (K i ∪ K j)) := fun r => isPreconnected_arc_union hQc (H.compact i) (H.compact j) (H.nonempty i) (H.nonempty j) (H.pieces.conn i) (H.pieces.conn j) r.perp.ne (h.over₁ _ r.memL r.perp.mem) (h.over₂ _ r.memM r.perp.mem')
  set C := K i ∪ K j ∪ (r.arc ∪ r'.arc) with hC
  have hCe : (r.arc ∪ (K i ∪ K j)) ∪ (r'.arc ∪ (K i ∪ K j)) = C := by ext z; simp only [hC, mem_union]; tauto
  have hCi : (r.arc ∪ (K i ∪ K j)) ∩ (r'.arc ∪ (K i ∪ K j)) = K i ∪ K j := by rw [← inter_union_distrib_right, hdis.inter_eq, empty_union]
  have hCc : IsCompact C := by rw [← hCe]; exact (hcomp r).union (hcomp r')
  -- the two arcs separate the plane
  have hsep : ¬ IsPreconnected Cᶜ := by
    rw [← hCe]
    refine TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter (hcomp r).isClosed (hcomp r').isClosed (hconn r) (hconn r') ((hcomp r).isBounded.subset inter_subset_left) ?_
    rw [hCi]
    intro hp
    obtain ⟨z, -, hz1, hz2⟩ := isPreconnected_closed_iff.1 hp (K i) (K j) (H.compact i).isClosed (H.compact j).isClosed Subset.rfl (by rw [union_inter_cancel_left]; exact H.nonempty i) (by rw [union_inter_cancel_right]; exact H.nonempty j)
    exact disjoint_left.1 (H.disj i j hij) hz1 hz2
  have hEC : Disjoint E₀ C := ((H.pieces.offK i).union_right (H.pieces.offK j)).union_right ((H.pieces.offY.mono_right (harcY r)).union_right (H.pieces.offY.mono_right (harcY r')))
  obtain ⟨w, hw, hd⟩ := Plane.exists_other hsep H.pieces.outer hEC ⟨z₀, H.pieces.mem⟩
  have hDY : connectedComponentIn Cᶜ w ⊆ Y := component_subset H hF hr hCc.isClosed (union_subset (union_subset (hKF i) (hKF j)) (union_subset h1 h2)) (fun x => by
    by_cases hxi : x = i
    · left; rw [hxi]; exact subset_union_left.trans subset_union_left
    by_cases hxj : x = j
    · left; rw [hxj]; exact subset_union_right.trans subset_union_left
    · exact .inr (((H.disj x i hxi).union_right (H.disj x j hxj)).union_right ((hoffK r x).symm.union_right (hoffK r' x).symm))) hd
  exact sameClass_of_component hP.cov H.isOpen H.pieces.bounded S.goodCover (Rep.twoPairs h r r') (H.compact i) (H.compact j) (H.nonempty i) (H.nonempty j) (H.pieces.conn i) (H.pieces.conn j) (H.pieces.full i) (H.pieces.full j) (H.disj i j hij) (H.off i) (H.off j)
    r.perp r'.perp r.inj r'.inj hdis (h.over₁ _ r.memL r.perp.mem) (h.over₂ _ r.memM r.perp.mem') (h.over₁ _ r'.memL r'.perp.mem) (h.over₂ _ r'.memM r'.perp.mem') hw hDY

/-- **The system contains no loops.** -/
theorem no_loop_of_reach (S : HoleSystem Y (Fin.cons B K : Fin (k + 1) → Set ℂ) (Fin.cons P₁ Pa) l 0 P₀) (H : HoledDomain Y E₀ K z₀ Pa) (hF : IsCompact F) (hr : ∀ i, (closure (outer F) ∩ K i).Nonempty) (hKF : ∀ i, K i ⊆ F)
    (a : LoopArc (P₀ ∘ uncayley) (Fin.cons B K : Fin (k + 1) → Set ℂ) 0) {i : Fin k} (hi : a.i = i.succ) (h1 : a.arc ⊆ F) : False := by
  have hKi : (Fin.cons B K : Fin (k + 1) → Set ℂ) a.i = K i := by rw [hi]; rfl
  have hG := S.goodCover
  have hQc := hG.cover.holo.continuousOn
  obtain ⟨e1, e2⟩ := HoleSystem.loop_ends a
  rw [hKi] at e1 e2
  have hmaps := S.cover.halfPlane.2.1
  have harcY : a.arc ⊆ Y := S.loop_subset a
  have hoff : ∀ v ∈ upper, (P₀ ∘ uncayley) v ∉ K i := fun v hv h => disjoint_left.1 (H.off i) h (hmaps hv)
  -- the arc at its hole
  have hK : Plane.Holes (fun _ : Fin 1 => K i) z₀ := ⟨fun _ => H.compact i, fun _ => H.nonempty i, fun _ => H.pieces.conn i, fun _ => H.pieces.full i, fun x y hxy => absurd (Subsingleton.elim x y) hxy, fun _ h => disjoint_left.1 (H.pieces.offK i) H.pieces.mem h⟩
  have hA : Plane.IsArcAt (fun _ : Fin 1 => K i) z₀ 0 a.arc := by
    have c1 := isCompact_arc_union hQc (H.compact i) (H.compact i) (H.nonempty _) (H.nonempty _) e1 e2
    have c2 := isPreconnected_arc_union hQc (H.compact i) (H.compact i) (H.nonempty _) (H.nonempty _) (H.pieces.conn _) (H.pieces.conn _) a.perp.ne e1 e2
    rw [union_self, union_comm] at c1 c2
    exact ⟨(isPreconnected_geod a.perp.ne).image _ (hQc.mono fun z hz => hz.1), (nonempty_geod a.perp.ne).image _, c1, c2, fun _ => ((H.off i).mono_right harcY).symm, fun h => disjoint_left.1 H.pieces.offY H.pieces.mem (harcY h)⟩
  have hR := hA.isRing hK
  have hsep := loop_separates hQc (H.compact i) (H.nonempty _) (H.pieces.conn _) hoff a.perp.ne e1 e2 a.inj
  change ¬ IsPreconnected (K i ∪ a.arc)ᶜ at hsep
  have hEC : Disjoint E₀ (K i ∪ a.arc) := (H.pieces.offK i).union_right (H.pieces.offY.mono_right harcY)
  obtain ⟨w, hw, hd⟩ := Plane.exists_other hsep H.pieces.outer hEC ⟨z₀, H.pieces.mem⟩
  have hDY := component_subset H hF hr hA.compact.isClosed (C := K i ∪ a.arc) (union_subset (hKF i) h1) (fun x => by
    by_cases hx : x = i
    · left; rw [hx]; exact subset_union_left
    · exact .inr ((H.disj x i hx).union_right ((H.off x).mono_right harcY))) hd
  set D := connectedComponentIn (K i ∪ a.arc)ᶜ w with hD
  have hz₀D : z₀ ∉ D := fun h => disjoint_left.1 hd H.pieces.mem h
  have hDO : Disjoint D (Plane.outer (K i ∪ a.arc) z₀) := by
    refine disjoint_left.2 fun z hz hz' => hz₀D ?_
    rw [hD, connectedComponentIn_eq hz, ← connectedComponentIn_eq hz']; exact mem_connectedComponentIn hR.base
  have hDo : IsOpen D := hA.compact.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨x, hx⟩ := H.nonempty i
  have hDs := isSimplyConnected_component hA.compact hA.union ⟨x, .inl hx⟩ hw (H.pieces.bounded.subset hDY)
  have hreg : Region (P₀ ∘ uncayley) a.arc D := by
    refine ⟨fun G hG hGu hGA ⟨v, hv, hvD⟩ u hu => ?_, fun G hG hGu hGD v hv u hu e => eq_of_connected S.cover S.isOpen hDo hDs hDY hG hGu hGD hv hu e⟩
    have h1 : (P₀ ∘ uncayley) '' G ⊆ D := Plane.subset_of_meets (hG.image _ (hQc.mono hGu)) (disjoint_left.2 (by
      rintro _ ⟨a, ha, rfl⟩ (h2 | h2)
      exacts [hoff a (hGu ha) h2, hGA a ha h2])) ⟨_, ⟨v, hv, rfl⟩, hvD⟩
    exact h1 ⟨u, hu, rfl⟩
  have hDA : Disjoint D a.arc := disjoint_left.2 fun z hz hzA => connectedComponentIn_subset _ _ hz (.inr hzA)
  have hiso : ∀ z ∈ geod a.x a.y, ∀ᶠ u in 𝓝 z, u ∈ upper → (P₀ ∘ uncayley) u ∈ a.arc → u ∈ geod a.x a.y := fun z hz => by
    have he : geod a.x a.x = ∅ := eq_empty_of_forall_notMem fun u hu => by
      have h1 : 0 < u.im := hu.1
      have h2 := hu.2
      nlinarith [mul_self_nonneg (u.re - a.x), pow_pos h1 2]
    have h4 := eventually_perp hG.cover.holo hG.ne (x₂ := a.x) (y₂ := a.x) a.inj (by rw [he, image_empty]; exact disjoint_empty _) hz (by
      rintro e (rfl | rfl | rfl | rfl)
      exacts [S.loop_far a hz.1 _ (.inl rfl), S.loop_far a hz.1 _ (.inr rfl), S.loop_far a hz.1 _ (.inl rfl), S.loop_far a hz.1 _ (.inl rfl)])
    filter_upwards [h4] with u hu huu huA using hu huu (.inl huA)
  obtain ⟨s, hs, hsee⟩ := sees_of_touch hG a.perp hDA (hA.touch hK hw)
  have hone := not_sees_both hG hs a.perp hreg hiso ⟨Plane.outer (K i ∪ a.arc) z₀, hDO.symm, Plane.outer_disjoint.mono_right subset_union_right, hA.touch hK hR.base⟩ hsee
  have hcl : ∀ v ∈ upper, (P₀ ∘ uncayley) v ∈ closure ((P₀ ∘ uncayley) '' geod a.x a.y ∪ ∅) → (P₀ ∘ uncayley) v ∈ (P₀ ∘ uncayley) '' geod a.x a.y ∪ ∅ := fun v hv h => by
    rw [union_empty] at h ⊢
    exact (closure_minimal subset_union_right hA.compact.isClosed h).resolve_left (hoff v hv)
  obtain ⟨t, -, -, h5⟩ := exists_next (B := ∅) hG a.memL.1 hs a.perp (by rw [union_empty]; exact hreg) (by rw [union_empty]; exact hiso) hcl hsee hone
  exact h5

namespace IsWideSystem

variable {ω : ℂ ≃ₜ ℂ} {c : ℂ} {Δ Γ : Set ℂ} {t n : ℕ} {M : ℝ≥0∞} {q : Fin n → Fin k × Fin k × (ℝ → ℂ)} {L N : Fin n → Seg} {xs ys : Fin n → ℝ} (W : IsWideSystem ω c Δ Γ K P₀ Pa t M q L N xs ys) (S : HoleSystem (tsurf ω c Δ K 0) (Fin.cons Γ K : Fin (k + 1) → Set ℂ) (Fin.cons P₁ Pa) l 0 P₀)
include W S

/-- The marks of the perpendiculars. -/
theorem marksOf (a : Fin n) : L a ∈ over₁ (P₀ ∘ uncayley) (Fin.cons Γ K : Fin (k + 1) → Set ℂ) (q a).1.succ ∧ N a ∈ over₁ (P₀ ∘ uncayley) (Fin.cons Γ K : Fin (k + 1) → Set ℂ) (q a).2.1.succ ∧ MarksOf P₀ (Pa (q a).1) (Pa (q a).2.1) (arcPath P₀ xs ys a) (L a) (N a) := by
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  have hxy := (W.arcs.perp a).ne
  have key : ∀ {i : Fin k} {x : ℝ} {A : Seg}, InMark P₀ (Pa i) x → A ∈ MLC.Waves.marks (P₀ ∘ uncayley) (range (Fin.cons Γ K : Fin (k + 1) → Set ℂ)) → x ∈ Ioo A.a A.b → ∃ m : Moebius, Coord P₀ (Pa i) m ∧ 0 < m.r * m.s ∧ x ∈ Ioo (m.onLine 0) (m.p / m.r) ∧ A ∈ over₁ (P₀ ∘ uncayley) (Fin.cons Γ K : Fin (k + 1) → Set ℂ) i.succ ∧ A.a = m.onLine 0 ∧ A.b = m.p / m.r := by
    rintro i x A ⟨m, hm, hrs, hx⟩ hA hxA
    obtain ⟨A', hA', h1, h2⟩ := S.exists_seg (i := i.succ) (Fin.succ_ne_zero i) hm
    rw [← h1, ← h2] at hx
    have : A' = A := by
      rcases S.sep _ hA'.1 _ hA with h | h | h
      · exact h
      · exact absurd (hx.2.trans (h.trans hxA.1)) (lt_irrefl _)
      · exact absurd (hxA.2.trans (h.trans hx.1)) (lt_irrefl _)
    subst this
    exact ⟨m, hm, hrs, by rw [← h1, ← h2]; exact hx, hA', h1, h2⟩
  obtain ⟨m, hm, r1, x1, o1, La, Lb⟩ := key (W.first a) (W.marks a).1 (W.arcs.perp a).mem
  obtain ⟨m', hm', r2, y1, o2, Ma, Mb⟩ := key (W.second a) (W.marks a).2 (W.arcs.perp a).mem'
  refine ⟨o1, o2, geodPath (xs a) (ys a), m, m', ⟨continuous_geodPath.continuousOn, fun t ht => geodPath_upper hxy ht, fun _ _ => rfl⟩, hm, hm', ?_, ?_, ⟨La, Lb⟩, ⟨Ma, Mb⟩⟩
  · exact begins_of_tendsto r1 (by filter_upwards [hI] with t ht using geodPath_upper hxy ht) x1 ((tendsto_geodPath_zero hxy).mono_right nhdsWithin_le_nhds)
  · rw [rev_geodPath]
    exact begins_of_tendsto r2 (by filter_upwards [hI] with t ht using geodPath_upper hxy.symm ht) y1 ((tendsto_geodPath_zero hxy.symm).mono_right nhdsWithin_le_nhds)

variable (H : HoledDomain (tsurf ω c Δ K 0) E₀ K z₀ Pa) (hr : ∀ i, ∃ R, RayTo (K i) (outer (sysSet (P₀ ∘ uncayley) K xs ys)) R)
include H hr

/-- **The system contains no loops.** -/
theorem no_loops (a : Fin n) : (q a).1 ≠ (q a).2.1 := by
  intro he
  have hF : IsCompact (sysSet (P₀ ∘ uncayley) K xs ys) := W.arcs.isCompact S.cover.halfPlane.1 H.compact H.nonempty
  obtain ⟨o1, o2, hm⟩ := W.marksOf S a
  have hne : L a ≠ N a := (W.arcs.perp a).marks_ne
  refine no_loop_of_reach S H hF (fun i => ?_) (fun i => (subset_iUnion K i).trans subset_union_left) ⟨(q a).1.succ, Fin.succ_ne_zero _, L a, N a, xs a, ys a, o1, by rw [he]; exact o2, hne, W.arcs.perp a, W.arcs.inj a⟩ rfl ((subset_iUnion (fun a => (P₀ ∘ uncayley) '' geod (xs a) (ys a)) a).trans subset_union_right)
  obtain ⟨R, hR⟩ := hr i
  exact hR.touches (H.compact i) (H.nonempty i)

/-- **At most one class for two bushes.** -/
theorem unique {a b : Fin n} (hab : a ≠ b) : ¬ ((q a).1 = (q b).1 ∧ (q a).2.1 = (q b).2.1) ∧ ¬ ((q a).1 = (q b).2.1 ∧ (q a).2.1 = (q b).1) := by
  have hF : IsCompact (sysSet (P₀ ∘ uncayley) K xs ys) := W.arcs.isCompact S.cover.halfPlane.1 H.compact H.nonempty
  have hreach : ∀ i, (closure (outer (sysSet (P₀ ∘ uncayley) K xs ys)) ∩ K i).Nonempty := fun i => by
    obtain ⟨R, hR⟩ := hr i
    exact hR.touches (H.compact i) (H.nonempty i)
  have hKF : ∀ i, K i ⊆ sysSet (P₀ ∘ uncayley) K xs ys := fun i => (subset_iUnion K i).trans subset_union_left
  have harc : ∀ a, (P₀ ∘ uncayley) '' geod (xs a) (ys a) ⊆ sysSet (P₀ ∘ uncayley) K xs ys := fun a => (subset_iUnion (fun a => (P₀ ∘ uncayley) '' geod (xs a) (ys a)) a).trans subset_union_right
  have hij := W.no_loops S H hr a
  obtain ⟨o1, o2, hm⟩ := W.marksOf S a
  obtain ⟨o3, o4, hm'⟩ := W.marksOf S b
  have hP := S.dom
  have hR := H.ringCov
  have hs := W.same a
  have hs' := W.same b
  have hd := W.distinct a b hab
  refine ⟨fun ⟨e1, e2⟩ => ?_, fun ⟨e1, e2⟩ => ?_⟩
  · refine hd.1 e1 e2 ?_
    rw [e1, e2] at hs hm hij
    rw [e1] at o1; rw [e2] at o2
    obtain ⟨f, hf, h, h', k1, k2⟩ := same_of_reach S H hF hreach hKF hij ⟨L a, N a, xs a, ys a, o1, o2, W.arcs.perp a, W.arcs.inj a⟩ ⟨L b, N b, xs b, ys b, o3, o4, W.arcs.perp b, W.arcs.inj b⟩ (harc a) (harc b) (W.arcs.disj a b hab)
    have h5 : SameLifts P₀ (Pa (q b).1) (Pa (q b).2.1) (arcPath P₀ xs ys a) (arcPath P₀ xs ys b) := S.sameLifts_of_moved (i := (q b).1.succ) (j := (q b).2.1.succ) (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) hm hm' hf h h' k1 k2
    exact (hs.symm.trans hP.cov (hR _) (hR _) h5).trans hP.cov (hR _) (hR _) hs'
  · refine hd.2 e1 e2 ?_
    rw [e1, e2] at hs hm hij
    rw [e1] at o1; rw [e2] at o2
    obtain ⟨f, hf, h, h', k1, k2⟩ := same_of_reach S H hF hreach hKF hij ⟨L a, N a, xs a, ys a, o1, o2, W.arcs.perp a, W.arcs.inj a⟩ ⟨N b, L b, ys b, xs b, o4, o3, (W.arcs.perp b).symm, by rw [geod_symm]; exact W.arcs.inj b⟩ (harc a) (by
      show (P₀ ∘ uncayley) '' geod (ys b) (xs b) ⊆ _
      rw [geod_symm]; exact harc b) (by
      show Disjoint ((P₀ ∘ uncayley) '' geod (xs a) (ys a)) ((P₀ ∘ uncayley) '' geod (ys b) (xs b))
      rw [geod_symm (s := ys b)]; exact W.arcs.disj a b hab)
    have h5 : SameLifts P₀ (Pa (q b).2.1) (Pa (q b).1) (arcPath P₀ xs ys a) (rev (arcPath P₀ xs ys b)) := S.sameLifts_of_moved (i := (q b).2.1.succ) (j := (q b).1.succ) (Fin.succ_ne_zero _) (Fin.succ_ne_zero _) hm hm'.reverse hf h h' k1 k2
    exact (hs.symm.trans hP.cov (hR _) (hR _) h5).trans hP.cov (hR _) (hR _) hs'.reverse

end IsWideSystem

end

end MLC.Waves
