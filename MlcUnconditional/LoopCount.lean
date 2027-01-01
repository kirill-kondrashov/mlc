import MlcUnconditional.LoopClasses
import MlcUnconditional.PlanarLoopPairs
import MlcUnconditional.LinearHoleClasses

/-!
# The number of classes of disjoint arcs from holes to themselves is linear

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

* `HoleSystem.LoopArc`: an embedded perpendicular of two different marks over one hole.
* `HoleSystem.loop_encloses`: it encloses a hole.
* **`HoleSystem.loop_same`**: two disjoint ones at one hole that enclose the same holes are of one class.
* **`HoleSystem.card_loops_le`**: disjoint ones of different classes are at most `2 n` for `n` holes.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

variable {L M : Seg} {x y σ : ℝ} {Q : ℂ → ℂ} {A D W : Set ℂ} {𝓛 : Set Seg}

/-- Points over a set near a point over its closure. -/
lemma frequently_over (hQ : DifferentiableOn ℂ Q upper) (hd : ∀ v ∈ upper, deriv Q v ≠ 0) {z : ℂ} (hz : z ∈ upper) (h : Q z ∈ closure D) : ∃ᶠ u in 𝓝 z, u ∈ upper ∧ Q u ∈ D := by
  intro hev
  have h1 : (𝓝 z).map Q = 𝓝 (Q z) := (((hQ.analyticOnNhd isOpen_upper) z hz).hasStrictDerivAt).map_nhds_eq (hd z hz)
  have h2 : Q '' {u | u ∈ upper ∧ Q u ∉ D} ∈ 𝓝 (Q z) := by
    rw [← h1]
    refine Filter.mem_map.2 ?_
    filter_upwards [hev, isOpen_upper.mem_nhds hz] with u hu huu
    exact ⟨u, ⟨huu, fun h => hu ⟨huu, h⟩⟩, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, huD⟩ := mem_closure_iff_nhds.1 h _ h2
  exact hu.2 huD

/-- A component that comes near a perpendicular sees it from some side. -/
lemma sees_of_touch (hG : GoodCover Q 𝓛) (hp : Perp L M x y) (hD : Disjoint D (Q '' geod x y)) (ht : (closure D ∩ Q '' geod x y).Nonempty) : ∃ s, s * s = 1 ∧ Sees Q D L x y s := by
  obtain ⟨_, haD, z, hz, rfl⟩ := ht
  have hfr := frequently_over hG.cover.holo hG.ne hz.1 haD
  by_cases h : ∃ᶠ u in 𝓝 z, (u ∈ upper ∧ Q u ∈ D) ∧ 0 < depth L x 1 u
  · exact ⟨1, one_mul 1, z, hz, h.mono fun u hu => ⟨hu.1.1, hu.2, hu.1.2⟩⟩
  · refine ⟨-1, by norm_num, z, hz, (hfr.and_eventually (Filter.not_frequently.1 h)).mono fun u hu => ⟨hu.1.1, ?_, hu.1.2⟩⟩
    rw [depth_neg]
    have h1 : ¬ 0 < depth L x 1 u := fun h => hu.2 ⟨hu.1, h⟩
    have h2 : depth L x 1 u ≠ 0 := fun h0 => disjoint_left.1 hD hu.1.2 ⟨u, (depth_eq_zero (one_mul 1) hp hu.1.1).1 h0, rfl⟩
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h1) h2)

/-- **A region on one side of an arc**: another component comes near the arc. -/
lemma not_sees_both (hG : GoodCover Q 𝓛) (hσ : σ * σ = 1) (hp : Perp L M x y) (hR : Region Q W D) (hiso : ∀ z ∈ geod x y, ∀ᶠ u in 𝓝 z, u ∈ upper → Q u ∈ W → u ∈ geod x y) (ho : Plane.OneSided D (Q '' geod x y)) (h1 : Sees Q D L x y σ) : ¬ Sees Q D L x y (-σ) := by
  intro h2
  obtain ⟨O, o1, o2, _, haO, z, hz, rfl⟩ := ho
  have hfr := frequently_over hG.cover.holo hG.ne hz.1 haO
  have ha := arg_mem (Moebius.onPlane_im hz.1 : (toMark L).inv.onPlane z ∈ upper)
  obtain ⟨α, β, a1, a2, a3, a4, -, -⟩ := exists_angles ha ha
  obtain ⟨δ, hδ, c1⟩ := collar hσ hp hR hiso h1 a1 a2
  obtain ⟨δ', hδ', c2⟩ := collar (neg_mul_neg_one hσ) hp hR hiso h2 a1 a2
  obtain ⟨u, ⟨hu, huO⟩, e1, e2⟩ := (hfr.and_eventually ((eventually_strip' hσ hp hz hδ a3 a4).and (eventually_strip' (neg_mul_neg_one hσ) hp hz hδ' a3 a4))).exists
  have h3 : depth L x σ u ≠ 0 := fun h0 => disjoint_left.1 o2 huO ⟨u, (depth_eq_zero hσ hp hu).1 h0, rfl⟩
  rcases lt_or_gt_of_ne h3 with h | h
  · exact disjoint_left.1 o1 huO (c2 u (e2 (by rw [depth_neg]; linarith)))
  · exact disjoint_left.1 o1 huO (c1 u (e1 h))

/-- A closed part of a geodesic with its end hole is compact. -/
lemma isCompact_part {K C : Set ℂ} (hQ : ContinuousOn Q upper) (hK : IsCompact K) (hKn : K.Nonempty) {e : ℝ} (he : e ∈ limitSet Q K) (hCb : Bornology.IsBounded C) (hCu : C ⊆ upper) (hC : closure C ⊆ insert (e : ℂ) C) : IsCompact (K ∪ Q '' C) := by
  refine IsSeqCompact.isCompact fun w hw => ?_
  by_cases hfr : ∃ᶠ n in atTop, w n ∈ K
  · obtain ⟨φ, hφ, h2⟩ := Filter.extraction_of_frequently_atTop hfr
    obtain ⟨k, hk, ψ, hψ, h3⟩ := hK.tendsto_subseq h2
    exact ⟨k, .inl hk, φ ∘ ψ, hφ.comp hψ, h3⟩
  obtain ⟨φ, hφ, h2⟩ := Filter.extraction_of_frequently_atTop (Filter.not_frequently.1 hfr).frequently
  have h3 : ∀ n, ∃ c ∈ C, Q c = w (φ n) := fun n => (hw (φ n)).resolve_left (h2 n)
  choose c hc hcw using h3
  obtain ⟨p, hp, ψ, hψ, h4⟩ := tendsto_subseq_of_bounded hCb hc
  rcases hC hp with rfl | hpC
  · have h5 : Tendsto (c ∘ ψ) atTop (𝓝[upper] (e : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨h4, .of_forall fun n => hCu (hc _)⟩
    obtain ⟨k, hk, χ, hχ, h6⟩ := exists_limit_in hK hKn ((show Tendsto _ _ _ from he).comp h5)
    exact ⟨k, .inl hk, φ ∘ ψ ∘ χ, hφ.comp (hψ.comp hχ), h6.congr fun n => hcw _⟩
  · refine ⟨Q p, .inr ⟨p, hpC, rfl⟩, φ ∘ ψ, hφ.comp hψ, ?_⟩
    have h5 := ((hQ.continuousAt (isOpen_upper.mem_nhds (hCu hpC))).tendsto.comp h4)
    exact h5.congr fun n => hcw _

/-- The half circle as a graph. -/
lemma geod_graph (hxy : x < y) : geod x y = (fun r : ℝ => (r : ℂ) + (√((r - x) * (y - r)) : ℝ) * I) '' Ioo x y := by
  ext z; constructor
  · rintro ⟨h1, h2⟩
    have h3 : (z.re - x) * (y - z.re) = z.im ^ 2 := by linarith [show (z.re - x) * (z.re - y) = -((z.re - x) * (y - z.re)) by ring]
    have h4 : 0 < (z.re - x) * (y - z.re) := by rw [h3]; positivity
    have h5 : z.re ∈ Ioo x y := by
      rcases mul_pos_iff.1 h4 with ⟨a, b⟩ | ⟨a, b⟩
      · exact ⟨by linarith, by linarith⟩
      · linarith
    exact ⟨z.re, h5, by simp only [h3, Real.sqrt_sq h1.le]; exact re_add_im z⟩
  · rintro ⟨r, hr, rfl⟩
    have h4 : 0 < (r - x) * (y - r) := mul_pos (by linarith [hr.1]) (by linarith [hr.2])
    refine ⟨by simpa using Real.sqrt_pos.2 h4, ?_⟩
    simp only [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add, Real.sq_sqrt h4.le]; ring

/-- **An embedded arc from a hole to itself separates the plane.** -/
theorem loop_separates {K : Set ℂ} (hQ : ContinuousOn Q upper) (hK : IsCompact K) (hKn : K.Nonempty) (hKc : IsPreconnected K) (hoff : ∀ v ∈ upper, Q v ∉ K) (hxy : x ≠ y) (hx : x ∈ limitSet Q K) (hy : y ∈ limitSet Q K) (hi : InjOn Q (geod x y)) : ¬ IsPreconnected (K ∪ Q '' geod x y)ᶜ := by
  wlog h : x < y generalizing x y
  · have := this hxy.symm hy hx (by rwa [geod_symm]) (lt_of_le_of_ne (not_lt.1 h) hxy.symm)
    rwa [geod_symm] at this
  set γ : ℝ → ℂ := fun r => (r : ℂ) + (√((r - x) * (y - r)) : ℝ) * I with hγ
  have hγc : Continuous γ := by fun_prop
  have hgeo : geod x y = γ '' Ioo x y := geod_graph h
  have hγu : ∀ r ∈ Ioo x y, γ r ∈ geod x y := fun r hr => by rw [hgeo]; exact ⟨r, hr, rfl⟩
  have hγi : ∀ {r r' : ℝ}, γ r = γ r' → r = r' := fun {r r'} e => by have := congrArg re e; simpa [hγ] using this
  have hγx : γ x = x := by simp [hγ]
  have hγy : γ y = y := by simp [hγ]
  obtain ⟨c, hc1, hc2⟩ := exists_between h
  -- the two halves with the hole
  have hcl1 : closure (γ '' Ioc x c) ⊆ insert (x : ℂ) (γ '' Ioc x c) := by
    refine (closure_minimal (image_mono Ioc_subset_Icc_self) (isCompact_Icc.image hγc).isClosed).trans ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hr.1 with e | e
    · left; rw [← e, hγx]
    · exact .inr ⟨r, ⟨e, hr.2⟩, rfl⟩
  have hcl2 : closure (γ '' Ico c y) ⊆ insert (y : ℂ) (γ '' Ico c y) := by
    refine (closure_minimal (image_mono Ico_subset_Icc_self) (isCompact_Icc.image hγc).isClosed).trans ?_
    rintro _ ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hr.2 with e | e
    · left; rw [e, hγy]
    · exact .inr ⟨r, ⟨hr.1, e⟩, rfl⟩
  have hu1 : γ '' Ioc x c ⊆ upper := by rintro _ ⟨r, hr, rfl⟩; exact (hγu r ⟨hr.1, hr.2.trans_lt hc2⟩).1
  have hu2 : γ '' Ico c y ⊆ upper := by rintro _ ⟨r, hr, rfl⟩; exact (hγu r ⟨hc1.trans_le hr.1, hr.2⟩).1
  have k1 := isCompact_part hQ hK hKn hx ((isCompact_Icc.image hγc).isBounded.subset (image_mono Ioc_subset_Icc_self)) hu1 hcl1
  have k2 := isCompact_part hQ hK hKn hy ((isCompact_Icc.image hγc).isBounded.subset (image_mono Ico_subset_Icc_self)) hu2 hcl2
  -- they are connected
  have conn : ∀ {I : Set ℝ} {e : ℝ}, IsPreconnected I → γ '' I ⊆ upper → e ∈ closure I → γ e = e → e ∈ limitSet Q K → IsPreconnected (K ∪ Q '' (γ '' I)) := by
    intro I e hI hu he1 he2 he3
    rw [union_comm]
    refine Plane.union_touch ((hI.image _ hγc.continuousOn).image _ (hQ.mono hu)) hKc ?_
    obtain ⟨r, hr, hlim⟩ := mem_closure_iff_seq_limit.1 he1
    have h1 : Tendsto (γ ∘ r) atTop (𝓝[upper] (e : ℂ)) := tendsto_nhdsWithin_iff.2 ⟨by rw [← he2]; exact (hγc.tendsto e).comp hlim, .of_forall fun n => hu ⟨_, hr n, rfl⟩⟩
    obtain ⟨k, hk, χ, -, h6⟩ := exists_limit_in hK hKn ((show Tendsto _ _ _ from he3).comp h1)
    exact ⟨k, mem_closure_of_tendsto h6 (.of_forall fun n => ⟨_, ⟨_, hr _, rfl⟩, rfl⟩), hk⟩
  have c1 := conn (e := x) isPreconnected_Ioc hu1 (by rw [closure_Ioc hc1.ne]; exact ⟨le_rfl, hc1.le⟩) hγx hx
  have c2 := conn (e := y) isPreconnected_Ico hu2 (by rw [closure_Ico hc2.ne]; exact ⟨hc2.le, le_rfl⟩) hγy hy
  have hun : (K ∪ Q '' (γ '' Ioc x c)) ∪ (K ∪ Q '' (γ '' Ico c y)) = K ∪ Q '' geod x y := by
    rw [hgeo, ← Ioc_union_Ico_eq_Ioo hc1 hc2, image_union, image_union]; ext z; simp only [mem_union]; tauto
  have hgc : γ c ∈ geod x y := hγu c ⟨hc1, hc2⟩
  have hin : (K ∪ Q '' (γ '' Ioc x c)) ∩ (K ∪ Q '' (γ '' Ico c y)) = K ∪ {Q (γ c)} := by
    refine Subset.antisymm ?_ ?_
    · rintro z ⟨h1 | h1, h2 | h2⟩
      · exact .inl h1
      · exact .inl h1
      · exact .inl h2
      · obtain ⟨_, ⟨r, hr, rfl⟩, rfl⟩ := h1
        obtain ⟨_, ⟨r', hr', rfl⟩, e⟩ := h2
        have e1 := hγi (hi (hγu r' ⟨hc1.trans_le hr'.1, hr'.2⟩) (hγu r ⟨hr.1, hr.2.trans_lt hc2⟩) e)
        right
        rw [mem_singleton_iff, le_antisymm hr.2 (e1 ▸ hr'.1)]
    · rintro z (h1 | rfl)
      · exact ⟨.inl h1, .inl h1⟩
      · exact ⟨.inr ⟨_, ⟨c, ⟨hc1, le_rfl⟩, rfl⟩, rfl⟩, .inr ⟨_, ⟨c, ⟨le_rfl, hc2⟩, rfl⟩, rfl⟩⟩
  rw [← hun]
  refine TauCeti.not_isPreconnected_compl_union_of_not_isPreconnected_inter k1.isClosed k2.isClosed c1 c2 (k1.isBounded.subset inter_subset_left) ?_
  rw [hin]
  intro hp
  obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.1 hp K {Q (γ c)} hK.isClosed isClosed_singleton Subset.rfl ⟨_, .inl hKn.some_mem, hKn.some_mem⟩ ⟨_, .inr rfl, rfl⟩
  exact hoff _ hgc.1 (hz'.2 ▸ hz'.1)

/-! ### Loops at the holes of a domain -/

variable {n : ℕ} {Y E₀ : Set ℂ} {K : Fin n → Set ℂ} {P : Fin n → ℂ → ℂ} {l : Fin n → ℝ} {i₀ : Fin n} {P₀ : ℂ → ℂ} {z₀ : ℂ}

/-- An embedded perpendicular of two different marks over one hole. -/
structure LoopArc (Q : ℂ → ℂ) (K : Fin n → Set ℂ) (i₀ : Fin n) where
  i : Fin n
  ne_base : i ≠ i₀
  L : Seg
  M : Seg
  x : ℝ
  y : ℝ
  memL : L ∈ over₁ Q K i
  memM : M ∈ over₁ Q K i
  ne : L ≠ M
  perp : Perp L M x y
  inj : InjOn Q (geod x y)

namespace LoopArc

/-- The arc in the surface. -/
def arc (a : LoopArc Q K i₀) : Set ℂ := Q '' geod a.x a.y

/-- One class. -/
def Same (a b : LoopArc Q K i₀) : Prop := ∃ g : Moebius, IsDeck Q g ∧ Moves g b.L b.M a.L a.M

end LoopArc

namespace HoleSystem

variable (S : HoleSystem Y K P l i₀ P₀) (H : Pieces Y E₀ K z₀)
include S

omit S in
lemma loop_ends (a : LoopArc (P₀ ∘ uncayley) K i₀) : a.x ∈ limitSet (P₀ ∘ uncayley) (K a.i) ∧ a.y ∈ limitSet (P₀ ∘ uncayley) (K a.i) := ⟨interior_subset (a.memL.2 a.perp.mem), interior_subset (a.memM.2 a.perp.mem')⟩

lemma offK {v : ℂ} (hv : v ∈ upper) (i : Fin n) : (P₀ ∘ uncayley) v ∉ K i := fun h => disjoint_left.1 (S.off i) h (S.cover.halfPlane.2.1 hv)

lemma loop_subset (a : LoopArc (P₀ ∘ uncayley) K i₀) : a.arc ⊆ Y := by rintro _ ⟨z, hz, rfl⟩; exact S.cover.halfPlane.2.1 hz.1

include H in
lemma loop_isArcAt (a : LoopArc (P₀ ∘ uncayley) K i₀) : Plane.IsArcAt K z₀ a.i a.arc := by
  have hQc := S.goodCover.cover.holo.continuousOn
  obtain ⟨h1, h2⟩ := loop_ends a
  have c1 := isCompact_arc_union hQc (S.compact a.i) (S.compact a.i) (S.nonempty _) (S.nonempty _) h1 h2
  have c2 := isPreconnected_arc_union hQc (S.compact a.i) (S.compact a.i) (S.nonempty _) (S.nonempty _) (H.conn _) (H.conn _) a.perp.ne h1 h2
  rw [union_self, union_comm] at c1 c2
  refine ⟨(isPreconnected_geod a.perp.ne).image _ (hQc.mono fun z hz => hz.1), ?_, c1, c2, fun k => ((S.off k).mono_right (S.loop_subset a)).symm, fun h => disjoint_left.1 H.offY H.mem (S.loop_subset a h)⟩
  by_contra h
  have := exists_limit_at_end (Q := P₀ ∘ uncayley) (S.compact a.i) (S.nonempty _) a.perp.ne h1
  rw [show (P₀ ∘ uncayley) '' geod a.x a.y = ∅ from not_nonempty_iff_eq_empty.1 h, closure_empty, empty_inter] at this
  exact not_nonempty_empty this

include H in
/-- **A component without pieces of the complement** gives a region in the half plane. -/
lemma region {i : Fin n} {F w} (hA : F ⊆ Y) (hc : IsCompact (K i ∪ F)) (hp : IsPreconnected (K i ∪ F)) (hw : w ∉ K i ∪ F) (hk : ∀ k, k ≠ i → Disjoint (K k) (connectedComponentIn (K i ∪ F)ᶜ w)) (hz : z₀ ∉ connectedComponentIn (K i ∪ F)ᶜ w) :
    Region (P₀ ∘ uncayley) F (connectedComponentIn (K i ∪ F)ᶜ w) := by
  set D := connectedComponentIn (K i ∪ F)ᶜ w with hD
  have hDo : IsOpen D := hc.isClosed.isOpen_compl.connectedComponentIn
  have hDY : D ⊆ Y := by
    intro z hzD
    by_contra hzY
    rcases H.cover z hzY with h | ⟨k, h⟩
    · refine hz (Plane.subset_of_meets H.outer ((H.offK i).union_right (H.offY.mono_right hA)) ⟨z, h, hzD⟩ H.mem)
    · by_cases hki : k = i
      · exact connectedComponentIn_subset _ _ hzD (.inl (hki ▸ h))
      · exact disjoint_left.1 (hk k hki) h hzD
  obtain ⟨x, hx⟩ := S.nonempty i
  have hDs := isSimplyConnected_component hc hp ⟨x, .inl hx⟩ hw (H.bounded.subset hDY)
  have hQc := S.goodCover.cover.holo.continuousOn
  refine ⟨fun G hG hGu hGA ⟨v, hv, hvD⟩ u hu => ?_, fun G hG hGu hGD v hv u hu e => eq_of_connected S.cover S.isOpen hDo hDs hDY hG hGu hGD hv hu e⟩
  have h1 : (P₀ ∘ uncayley) '' G ⊆ D := Plane.subset_of_meets (hG.image _ (hQc.mono hGu)) (disjoint_left.2 (by
    rintro _ ⟨a, ha, rfl⟩ (h2 | h2)
    exacts [S.offK (hGu ha) i h2, hGA a ha h2])) ⟨_, ⟨v, hv, rfl⟩, hvD⟩
  exact h1 ⟨u, hu, rfl⟩

lemma loop_far (a : LoopArc (P₀ ∘ uncayley) K i₀) {w : ℂ} (hw : w ∈ upper) : ∀ e ∈ ({a.x, a.y} : Set ℝ), ∃ K' : Set ℂ, e ∈ limitSet (P₀ ∘ uncayley) K' ∧ 0 < infDist ((P₀ ∘ uncayley) w) K' := by
  obtain ⟨h1, h2⟩ := loop_ends a
  rintro e (rfl | rfl)
  exacts [⟨_, h1, S.pos _ (mem_range_self a.i) w hw⟩, ⟨_, h2, S.pos _ (mem_range_self a.i) w hw⟩]

include H in
/-- **A loop encloses a hole.** -/
theorem loop_encloses (a : LoopArc (P₀ ∘ uncayley) K i₀) : (Plane.enc K z₀ {a.i} (K a.i ∪ a.arc)).Nonempty := by
  by_contra hno
  have hK := S.holes H
  have hA := S.loop_isArcAt H a
  have hR := hA.isRing hK
  have hG := S.goodCover
  obtain ⟨h1, h2⟩ := loop_ends a
  have hsep := loop_separates hG.cover.holo.continuousOn (S.compact a.i) (S.nonempty _) (H.conn _) (fun v hv => S.offK hv _) a.perp.ne h1 h2 a.inj
  obtain ⟨w, hw, hd⟩ := Plane.exists_other (T := {z₀}) hsep isPreconnected_singleton (disjoint_singleton_left.2 hR.base) (singleton_nonempty _)
  set D := connectedComponentIn (K a.i ∪ a.arc)ᶜ w with hD
  have hDO : Disjoint D (Plane.outer (K a.i ∪ a.arc) z₀) := by
    refine disjoint_left.2 fun z hz hz' => disjoint_singleton_left.1 hd ?_
    show z₀ ∈ D
    rw [hD, connectedComponentIn_eq hz, ← connectedComponentIn_eq hz']; exact mem_connectedComponentIn hR.base
  have hk : ∀ k, k ≠ a.i → Disjoint (K k) D := fun k hk => by
    by_contra h
    have hkV : k ∉ ({a.i} : Finset (Fin n)) := by simpa using hk
    have h3 : K k ⊆ D := Plane.subset_of_meets (hK.conn k) (hR.off k hkV) (not_disjoint_iff_nonempty_inter.1 h)
    exact hno ⟨k, Plane.mem_enc.2 ⟨hkV, hDO.mono_left h3⟩⟩
  have hreg := S.region H (S.loop_subset a) hA.compact hA.union hw hk (disjoint_singleton_left.1 hd)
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
  have hone := not_sees_both hG hs a.perp hreg hiso ⟨Plane.outer (K a.i ∪ a.arc) z₀, hDO.symm, Plane.outer_disjoint.mono_right subset_union_right, hA.touch hK hR.base⟩ hsee
  have hcl : ∀ v ∈ upper, (P₀ ∘ uncayley) v ∈ closure ((P₀ ∘ uncayley) '' geod a.x a.y ∪ ∅) → (P₀ ∘ uncayley) v ∈ (P₀ ∘ uncayley) '' geod a.x a.y ∪ ∅ := fun v hv h => by
    rw [union_empty] at h ⊢
    exact (closure_minimal subset_union_right hA.compact.isClosed h).resolve_left (S.offK hv _)
  obtain ⟨t, -, -, h5⟩ := exists_next (B := ∅) hG a.memL.1 hs a.perp (by rw [union_empty]; exact hreg) (by rw [union_empty]; exact hiso) hcl hsee hone
  exact h5

include H in
/-- **Two disjoint loops at one hole that enclose the same holes are of one class.** -/
theorem loop_same {a b : LoopArc (P₀ ∘ uncayley) K i₀} (hi : a.i = b.i) (hd : Disjoint a.arc b.arc) (he : Plane.enc K z₀ {a.i} (K a.i ∪ a.arc) = Plane.enc K z₀ {b.i} (K b.i ∪ b.arc)) : a.Same b := by
  have hK := S.holes H
  have hG := S.goodCover
  have hA := S.loop_isArcAt H a
  have hB := S.loop_isArcAt H b
  rw [← hi] at hB he
  obtain ⟨w, hw, w1, w2, w3, w4, w5, w6⟩ := hA.exists_region_between hK hB hd he (S.loop_encloses H a)
  set D := connectedComponentIn (K a.i ∪ (a.arc ∪ b.arc))ᶜ w with hD
  have e1 : K a.i ∪ (a.arc ∪ b.arc) = (K a.i ∪ a.arc) ∪ (K a.i ∪ b.arc) := by ext z; simp only [mem_union]; tauto
  obtain ⟨p, hp⟩ := S.nonempty a.i
  have hc : IsCompact (K a.i ∪ (a.arc ∪ b.arc)) := by rw [e1]; exact hA.compact.union hB.compact
  have hpc : IsPreconnected (K a.i ∪ (a.arc ∪ b.arc)) := by rw [e1]; exact hA.union.union p (.inl hp) (.inl hp) hB.union
  have hreg := S.region H (union_subset (S.loop_subset a) (S.loop_subset b)) hc hpc hw w1 w2
  have hDoff : Disjoint D (a.arc ∪ b.arc) := disjoint_left.2 fun z hz hzA => connectedComponentIn_subset _ _ hz (.inr hzA)
  have iso : ∀ {a b : LoopArc (P₀ ∘ uncayley) K i₀}, Disjoint a.arc b.arc → ∀ z ∈ geod a.x a.y, ∀ᶠ u in 𝓝 z, u ∈ upper → (P₀ ∘ uncayley) u ∈ a.arc ∪ b.arc → u ∈ geod a.x a.y := fun {a b} hd z hz =>
    eventually_perp hG.cover.holo hG.ne a.inj hd hz (by
      rintro e (rfl | rfl | rfl | rfl)
      exacts [S.loop_far a hz.1 _ (.inl rfl), S.loop_far a hz.1 _ (.inr rfl), S.loop_far b hz.1 _ (.inl rfl), S.loop_far b hz.1 _ (.inr rfl)])
  have isoA := iso hd
  have isoB : ∀ z ∈ geod b.x b.y, ∀ᶠ u in 𝓝 z, u ∈ upper → (P₀ ∘ uncayley) u ∈ a.arc ∪ b.arc → u ∈ geod b.x b.y := by rw [union_comm]; exact iso hd.symm
  have hcl : ∀ v ∈ upper, (P₀ ∘ uncayley) v ∈ closure (a.arc ∪ b.arc) → (P₀ ∘ uncayley) v ∈ a.arc ∪ b.arc := fun v hv h => (closure_minimal subset_union_right hc.isClosed h).resolve_left (S.offK hv _)
  obtain ⟨s, hs, hsee⟩ := sees_of_touch hG a.perp (hDoff.mono_right subset_union_left) w3
  exact moves_of_region hG a.memL.1 a.memM.1 b.memL.1 b.memM.1 a.ne b.ne a.perp b.perp hreg isoA isoB hcl hs hsee (not_sees_both hG hs a.perp hreg isoA w4 hsee) fun s' hs' h' => not_sees_both hG hs' b.perp hreg isoB w5 h'

include H in
/-- **At most `2 n` disjoint loops of different classes.** -/
theorem card_loops_le {α : Type*} [Fintype α] (r : α → LoopArc (P₀ ∘ uncayley) K i₀) (hdis : ∀ a b, a ≠ b → Disjoint (r a).arc (r b).arc) (hne : ∀ a b, a ≠ b → ¬ (r a).Same (r b)) : Fintype.card α ≤ 2 * n := by
  classical
  have hK := S.holes H
  set φ : α → Finset (Fin n) := fun a => Plane.enc K z₀ {(r a).i} (K (r a).i ∪ (r a).arc) with hφ
  have hpair : ∀ a b, a ≠ b → (φ a).NestedOrDisjoint (φ b) ∧ φ a ≠ φ b := by
    intro a b hab
    have hA := S.loop_isArcAt H (r a)
    have hB := S.loop_isArcAt H (r b)
    have hd := hdis a b hab
    by_cases hi : (r a).i = (r b).i
    · refine ⟨?_, fun e => hne a b hab (S.loop_same H hi hd e)⟩
      have hB' := hB
      rw [← hi] at hB'
      simp only [hφ]; rw [← hi]
      refine (Plane.IsRing.laminar hK.nonempty (hA.isRing hK) (hB'.isRing hK) ?_ ?_ ?_).1
      · rw [Plane.diff_last (hB'.off _) hd.symm]; exact hB'.conn
      · rw [Plane.diff_last (hA.off _) hd]; exact hA.conn
      · rw [← union_inter_distrib_left, hd.inter_eq, union_empty]; exact hK.full _
    · have hdd : Disjoint (K (r a).i ∪ (r a).arc) (K (r b).i ∪ (r b).arc) := ((hK.disj _ _ hi).union_right (hB.off _).symm).union_left ((hA.off _).union_right hd)
      obtain ⟨h1, h2⟩ := Plane.IsRing.laminar hK.nonempty (hA.isRing hK) (hB.isRing hK) (by rw [hdd.symm.sdiff_eq_left]; exact hB.union) (by rw [hdd.sdiff_eq_left]; exact hA.union) (by rw [hdd.inter_eq, compl_empty]; exact isPreconnected_univ)
      exact ⟨h1, h2 (by simp) (by simpa using hi) (S.loop_encloses H (r a))⟩
  have hinj : Function.Injective φ := fun a b e => by by_contra hab; exact (hpair a b hab).2 e
  rw [← Finset.card_univ, ← Finset.card_image_of_injective _ hinj]
  refine (Graph.card_laminar_le Finset.univ (Finset.univ.image φ) (fun A hA B hB => ?_) fun A hA => ?_).trans (by simp)
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hB
    by_cases h : a = b
    · rw [h]; exact .inl (Finset.Subset.refl _)
    · exact (hpair a b h).1
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hA
    exact ⟨S.loop_encloses H (r a), Finset.subset_univ _⟩

end HoleSystem

end

end MLC.Waves
