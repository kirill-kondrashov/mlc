import MlcUnconditional.CornerRay
import MlcUnconditional.TrailArcs

/-!
# Rays from the holes to infinity, off a system of arcs

For stage 7 of `docs/plans/bounded_satellites.md`; the vertical arcs of `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal.

* `RayTo A U R`: `R` is a path in `U` from the set `A` to infinity.
* `RayTo.isClosed_union`: together with the compact connected set `A` it is a closed connected unbounded set.
* **`exists_rayTo`**: if the outer component of the complement of a system of holes and arcs comes near a hole, then there is a ray in it from the hole to infinity.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic

noncomputable section

/-- A path in `U` from the set `A` to infinity. -/
structure RayTo (A U : Set ℂ) (R : ℝ → ℂ) : Prop where
  cont : ContinuousOn R (Ioo 0 1)
  maps : MapsTo R (Ioo 0 1) U
  first : Tendsto (fun t => infDist (R t) A) (𝓝[>] 0) (𝓝 0)
  last : Tendsto (fun t => ‖R t‖) (𝓝[<] 1) atTop

/-- **A ray with its hole is closed, connected and unbounded.** -/
theorem RayTo.isClosed_union {A U : Set ℂ} {R : ℝ → ℂ} (h : RayTo A U R) (hA : IsCompact A) (hAn : A.Nonempty) (hAc : IsPreconnected A) : IsClosed (A ∪ R '' Ioo 0 1) ∧ IsPreconnected (A ∪ R '' Ioo 0 1) ∧ ¬ Bornology.IsBounded (A ∪ R '' Ioo 0 1) := by
  have hR : IsPreconnected (R '' Ioo 0 1) := isPreconnected_Ioo.image _ h.cont
  -- a sequence of times that tends to an end
  have hzero : ∀ {u : ℕ → ℝ} {w : ℂ}, (∀ n, u n ∈ Ioo (0 : ℝ) 1) → Tendsto u atTop (𝓝 0) → Tendsto (fun n => R (u n)) atTop (𝓝 w) → w ∈ A := fun {u w} hu hu0 hw =>
    (hA.isClosed.mem_iff_infDist_zero hAn).2 (tendsto_nhds_unique (((continuous_infDist_pt A).tendsto w).comp hw) (h.first.comp (tendsto_nhdsWithin_iff.2 ⟨hu0, .of_forall fun n => (hu n).1⟩)))
  have hone : ∀ {u : ℕ → ℝ} {w : ℂ}, (∀ n, u n ∈ Ioo (0 : ℝ) 1) → Tendsto u atTop (𝓝 1) → Tendsto (fun n => R (u n)) atTop (𝓝 w) → False := fun {u w} hu hu0 hw =>
    not_tendsto_nhds_of_tendsto_atTop (h.last.comp (tendsto_nhdsWithin_iff.2 ⟨hu0, .of_forall fun n => (hu n).2⟩)) _ ((continuous_norm.tendsto w).comp hw)
  refine ⟨?_, ?_, fun hb => ?_⟩
  · rw [← isSeqClosed_iff_isClosed]
    intro q w hq hw
    by_cases hfr : ∃ᶠ n in atTop, q n ∈ A
    · obtain ⟨φ, hφ, h4⟩ := Filter.extraction_of_frequently_atTop hfr
      exact .inl (hA.isClosed.mem_of_tendsto (hw.comp hφ.tendsto_atTop) (.of_forall h4))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (Filter.not_frequently.1 hfr)
    have hpath : ∀ n, q (n + N) ∈ R '' Ioo (0 : ℝ) 1 := fun n => (hq _).resolve_left (hN _ (by omega))
    choose t ht htq using hpath
    have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
    obtain ⟨s, hs, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n => Ioo_subset_Icc_self (ht n)
    have hw' : Tendsto (fun n => R (t (φ n))) atTop (𝓝 w) := (hw.comp (hshift.comp hφ.tendsto_atTop)).congr fun n => (htq _).symm
    rcases eq_or_lt_of_le hs.1 with h1 | h1
    · exact .inl (hzero (fun n => ht (φ n)) (by rw [h1]; exact hlim) hw')
    rcases eq_or_lt_of_le hs.2 with h2 | h2
    · exact (hone (fun n => ht (φ n)) (by rw [← h2]; exact hlim) hw').elim
    · exact .inr ⟨s, ⟨h1, h2⟩, tendsto_nhds_unique ((h.cont.continuousAt (Ioo_mem_nhds h1 h2)).tendsto.comp hlim) hw'⟩
  · rw [union_comm]
    refine isPreconnected_union_of_closure hR hAc ?_
    obtain ⟨u, hu, hu0⟩ := exists_seq_zero
    have hu0' : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hu0, .of_forall fun n => (hu n).1⟩
    have h1 : ∀ᶠ n in atTop, R (u n) ∈ cthickening 1 A := by
      filter_upwards [(h.first.comp hu0').eventually (gt_mem_nhds one_pos)] with n hn
      exact thickening_subset_cthickening _ _ ((mem_thickening_iff_infDist_lt hAn).2 hn)
    obtain ⟨w, -, φ, hφ, hw⟩ := hA.cthickening.tendsto_subseq' h1.frequently
    exact ⟨w, mem_closure_of_tendsto hw (.of_forall fun n => ⟨_, hu _, rfl⟩), hzero (fun n => hu (φ n)) (hu0.comp hφ.tendsto_atTop) hw⟩
  · obtain ⟨B, hB⟩ := hb.exists_norm_le
    obtain ⟨t, t1, t2⟩ := ((h.last.eventually (eventually_gt_atTop B)).and (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))).exists
    exact absurd (hB _ (.inr ⟨t, t2, rfl⟩)) (not_le.2 t1)

/-- Two pieces of a path. -/
lemma continuousOn_join {f : ℝ → ℂ} {a b c : ℝ} (hab : a < b) (hbc : b < c) (h1 : ContinuousOn f (Ioc a b)) (h2 : ContinuousOn f (Ico b c)) : ContinuousOn f (Ioo a c) := by
  have e : Ioo a c = Ioc a b ∪ Ico b c := by ext x; simp only [mem_Ioo, mem_union, mem_Ioc, mem_Ico]; constructor
                                             · intro h; rcases le_total x b with h' | h'; exacts [.inl ⟨h.1, h'⟩, .inr ⟨h', h.2⟩]
                                             · rintro (h | h); exacts [⟨h.1, h.2.trans_lt hbc⟩, ⟨hab.trans_le h.1, h.2⟩]
  intro x hx
  rcases lt_trichotomy x b with h | h | h
  · exact ((h1 x ⟨hx.1, h.le⟩).continuousAt (Ioc_mem_nhds_iff.2 ⟨hx.1, h⟩)).continuousWithinAt
  · subst h
    rw [e]; exact (h1 x ⟨hab, le_rfl⟩).union (h2 x ⟨le_rfl, hbc⟩)
  · exact ((h2 x ⟨h.le, hx.2⟩).continuousAt (Ico_mem_nhds h hx.2)).continuousWithinAt

/-- **From a path to a hole to a ray.** -/
theorem exists_rayTo_of_path {A T : Set ℂ} (hT : IsCompact T) {g : ℝ → ℂ} (hg : ContinuousOn g (Ioc 0 1)) (hgU : MapsTo g (Ioc 0 1) (outer T)) (hl : Tendsto (fun t => infDist (g t) A) (𝓝[>] 0) (𝓝 0)) : ∃ R, RayTo A (outer T) R := by
  obtain ⟨R₀, hR₀⟩ := hT.isBounded.exists_norm_le
  set r := max R₀ 0 + 1 with hr
  have hr0 : 0 < r := by have := le_max_right R₀ 0; linarith
  have hE : IsPreconnected {w : ℂ | max R₀ 0 < ‖w‖} := MLC.Research.WV1.isPreconnected_exterior (le_max_right _ _)
  have hES : {w : ℂ | max R₀ 0 < ‖w‖} ⊆ Tᶜ := fun w hw h => absurd (hR₀ w h) (not_le.2 ((le_max_left _ _).trans_lt hw))
  have hEU : {w : ℂ | max R₀ 0 < ‖w‖} ⊆ outer T := by
    intro w hw
    refine ⟨hES hw, fun hb => ?_⟩
    obtain ⟨B, hB⟩ := (hb.subset (hE.subset_connectedComponentIn hw hES)).exists_norm_le
    have hm : (0 : ℝ) ≤ max B (max R₀ 0) := (le_max_right R₀ 0).trans (le_max_right _ _)
    have hn : ‖((max B (max R₀ 0) + 1 : ℝ) : ℂ)‖ = max B (max R₀ 0) + 1 := by rw [norm_real, Real.norm_of_nonneg (by linarith)]
    have := hB (((max B (max R₀ 0) + 1 : ℝ) : ℂ)) (by show max R₀ 0 < ‖((max B (max R₀ 0) + 1 : ℝ) : ℂ)‖; rw [hn]; linarith [le_max_right B (max R₀ 0)])
    rw [hn] at this; linarith [le_max_left B (max R₀ 0)]
  have hreal : ∀ q : ℝ, r ≤ q → (q : ℂ) ∈ outer T := fun q hq => hEU (by show max R₀ 0 < ‖(q : ℂ)‖; rw [norm_real, Real.norm_of_nonneg (by linarith)]; linarith)
  have h1 : g 1 ∈ outer T := hgU ⟨one_pos, le_rfl⟩
  have hpc : IsPathConnected (outer T) := (isOpen_outer hT).isConnected_iff_isPathConnected.1 ⟨⟨_, h1⟩, isPreconnected_outer hT⟩
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ h1 _ (hreal r le_rfl)
  -- the three pieces
  set R : ℝ → ℂ := fun t => if t ≤ 1 / 3 then g (3 * t) else if t ≤ 2 / 3 then γ.extend (3 * t - 1) else ((r / (3 * (1 - t)) : ℝ) : ℂ) with hR
  have r1 : ∀ t, t ≤ 1 / 3 → R t = g (3 * t) := fun t ht => by simp only [hR, ht, ite_true]
  have r2 : ∀ t ∈ Icc (1 / 3 : ℝ) (2 / 3), R t = γ.extend (3 * t - 1) := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [r1 t h.ge, ← h]; norm_num
    · simp only [hR, not_le.2 h, ite_false, ht.2, ite_true]
  have r3 : ∀ t, 2 / 3 ≤ t → R t = ((r / (3 * (1 - t)) : ℝ) : ℂ) := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · rw [r2 t ⟨by rw [← h]; norm_num, h.ge⟩, ← h]
      have e1 : (3 * (2 / 3) - 1 : ℝ) = 1 := by norm_num
      have e2 : (3 * (1 - 2 / 3) : ℝ) = 1 := by norm_num
      rw [e1, e2, div_one, Path.extend_one]
    · simp only [hR, not_le.2 h, ite_false, not_le.2 ((by norm_num : (1 / 3 : ℝ) < 2 / 3).trans h)]
  have hd : ∀ t ∈ Ico (2 / 3 : ℝ) 1, 0 < 3 * (1 - t) ∧ 3 * (1 - t) ≤ 1 := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨R, ?_, fun t ht => ?_, ?_, ?_⟩
  · refine continuousOn_join (b := 2 / 3) (by norm_num) (by norm_num) ?_ ?_
    · have h2 : ContinuousOn R (Ioo 0 1) → ContinuousOn R (Ioc 0 (2 / 3)) := fun h => h.mono fun t ht => ⟨ht.1, ht.2.trans_lt (by norm_num)⟩
      -- the first two pieces
      have a1 : ContinuousOn R (Ioc 0 (1 / 3)) := (hg.comp (by fun_prop : ContinuousOn (fun t : ℝ => 3 * t) (Ioc 0 (1 / 3))) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).congr fun t ht => r1 t ht.2
      have a2' : Continuous fun t : ℝ => γ.extend (3 * t - 1) := γ.continuous_extend.comp (by fun_prop)
      have a2 : ContinuousOn R (Icc (1 / 3) (2 / 3)) := a2'.continuousOn.congr r2
      intro t ht
      rcases lt_trichotomy t (1 / 3) with h | h | h
      · exact ((a1 t ⟨ht.1, h.le⟩).continuousAt (Ioc_mem_nhds_iff.2 ⟨ht.1, h⟩)).continuousWithinAt
      · have e : Ioc (0 : ℝ) (2 / 3) = Ioc 0 (1 / 3) ∪ Icc (1 / 3) (2 / 3) := by
          ext x; simp only [mem_union, mem_Ioc, mem_Icc]; constructor
          · intro h; rcases le_total x (1 / 3) with h' | h'; exacts [.inl ⟨h.1, h'⟩, .inr ⟨h', h.2⟩]
          · rintro (h | h); exacts [⟨h.1, h.2.trans (by norm_num)⟩, ⟨by linarith [h.1], h.2⟩]
        rw [e]; exact (a1 t ⟨ht.1, h.le⟩).union (a2 t ⟨h.ge, ht.2⟩)
      · refine (a2 t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with x hx hx' using ⟨le_of_lt hx', hx.2⟩
    · have b0 : Continuous fun t : ℝ => 3 * (1 - t) := by fun_prop
      have b1 : ContinuousOn (fun t : ℝ => r / (3 * (1 - t))) (Ico (2 / 3) 1) := ContinuousOn.div continuousOn_const b0.continuousOn fun t ht => ne_of_gt (hd t ht).1
      have b2 : ContinuousOn (fun t : ℝ => ((r / (3 * (1 - t)) : ℝ) : ℂ)) (Ico (2 / 3) 1) := continuous_ofReal.comp_continuousOn b1
      exact b2.congr fun t ht => r3 t ht.1
  · rcases le_total t (1 / 3) with h | h
    · rw [r1 t h]; exact hgU ⟨by linarith [ht.1], by linarith⟩
    rcases le_total t (2 / 3) with h' | h'
    · rw [r2 t ⟨h, h'⟩, Path.extend_apply γ ⟨by linarith, by linarith⟩]; exact hγ _
    · rw [r3 t h']
      obtain ⟨d1, d2⟩ := hd t ⟨h', ht.2⟩
      exact hreal _ (by rw [le_div_iff₀ d1]; nlinarith)
  · have h3 : Tendsto (fun t : ℝ => 3 * t) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => 3 * t := by fun_prop
        have h := this.tendsto 0
        rw [mul_zero] at h; exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : (0 : ℝ) < t := ht
        exact (by positivity : (0 : ℝ) < 3 * t)
    refine (hl.comp h3).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with t ht
    rw [Function.comp_apply, r1 t ht.2.le]
  · have h3 : Tendsto (fun t : ℝ => 3 * (1 - t)) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun t : ℝ => 3 * (1 - t) := by fun_prop
        have h := this.tendsto 1
        rw [sub_self, mul_zero] at h; exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have : t < (1 : ℝ) := ht
        exact (by linarith : (0 : ℝ) < 3 * (1 - t))
    have h4 : Tendsto (fun t : ℝ => r * (3 * (1 - t))⁻¹) (𝓝[<] 1) atTop := (tendsto_inv_nhdsGT_zero.comp h3).const_mul_atTop hr0
    refine h4.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (2 / 3 : ℝ) < 1)] with t ht
    obtain ⟨d1, -⟩ := hd t ⟨ht.1.le, ht.2⟩
    rw [r3 t ht.1.le, norm_real, Real.norm_of_nonneg (by positivity), div_eq_mul_inv]

/-! ### The ray at a hole of a system -/

/-- Möbius maps that agree on the half plane agree on the line. -/
lemma onLine_congr {g g' : Moebius} (h : ∀ z ∈ upper, g.onPlane z = g'.onPlane z) {x : ℝ} (hx : g.den x ≠ 0) (hx' : g'.den x ≠ 0) : g.onLine x = g'.onLine x := by
  have h1 : Tendsto g.onPlane (𝓝[upper] (x : ℂ)) (𝓝 (g.onPlane x)) := (Moebius.continuousAt_onPlane hx).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto g.onPlane (𝓝[upper] (x : ℂ)) (𝓝 (g'.onPlane x)) := ((Moebius.continuousAt_onPlane hx').tendsto.mono_left nhdsWithin_le_nhds).congr' (by
    filter_upwards [self_mem_nhdsWithin] with v hv using (h v hv).symm)
  have : (𝓝[upper] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (closure_mono (show geod x (x + 1) ⊆ upper from fun z hz => hz.1) (left_mem_closure_geod (x := x) (y := x + 1) (lt_add_one x).ne))
  have h3 := tendsto_nhds_unique h1 h2
  rw [Moebius.onPlane_ofReal, Moebius.onPlane_ofReal] at h3
  exact_mod_cast h3

variable {Y : Set ℂ} {k : ℕ} {E₀ B : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ} {P₁ P₀ : ℂ → ℂ} {l : Fin (k + 1) → ℝ} {α : Type*} {L M : α → Seg} {xs ys : α → ℝ} {h h' : α → Fin k}

/-- **A ray from a hole that can be reached.** `S` is a marked covering for the holes `K i` and the outer boundary `B`; the arcs of the system end at marks of it. -/
theorem exists_rayTo [Finite α] (S : HoleSystem Y (Fin.cons B K : Fin (k + 1) → Set ℂ) (Fin.cons P₁ Pa) l 0 P₀) (hsys : ArcSystem (P₀ ∘ uncayley) K L M xs ys h h') (hLm : ∀ a, L a ∈ marks (P₀ ∘ uncayley) (range (Fin.cons B K : Fin (k + 1) → Set ℂ)) ∧ M a ∈ marks (P₀ ∘ uncayley) (range (Fin.cons B K : Fin (k + 1) → Set ℂ)))
    (t : Fin k) {ε : ℝ} (hε : 0 < ε) (hnear : ∀ y, infDist y (K t) < ε → y ∉ ⋃ i, K i → y ∈ Y) (hu : (closure (outer (sysSet (P₀ ∘ uncayley) K xs ys)) ∩ K t).Nonempty) : ∃ R, RayTo (K t) (outer (sysSet (P₀ ∘ uncayley) K xs ys)) R := by
  classical
  have hKc : ∀ i : Fin k, IsCompact (K i) := fun i => S.compact i.succ
  have hKn : ∀ i : Fin k, (K i).Nonempty := fun i => S.nonempty i.succ
  have hKY : ∀ i : Fin k, Disjoint (K i) Y := fun i => S.off i.succ
  have ht0 : t.succ ≠ 0 := Fin.succ_ne_zero t
  obtain ⟨q1, q2, q3, q4⟩ := S.cover.halfPlane
  set Q := P₀ ∘ uncayley with hQ
  set F := sysSet Q K xs ys with hF
  have hFc : IsCompact F := hsys.isCompact q1 hKc hKn
  -- the annular covering at the hole
  set Pt := Pa t with hPt
  have hcovt : IsDiscCov Pt (ball 0 1) Y := S.cov t.succ
  have hrt : RingEnd (Pt ∘ uncayley) Y (K t) (l t.succ) := S.ring t.succ
  set lt := l t.succ with hlt
  have hl := hrt.one_lt
  have hl0 : 0 < lt := by linarith
  obtain ⟨m₀, hm₀c⟩ : ∃ N₀ : Moebius, Coord P₀ Pt N₀ := by
    obtain ⟨g, hg, hgP⟩ := exists_aut S.cover hcovt S.isOpen S.conn
    obtain ⟨m, hm⟩ := exists_moebius hg
    refine ⟨m, fun z hz => ?_⟩
    have h1 := hm _ (uncayley_mem hz)
    rw [cayley_uncayley hz] at h1
    rw [Function.comp_apply, Function.comp_apply, ← h1, uncayley_cayley (hg.mapsTo (uncayley_mem hz)), hgP _ (uncayley_mem hz)]
  -- the lifts of the arcs in this coordinate
  set G : Set (ℝ × ℝ) := {q | ∃ (a : α) (N : Moebius), Coord P₀ Pt N ∧ N.den q.1 ≠ 0 ∧ N.den q.2 ≠ 0 ∧ N.onLine q.1 = xs a ∧ N.onLine q.2 = ys a} with hG
  have hxL : ∀ a, xs a ∈ limitSet Q (K (h a)) := hsys.first
  have hyL : ∀ a, ys a ∈ limitSet Q (K (h' a)) := hsys.second
  have hpos : ∀ i : Fin k, ∀ z ∈ upper, 0 < infDist (Q z) (K i) := fun i z hz => S.pos (K i) ⟨i.succ, rfl⟩ z hz
  have hInorm : ∀ n : ℕ, ((((lt ^ n)⁻¹ : ℝ) : ℂ) * I) ∈ upper ∧ (((lt ^ n : ℝ) : ℂ) * I) ∈ upper := fun n => ⟨mul_mem_upper (inv_pos.2 (pow_pos hl0 n)) I_mem_upper, mul_mem_upper (pow_pos hl0 n) I_mem_upper⟩
  have horb := fun n => hrt.toOverRay.orbit n
  have hCQ : ∀ {N : Moebius}, Coord P₀ Pt N → ∀ z ∈ upper, Q (N.onPlane z) = (Pt ∘ uncayley) z := fun h => h
  -- the ends of the mark are not limits of holes
  have hzero : ∀ {N : Moebius} {i : Fin k}, Coord P₀ Pt N → N.s ≠ 0 → N.onLine 0 ∉ limitSet Q (K i) := fun {N i} hN hs =>
    not_mem_limitSet_of_seq (fun n => Moebius.onPlane_im (hInorm n).1) (tendsto_zero_end hl hs) (c := (Pt ∘ uncayley) I) (fun n => (hCQ hN _ (hInorm n).1).trans (horb n).2) (by rw [← hCQ hN I I_mem_upper]; exact hpos i _ (Moebius.onPlane_im I_mem_upper))
  have hinfty : ∀ {N : Moebius} {i : Fin k}, Coord P₀ Pt N → N.r ≠ 0 → N.p / N.r ∉ limitSet Q (K i) := fun {N i} hN hr =>
    not_mem_limitSet_of_seq (fun n => Moebius.onPlane_im (hInorm n).2) (tendsto_infty_end hl hr) (c := (Pt ∘ uncayley) I) (fun n => (hCQ hN _ (hInorm n).2).trans (horb n).1) (by rw [← hCQ hN I I_mem_upper]; exact hpos i _ (Moebius.onPlane_im I_mem_upper))
  have hden : ∀ {N : Moebius} {i : Fin k} {x : ℝ}, Coord P₀ Pt N → x ∈ limitSet Q (K i) → N.inv.den x ≠ 0 := by
    intro N i x hN hx h0
    have e : N.inv.den x = N.p - N.r * x := by simp [Moebius.den, Moebius.inv]; ring
    rw [e] at h0
    by_cases hr : N.r = 0
    · rw [hr, zero_mul, sub_zero] at h0
      have := N.det; rw [h0, hr] at this; simp at this
    · refine hinfty hN hr (i := i) ?_
      have : N.p / N.r = x := by rw [div_eq_iff hr]; linarith
      rw [this]; exact hx
  have hback : ∀ {N : Moebius} {x : ℝ}, N.inv.den x ≠ 0 → N.den (N.inv.onLine x) ≠ 0 ∧ N.onLine (N.inv.onLine x) = x := fun {N x} hx => by
    have h1 := Moebius.den_inv_ne (g := N.inv) hx
    have h2 := Moebius.onLine_inv (g := N.inv) hx
    rw [Moebius.inv_inv] at h1 h2; exact ⟨h1, h2⟩
  have hxy : ∀ a, xs a ≠ ys a := fun a => (hsys.perp a).ne
  -- a point on a lift lies over the arc
  have hover : ∀ {u v : ℝ} {a : α} {N : Moebius}, Coord P₀ Pt N → N.den u ≠ 0 → N.den v ≠ 0 → N.onLine u = xs a → N.onLine v = ys a → ∀ z ∈ upper, sideOf u v z = 0 → N.onPlane z ∈ geod (xs a) (ys a) := fun {u v a N} hN hu hv e1 e2 z hz hs => by
    have := Moebius.map_geod (g := N) ((mem_geod_iff_side hz).2 hs) hu hv
    rwa [e1, e2] at this
  -- and all points over the arc are on a lift
  have hlift : ∀ z ∈ upper, ∀ a, (Pt ∘ uncayley) z ∈ Q '' geod (xs a) (ys a) → ∃ q ∈ G, sideOf q.1 q.2 z = 0 := by
    rintro z hz a ⟨w, hw, e⟩
    rw [← hCQ hm₀c z hz] at e
    obtain ⟨g, g1, g2, -⟩ := q4 _ (Moebius.onPlane_im hz) w hw.1 e.symm
    have hN : Coord P₀ Pt (g.comp m₀) := hm₀c.deck g2
    have hNz : (g.comp m₀).onPlane z = w := by rw [Moebius.onPlane_comp hz, g1]
    have d1 := hden hN (hxL a)
    have d2 := hden hN (hyL a)
    refine ⟨((g.comp m₀).inv.onLine (xs a), (g.comp m₀).inv.onLine (ys a)), ⟨a, _, hN, (hback d1).1, (hback d2).1, (hback d1).2, (hback d2).2⟩, ?_⟩
    have h1 := Moebius.map_geod (g := (g.comp m₀).inv) (z := w) hw d1 d2
    rw [← hNz, Moebius.onPlane_inv hz] at h1
    exact (mem_geod_iff_side hz).1 h1
  -- the hypotheses on the family
  have hG1 : ∀ q ∈ G, ¬ (0 < q.1 ∧ 0 < q.2) := by
    rintro ⟨u, v⟩ ⟨a, N, hN, d1, d2, e1, e2⟩ ⟨hu0, hv0⟩
    have hrs := S.rs t.succ ht0 N hN
    obtain ⟨L₀, hL₀, La, Lb⟩ := S.exists_seg ht0 hN
    have hin : ∀ w : ℝ, 0 < w → N.den w ≠ 0 → N.onLine w ∈ Ioo L₀.a L₀.b := fun w hw _ => by
      have hr : N.r ≠ 0 := left_ne_zero_of_mul hrs.ne'
      have hs : N.s ≠ 0 := right_ne_zero_of_mul hrs.ne'
      have hdet := N.det
      have p1 : 0 < N.s * (N.r * w + N.s) := by nlinarith [mul_pos hrs hw, mul_self_pos.2 hs]
      have p2 : 0 < N.r * (N.r * w + N.s) := by nlinarith [mul_pos (mul_self_pos.2 hr) hw]
      have p3 : N.r * w + N.s ≠ 0 := right_ne_zero_of_mul p1.ne'
      have e0 : N.onLine 0 = N.q / N.s := by simp [Moebius.onLine, Moebius.den]
      have ew : N.onLine w = (N.p * w + N.q) / (N.r * w + N.s) := rfl
      rw [La, Lb, e0, ew]
      constructor
      · have h4 : (N.p * w + N.q) / (N.r * w + N.s) - N.q / N.s = w / (N.s * (N.r * w + N.s)) := by
          rw [div_sub_div _ _ p3 hs, mul_comm (N.r * w + N.s) N.s]; congr 1; linear_combination w * hdet
        have := div_pos hw p1; linarith
      · have h4 : N.p / N.r - (N.p * w + N.q) / (N.r * w + N.s) = 1 / (N.r * (N.r * w + N.s)) := by
          rw [div_sub_div _ _ hr p3]; congr 1; linear_combination hdet
        have := one_div_pos.2 p2; linarith
    have h1 := hin u hu0 d1
    have h2 := hin v hv0 d2
    rw [e1] at h1; rw [e2] at h2
    have hp := hsys.perp a
    have a1 : L₀ = L a := (S.sep L₀ hL₀.1 _ (hLm a).1).eq_of_mem (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self hp.mem)
    have a2 : L₀ = M a := (S.sep L₀ hL₀.1 _ (hLm a).2).eq_of_mem (Ioo_subset_Icc_self h2) (Ioo_subset_Icc_self hp.mem')
    -- a perpendicular does not join a mark with itself
    have b1 := hp.mem; have b2 := hp.mem'; have b3 := hp.harm
    rw [← a1] at b1 b3; rw [← a2] at b2
    nlinarith [mul_pos (sub_pos.2 b1.1) (sub_pos.2 b2.2), mul_pos (sub_pos.2 b1.2) (sub_pos.2 b2.1)]
  have hG2 : ∀ q ∈ G, q.1 ≠ 0 ∧ q.2 ≠ 0 := by
    rintro ⟨u, v⟩ ⟨a, N, hN, d1, d2, e1, e2⟩
    constructor
    · intro h0
      have h0' : u = 0 := h0
      have d1' : N.den u ≠ 0 := d1
      have e1' : N.onLine u = xs a := e1
      rw [h0'] at d1' e1'
      exact hzero hN (by simpa [Moebius.den] using d1') (e1' ▸ hxL a)
    · intro h0
      have h0' : v = 0 := h0
      have d2' : N.den v ≠ 0 := d2
      have e2' : N.onLine v = ys a := e2
      rw [h0'] at d2' e2'
      exact hzero hN (by simpa [Moebius.den] using d2') (e2' ▸ hyL a)
  have hG3 : ∀ q ∈ G, ∀ r ∈ G, ∀ z ∈ upper, sideOf q.1 q.2 z = 0 → sideOf r.1 r.2 z = 0 → q = r := by
    rintro ⟨u, v⟩ ⟨a, N, hN, d1, d2, e1, e2⟩ ⟨u', v'⟩ ⟨a', N', hN', d1', d2', e1', e2'⟩ z hz s1 s2
    have w1 := hover hN d1 d2 e1 e2 z hz s1
    have w2 := hover hN' d1' d2' e1' e2' z hz s2
    have w3 : Q (N.onPlane z) = Q (N'.onPlane z) := (hN z hz).trans (hN' z hz).symm
    have haa : a = a' := by
      by_contra hne
      exact disjoint_left.1 (hsys.disj a a' hne) ⟨_, w1, rfl⟩ ⟨_, w2, w3.symm⟩
    subst haa
    have w4 : N.onPlane z = N'.onPlane z := hsys.inj a w1 w2 w3
    -- the two coordinates agree
    have hdeck : IsDeck Q (N'.comp N.inv) := fun w hw => by
      have hi : N.inv.onPlane w ∈ upper := Moebius.onPlane_im hw
      rw [Moebius.onPlane_comp hw, hCQ hN' _ hi, ← hCQ hN _ hi]
      have := Moebius.onPlane_inv (g := N.inv) (z := w) hw; rw [Moebius.inv_inv] at this; rw [this]
    have hid := deck_free S.cover hdeck ⟨N.onPlane z, Moebius.onPlane_im hz, by rw [Moebius.onPlane_comp (Moebius.onPlane_im hz), Moebius.onPlane_inv hz, w4]⟩
    have hNN : ∀ w ∈ upper, N'.inv.onPlane w = N.inv.onPlane w := fun w hw => by
      have hi : N.inv.onPlane w ∈ upper := Moebius.onPlane_im hw
      have := hid w hw
      rw [Moebius.onPlane_comp hw] at this
      rw [← this, Moebius.onPlane_inv hi]
      rw [this]
    have hend : ∀ {p p' x : ℝ} {i : Fin k}, N.den p ≠ 0 → N'.den p' ≠ 0 → N.onLine p = x → N'.onLine p' = x → x ∈ limitSet Q (K i) → p = p' := fun {p p' x i} c1 c2 c3 c4 c5 => by
      have k1 := onLine_congr hNN (hden hN' c5) (hden hN c5)
      rw [← Moebius.onLine_inv c1, ← Moebius.onLine_inv c2, c3, c4, k1]
    exact Prod.ext (hend d1 d1' e1 e1' (hxL a)) (hend d2 d2' e2 e2' (hyL a))
  have hG4 : ∀ q ∈ G, ∀ n : ℤ, (lt ^ n * q.1, lt ^ n * q.2) ∈ G := by
    rintro ⟨u, v⟩ ⟨a, N, hN, d1, d2, e1, e2⟩ n
    have hp : 0 < lt ^ (-n) := zpow_pos hl0 _
    set D := dilation hp with hD
    have hDl : ∀ w : ℝ, D.den w ≠ 0 ∧ D.onLine (lt ^ n * w) = w := fun w => by
      have h1 : D.den w = (Real.sqrt (lt ^ (-n)))⁻¹ := by simp [hD, dilation, Moebius.den]
      have h2 : D.den (lt ^ n * w) = (Real.sqrt (lt ^ (-n)))⁻¹ := by simp [hD, dilation, Moebius.den]
      have h3 : Real.sqrt (lt ^ (-n)) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
      refine ⟨by rw [h1]; exact inv_ne_zero h3, ?_⟩
      rw [Moebius.onLine, h2]
      have h4 : D.p * (lt ^ n * w) + D.q = Real.sqrt (lt ^ (-n)) * (lt ^ n * w) := by simp [hD, dilation]
      rw [h4, div_inv_eq_mul]
      have h5 : Real.sqrt (lt ^ (-n)) * (lt ^ n * w) * Real.sqrt (lt ^ (-n)) = (Real.sqrt (lt ^ (-n)) * Real.sqrt (lt ^ (-n))) * (lt ^ n * w) := by ring
      rw [h5, Real.mul_self_sqrt hp.le, ← mul_assoc, ← zpow_add₀ hl0.ne', neg_add_cancel, zpow_zero, one_mul]
    have hDd : ∀ w : ℝ, D.den (lt ^ n * w) ≠ 0 := fun w => (hDl (lt ^ n * w)).1
    have hN' : Coord P₀ Pt (N.comp D) := fun z hz => by
      have hz' : ((lt ^ (-n) : ℝ) : ℂ) * z ∈ upper := mul_mem_upper hp hz
      rw [Moebius.onPlane_comp hz, hD, dilation_onPlane hp, hN _ hz']; exact dil_zpow hrt (-n) hz
    refine ⟨a, N.comp D, hN', ?_, ?_, ?_, ?_⟩
    · show (N.comp D).den (lt ^ n * u) ≠ 0
      rw [Moebius.den_comp (hDd u), (hDl u).2]; exact mul_ne_zero d1 (hDd u)
    · show (N.comp D).den (lt ^ n * v) ≠ 0
      rw [Moebius.den_comp (hDd v), (hDl v).2]; exact mul_ne_zero d2 (hDd v)
    · show (N.comp D).onLine (lt ^ n * u) = xs a
      rw [Moebius.onLine_comp (hDd u) (by rw [(hDl u).2]; exact d1), (hDl u).2]; exact e1
    · show (N.comp D).onLine (lt ^ n * v) = ys a
      rw [Moebius.onLine_comp (hDd v) (by rw [(hDl v).2]; exact d2), (hDl v).2]; exact e2
  -- a point of the outer component near the hole
  obtain ⟨ε', hε', hn'⟩ := hrt.near (Real.pi / 2) (by positivity)
  obtain ⟨x₀, hx₀, hx₀t⟩ := hu
  obtain ⟨y, hyx, hyU⟩ := mem_closure_iff_nhds.1 hx₀ (ball x₀ (min ε ε')) (ball_mem_nhds _ (lt_min hε hε'))
  have hyd : infDist y (K t) < min ε ε' := (infDist_le_dist_of_mem hx₀t).trans_lt hyx
  have hyF : y ∉ F := outer_subset _ hyU
  have hyY : y ∈ Y := hnear y (hyd.trans_le (min_le_left _ _)) fun h1 => hyF (.inl h1)
  obtain ⟨w₀, hw₀, hwa, hwy⟩ := hn' y hyY (hyd.trans_le (min_le_right _ _))
  have hw₀i : 0 < w₀.im := hw₀
  have hre : 0 < w₀.re := by
    rcases abs_arg_lt_pi_div_two_iff.1 (by rw [abs_of_nonneg (arg_nonneg_iff.2 hw₀i.le)]; exact hwa) with h1 | h1
    · exact h1
    · rw [h1] at hw₀i; simp at hw₀i
  have hoffG : ∀ q ∈ G, sideOf q.1 q.2 w₀ ≠ 0 := by
    rintro ⟨u, v⟩ ⟨a, N, hN, d1, d2, e1, e2⟩ hs
    refine hyF (.inr (mem_iUnion.2 ⟨a, N.onPlane w₀, hover hN d1 d2 e1 e2 w₀ hw₀ hs, ?_⟩))
    exact (hCQ hN w₀ hw₀).trans hwy
  obtain ⟨x, hx, hsl⟩ := exists_slide hG1 hG2 hG3 hl hG4 hw₀ hre hoffG
  -- the path to the hole
  set g : ℝ → ℂ := (Pt ∘ uncayley) ∘ slide x w₀ with hg
  have hsu : MapsTo (slide x w₀) (Ioc 0 1) upper := fun s hs => slide_upper hw₀ hs
  have hgc : ContinuousOn g (Ioc 0 1) := hcovt.halfPlane.1.continuousOn.comp continuous_slide.continuousOn hsu
  have hgF : ∀ s ∈ Ioc (0 : ℝ) 1, g s ∉ F := by
    rintro s hs (h1 | h1)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      exact disjoint_left.1 (hKY i) hi (hcovt.halfPlane.2.1 (hsu hs))
    · obtain ⟨a, ha⟩ := mem_iUnion.1 h1
      obtain ⟨q, hq, hq0⟩ := hlift _ (hsu hs) a ha
      exact hsl s hs q hq hq0
  have hgU : MapsTo g (Ioc 0 1) (outer F) := by
    have hg1 : g 1 = y := by simp only [hg, Function.comp_apply]; rw [slide_one hw₀]; exact hwy
    have h1 : IsPreconnected (g '' Ioc 0 1) := isPreconnected_Ioc.image _ hgc
    have h2 := h1.subset_connectedComponentIn (F := Fᶜ) ⟨1, ⟨one_pos, le_rfl⟩, hg1⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hgF s hs)
    rw [outer_eq hFc hyU] at h2
    exact fun s hs => h2 ⟨s, hs, rfl⟩
  refine exists_rayTo_of_path hFc hgc hgU ?_
  have h1 : Tendsto (slide x w₀) (𝓝[>] 0) (𝓝[upper] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (continuous_slide (x := x) (z₀ := w₀)).tendsto 0
      rw [slide_zero] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with s hs using hsu ⟨hs.1, hs.2.le⟩
  exact (show Tendsto _ _ _ from hrt.lim x hx).comp h1

/-- **The stable system of a primitive level, with a ray at every small Julia set.** -/
theorem exists_stable_rays {c : ℂ} (hc : c ∈ MLC.Quadratic.MandelbrotSet) (h3 : 3 ≤ k) (hK : ∀ i, IsCompact (K i)) (hKc : ∀ i, IsPreconnected (K i)) (hKf : ∀ i, IsPreconnected (K i)ᶜ) (hKn : ∀ i, (K i).Nontrivial) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hKJ : ∀ i, K i ⊆ MLC.Quadratic.K c) (hcv : c ∈ ⋃ i, K i) {next : Fin k → Fin k} (himg : ∀ i, MLC.Quadratic.fc c '' K i = K (next i)) (horb : ∀ i j, ∃ n, next^[n] i = j) (hprim : ∀ i, c ∈ K (next i) → MLC.Quadratic.fc c ⁻¹' K (next i) ⊆ K i) :
    ∃ (P₀ P₁ : ℂ → ℂ) (Pa : Fin k → ℂ → ℂ) (l : Fin (k + 1) → ℝ), HoleSystem (surface c K 1) (withOuter c K 1) (Fin.cons P₁ Pa) l 0 P₀ ∧ (∀ i, RingCov (surface c K 1) (K i) (Pa i)) ∧
      ∀ M : ℕ → ENNReal, (27 * k + 1 : ℕ) * ENNReal.ofReal (81 * Real.pi) + ENNReal.ofReal classError ≤ M 0 → (∀ t, (54 * k : ℕ) * (M t + ENNReal.ofReal (81 * Real.pi)) + ENNReal.ofReal classError ≤ M (t + 1)) → Monotone M →
        ∃ t ≤ 27 * k, ∃ (n : ℕ) (q : Fin n → Fin k × Fin k × (ℝ → ℂ)) (L N : Fin n → Seg) (xs ys : Fin n → ℝ), (∀ a, WideAt c K t (M t) (q a)) ∧ ArcSystem (P₀ ∘ uncayley) K L N xs ys (fun a => (q a).1) (fun a => (q a).2.1) ∧
          (∀ a, L a ∈ marks (P₀ ∘ uncayley) (range (withOuter c K 1)) ∧ N a ∈ marks (P₀ ∘ uncayley) (range (withOuter c K 1))) ∧
          (∀ a, SameLifts P₀ (Pa (q a).1) (Pa (q a).2.1) (arcPath P₀ xs ys a) (q a).2.2) ∧
          (∀ i j δ, WideAt c K t (M t) (i, j, δ) → ∃ a, ((q a).1 = i ∧ (q a).2.1 = j ∧ SameLifts P₀ (Pa i) (Pa j) δ (arcPath P₀ xs ys a)) ∨ ((q a).2.1 = i ∧ (q a).1 = j ∧ SameLifts P₀ (Pa i) (Pa j) δ (rev (arcPath P₀ xs ys a)))) ∧
          InvariantSystem c (surface c K 1) P₀ K Pa xs ys (fun a => (q a).1) (fun a => (q a).2.1) ∧
          ∀ i, ∃ R, RayTo (K i) (outer (sysSet (P₀ ∘ uncayley) K xs ys)) R := by
  obtain ⟨P₀, P₁, Pa, l, S, hR, h⟩ := exists_stable_reach hc h3 hK hKc hKf hKn hKd hKJ hcv himg horb hprim
  refine ⟨P₀, P₁, Pa, l, S, hR, fun M h0 h1 h2 => ?_⟩
  obtain ⟨t, ht, n, q, L, N, xs, ys, a1, a2, a3, a4, a5, a5', a6⟩ := h M h0 h1 h2
  refine ⟨t, ht, n, q, L, N, xs, ys, a1, a2, a3, a4, a5, a5', fun i => ?_⟩
  -- the points near a small Julia set are in the surface
  have hsub : K i ⊆ {z | green_function c z < 1} := fun z hz => by
    show green_function c z < 1
    rw [(green_function_eq_zero_iff_mem_K c z).2 (hKJ i hz)]; exact one_pos
  obtain ⟨ε, hε, h3⟩ := (hK i).exists_thickening_subset_open (isOpen_lt (MLC.Quadratic.continuous_green_function c) continuous_const) hsub
  exact exists_rayTo S a2 a3 i hε (fun y hy hyK => ⟨h3 ((mem_thickening_iff_infDist_lt (hKn i).nonempty).2 hy), hyK⟩) (a6 i)

end

end MLC.Waves
