import MlcUnconditional.ClassBridges
import MlcUnconditional.LinearHoleClasses
import MlcUnconditional.LoopCount

/-!
# Few classes of simple arcs, in the language of paths

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 11. No code of Kurik, no result of Jaswal.

* `begins_of_tendsto`: a path that lands in the inner part of a marked interval begins in its collar; `HoleSystem.begins_iff_of_ends`: coordinates with the same interval have the same collars.
* `Bridge`: a simple closed path between two holes; `HoleSystem.exists_marks`: its marks as intervals on the line.
-/

open Set Filter Topology Metric Complex MeasureTheory
open scoped ENNReal

namespace MLC.Waves

open MLC.Research MLC.Foundations MLC.Foundations.Riem MLC.Covering

noncomputable section

variable {m n g : Moebius}

/-- **A family in few classes of bounded width.** -/
theorem width_le_of_classes {α : Type*} (cls : Set ℂ → α) {ε : ℝ} (hε : 0 < ε) (F : Set (Set ℂ)) (hF : ∀ T ∈ F, IsCompact T ∧ ε ≤ diam T) (N : ℕ) {M : ℝ≥0∞}
    (hN : ∀ s : Finset (Set ℂ), (∀ T ∈ s, T ∈ F ∧ IsArc T) → (∀ T ∈ s, ∀ S ∈ s, T ≠ S → Disjoint T S ∧ cls T ≠ cls S) → s.card ≤ N) (hM : ∀ S ∈ F, width {T | T ∈ F ∧ cls T = cls S} ≤ M) : width F ≤ N * (M + ENNReal.ofReal (81 * Real.pi)) := by
  classical
  obtain ⟨s, h1, h2, -, h4⟩ := exists_finite_classes cls hε F hF N hN
  have hsub : F ⊆ {T | T ∈ F ∧ ∀ S ∈ s, cls T ≠ cls S} ∪ ⋃ S ∈ s, {T | T ∈ F ∧ cls T = cls S} := fun T hT => by
    by_cases h : ∀ S ∈ s, cls T ≠ cls S
    · exact .inl ⟨hT, h⟩
    · push Not at h
      obtain ⟨S, hS, e⟩ := h
      exact .inr (mem_iUnion₂.2 ⟨S, hS, hT, e⟩)
  have hun : width (⋃ S ∈ s, {T | T ∈ F ∧ cls T = cls S}) ≤ N * M := by
    refine (width_biUnion_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun S hS => hM S (h2 S hS).1).trans ?_)
    rw [nsmul_eq_mul]; gcongr
  refine (width_mono hsub).trans ((width_union_le _ _).trans ((add_le_add h4 hun).trans (le_of_eq ?_)))
  rw [mul_add, add_comm]

/-- **Points near an inner point of a marked interval are in its collar.** -/
theorem eventually_sector (hrs : 0 < m.r * m.s) {x : ℝ} (hx : x ∈ Ioo (m.onLine 0) (m.p / m.r)) {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ z in 𝓝[upper] (x : ℂ), z ∈ sector m θ := by
  have hr : m.r ≠ 0 := left_ne_zero_of_mul hrs.ne'
  have hs : m.s ≠ 0 := right_ne_zero_of_mul hrs.ne'
  have e0 : m.onLine 0 = m.q / m.s := by simp [Moebius.onLine, Moebius.den]
  obtain ⟨h1, h2⟩ := hx
  rw [e0] at h1
  -- the coordinate of `x` is positive
  have hi : m.inv.den x = m.p - m.r * x := by simp [Moebius.den, Moebius.inv]; ring
  have hpos : 0 < (m.s * x - m.q) * (m.p - m.r * x) := by
    rcases lt_or_gt_of_ne hs with hs' | hs'
    · have hr' : m.r < 0 := by nlinarith
      have a1 := (div_lt_iff_of_neg hs').1 h1
      have a2 := (lt_div_iff_of_neg hr').1 h2
      nlinarith
    · have hr' : 0 < m.r := by nlinarith
      have a1 := (div_lt_iff₀ hs').1 h1
      have a2 := (lt_div_iff₀ hr').1 h2
      nlinarith
  have hne : m.p - m.r * x ≠ 0 := right_ne_zero_of_mul hpos.ne'
  have hy : 0 < m.inv.onLine x := by
    have : m.inv.onLine x = (m.s * x - m.q) / (m.p - m.r * x) := by rw [Moebius.onLine, hi]; congr 1
    rw [this, ← mul_div_mul_right _ _ hne]; exact div_pos hpos (mul_self_pos.2 hne)
  have h3 : Tendsto m.inv.onPlane (𝓝[upper] (x : ℂ)) (𝓝 ((m.inv.onLine x : ℝ) : ℂ)) := by
    have := (Moebius.continuousAt_onPlane (g := m.inv) (x := x) (by rw [hi]; exact hne)).tendsto
    rw [Moebius.onPlane_ofReal] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun z => arg (m.inv.onPlane z)) (𝓝[upper] (x : ℂ)) (𝓝 0) := by
    have h5 : ContinuousAt arg ((m.inv.onLine x : ℝ) : ℂ) := continuousAt_arg (.inl (by simpa using hy))
    have := h5.tendsto.comp h3
    rwa [arg_ofReal_of_nonneg hy.le] at this
  filter_upwards [h4.eventually (gt_mem_nhds hθ), self_mem_nhdsWithin] with z ht hu
  refine ⟨_, ⟨Moebius.onPlane_im hu, ht⟩, ?_⟩
  have := Moebius.onPlane_inv (g := m.inv) (z := z) hu; rwa [Moebius.inv_inv] at this

/-- **A path that lands in the inner part of a marked interval begins in its collar.** -/
theorem begins_of_tendsto (hrs : 0 < m.r * m.s) {τ : ℝ → ℂ} (hτ : ∀ᶠ t in 𝓝[>] (0 : ℝ), τ t ∈ upper) {x : ℝ} (hx : x ∈ Ioo (m.onLine 0) (m.p / m.r)) (hl : Tendsto τ (𝓝[>] 0) (𝓝 (x : ℂ))) : Begins τ m :=
  fun _ hθ => (tendsto_nhdsWithin_iff.2 ⟨hl, hτ⟩).eventually (eventually_sector hrs hx hθ)

/-- A path that begins in a collar has cluster points in the closed interval. -/
theorem Begins.cluster {q : Moebius} {τ : ℝ → ℂ} (hq : Begins τ q) (hrs : 0 < q.r * q.s) (hτ : MapsTo τ (Ioo 0 1) upper) (u : ℕ → ℝ) (hu : ∀ n, u n ∈ Ioo (0 : ℝ) 1) (hu0 : Tendsto u atTop (𝓝 0)) :
    ∃ x ∈ Icc (q.onLine 0) (q.p / q.r), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => τ (u (φ n))) atTop (𝓝 (x : ℂ)) := by
  have hinv : ∀ t ∈ Ioo (0 : ℝ) 1, q.onPlane (q.inv.onPlane (τ t)) = τ t := fun t ht => by have := Moebius.onPlane_inv (g := q.inv) (z := τ t) (hτ ht); rwa [Moebius.inv_inv] at this
  have hlim : Tendsto (fun t => arg (q.inv.onPlane (τ t))) (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    filter_upwards [hq δ hδ, Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ⟨z, ⟨hz, hza⟩, e⟩ ht
    have h3 : 0 ≤ arg z := arg_nonneg_iff.2 (le_of_lt hz)
    rw [← e, Moebius.onPlane_inv hz, Real.dist_eq, sub_zero, abs_of_nonneg h3]; exact hza
  have hu0' : Tendsto u atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hu0, .of_forall fun n => (hu n).1⟩
  obtain ⟨x, hx, φ, hφm, hφ⟩ := exists_cluster hrs (z := fun n => q.inv.onPlane (τ (u n))) (fun n => Moebius.onPlane_im (hτ (hu n))) (hlim.comp hu0')
  exact ⟨x, hx, φ, hφm, hφ.congr fun n => hinv _ (hu _)⟩

/-- A simple closed path from `A` to `B` through `Y`. -/
structure Bridge (Y A B : Set ℂ) (γ : ℝ → ℂ) : Prop where
  cont : ContinuousOn γ (Icc 0 1)
  first : γ 0 ∈ A
  last : γ 1 ∈ B
  maps : MapsTo γ (Ioo 0 1) Y
  inj : InjOn γ (Ioo 0 1)

variable {Y A B : Set ℂ} {γ : ℝ → ℂ}

lemma Bridge.reverse (h : Bridge Y A B γ) : Bridge Y B A (rev γ) :=
  ⟨h.cont.comp (by fun_prop) fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simpa [rev] using h.last, by simpa [rev] using h.first, fun t ht => h.maps (mem_rev ht), fun t ht s hs e => by have := h.inj (mem_rev ht) (mem_rev hs) e; linarith⟩

lemma Bridge.tendsto (h : Bridge Y A B γ) : Tendsto (fun t => infDist (γ t) A) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto γ (𝓝[>] 0) (𝓝 (γ 0)) := ((h.cont 0 ⟨le_rfl, zero_le_one⟩).mono_left (by
    rw [← nhdsWithin_Ioo_eq_nhdsGT (one_pos : (0 : ℝ) < 1)]; exact nhdsWithin_mono _ Ioo_subset_Icc_self))
  have h2 := (continuous_infDist_pt A).tendsto (γ 0)
  rw [infDist_zero_of_mem h.first] at h2
  exact h2.comp h1

lemma Bridge.isPath (h : Bridge Y A B γ) : IsPath Y A B γ := ⟨h.cont.mono Ioo_subset_Icc_self, h.maps, h.tendsto, h.reverse.tendsto⟩

/-- The marks of `γ` are the intervals `L` and `M`. -/
def MarksOf (P₀ P₁ P₂ : ℂ → ℂ) (γ : ℝ → ℂ) (L M : Seg) : Prop := ∃ (σ : ℝ → ℂ) (m n : Moebius), IsLift P₀ γ σ ∧ Coord P₀ P₁ m ∧ Coord P₀ P₂ n ∧ Begins σ m ∧ Begins (rev σ) n ∧ (L.a = m.onLine 0 ∧ L.b = m.p / m.r) ∧ (M.a = n.onLine 0 ∧ M.b = n.p / n.r)

lemma MarksOf.reverse {P₀ P₁ P₂ : ℂ → ℂ} {L M : Seg} (h : MarksOf P₀ P₁ P₂ γ L M) : MarksOf P₀ P₂ P₁ (rev γ) M L := by
  obtain ⟨σ, m, n, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨rev σ, n, m, h1.reverse, h3, h2, h5, by rwa [rev_rev], h7, h6⟩

namespace HoleSystem

variable {k : ℕ} {K : Fin k → Set ℂ} {P : Fin k → ℂ → ℂ} {l : Fin k → ℝ} {i₀ i j : Fin k} {P₀ : ℂ → ℂ}
variable (S : HoleSystem Y K P l i₀ P₀)
include S

lemma dom : Dom Y P₀ := ⟨S.isOpen, S.conn, S.cover⟩
lemma ringCov (i : Fin k) : RingCov Y (K i) (P i) := ⟨S.cov i, _, S.ring i⟩

/-- **Coordinates with the same interval have the same collars.** -/
theorem begins_iff_of_ends (hi : i ≠ i₀) (hm : Coord P₀ (P i) m) (hn : Coord P₀ (P i) n) (h1 : m.onLine 0 = n.onLine 0) (h2 : m.p / m.r = n.p / n.r) (τ : ℝ → ℂ) : Begins τ m ↔ Begins τ n := by
  have r1 := S.rs i hi m hm
  have r2 := S.rs i hi n hn
  obtain ⟨L, -, -, La, Lb⟩ := mark_of_overRay (S.ring i).toOverRay (mem_range_self i) hm r1 S.pos
  set x := (L.a + L.b) / 2 with hx
  have hxL : x ∈ Ioo (m.onLine 0) (m.p / m.r) := by rw [← La, ← Lb]; exact ⟨by linarith [L.lt], by linarith [L.lt]⟩
  set σ : ℝ → ℂ := fun t => x + t * I with hσ
  have hσc : Continuous σ := by fun_prop
  have hσu : ∀ᶠ t in 𝓝[>] (0 : ℝ), σ t ∈ upper := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : (0 : ℝ) < t := ht
    change 0 < (x + t * I : ℂ).im; simpa using ht'
  have hσ0 : Tendsto σ (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have := hσc.tendsto 0
    rw [show σ 0 = x by simp [hσ]] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact begins_iff (S.ringCov i) hm hn (begins_of_tendsto r1 hσu hxL hσ0) (begins_of_tendsto r2 hσu (by rw [← h1, ← h2]; exact hxL) hσ0) τ

/-- The interval of a coordinate. -/
theorem exists_seg (hi : i ≠ i₀) (hm : Coord P₀ (P i) m) : ∃ L ∈ over₁ (P₀ ∘ uncayley) K i, L.a = m.onLine 0 ∧ L.b = m.p / m.r := by
  obtain ⟨L, h1, h2, h3, h4⟩ := mark_of_overRay (S.ring i).toOverRay (mem_range_self i) hm (S.rs i hi m hm) S.pos
  exact ⟨L, ⟨h1, h2⟩, h3, h4⟩

/-- **Moved marks.** If the deck transformation `g` moves the interval of `n` onto that of `m`, it moves the collars. -/
theorem begins_iff_of_moved (hi : i ≠ i₀) (hm : Coord P₀ (P i) m) (hn : Coord P₀ (P i) n) (hg : IsDeck (P₀ ∘ uncayley) g) {L M : Seg} (La : L.a = m.onLine 0) (Lb : L.b = m.p / m.r) (Ma : M.a = n.onLine 0) (Mb : M.b = n.p / n.r) (h : g.Fits M) (e : Moebius.seg h = L) (τ : ℝ → ℂ) : Begins τ (g.comp n) ↔ Begins τ m := by
  have hr := left_ne_zero_of_mul (S.rs i hi n hn).ne'
  have hs := right_ne_zero_of_mul (S.rs i hi n hn).ne'
  have e0 : n.onLine 0 = n.q / n.s := by simp [Moebius.onLine, Moebius.den]
  have d1 := h.ne (Moebius.left_mem M)
  have d2 := h.ne (Moebius.right_mem M)
  have e1 : g.onLine M.a = L.a := congrArg Seg.a e
  have e2 : g.onLine M.b = L.b := congrArg Seg.b e
  rw [Ma, e0] at d1 e1
  rw [Mb] at d2 e2
  refine S.begins_iff_of_ends hi (hn.deck hg) hm ?_ ?_ τ
  · rw [← La, ← e1]
    have h3 : g.r * n.q + g.s * n.s ≠ 0 := fun h0 => d1 (by rw [Moebius.den]; field_simp; linarith)
    simp only [Moebius.onLine, Moebius.den, Moebius.comp, mul_zero, zero_add]
    field_simp
  · rw [← Lb, ← e2]
    have h3 : g.r * n.p + g.s * n.r ≠ 0 := fun h0 => d2 (by rw [Moebius.den]; field_simp; linarith)
    simp only [Moebius.onLine, Moebius.den, Moebius.comp]
    field_simp

/-- **The marks of a simple closed path**, as intervals on the line. -/
theorem exists_marks (hi : i ≠ i₀) (hj : j ≠ i₀) (hb : Bridge Y (K i) (K j) γ) :
    ∃ (L M : Seg) (W : Set ℂ), L ∈ over₁ (P₀ ∘ uncayley) K i ∧ M ∈ over₁ (P₀ ∘ uncayley) K j ∧ MarksOf P₀ (P i) (P j) γ L M ∧ LiftOf (P₀ ∘ uncayley) (γ '' Icc 0 1) L M W ∧ InjOn (P₀ ∘ uncayley) W := by
  obtain ⟨m, n, σ, l1, hm, hn, b, e⟩ := exists_hasMarks S.dom (S.ringCov i) (S.ringCov j) hb.isPath
  obtain ⟨L, hL, La, Lb⟩ := S.exists_seg hi hm
  obtain ⟨M, hM, Ma, Mb⟩ := S.exists_seg hj hn
  -- the ends of the lift
  have hend := b.cluster (S.rs i hi m hm) l1.maps
  have hend' := e.cluster (S.rs j hj n hn) l1.reverse.maps
  have hcl := isCompact_path l1.cont isCompact_Icc isCompact_Icc hend hend'
  obtain ⟨u, hu, hu0⟩ := exists_seq_zero
  obtain ⟨x, hx, φ, -, hφ⟩ := hend u hu hu0
  obtain ⟨x', hx', φ', -, hφ'⟩ := hend' u hu hu0
  have hxc : (x : ℂ) ∈ closure (σ '' Ioo 0 1) := mem_closure_of_tendsto hφ (.of_forall fun n => mem_image_of_mem σ (hu _))
  have hxc' : (x' : ℂ) ∈ closure (σ '' Ioo 0 1) := mem_closure_of_tendsto hφ' (.of_forall fun n => mem_image_of_mem σ (mem_rev (hu _)))
  rw [← La, ← Lb] at hx hcl
  rw [← Ma, ← Mb] at hx' hcl
  refine ⟨L, M, _, hL, hM, ⟨σ, m, n, l1, hm, hn, b, e, ⟨La, Lb⟩, ⟨Ma, Mb⟩⟩, ⟨isPreconnected_Ioo.image _ l1.cont, image_subset_iff.2 l1.maps, ?_, ⟨x, hx, hxc⟩, ⟨x', hx', hxc'⟩, hcl⟩, ?_⟩
  · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩; rw [l1.eq t ht]; exact ⟨t, Ioo_subset_Icc_self ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ h
    rw [l1.eq t ht, l1.eq s hs] at h
    rw [hb.inj ht hs h]

/-- **The perpendicular** of two different marks of a simple path is embedded. -/
theorem exists_perp {T W : Set ℂ} {L M : Seg} (hL : L ∈ marks (P₀ ∘ uncayley) (range K)) (hM : M ∈ marks (P₀ ∘ uncayley) (range K)) (hne : L ≠ M) (h : LiftOf (P₀ ∘ uncayley) T L M W) (hi : InjOn (P₀ ∘ uncayley) W) : ∃ x y, Perp L M x y ∧ InjOn (P₀ ∘ uncayley) (geod x y) := by
  have hG := S.goodCover
  rcases (S.sep L hL M hM).resolve_left hne with h' | h'
  · obtain ⟨x, y, ho⟩ := exists_ortho h'
    exact ⟨x, y, ho.perp, (injOn_orthoArc_of_simple hG.cover hG.keeps hG.free h hi hL hM h').mono (show geod x y ⊆ orthoArc L M from fun z hz => ⟨x, y, ho, hz⟩)⟩
  · obtain ⟨y, x, ho⟩ := exists_ortho h'
    exact ⟨x, y, ho.perp.symm, (injOn_orthoArc_of_simple hG.cover hG.keeps hG.free h.symm hi hM hL h').mono (show geod x y ⊆ orthoArc M L from fun z hz => ⟨y, x, ho, by rw [geod_symm]; exact hz⟩)⟩

/-- **Marks that are moved onto each other belong to paths of one class.** -/
theorem sameLifts_of_moved (hi : i ≠ i₀) (hj : j ≠ i₀) {γ γ' : ℝ → ℂ} {L M L' M' : Seg} (h1 : MarksOf P₀ (P i) (P j) γ L M) (h2 : MarksOf P₀ (P i) (P j) γ' L' M') (hg : IsDeck (P₀ ∘ uncayley) g) (h : g.Fits L') (h' : g.Fits M') (k : Moebius.seg h = L) (k' : Moebius.seg h' = M) : SameLifts P₀ (P i) (P j) γ γ' := by
  obtain ⟨σ, m, n, l1, hm, hn, b, e, Lm, Mn⟩ := h1
  obtain ⟨σ', m', n', l2, hm', hn', b', e', Lm', Mn'⟩ := h2
  exact ⟨σ, g.onPlane ∘ σ', m, n, l1, ⟨(Branch.onPlane_diff g).continuousOn.comp l2.cont l2.maps, fun _ ht => Moebius.onPlane_im (l2.maps ht), fun t ht => (hg _ (l2.maps ht)).trans (l2.eq t ht)⟩, hm, hn, b,
    (S.begins_iff_of_moved hi hm hm' hg Lm.1 Lm.2 Lm'.1 Lm'.2 h k _).1 (b'.moebius g), e, (S.begins_iff_of_moved hj hn hn' hg Mn.1 Mn.2 Mn'.1 Mn'.2 h' k' _).1 (e'.moebius g)⟩

/-- Different holes have a positive distance. -/
lemma exists_dist : ∃ ε > 0, ∀ i j, i ≠ j → ∀ x ∈ K i, ∀ y ∈ K j, ε ≤ dist x y := by
  have hdist : ∀ q : Fin k × Fin k, ∃ ε > (0 : ℝ), q.1 ≠ q.2 → ∀ x ∈ K q.1, ∀ y ∈ K q.2, ε ≤ dist x y := by
    intro q
    by_cases h : q.1 = q.2
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    obtain ⟨a, ha, hmin⟩ := (S.compact q.1).exists_isMinOn (S.nonempty q.1) (continuous_infDist_pt (K q.2)).continuousOn
    exact ⟨infDist a (K q.2), ((S.compact q.2).isClosed.notMem_iff_infDist_pos (S.nonempty q.2)).1 fun h' => disjoint_left.1 (S.disj _ _ h) ha h', fun _ x hx y hy => (hmin hx).trans (infDist_le_dist_of_mem hy)⟩
  choose δ hδ hδd using hdist
  have : Nonempty (Fin k × Fin k) := ⟨(i₀, i₀)⟩
  obtain ⟨o, ho⟩ := Finite.exists_min δ
  exact ⟨δ o, hδ o, fun i j hij x hx y hy => (ho (i, j)).trans (hδd (i, j) hij x hx y hy)⟩

/-- **Disjoint simple arcs of different classes between different holes** are at most `7 k`. -/
theorem card_bridge_classes_le {E₀ : Set ℂ} {z₀ : ℂ} (H : Pieces Y E₀ K z₀) {α : Type*} [Fintype α] (p : α → Fin k × Fin k) (γ : α → ℝ → ℂ) (hp : ∀ a, (p a).1 < (p a).2 ∧ (p a).1 ≠ i₀ ∧ (p a).2 ≠ i₀) (hb : ∀ a, Bridge Y (K (p a).1) (K (p a).2) (γ a))
    (hd : ∀ a b, a ≠ b → Disjoint (γ a '' Icc 0 1) (γ b '' Icc 0 1)) (hne : ∀ a b, a ≠ b → ¬ (p a = p b ∧ SameLifts P₀ (P (p b).1) (P (p b).2) (γ a) (γ b))) : Fintype.card α ≤ 7 * k := by
  classical
  have hget : ∀ a, ∃ (r : HoleArc (P₀ ∘ uncayley) K i₀) (W : Set ℂ), r.1.1 = p a ∧ MarksOf P₀ (P (p a).1) (P (p a).2) (γ a) r.2.L r.2.M ∧ LiftOf (P₀ ∘ uncayley) (γ a '' Icc 0 1) r.2.L r.2.M W := fun a => by
    have hq := hp a
    obtain ⟨L, M, W, h1, h2, h3, h4, h5⟩ := S.exists_marks hq.2.1 hq.2.2 (hb a)
    have hne : L ≠ M := fun e => by
      have hx : (L.a + L.b) / 2 ∈ Ioo L.a L.b := ⟨by linarith [L.lt], by linarith [L.lt]⟩
      exact not_both (S.compact _) (S.nonempty _) (S.compact _) (S.nonempty _) (S.disj _ _ hq.1.ne) (interior_subset (h1.2 hx)) (interior_subset (h2.2 (e ▸ hx)))
    obtain ⟨x, y, h6, h7⟩ := S.exists_perp h1.1 h2.1 hne h4 h5
    exact ⟨⟨⟨p a, hq⟩, ⟨L, M, x, y, h1, h2, h6, h7⟩⟩, W, rfl, h3, h4⟩
  choose r W hr1 hr2 hr3 using hget
  have hns : ∀ a b, a ≠ b → ¬ (r a).Same (r b) := fun a b hab ⟨f, hf, h, h', e, e'⟩ => by
    have h1 : p a = p b := by rw [← hr1, ← hr1, S.pair_eq ⟨f, hf, h, h', e, e'⟩]
    have h2 := hr2 a
    rw [h1] at h2
    exact hne a b hab ⟨h1, S.sameLifts_of_moved (hp b).2.1 (hp b).2.2 h2 (hr2 b) hf h h' e e'⟩
  have k1 := S.card_arcs_le H r (fun a b hab => (S.disjoint_or_same (hr3 a) (hr3 b) (hd a b hab)).resolve_right (hns b a hab.symm)) hns
  have k2 := card_pairs_le S.compact S.nonempty H.conn S.disj S.off (fun a => γ a '' Icc 0 1) (fun a => ((r a).1.1.1, (r a).1.1.2)) (fun a => (r a).1.2.1) (fun a => by
    have hB := hb a
    rw [← hr1 a] at hB
    exact ⟨γ a, hB.cont, rfl, hB.first, hB.last, image_subset_iff.2 hB.maps, hB.inj⟩) hd
  omega

/-- **The narrow classes between different holes** have together a width that is linear in the number of holes. -/
theorem width_bridges_le {E₀ : Set ℂ} {z₀ : ℂ} (H : Pieces Y E₀ K z₀) (M : ℝ≥0∞) :
    width {T | ∃ (p : HolePair k i₀) (γ : ℝ → ℂ), Bridge Y (K p.1.1) (K p.1.2) γ ∧ pathWidth Y (K p.1.1) (K p.1.2) γ ≤ M ∧ T = γ '' Icc 0 1} ≤ (7 * k : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) := by
  classical
  set F := {T | ∃ (p : HolePair k i₀) (γ : ℝ → ℂ), Bridge Y (K p.1.1) (K p.1.2) γ ∧ pathWidth Y (K p.1.1) (K p.1.2) γ ≤ M ∧ T = γ '' Icc 0 1} with hF
  have hex : ∀ T, ∃ (p : Fin k × Fin k) (γ : ℝ → ℂ), T ∈ F → (p.1 < p.2 ∧ p.1 ≠ i₀ ∧ p.2 ≠ i₀) ∧ Bridge Y (K p.1) (K p.2) γ ∧ pathWidth Y (K p.1) (K p.2) γ ≤ M ∧ T = γ '' Icc 0 1 := fun T => by
    by_cases h : T ∈ F
    · obtain ⟨p, γ, h1, h2, h3⟩ := h; exact ⟨p.1, γ, fun _ => ⟨p.2, h1, h2, h3⟩⟩
    · exact ⟨(i₀, i₀), 0, fun h' => absurd h' h⟩
  choose p γ hp hb hw hT using hex
  set cls : Set ℂ → (Fin k × Fin k) × Set (ℝ → ℂ) := fun T => (p T, {δ | SameLifts P₀ (P (p T).1) (P (p T).2) (γ T) δ}) with hcls
  have hrefl : ∀ {T}, T ∈ F → SameLifts P₀ (P (p T).1) (P (p T).2) (γ T) (γ T) := fun {T} h => SameLifts.refl S.dom (S.ringCov _) (S.ringCov _) (hb T h).isPath
  have hsame : ∀ {T T'}, T' ∈ F → cls T = cls T' → p T = p T' ∧ SameLifts P₀ (P (p T').1) (P (p T').2) (γ T) (γ T') := fun {T T'} h e => by
    have e1 : p T = p T' := congrArg Prod.fst e
    have e2 : {δ | SameLifts P₀ (P (p T).1) (P (p T).2) (γ T) δ} = {δ | SameLifts P₀ (P (p T').1) (P (p T').2) (γ T') δ} := congrArg Prod.snd e
    have h1 : γ T' ∈ {δ | SameLifts P₀ (P (p T).1) (P (p T).2) (γ T) δ} := by rw [e2]; exact hrefl h
    rw [e1] at h1; exact ⟨e1, h1⟩
  have hclass : ∀ {T T'}, p T = p T' → SameLifts P₀ (P (p T').1) (P (p T').2) (γ T) (γ T') → cls T = cls T' := fun {T T'} e h => by
    refine Prod.ext e ?_
    show {δ | SameLifts P₀ (P (p T).1) (P (p T).2) (γ T) δ} = {δ | SameLifts P₀ (P (p T').1) (P (p T').2) (γ T') δ}
    rw [e]
    ext δ; exact ⟨fun h' => h.symm.trans S.cover (S.ringCov _) (S.ringCov _) h', fun h' => h.trans S.cover (S.ringCov _) (S.ringCov _) h'⟩
  obtain ⟨ε, hε, hεd⟩ := S.exists_dist
  refine width_le_of_classes cls hε F (fun T h => ?_) (7 * k) (fun s hs hsd => ?_) fun T' h' => ?_
  · have hc := isCompact_Icc.image_of_continuousOn (hb T h).cont
    rw [← hT T h] at hc
    refine ⟨hc, (hεd _ _ (hp T h).1.ne _ (hb T h).first _ (hb T h).last).trans (dist_le_diam_of_mem hc.isBounded ?_ ?_)⟩
    · rw [hT T h]; exact ⟨0, by simp, by rw [← hT T h]⟩
    · rw [hT T h]; exact ⟨1, by simp, by rw [← hT T h]⟩
  · have hcard := S.card_bridge_classes_le H (fun T : s => p T) (fun T : s => γ T) (fun T => hp T (hs T T.2).1) (fun T => hb T (hs T T.2).1) (fun T T' hne => by
        rw [← hT T (hs T T.2).1, ← hT T' (hs T' T'.2).1]; exact (hsd T T.2 T' T'.2 fun h => hne (Subtype.ext h)).1) fun T T' hne ⟨h1, h2⟩ => (hsd T T.2 T' T'.2 fun h => hne (Subtype.ext h)).2 (hclass h1 h2)
    rwa [Fintype.card_coe] at hcard
  · refine (width_mono ?_).trans ((width_class_le S.dom (S.ringCov _) (S.ringCov _) (hb T' h').isPath).trans (hw T' h'))
    rintro T ⟨hTF, e⟩
    refine ⟨γ T, (hb T hTF).inj, (hsame h' e).2, ?_⟩
    intro z hz
    rw [hT T hTF]; exact image_mono Ioo_subset_Icc_self hz

/-- **Paths close to a hole are trivial.** -/
theorem exists_trivial (i : Fin k) : ∃ ε > 0, ∀ γ, IsPath Y (K i) (K i) γ → (∀ t ∈ Ioo (0 : ℝ) 1, infDist (γ t) (K i) < ε) → Trivial Y (K i) γ := by
  obtain ⟨θ₀, hθ₀, hsec⟩ := exists_sector S.cover (S.cov i) S.isOpen S.conn (S.ring i)
  obtain ⟨θ₂, hθ₂, hsep⟩ := (S.ring i).sep
  set θ := min θ₀ θ₂ with hθ
  have hθ0 : 0 < θ := lt_min hθ₀ hθ₂
  have hsep' : ∀ z ∈ upper, ∀ w ∈ upper, arg z < θ → arg w < θ → (P i ∘ uncayley) z = (P i ∘ uncayley) w → arg z = arg w := fun z hz w hw h1 h2 => hsep z hz w hw (h1.trans_le (min_le_right _ _)) (h2.trans_le (min_le_right _ _))
  obtain ⟨ε, hε, h1⟩ := hsec θ ⟨hθ0, min_le_left _ _⟩
  refine ⟨ε, hε, fun γ hγ hn => ?_⟩
  obtain ⟨m, n, σ, l1, hm, hn', b, e⟩ := exists_hasMarks S.dom (S.ringCov i) (S.ringCov i) hγ
  refine ⟨P₀, P i, m, n, S.dom, S.ringCov i, ⟨σ, l1, hm, hn', b, e⟩, ?_⟩
  -- the lift is in one collar
  obtain ⟨q, hq, -, h2⟩ := h1 (σ '' Ioo 0 1) (image_subset_iff.2 l1.maps) (isPreconnected_Ioo.image _ l1.cont) ((nonempty_Ioo.2 one_pos).image _) (by
    rintro _ ⟨t, ht, rfl⟩; rw [l1.eq t ht]; exact hn t ht)
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  obtain ⟨t, t1, t2⟩ := ((b θ hθ0).and hI).exists
  obtain ⟨t', t3, t4⟩ := ((e θ hθ0).and hI).exists
  have heq : sector m θ = sector n θ := (h2 m hm ⟨_, ⟨t, t2, rfl⟩, t1⟩).trans (h2 n hn' ⟨_, ⟨1 - t', mem_rev t4, rfl⟩, t3⟩).symm
  have key : ∀ {q q' : Moebius}, Coord P₀ (P i) q → Coord P₀ (P i) q' → sector q θ = sector q' θ → ∀ τ, Begins τ q → Begins τ q' := fun {q q'} h h' hs τ hτ θ' hθ' => by
    filter_upwards [hτ (min θ' θ) (lt_min hθ' hθ0)] with t ht
    rw [sector_eq_of_eq hsep' h h' hs (lt_min hθ' hθ0) (min_le_right _ _)] at ht
    exact sector_mono q' (min_le_left _ _) ht
  exact fun τ => ⟨key hm hn' heq τ, key hn' hm heq.symm τ⟩

/-- **Disjoint loops have disjoint perpendiculars, or their marks are moved onto each other.** -/
theorem loops_disjoint_or {a b : LoopArc (P₀ ∘ uncayley) K i₀} {T T' W W' : Set ℂ} (hS : LiftOf (P₀ ∘ uncayley) T a.L a.M W) (hS' : LiftOf (P₀ ∘ uncayley) T' b.L b.M W') (hT : Disjoint T T') : Disjoint a.arc b.arc ∨ ∃ g : Moebius, IsDeck (P₀ ∘ uncayley) g ∧ Moves g a.L a.M b.L b.M := by
  have hG := S.goodCover
  have hor : ∀ (c : LoopArc (P₀ ∘ uncayley) K i₀) {T W : Set ℂ}, LiftOf (P₀ ∘ uncayley) T c.L c.M W → ∃ A B : Seg, A ∈ marks (P₀ ∘ uncayley) (range K) ∧ B ∈ marks (P₀ ∘ uncayley) (range K) ∧ A.Left B ∧ LiftOf (P₀ ∘ uncayley) T A B W ∧ c.arc ⊆ (P₀ ∘ uncayley) '' orthoArc A B ∧ ((A = c.L ∧ B = c.M) ∨ (A = c.M ∧ B = c.L)) := fun c T W h => by
    rcases (S.sep _ c.memL.1 _ c.memM.1).resolve_left c.ne with h1 | h1
    · exact ⟨_, _, c.memL.1, c.memM.1, h1, h, image_mono fun z hz => ⟨_, _, c.perp.ortho h1, hz⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, c.memM.1, c.memL.1, h1, h.symm, image_mono fun z hz => ⟨_, _, c.perp.symm.ortho h1, by rw [geod_symm]; exact hz⟩, .inr ⟨rfl, rfl⟩⟩
  obtain ⟨A, B, hA, hB, hAB, l1, s1, o1⟩ := hor a hS
  obtain ⟨A', B', hA', hB', -, l2, s2, o2⟩ := hor b hS'
  refine (orthoArcs_of_disjoint hG.cover hG.keeps hT l1 l2 hA hB hA' hB' hAB).imp (fun h => h.mono s1 s2) ?_
  rintro ⟨g, hg, h, h', hm⟩
  rcases o1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases o2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨g, hg, h, h', hm⟩
  · exact ⟨g, hg, h, h', hm.symm⟩
  · exact ⟨g, hg, h', h, hm.symm.imp And.symm And.symm⟩
  · exact ⟨g, hg, h', h, hm.imp And.symm And.symm⟩

/-- **Disjoint simple loops of different classes** are at most `2 k`. -/
theorem card_loop_classes_le {E₀ : Set ℂ} {z₀ : ℂ} (H : Pieces Y E₀ K z₀) {α : Type*} [Fintype α] (p : α → Fin k) (γ : α → ℝ → ℂ) (hp : ∀ a, p a ≠ i₀) (hb : ∀ a, Bridge Y (K (p a)) (K (p a)) (γ a)) (hnt : ∀ a, ¬ Trivial Y (K (p a)) (γ a))
    (hd : ∀ a b, a ≠ b → Disjoint (γ a '' Icc 0 1) (γ b '' Icc 0 1)) (hne : ∀ a b, a ≠ b → ¬ (p a = p b ∧ (SameLifts P₀ (P (p b)) (P (p b)) (γ a) (γ b) ∨ SameLifts P₀ (P (p b)) (P (p b)) (γ a) (rev (γ b))))) : Fintype.card α ≤ 2 * k := by
  classical
  have hget : ∀ a, ∃ (r : LoopArc (P₀ ∘ uncayley) K i₀) (W : Set ℂ), r.i = p a ∧ MarksOf P₀ (P (p a)) (P (p a)) (γ a) r.L r.M ∧ LiftOf (P₀ ∘ uncayley) (γ a '' Icc 0 1) r.L r.M W := fun a => by
    obtain ⟨L, M, W, h1, h2, h3, h4, h5⟩ := S.exists_marks (hp a) (hp a) (hb a)
    have hne : L ≠ M := fun e => hnt a (by
      obtain ⟨σ, m, n, l1, hm, hn, b, e', ⟨a1, a2⟩, ⟨a3, a4⟩⟩ := h3
      exact ⟨P₀, P (p a), m, n, S.dom, S.ringCov _, ⟨σ, l1, hm, hn, b, e'⟩, S.begins_iff_of_ends (hp a) hm hn (by rw [← a1, ← a3, e]) (by rw [← a2, ← a4, e])⟩)
    obtain ⟨x, y, h6, h7⟩ := S.exists_perp h1.1 h2.1 hne h4 h5
    exact ⟨⟨p a, hp a, L, M, x, y, h1, h2, hne, h6, h7⟩, W, rfl, h3, h4⟩
  choose r W hr1 hr2 hr3 using hget
  have hns : ∀ a b, a ≠ b → ¬ ∃ g : Moebius, IsDeck (P₀ ∘ uncayley) g ∧ Moves g (r b).L (r b).M (r a).L (r a).M := fun a b hab ⟨g, hg, h, h', hm⟩ => by
    -- the holes are the same
    have h1 : p a = p b := by
      by_contra hij
      have hf := (S.twoHoles (hp a) (hp b) hij).foreign
      have a1 := (r a).memL; have a2 := (r a).memM; have a3 := (r b).memL
      rw [hr1] at a1 a2 a3
      rcases hm with ⟨e, -⟩ | ⟨e, -⟩
      · exact hf _ a1 _ a3 g hg h e
      · exact hf _ a2 _ a3 g hg h e
    have h2 := hr2 a
    rw [h1] at h2
    refine hne a b hab ⟨h1, ?_⟩
    rcases hm with ⟨e, e'⟩ | ⟨e, e'⟩
    · exact .inl (S.sameLifts_of_moved (hp b) (hp b) h2 (hr2 b) hg h h' e e')
    · exact .inr (S.sameLifts_of_moved (hp b) (hp b) h2 (hr2 b).reverse hg h' h e' e)
  exact S.card_loops_le H r (fun a b hab => (S.loops_disjoint_or (hr3 a) (hr3 b) (hd a b hab)).resolve_right (hns b a hab.symm)) hns

/-- **The narrow classes of loops** have together a width that is linear in the number of holes. -/
theorem width_loops_le {E₀ : Set ℂ} {z₀ : ℂ} (H : Pieces Y E₀ K z₀) (M : ℝ≥0∞) :
    width {T | ∃ (i : Fin k) (γ : ℝ → ℂ), i ≠ i₀ ∧ Bridge Y (K i) (K i) γ ∧ ¬ Trivial Y (K i) γ ∧ pathWidth Y (K i) (K i) γ ≤ M ∧ T = γ '' Icc 0 1} ≤ (2 * k : ℕ) * (M + ENNReal.ofReal (81 * Real.pi)) := by
  classical
  set F := {T | ∃ (i : Fin k) (γ : ℝ → ℂ), i ≠ i₀ ∧ Bridge Y (K i) (K i) γ ∧ ¬ Trivial Y (K i) γ ∧ pathWidth Y (K i) (K i) γ ≤ M ∧ T = γ '' Icc 0 1} with hF
  have hex : ∀ T, ∃ (i : Fin k) (γ : ℝ → ℂ), T ∈ F → i ≠ i₀ ∧ Bridge Y (K i) (K i) γ ∧ ¬ Trivial Y (K i) γ ∧ pathWidth Y (K i) (K i) γ ≤ M ∧ T = γ '' Icc 0 1 := fun T => by
    by_cases h : T ∈ F
    · obtain ⟨i, γ, h⟩ := h; exact ⟨i, γ, fun _ => h⟩
    · exact ⟨i₀, 0, fun h' => absurd h' h⟩
  choose p γ hp hb hnt hw hT using hex
  -- one class, in one of the two directions
  set R : Fin k → (ℝ → ℂ) → (ℝ → ℂ) → Prop := fun i δ δ' => SameLifts P₀ (P i) (P i) δ δ' ∨ SameLifts P₀ (P i) (P i) δ (rev δ') with hR
  have hRs : ∀ {i δ δ'}, R i δ δ' → R i δ' δ := fun {i δ δ'} h => h.imp SameLifts.symm fun h => by have := h.symm.reverse; rwa [rev_rev] at this
  have hRr : ∀ {i δ δ'}, R i δ δ' → R i δ (rev δ') := fun {i δ δ'} h => h.symm.imp id fun h => by rwa [rev_rev]
  have hRt : ∀ {i δ δ' δ''}, R i δ δ' → R i δ' δ'' → R i δ δ'' := fun {i δ δ' δ''} h h' => by
    have tr : ∀ {a b c : ℝ → ℂ}, SameLifts P₀ (P i) (P i) a b → SameLifts P₀ (P i) (P i) b c → SameLifts P₀ (P i) (P i) a c := fun h h' => h.trans S.cover (S.ringCov _) (S.ringCov _) h'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact .inl (tr h h')
    · exact .inr (tr h h')
    · exact .inr (tr h h'.reverse)
    · refine .inl (tr h ?_); have := h'.reverse; rwa [rev_rev] at this
  set cls : Set ℂ → Fin k × Set (ℝ → ℂ) := fun T => (p T, {δ | R (p T) (γ T) δ}) with hcls
  have hsame : ∀ {T T'}, T' ∈ F → cls T = cls T' → p T = p T' ∧ R (p T') (γ T) (γ T') := fun {T T'} h e => by
    have e1 : p T = p T' := congrArg Prod.fst e
    have e2 : {δ | R (p T) (γ T) δ} = {δ | R (p T') (γ T') δ} := congrArg Prod.snd e
    have h1 : γ T' ∈ {δ | R (p T) (γ T) δ} := by rw [e2]; exact .inl (SameLifts.refl S.dom (S.ringCov _) (S.ringCov _) (hb T' h).isPath)
    rw [e1] at h1; exact ⟨e1, h1⟩
  have hclass : ∀ {T T'}, p T = p T' → R (p T') (γ T) (γ T') → cls T = cls T' := fun {T T'} e h => by
    refine Prod.ext e ?_
    show {δ | R (p T) (γ T) δ} = {δ | R (p T') (γ T') δ}
    rw [e]
    ext δ; exact ⟨fun h' => hRt (hRs h) h', fun h' => hRt h h'⟩
  -- the loops are not small
  choose δ hδ hδt using S.exists_trivial
  have : Nonempty (Fin k) := ⟨i₀⟩
  obtain ⟨o, ho⟩ := Finite.exists_min δ
  refine width_le_of_classes cls (hδ o) F (fun T h => ?_) (2 * k) (fun s hs hsd => ?_) fun T' h' => ?_
  · have hc := isCompact_Icc.image_of_continuousOn (hb T h).cont
    rw [← hT T h] at hc
    refine ⟨hc, ?_⟩
    by_contra hlt
    refine hnt T h (hδt _ _ (hb T h).isPath fun t ht => ?_)
    refine ((infDist_le_dist_of_mem (hb T h).first).trans (dist_le_diam_of_mem hc.isBounded ?_ ?_)).trans_lt ((not_le.1 hlt).trans_le (ho _))
    · rw [hT T h]; exact ⟨t, Ioo_subset_Icc_self ht, by rw [← hT T h]⟩
    · rw [hT T h]; exact ⟨0, by simp, by rw [← hT T h]⟩
  · have hcard := S.card_loop_classes_le H (fun T : s => p T) (fun T : s => γ T) (fun T => hp T (hs T T.2).1) (fun T => hb T (hs T T.2).1) (fun T => hnt T (hs T T.2).1) (fun T T' hne => by
        rw [← hT T (hs T T.2).1, ← hT T' (hs T' T'.2).1]; exact (hsd T T.2 T' T'.2 fun h => hne (Subtype.ext h)).1) fun T T' hne ⟨h1, h2⟩ => (hsd T T.2 T' T'.2 fun h => hne (Subtype.ext h)).2 (hclass h1 h2)
    rwa [Fintype.card_coe] at hcard
  · refine (width_mono ?_).trans ((width_class_le S.dom (S.ringCov _) (S.ringCov _) (hb T' h').isPath).trans (hw T' h'))
    rintro T ⟨hTF, e⟩
    have hsub : γ T '' Ioo 0 1 ⊆ T := fun z hz => by rw [hT T hTF]; exact image_mono Ioo_subset_Icc_self hz
    rcases (hsame h' e).2 with h | h
    · exact ⟨γ T, (hb T hTF).inj, h, hsub⟩
    · exact ⟨rev (γ T), (hb T hTF).reverse.inj, by have := h.reverse; rwa [rev_rev] at this, by rw [image_rev]; exact hsub⟩

end HoleSystem

end

end MLC.Waves
