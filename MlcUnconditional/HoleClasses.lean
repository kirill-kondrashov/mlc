import MlcUnconditional.ClassCount
import MlcUnconditional.DisjointClasses
import MlcUnconditional.FiniteClasses

/-!
# The arcs between two holes are in finitely many classes, up to a bounded width

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

* `HoleSystem`: a plane domain `Y` with at least three holes, each with a ring around it, and its covering by the half plane with infinity over the hole `i₀` (`exists_holeSystem`).
* `HoleSystem.eq_mark`: every mark over the hole `K i` comes from the annular cover of this hole; so the deck transformations are transitive on these marks (`move`) and map them to marks (`all`).
* `HoleSystem.goodCover`, `HoleSystem.twoHoles`: the hypotheses of `card_classes_le`.
* `HoleSystem.exists_rep`: a simple path between two holes has a class, with an embedded perpendicular.
* **`HoleSystem.exists_finite_classes`**: all simple arcs in `Y` between two holes, except a family of width at most `81 π N`, are in at most `N` classes with disjoint perpendiculars, where `N` depends only on the number of the pieces of the complement.
-/

open Set Metric Filter Topology Complex MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

noncomputable section

variable {ι : Type*} {Y : Set ℂ} {K : ι → Set ℂ} {P : ι → ℂ → ℂ} {l : ι → ℝ} {i₀ i j : ι} {P₀ : ℂ → ℂ}

/-- A domain with holes and its marked covering. -/
structure HoleSystem (Y : Set ℂ) (K : ι → Set ℂ) (P : ι → ℂ → ℂ) (l : ι → ℝ) (i₀ : ι) (P₀ : ℂ → ℂ) : Prop where
  isOpen : IsOpen Y
  conn : IsPreconnected Y
  compact : ∀ i, IsCompact (K i)
  nonempty : ∀ i, (K i).Nonempty
  off : ∀ i, Disjoint (K i) Y
  disj : ∀ i j, i ≠ j → Disjoint (K i) (K j)
  cov : ∀ i, IsDiscCov (P i) (ball 0 1) Y
  ring : ∀ i, RingEnd (P i ∘ uncayley) Y (K i) (l i)
  cover : IsDiscCov P₀ (ball 0 1) Y
  marked : MarkedCover (P₀ ∘ uncayley) (marks (P₀ ∘ uncayley) (range K))
  rs : ∀ i ≠ i₀, ∀ m : Moebius, (∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P i ∘ uncayley) z) → 0 < m.r * m.s
  notRing : NotRing (P₀ ∘ uncayley) (range K)

/-- **A domain with at least three holes** that have rings around them. -/
theorem exists_holeSystem (hY : IsOpen Y) (hYc : IsPreconnected Y) (hK : ∀ i, IsCompact (K i)) (hKne : ∀ i, (K i).Nonempty) (hKY : ∀ i, Disjoint (K i) Y) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hPc : ∀ i, IsDiscCov (P i) (ball 0 1) Y) (hPl : ∀ i, RingEnd (P i ∘ uncayley) Y (K i) (l i)) (i₀ : ι) (h3 : ∃ i₁ i₂, i₁ ≠ i₀ ∧ i₂ ≠ i₀ ∧ i₁ ≠ i₂) : ∃ P₀, HoleSystem Y K P l i₀ P₀ := by
  obtain ⟨Q, q1, -, -, -, ⟨P₀, h1, rfl⟩, q6, -, q8⟩ := exists_markedCover hY hYc K hK hKne hKY hKd hPc (fun i => (hPl i).toOverRay) i₀ h3
  exact ⟨P₀, hY, hYc, hK, hKne, hKY, hKd, hPc, hPl, h1, q1, q6, q8⟩

/-- The marks over one hole. -/
def over₁ (Q : ℂ → ℂ) (K : ι → Set ℂ) (i : ι) : Set Seg := {L | L ∈ marks Q (range K) ∧ Ioo L.a L.b ⊆ overHole Q (K i)}

/-- The point over `1` is an inner point. -/
lemma inner_one {m : Moebius} (h : 0 < m.r * m.s) {L : Seg} (ha : L.a = m.onLine 0) (hb : L.b = m.p / m.r) : m.den 1 ≠ 0 ∧ m.onLine 1 ∈ Ioo L.a L.b := by
  have hr : m.r ≠ 0 := left_ne_zero_of_mul h.ne'
  have hs : m.s ≠ 0 := right_ne_zero_of_mul h.ne'
  have hdet := m.det
  have e : m.den 1 = m.r + m.s := by simp [Moebius.den]
  have h1 : 0 < m.s * (m.r + m.s) := by nlinarith [sq_nonneg m.s]
  have h2 : 0 < m.r * (m.r + m.s) := by nlinarith [sq_nonneg m.r]
  have h3 : m.r + m.s ≠ 0 := right_ne_zero_of_mul h1.ne'
  have e0 : m.onLine 0 = m.q / m.s := by simp [Moebius.onLine, Moebius.den]
  have e1 : m.onLine 1 = (m.p + m.q) / (m.r + m.s) := by simp [Moebius.onLine, Moebius.den]
  refine ⟨by rw [e]; exact h3, ?_, ?_⟩
  · have h4 : m.onLine 1 - L.a = 1 / (m.s * (m.r + m.s)) := by
      rw [ha, e0, e1, div_sub_div _ _ h3 hs, mul_comm (m.r + m.s) m.s]; congr 1; linear_combination hdet
    have := one_div_pos.2 h1; linarith
  · have h4 : L.b - m.onLine 1 = 1 / (m.r * (m.r + m.s)) := by
      rw [hb, e1, div_sub_div _ _ hr h3]; congr 1; linear_combination hdet
    have := one_div_pos.2 h2; linarith

namespace HoleSystem

variable (S : HoleSystem Y K P l i₀ P₀)
include S

lemma pos : ∀ K' ∈ range K, ∀ z ∈ upper, 0 < infDist ((P₀ ∘ uncayley) z) K' := by
  rintro _ ⟨i, rfl⟩ z hz
  exact ((S.compact i).isClosed.notMem_iff_infDist_pos (S.nonempty i)).1 fun h => disjoint_left.1 (S.off i) h (S.cover.halfPlane.2.1 hz)

lemma sep : ∀ L ∈ marks (P₀ ∘ uncayley) (range K), ∀ M ∈ marks (P₀ ∘ uncayley) (range K), Apart L M := apart_marks S.notRing

/-- **The assumptions on the covering.** -/
theorem goodCover : GoodCover (P₀ ∘ uncayley) (marks (P₀ ∘ uncayley) (range K)) where
  cover := S.marked
  ne := S.cover.halfPlane.2.2.1
  keeps _ hg := keeps_marks S.notRing hg
  free _ hg hv := deck_free S.cover hg hv
  apart := S.sep
  ends A hA e he := by
    obtain ⟨⟨K', hK', h⟩, -⟩ := hA
    exact ⟨K', interior_subset (h he), S.pos K' hK'⟩
  stab A hA := by
    obtain ⟨-, -, f, h1, h2, h3, -, h5, -⟩ := hA
    exact ⟨f, h1, h2, h3, h5⟩

/-- **Every mark comes from the annular cover.** -/
theorem eq_mark (hi : i ≠ i₀) {L : Seg} (hL : L ∈ over₁ (P₀ ∘ uncayley) K i) : ∃ m : Moebius, (∀ z ∈ upper, (P₀ ∘ uncayley) (m.onPlane z) = (P i ∘ uncayley) z) ∧ L.a = m.onLine 0 ∧ L.b = m.p / m.r := by
  set x := (L.a + L.b) / 2 with hx
  have hxL : x ∈ Ioo L.a L.b := ⟨by linarith [L.lt], by linarith [L.lt]⟩
  have hxK : x ∈ limitSet (P₀ ∘ uncayley) (K i) := interior_subset (hL.2 hxL)
  -- the vertical path to `x`
  set σ : ℝ → ℂ := fun t => x + t * I with hσ
  have hσc : Continuous σ := by fun_prop
  have hσu : ∀ t : ℝ, 0 < t → σ t ∈ upper := fun t ht => by change 0 < (x + t * I : ℂ).im; simpa using ht
  have hσ0 : Tendsto σ (𝓝[>] 0) (𝓝 (x : ℂ)) := by
    have := hσc.tendsto 0
    rw [show σ 0 = x by simp [hσ]] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun t => infDist ((P₀ ∘ uncayley) (σ t)) (K i)) (𝓝[>] 0) (𝓝 0) := by
    refine (show Tendsto _ _ _ from hxK).comp (tendsto_nhdsWithin_iff.2 ⟨hσ0, ?_⟩)
    filter_upwards [self_mem_nhdsWithin] with t ht using hσu t ht
  obtain ⟨m, hm, hend⟩ := exists_mark_at_end S.cover (S.cov i) S.isOpen S.conn (S.ring i) (S.rs i hi) hσc.continuousOn (fun t ht => hσu t ht.1) h0
  obtain ⟨u, hu, hu0⟩ := exists_seq_zero
  obtain ⟨x', hx', φ, hφ, hlim⟩ := hend u hu hu0
  have hlim' : Tendsto (fun n => σ (u (φ n))) atTop (𝓝 (x : ℂ)) := hσ0.comp (tendsto_nhdsWithin_iff.2 ⟨hu0.comp hφ.tendsto_atTop, .of_forall fun n => (hu _).1⟩)
  have e : x' = x := by exact_mod_cast tendsto_nhds_unique hlim hlim'
  obtain ⟨L', hL', -, ha, hb⟩ := mark_of_overRay (S.ring i).toOverRay (mem_range_self i) hm (S.rs i hi m hm) S.pos
  rw [e, ← ha, ← hb] at hx'
  have hLL : L = L' := by
    rcases S.sep L hL.1 L' hL' with h | h | h
    · exact h
    · have h1 : L.b < L'.a := h; linarith [hx'.1, hxL.2]
    · have h1 : L'.b < L.a := h; linarith [hx'.2, hxL.1]
  exact ⟨m, hm, hLL ▸ ha, hLL ▸ hb⟩

/-- **Marks over one hole are moved to each other.** -/
theorem move (hi : i ≠ i₀) : ∀ L ∈ over₁ (P₀ ∘ uncayley) K i, ∀ L' ∈ over₁ (P₀ ∘ uncayley) K i, ∃ g : Moebius, IsDeck (P₀ ∘ uncayley) g ∧ ∃ h : g.Fits L', Moebius.seg h = L := by
  intro L hL L' hL'
  obtain ⟨m, hm, a, b⟩ := S.eq_mark hi hL
  obtain ⟨m', hm', a', b'⟩ := S.eq_mark hi hL'
  obtain ⟨d, e⟩ := inner_one (S.rs i hi m hm) a b
  obtain ⟨d', e'⟩ := inner_one (S.rs i hi m' hm') a' b'
  have hg : IsDeck (P₀ ∘ uncayley) (m.comp m'.inv) := fun v hv => by
    have h1 : m'.inv.onPlane v ∈ upper := Moebius.onPlane_im hv
    have h2 : m'.onPlane (m'.inv.onPlane v) = v := by have := Moebius.onPlane_inv (g := m'.inv) hv; rwa [Moebius.inv_inv] at this
    rw [Moebius.onPlane_comp hv, hm _ h1, ← hm' _ h1, h2]
  obtain ⟨d1, e1⟩ := Moebius.comp_step (Moebius.inv_step ⟨d', rfl⟩) ⟨d, rfl⟩
  exact ⟨_, hg, S.goodCover.keeps _ hg L' hL'.1 L hL.1 _ (Ioo_subset_Icc_self e') d1 (by rw [e1]; exact Ioo_subset_Icc_self e)⟩

/-- **Marks over a hole are mapped to marks.** -/
theorem all (hi : i ≠ i₀) : ∀ N ∈ over₁ (P₀ ∘ uncayley) K i, ∀ g : Moebius, IsDeck (P₀ ∘ uncayley) g → ∃ h : g.Fits N, Moebius.seg h ∈ marks (P₀ ∘ uncayley) (range K) := by
  intro N hN g hg
  obtain ⟨m, hm, a, b⟩ := S.eq_mark hi hN
  obtain ⟨d, e⟩ := inner_one (S.rs i hi m hm) a b
  have hm' : ∀ z ∈ upper, (P₀ ∘ uncayley) ((g.comp m).onPlane z) = (P i ∘ uncayley) z := fun z hz => by
    rw [Moebius.onPlane_comp hz, hg _ (Moebius.onPlane_im hz), hm z hz]
  obtain ⟨L', hL', -, a', b'⟩ := mark_of_overRay (S.ring i).toOverRay (mem_range_self i) hm' (S.rs i hi _ hm') S.pos
  obtain ⟨d', e'⟩ := inner_one (S.rs i hi _ hm') a' b'
  have d1 : g.den (m.onLine 1) ≠ 0 := by rw [Moebius.den_comp d] at d'; exact left_ne_zero_of_mul d'
  rw [Moebius.onLine_comp d d1] at e'
  obtain ⟨h, e2⟩ := S.goodCover.keeps g hg N hN.1 L' hL' _ (Ioo_subset_Icc_self e) d1 (Ioo_subset_Icc_self e')
  exact ⟨h, e2 ▸ hL'⟩

/-- **The marks over two different holes.** -/
theorem twoHoles (hi : i ≠ i₀) (hj : j ≠ i₀) (hij : i ≠ j) : TwoHoles (P₀ ∘ uncayley) (marks (P₀ ∘ uncayley) (range K)) (over₁ (P₀ ∘ uncayley) K i) (over₁ (P₀ ∘ uncayley) K j) (K i) (K j) where
  sub₁ _ h := h.1
  sub₂ _ h := h.1
  foreign L hL M hM g hg h e := by
    set x := (M.a + M.b) / 2 with hx
    have hxM : x ∈ Ioo M.a M.b := ⟨by linarith [M.lt], by linarith [M.lt]⟩
    have h1 := over_moved hg (h.ne (Ioo_subset_Icc_self hxM)) (hM.2 hxM)
    have h2 : g.onLine x ∈ Icc L.a L.b := by rw [← e]; exact Moebius.seg_mem h (Ioo_subset_Icc_self hxM)
    have h3 := hL.1.2.1 (K j) (mem_range_self j)
    have h4 : g.onLine x ∈ Ioo L.a L.b := ⟨lt_of_le_of_ne h2.1 fun e => h3.1 (e ▸ h1), lt_of_le_of_ne h2.2 fun e => h3.2 (e ▸ h1)⟩
    exact not_both (S.compact i) (S.nonempty i) (S.compact j) (S.nonempty j) (S.disj i j hij) (interior_subset (hL.2 h4)) (interior_subset h1)
  all₁ := S.all hi
  all₂ := S.all hj
  move₁ := S.move hi
  move₂ := S.move hj
  over₁ _ h := h.2.trans interior_subset
  over₂ _ h := h.2.trans interior_subset

end HoleSystem

/-! ### Classes -/

variable {Q : ℂ → ℂ} {𝓛 𝓜₁ 𝓜₂ : Set Seg} {K₁ K₂ T T' : Set ℂ}

/-- The same lift, read in the other direction. -/
lemma LiftOf.symm {L M : Seg} {S : Set ℂ} (h : LiftOf Q T L M S) : LiftOf Q T M L S := ⟨h.connected, h.sub, h.image, h.second, h.first, by rw [union_comm ((fun t : ℝ => (t : ℂ)) '' Icc M.a M.b)]; exact h.compact⟩

namespace Rep

lemma same_of_points (hG : GoodCover Q 𝓛) (h : TwoHoles Q 𝓛 𝓜₁ 𝓜₂ K₁ K₂) {r r' : Rep Q 𝓜₁ 𝓜₂} {f : Moebius} (hf : IsDeck Q f) (h1 : f.den r'.L.a ≠ 0 ∧ f.onLine r'.L.a ∈ Icc r.L.a r.L.b) (h2 : f.den r'.M.a ≠ 0 ∧ f.onLine r'.M.a ∈ Icc r.M.a r.M.b) : r.Same r' := by
  obtain ⟨k, e⟩ := hG.keeps f hf _ (h.sub₁ r'.memL) _ (h.sub₁ r.memL) _ (Moebius.left_mem _) h1.1 h1.2
  obtain ⟨k', e'⟩ := hG.keeps f hf _ (h.sub₂ r'.memM) _ (h.sub₂ r.memM) _ (Moebius.left_mem _) h2.1 h2.2
  exact ⟨f, hf, k, k', e, e'⟩

lemma Same.refl (hG : GoodCover Q 𝓛) (h : TwoHoles Q 𝓛 𝓜₁ 𝓜₂ K₁ K₂) (r : Rep Q 𝓜₁ 𝓜₂) : r.Same r := by
  set e : Moebius := ⟨1, 0, 0, 1, by ring⟩ with he
  have e1 : ∀ t, e.den t ≠ 0 := fun t => by simp [he, Moebius.den]
  have e2 : ∀ t, e.onLine t = t := fun t => by simp [he, Moebius.onLine, Moebius.den]
  exact same_of_points hG h (f := e) (fun v _ => by simp [he, Moebius.onPlane]) ⟨e1 _, by rw [e2]; exact Moebius.left_mem _⟩ ⟨e1 _, by rw [e2]; exact Moebius.left_mem _⟩

lemma Same.symm (hG : GoodCover Q 𝓛) (h : TwoHoles Q 𝓛 𝓜₁ 𝓜₂ K₁ K₂) {r r' : Rep Q 𝓜₁ 𝓜₂} (hs : r.Same r') : r'.Same r := by
  obtain ⟨f, hf, k, k', e, e'⟩ := hs
  obtain ⟨q, hq⟩ := inv_moves hG (h.sub₁ r.memL) (h.sub₁ r'.memL) hf k e
  obtain ⟨q', hq'⟩ := inv_moves hG (h.sub₂ r.memM) (h.sub₂ r'.memM) hf k' e'
  exact ⟨_, hf.inv, q, q', hq, hq'⟩

lemma Same.trans (hG : GoodCover Q 𝓛) (h : TwoHoles Q 𝓛 𝓜₁ 𝓜₂ K₁ K₂) {r r' r'' : Rep Q 𝓜₁ 𝓜₂} (h1 : r.Same r') (h2 : r'.Same r'') : r.Same r'' := by
  obtain ⟨f, hf, k, k', e, e'⟩ := h1
  obtain ⟨g, hg, m, m', a, a'⟩ := h2
  have b1 : g.onLine r''.L.a ∈ Icc r'.L.a r'.L.b := by rw [← a]; exact Moebius.seg_mem m (Moebius.left_mem _)
  have b2 : g.onLine r''.M.a ∈ Icc r'.M.a r'.M.b := by rw [← a']; exact Moebius.seg_mem m' (Moebius.left_mem _)
  obtain ⟨c1, c2⟩ := Moebius.comp_step ⟨m.ne (Moebius.left_mem _), rfl⟩ ⟨k.ne b1, rfl⟩
  obtain ⟨d1, d2⟩ := Moebius.comp_step ⟨m'.ne (Moebius.left_mem _), rfl⟩ ⟨k'.ne b2, rfl⟩
  exact same_of_points hG h (hf.comp hg) ⟨c1, by rw [c2, ← e]; exact Moebius.seg_mem k b1⟩ ⟨d1, by rw [d2, ← e']; exact Moebius.seg_mem k' b2⟩

/-- **The arcs of a class** do not depend on the representative. -/
lemma Same.classArcs_subset {r r' : Rep Q 𝓜₁ 𝓜₂} (hs : r.Same r') : classArcs Q r'.L r'.M ⊆ classArcs Q r.L r.M := by
  obtain ⟨f, hf, k, k', e, e'⟩ := hs
  rintro T ⟨S, ⟨hS, x, hx, y, hy, hxS, hyS⟩, hSa, hSi, hST⟩
  have hd : DifferentiableOn ℂ f.onPlane upper := fun z hz => by
    have h1 : DifferentiableAt ℂ (fun z : ℂ => (f.p * z + f.q) / (f.r * z + f.s)) z := by fun_prop (disch := exact Moebius.den_ne hz)
    exact h1.differentiableWithinAt
  have hcl : ∀ {t : ℝ}, f.den t ≠ 0 → (t : ℂ) ∈ closure S → ((f.onLine t : ℝ) : ℂ) ∈ closure (f.onPlane '' S) := fun {t} ht htS => by
    rw [← Moebius.onPlane_ofReal]; exact mem_closure_image (Moebius.continuousAt_onPlane ht) htS
  refine ⟨f.onPlane '' S, ⟨by rintro _ ⟨z, hz, rfl⟩; exact Moebius.onPlane_im (hS hz), f.onLine x, by rw [← e]; exact Moebius.seg_mem k hx, f.onLine y, by rw [← e']; exact Moebius.seg_mem k' hy, hcl (k.ne hx) hxS, hcl (k'.ne hy) hyS⟩, hSa.image isOpen_upper hd hS, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hf z (hS hz), hf w (hS hw)] at h
    rw [hSi hz hw h]
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [hf z (hS hz)]; exact hST ⟨z, hz, rfl⟩

/-- The two marks in their order on the line. -/
lemma oriented (hG : GoodCover Q 𝓛) (h : TwoHoles Q 𝓛 𝓜₁ 𝓜₂ K₁ K₂) (r : Rep Q 𝓜₁ 𝓜₂) {S : Set ℂ} (hS : LiftOf Q T r.L r.M S) : ∃ A B : Seg, A ∈ 𝓛 ∧ B ∈ 𝓛 ∧ A.Left B ∧ LiftOf Q T A B S ∧ r.arc ⊆ Q '' orthoArc A B ∧ ((A = r.L ∧ B = r.M) ∨ (A = r.M ∧ B = r.L)) := by
  rcases (hG.apart _ (h.sub₁ r.memL) _ (h.sub₂ r.memM)).resolve_left (h.foreign _ r.memL _ r.memM).ne.symm with h1 | h1
  · exact ⟨_, _, h.sub₁ r.memL, h.sub₂ r.memM, h1, hS, image_mono fun z hz => ⟨_, _, r.perp.ortho h1, hz⟩, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨_, _, h.sub₂ r.memM, h.sub₁ r.memL, h1, hS.symm, image_mono fun z hz => ⟨_, _, r.perp.symm.ortho h1, by rw [geod_symm]; exact hz⟩, .inr ⟨rfl, rfl⟩⟩

/-- **Disjoint paths have disjoint perpendiculars, or one class.** -/
theorem disjoint_or_same (hG : GoodCover Q 𝓛) (h : TwoHoles Q 𝓛 𝓜₁ 𝓜₂ K₁ K₂) {r r' : Rep Q 𝓜₁ 𝓜₂} {S S' : Set ℂ} (hS : LiftOf Q T r.L r.M S) (hS' : LiftOf Q T' r'.L r'.M S') (hT : Disjoint T T') : Disjoint r.arc r'.arc ∨ r'.Same r := by
  obtain ⟨A, B, hA, hB, hAB, l1, s1, o1⟩ := oriented hG h r hS
  obtain ⟨A', B', hA', hB', -, l2, s2, o2⟩ := oriented hG h r' hS'
  refine (orthoArcs_of_disjoint hG.cover hG.keeps hT l1 l2 hA hB hA' hB' hAB).imp (fun h1 => h1.mono s1 s2) ?_
  rintro ⟨g, hg, k, k', hm⟩
  have f1 := h.foreign _ r'.memL _ r.memM g hg
  have f2 := (h.foreign _ r.memL _ r'.memM).symm hG (h.sub₂ r'.memM) (h.sub₁ r.memL) g hg
  rcases o1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases o2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact ⟨g, hg, k, k', e, e'⟩
  · exact absurd e (f2 k)
  · exact absurd e (f2 k)
  · exact ⟨g, hg, k, k', e, e'⟩
  · exact absurd e (f1 k)
  · exact ⟨g, hg, k', k, e', e⟩
  · exact ⟨g, hg, k', k, e', e⟩
  · exact absurd e (f1 k)

end Rep

/-- The simple arcs from `A` to `B` in `Y`. -/
def SimpleBridges (Y A B : Set ℂ) : Set (Set ℂ) := {T | ∃ γ : ℝ → ℂ, ContinuousOn γ (Icc 0 1) ∧ T = γ '' Icc 0 1 ∧ γ 0 ∈ A ∧ γ 1 ∈ B ∧ γ '' Ioo 0 1 ⊆ Y ∧ InjOn γ (Ioo 0 1)}

namespace HoleSystem

variable (S : HoleSystem Y K P l i₀ P₀)
include S

/-- **A simple path between two holes has a class.** -/
theorem exists_rep (hi : i ≠ i₀) (hj : j ≠ i₀) (hij : i ≠ j) {T : Set ℂ} (hT : T ∈ SimpleBridges Y (K i) (K j)) (hTa : IsArc T) :
    ∃ (r : Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) K i) (over₁ (P₀ ∘ uncayley) K j)) (S' : Set ℂ), LiftOf (P₀ ∘ uncayley) T r.L r.M S' ∧ IsArc S' ∧ InjOn (P₀ ∘ uncayley) S' := by
  obtain ⟨γ, h1, h2, h3, h4, h5, h6⟩ := hT
  obtain ⟨L, hL, M, hM, hLo, hMo, -, S', l1, l2, l3⟩ := mem_classArcs_of_path S.isOpen S.conn S.cover (S.cov i) (S.cov j) (S.ring i) (S.ring j) (mem_range_self i) (mem_range_self j)
    (fun K' hK' y hy => by
      obtain ⟨k, rfl⟩ := hK'
      exact ((S.compact k).isClosed.notMem_iff_infDist_pos (S.nonempty k)).1 fun h => disjoint_left.1 (S.off k) h hy) S.sep (S.rs i hi) (S.rs j hj) hTa h1 h2 h3 h4 h5 h6
  have hG := S.goodCover
  have hne : L ≠ M := fun e => by
    have hx : (L.a + L.b) / 2 ∈ Ioo L.a L.b := ⟨by linarith [L.lt], by linarith [L.lt]⟩
    exact not_both (S.compact i) (S.nonempty i) (S.compact j) (S.nonempty j) (S.disj i j hij) (interior_subset (hLo hx)) (interior_subset (hMo (e ▸ hx)))
  rcases (S.sep L hL M hM).resolve_left hne with h | h
  · obtain ⟨x, y, ho⟩ := exists_ortho h
    exact ⟨⟨L, M, x, y, ⟨hL, hLo⟩, ⟨hM, hMo⟩, ho.perp, (injOn_orthoArc_of_simple hG.cover hG.keeps hG.free l1 l3 hL hM h).mono (show geod x y ⊆ orthoArc L M from fun z hz => ⟨x, y, ho, hz⟩)⟩, S', l1, l2, l3⟩
  · obtain ⟨y, x, ho⟩ := exists_ortho h
    exact ⟨⟨L, M, x, y, ⟨hL, hLo⟩, ⟨hM, hMo⟩, ho.perp.symm, (injOn_orthoArc_of_simple hG.cover hG.keeps hG.free l1.symm l3 hM hL h).mono (show geod x y ⊆ orthoArc M L from fun z hz => ⟨y, x, ho, by rw [geod_symm]; exact hz⟩)⟩, S', l1, l2, l3⟩

/-- **The simple arcs between two holes are in finitely many classes, up to a family of bounded width.** `E` are the other pieces of the complement of `Y`. -/
theorem exists_finite_classes (hYb : Bornology.IsBounded Y) (hi : i ≠ i₀) (hj : j ≠ i₀) (hij : i ≠ j) (p : ∀ i, IsPreconnected (K i)) (f : ∀ i, IsPreconnected (K i)ᶜ)
    {κ : Type*} [Fintype κ] (E : κ → Set ℂ) (hE : ∀ k, IsPreconnected (E k)) (hEn : ∀ k, (E k).Nonempty) (hEK : ∀ k, Disjoint (E k) (K i ∪ K j)) (hEY : ∀ k, Disjoint (E k) Y) (hcov : ∀ z ∉ Y, z ∈ K i ∪ K j ∨ ∃ k, z ∈ E k) :
    ∃ s : Finset (Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) K i) (over₁ (P₀ ∘ uncayley) K j)), s.card ≤ Graph.bound (Fintype.card κ ^ 2 + 1) ∧ (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a.arc b.arc ∧ ¬ a.Same b) ∧
      width {T | T ∈ SimpleBridges Y (K i) (K j) ∧ ∀ r ∈ s, T ∉ classArcs (P₀ ∘ uncayley) r.L r.M} ≤ (Graph.bound (Fintype.card κ ^ 2 + 1) : ℕ) * ENNReal.ofReal (81 * π) := by
  classical
  have hG := S.goodCover
  have hH := S.twoHoles hi hj hij
  set N := Graph.bound (Fintype.card κ ^ 2 + 1) with hN
  set F := SimpleBridges Y (K i) (K j) with hF
  -- a representative for every arc
  have hex : ∀ T, ∃ o : Option (Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) K i) (over₁ (P₀ ∘ uncayley) K j)), (T ∈ F ∧ IsArc T → ∃ r, o = some r) ∧ ∀ r, o = some r → ∃ S', LiftOf (P₀ ∘ uncayley) T r.L r.M S' ∧ IsArc S' ∧ InjOn (P₀ ∘ uncayley) S' := by
    intro T
    by_cases h : T ∈ F ∧ IsArc T
    · obtain ⟨r, hr⟩ := S.exists_rep hi hj hij h.1 h.2
      exact ⟨some r, fun _ => ⟨r, rfl⟩, fun q hq => by rw [← Option.some.inj hq]; exact hr⟩
    · exact ⟨none, fun h' => absurd h' h, fun r hr => absurd hr (Option.some_ne_none r).symm⟩
  choose ρ hρ hρl using hex
  set cls : Set ℂ → Option (Set (Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) K i) (over₁ (P₀ ∘ uncayley) K j))) := fun T => (ρ T).map fun r => {r' | r.Same r'} with hcls
  have hclass : ∀ {a b : Rep (P₀ ∘ uncayley) (over₁ (P₀ ∘ uncayley) K i) (over₁ (P₀ ∘ uncayley) K j)}, a.Same b → {r' | a.Same r'} = {r' | b.Same r'} := fun {a b} h => by
    ext c; exact ⟨fun hc => (h.symm hG hH).trans hG hH hc, fun hc => h.trans hG hH hc⟩
  -- disjoint arcs of different classes
  have hpair : ∀ {T T' : Set ℂ} {a b}, ρ T = some a → ρ T' = some b → Disjoint T T' → cls T ≠ cls T' → Disjoint a.arc b.arc ∧ ¬ a.Same b := by
    intro T T' a b ha hb hd hne
    have hns : ¬ a.Same b := fun h => hne (by simp only [hcls, ha, hb, Option.map_some]; rw [hclass h])
    obtain ⟨_, l1, -⟩ := hρl T a ha
    obtain ⟨_, l2, -⟩ := hρl T' b hb
    exact ⟨(Rep.disjoint_or_same hG hH l1 l2 hd).resolve_right fun h => hns (h.symm hG hH), hns⟩
  -- the arcs are not small
  obtain ⟨a, ha, hmin⟩ := (S.compact i).exists_isMinOn (S.nonempty i) (continuous_infDist_pt (K j)).continuousOn
  have hε : 0 < infDist a (K j) := ((S.compact j).isClosed.notMem_iff_infDist_pos (S.nonempty j)).1 fun h => disjoint_left.1 (S.disj i j hij) ha h
  have hFc : ∀ T ∈ F, IsCompact T ∧ infDist a (K j) ≤ diam T := by
    rintro T ⟨γ, h1, rfl, h3, h4, -⟩
    have hc := isCompact_Icc.image_of_continuousOn h1
    refine ⟨hc, (hmin h3).trans ((infDist_le_dist_of_mem h4).trans (dist_le_diam_of_mem hc.isBounded ⟨0, by simp, rfl⟩ ⟨1, by simp, rfl⟩))⟩
  obtain ⟨s, h1, h2, h3, h4⟩ := MLC.Waves.exists_finite_classes cls hε F hFc N (by
    intro s hs hsd
    rcases s.eq_empty_or_nonempty with rfl | ⟨T₀, hT₀⟩
    · simp
    obtain ⟨r₀, -⟩ := hρ T₀ (hs T₀ hT₀)
    have hget : ∀ T ∈ s, ρ T = some ((ρ T).getD r₀) := fun T hT => by obtain ⟨r, hr⟩ := hρ T (hs T hT); rw [hr]; rfl
    have hall := fun T hT T' hT' hne => hpair (hget T hT) (hget T' hT') (hsd T hT T' hT' hne).1 (hsd T hT T' hT' hne).2
    exact card_classes_le S.cover S.isOpen hYb hG hH (S.compact i) (S.compact j) (S.nonempty i) (S.nonempty j) (p i) (p j) (f i) (f j) (S.disj i j hij) (S.off i) (S.off j) E hE hEn hEK hEY hcov s (fun T => (ρ T).getD r₀)
      (fun T hT T' hT' hne => (hall T hT T' hT' hne).1) fun T hT T' hT' hne => (hall T hT T' hT' hne).2)
  refine ⟨s.biUnion fun T => (ρ T).toFinset, ?_, ?_, (width_mono ?_).trans h4⟩
  · refine (Finset.card_biUnion_le_card_mul s _ 1 fun T _ => ?_).trans (by rw [mul_one]; exact h1)
    cases ρ T <;> simp
  · intro a ha b hb hab
    obtain ⟨T, hT, ha⟩ := Finset.mem_biUnion.1 ha
    obtain ⟨T', hT', hb⟩ := Finset.mem_biUnion.1 hb
    rw [Option.mem_toFinset, Option.mem_def] at ha hb
    have hne : T ≠ T' := by rintro rfl; exact hab (Option.some.inj (ha.symm.trans hb))
    exact hpair ha hb (h3 T hT T' hT' hne).1 (h3 T hT T' hT' hne).2
  · rintro T ⟨hTF, hT⟩
    refine ⟨hTF, fun T' hT' e => ?_⟩
    obtain ⟨b, hb⟩ := hρ T' (h2 T' hT')
    simp only [hcls, hb, Option.map_some, Option.map_eq_some_iff] at e
    obtain ⟨a, ha, e⟩ := e
    have h5 : b.Same a := by have h6 : a ∈ {r' | a.Same r'} := Rep.Same.refl hG hH a; rw [e] at h6; exact h6
    obtain ⟨S', l1, l2, l3⟩ := hρl T a ha
    refine hT b (Finset.mem_biUnion.2 ⟨T', hT', by rw [Option.mem_toFinset, Option.mem_def]; exact hb⟩) (h5.classArcs_subset ?_)
    obtain ⟨x, hx, hxc⟩ := l1.first
    obtain ⟨y, hy, hyc⟩ := l1.second
    exact ⟨S', ⟨l1.sub, x, hx, y, hy, hxc, hyc⟩, l2, l3, l1.image⟩

end HoleSystem

end

end MLC.Waves
