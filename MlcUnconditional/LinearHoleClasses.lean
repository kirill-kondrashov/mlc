import MlcUnconditional.HoleClasses
import MlcUnconditional.LinearClasses
import MlcUnconditional.PlanarBridges

/-!
# All arcs between different holes are in linearly many classes, up to a linear width

For stage 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

A bounded plane domain `Y` has `n` holes `K i` and one more piece `E₀` of the complement, the one outside.

* `HoleSystem.Arc`: an embedded perpendicular between two different holes; `Arc.Same`: two of them are of one class.
* **`HoleSystem.card_arcs_le`**: disjoint perpendiculars of different classes are at most `2 n` more than the pairs of holes that they join.
* `card_pairs_le`: disjoint simple arcs join at most `5 n` pairs of holes.
* **`HoleSystem.exists_linear_classes`**: all simple arcs between different holes, except a family of width at most `81 π · 7 n`, are in at most `7 n` classes with disjoint perpendiculars.
-/

open Set Metric Filter Topology Complex MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

noncomputable section

variable {n : ℕ} {Y E₀ : Set ℂ} {K : Fin n → Set ℂ} {P : Fin n → ℂ → ℂ} {l : Fin n → ℝ} {i₀ : Fin n} {P₀ : ℂ → ℂ} {z₀ : ℂ}

/-- The pairs of holes. -/
abbrev HolePair (n : ℕ) (i₀ : Fin n) := {p : Fin n × Fin n // p.1 < p.2 ∧ p.1 ≠ i₀ ∧ p.2 ≠ i₀}

/-- A perpendicular between two different holes. -/
def HoleArc (Q : ℂ → ℂ) (K : Fin n → Set ℂ) (i₀ : Fin n) := Σ p : HolePair n i₀, Rep Q (over₁ Q K p.1.1) (over₁ Q K p.1.2)

namespace HoleArc

variable {Q : ℂ → ℂ}

/-- The arc in the surface. -/
def arc (a : HoleArc Q K i₀) : Set ℂ := a.2.arc

/-- One class. -/
def Same (a b : HoleArc Q K i₀) : Prop := ∃ f : Moebius, IsDeck Q f ∧ ∃ (h : f.Fits b.2.L) (h' : f.Fits b.2.M), Moebius.seg h = a.2.L ∧ Moebius.seg h' = a.2.M

end HoleArc

/-- The complement of `Y`: the holes and the piece outside. -/
structure Pieces (Y E₀ : Set ℂ) (K : Fin n → Set ℂ) (z₀ : ℂ) : Prop where
  bounded : Bornology.IsBounded Y
  conn : ∀ i, IsPreconnected (K i)
  full : ∀ i, IsPreconnected (K i)ᶜ
  outer : IsPreconnected E₀
  mem : z₀ ∈ E₀
  offK : ∀ i, Disjoint E₀ (K i)
  offY : Disjoint E₀ Y
  cover : ∀ z ∉ Y, z ∈ E₀ ∨ ∃ i, z ∈ K i

namespace HoleSystem

variable (S : HoleSystem Y K P l i₀ P₀) (H : Pieces Y E₀ K z₀)
include S

lemma two (p : HolePair n i₀) : TwoHoles (P₀ ∘ uncayley) (marks (P₀ ∘ uncayley) (range K)) (over₁ (P₀ ∘ uncayley) K p.1.1) (over₁ (P₀ ∘ uncayley) K p.1.2) (K p.1.1) (K p.1.2) := S.twoHoles p.2.2.1 p.2.2.2 p.2.1.ne

/-- The holes of two arcs of one class are the same. -/
lemma pair_eq {a b : HoleArc (P₀ ∘ uncayley) K i₀} (h : a.Same b) : a.1 = b.1 := by
  obtain ⟨f, hf, k, k', e, e'⟩ := h
  -- a mark is over one hole only
  have key : ∀ {i j : Fin n} {L M : Seg} (hL : L ∈ over₁ (P₀ ∘ uncayley) K i) (hM : M ∈ over₁ (P₀ ∘ uncayley) K j) (k : f.Fits M), Moebius.seg k = L → i = j := by
    intro i j L M hL hM k e
    by_contra hij
    set x := (M.a + M.b) / 2 with hx
    have hxM : x ∈ Ioo M.a M.b := ⟨by linarith [M.lt], by linarith [M.lt]⟩
    have h1 := over_moved hf (k.ne (Ioo_subset_Icc_self hxM)) (hM.2 hxM)
    have h2 : f.onLine x ∈ Icc L.a L.b := by rw [← e]; exact Moebius.seg_mem k (Ioo_subset_Icc_self hxM)
    have h3 := hL.1.2.1 (K j) (mem_range_self j)
    have h4 : f.onLine x ∈ Ioo L.a L.b := ⟨lt_of_le_of_ne h2.1 fun e => h3.1 (e ▸ h1), lt_of_le_of_ne h2.2 fun e => h3.2 (e ▸ h1)⟩
    exact not_both (S.compact i) (S.nonempty i) (S.compact j) (S.nonempty j) (S.disj i j hij) (interior_subset (hL.2 h4)) (interior_subset h1)
  exact Subtype.ext (Prod.ext (key a.2.memL b.2.memL k e) (key a.2.memM b.2.memM k' e'))

/-- **Disjoint paths give disjoint perpendiculars, or one class**, for all pairs of holes. -/
theorem disjoint_or_same {a b : HoleArc (P₀ ∘ uncayley) K i₀} {T T' W W' : Set ℂ} (hS : LiftOf (P₀ ∘ uncayley) T a.2.L a.2.M W) (hS' : LiftOf (P₀ ∘ uncayley) T' b.2.L b.2.M W') (hT : Disjoint T T') : Disjoint a.arc b.arc ∨ b.Same a := by
  obtain ⟨p, r⟩ := a
  obtain ⟨q, r'⟩ := b
  by_cases hpq : p = q
  · subst hpq
    exact Rep.disjoint_or_same S.goodCover (S.two p) hS hS' hT
  left
  have hG := S.goodCover
  obtain ⟨A, B, hA, hB, hAB, l1, s1, o1⟩ := Rep.oriented hG (S.two p) r hS
  obtain ⟨A', B', hA', hB', -, l2, s2, o2⟩ := Rep.oriented hG (S.two q) r' hS'
  refine ((orthoArcs_of_disjoint hG.cover hG.keeps hT l1 l2 hA hB hA' hB' hAB).resolve_right ?_).mono s1 s2
  rintro ⟨g, hg, k, k', hm⟩
  have key : ∀ {i j : Fin n} {L M : Seg} (hL : L ∈ over₁ (P₀ ∘ uncayley) K i) (hM : M ∈ over₁ (P₀ ∘ uncayley) K j) (k : g.Fits M), Moebius.seg k = L → i = j := by
    intro i j L M hL hM k e
    by_contra hij
    set x := (M.a + M.b) / 2 with hx
    have hxM : x ∈ Ioo M.a M.b := ⟨by linarith [M.lt], by linarith [M.lt]⟩
    have h1 := over_moved hg (k.ne (Ioo_subset_Icc_self hxM)) (hM.2 hxM)
    have h2 : g.onLine x ∈ Icc L.a L.b := by rw [← e]; exact Moebius.seg_mem k (Ioo_subset_Icc_self hxM)
    have h3 := hL.1.2.1 (K j) (mem_range_self j)
    have h4 : g.onLine x ∈ Ioo L.a L.b := ⟨lt_of_le_of_ne h2.1 fun e => h3.1 (e ▸ h1), lt_of_le_of_ne h2.2 fun e => h3.2 (e ▸ h1)⟩
    exact not_both (S.compact i) (S.nonempty i) (S.compact j) (S.nonempty j) (S.disj i j hij) (interior_subset (hL.2 h4)) (interior_subset h1)
  have q1 := p.2.1
  have q2 := q.2.1
  have hne : ∀ {x y : Fin n × Fin n}, x.1 = y.1 → x.2 = y.2 → x = y := fun a b => Prod.ext a b
  have straight : q.1.1 = p.1.1 → q.1.2 = p.1.2 → False := fun e1 e2 => hpq (Subtype.ext (hne e1.symm e2.symm))
  have crossed : q.1.2 = p.1.1 → q.1.1 = p.1.2 → False := fun e1 e2 => by rw [← e1, ← e2] at q1; exact absurd q1 (not_lt.2 q2.le)
  rcases o1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases o2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm with ⟨e, e'⟩ | ⟨e, e'⟩
  · exact straight (key r'.memL r.memL k e) (key r'.memM r.memM k' e')
  · exact crossed (key r'.memM r.memL k e) (key r'.memL r.memM k' e')
  · exact crossed (key r'.memM r.memL k e) (key r'.memL r.memM k' e')
  · exact straight (key r'.memL r.memL k e) (key r'.memM r.memM k' e')
  · exact crossed (key r'.memM r.memL k' e') (key r'.memL r.memM k e)
  · exact straight (key r'.memL r.memL k' e') (key r'.memM r.memM k e)
  · exact straight (key r'.memL r.memL k' e') (key r'.memM r.memM k e)
  · exact crossed (key r'.memM r.memL k' e') (key r'.memL r.memM k e)

include H

/-- The holes in the sense of `Plane.Holes`. -/
lemma holes : Plane.Holes K z₀ := ⟨S.compact, S.nonempty, H.conn, H.full, S.disj, fun i h => disjoint_left.1 (H.offK i) H.mem h⟩

/-- **The number of disjoint perpendiculars of different classes.** -/
theorem card_arcs_le {α : Type*} [Fintype α] (r : α → HoleArc (P₀ ∘ uncayley) K i₀) (hdis : ∀ a b, a ≠ b → Disjoint (r a).arc (r b).arc) (hne : ∀ a b, a ≠ b → ¬ (r a).Same (r b)) :
    Fintype.card α ≤ (Finset.univ.image fun a => ((r a).1.1.1, (r a).1.1.2)).card + 2 * n := by
  classical
  have hG := S.goodCover
  have hQc := hG.cover.holo.continuousOn
  have hmaps := S.cover.halfPlane.2.1
  have hx := fun a => (S.two (r a).1).over₁ _ (r a).2.memL (r a).2.perp.mem
  have hy := fun a => (S.two (r a).1).over₂ _ (r a).2.memM (r a).2.perp.mem'
  have harcY : ∀ a, (r a).arc ⊆ Y := by rintro a _ ⟨z, hz, rfl⟩; exact hmaps hz.1
  have hswap : ∀ a, (P₀ ∘ uncayley) '' geod (r a).2.y (r a).2.x = (r a).arc := fun a => by rw [geod_symm]; rfl
  have hoffK : ∀ a k, Disjoint (r a).arc (K k) := fun a k => ((S.off k).mono_right (harcY a)).symm
  have hC : Plane.ClassSystem K z₀ (fun a => (r a).arc) (fun a => (r a).1.1.1) (fun a => (r a).1.1.2) := by
    refine ⟨fun a => (r a).1.2.1, fun a => (isPreconnected_geod (r a).2.perp.ne).image _ (hQc.mono fun z hz => hz.1), fun a => exists_limit_at_end (S.compact _) (S.nonempty _) (r a).2.perp.ne (hx a),
      fun a => ?_, fun a => isCompact_arc_union hQc (S.compact _) (S.compact _) (S.nonempty _) (S.nonempty _) (hx a) (hy a), hoffK, hdis, fun a h => disjoint_left.1 H.offY H.mem (harcY a h), ?_, ?_⟩
    · have := exists_limit_at_end (Q := P₀ ∘ uncayley) (S.compact _) (S.nonempty _) (r a).2.perp.ne.symm (hy a)
      rwa [hswap] at this
    · -- one of two parallel arcs does not separate
      intro a b hab h1 h2
      have hd := hdis a b hab
      have hp : (r a).1 = (r b).1 := Subtype.ext (Prod.ext h1 h2)
      have hfull : ∀ p : HolePair n i₀, IsPreconnected (K p.1.1 ∪ K p.1.2)ᶜ := fun p => Plane.isPreconnected_compl_union (S.compact _).isClosed (S.compact _).isClosed (S.disj _ _ p.2.1.ne) (H.full _) (H.full _)
      generalize r a = u at *
      generalize r b = v at *
      obtain ⟨p, u⟩ := u
      obtain ⟨q, v⟩ := v
      obtain rfl : p = q := hp
      exact Rep.not_separating hG (S.two p) (S.compact _) (S.compact _) (S.nonempty _) (S.nonempty _) (hfull p) (fun w hw h => h.elim (disjoint_right.1 (S.off _) (hmaps hw)) (disjoint_right.1 (S.off _) (hmaps hw))) u v hd
    · -- a component that contains no piece lies in the domain
      intro a b hab h1 h2 w hw
      have hd := hdis a b hab
      have hs := hne a b hab
      have hp : (r a).1 = (r b).1 := Subtype.ext (Prod.ext h1 h2)
      have hoffK' : ∀ k, Disjoint (K k) ((r a).arc ∪ (r b).arc) := fun k => (hoffK a k).symm.union_right (hoffK b k).symm
      have hoffE : Disjoint E₀ ((r a).arc ∪ (r b).arc) := (H.offY.mono_right (harcY a)).union_right (H.offY.mono_right (harcY b))
      have e : K (r a).1.1.1 ∪ K (r a).1.1.2 ∪ (r a).arc ∪ (r b).arc = K (r a).1.1.1 ∪ K (r a).1.1.2 ∪ ((r a).arc ∪ (r b).arc) := union_assoc _ _ _
      simp only [e] at hw ⊢
      have hnot : ¬ connectedComponentIn (K (r a).1.1.1 ∪ K (r a).1.1.2 ∪ ((r a).arc ∪ (r b).arc))ᶜ w ⊆ Y := by
        intro hDY
        apply hs
        clear hoffK' hoffE hs e
        generalize r a = u at *
        generalize r b = v at *
        obtain ⟨p, u⟩ := u
        obtain ⟨q, v⟩ := v
        obtain rfl : p = q := hp
        have t := S.two p
        exact sameClass_of_component S.cover S.isOpen H.bounded hG (Rep.twoPairs t u v) (S.compact _) (S.compact _) (S.nonempty _) (S.nonempty _) (H.conn _) (H.conn _) (H.full _) (H.full _) (S.disj _ _ p.2.1.ne) (S.off _) (S.off _) u.perp v.perp u.inj v.inj hd
          (t.over₁ _ u.memL u.perp.mem) (t.over₂ _ u.memM u.perp.mem') (t.over₁ _ v.memL v.perp.mem) (t.over₂ _ v.memM v.perp.mem') hw hDY
      obtain ⟨x, hx, hxY⟩ := not_subset.1 hnot
      have hxC := connectedComponentIn_subset _ _ hx
      rcases H.cover x hxY with hxE | ⟨k, hxk⟩
      · left
        exact Plane.subset_of_meets H.outer (((H.offK _).union_right (H.offK _)).union_right hoffE) ⟨x, hxE, hx⟩ H.mem
      · right
        exact ⟨k, fun h => hxC (.inl (.inl (h ▸ hxk))), fun h => hxC (.inl (.inr (h ▸ hxk))), x, hxk, hx⟩
  exact hC.card_le (S.holes H)

/-! ### All simple arcs -/

omit S H in
/-- **Disjoint simple arcs join at most `5 n` pairs of holes.** -/
theorem card_pairs_le (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hKc : ∀ i, IsPreconnected (K i)) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j)) (hKY : ∀ i, Disjoint (K i) Y) {α : Type*} [Fintype α] (T : α → Set ℂ) (p : α → Fin n × Fin n) (hp : ∀ a, (p a).1 < (p a).2)
    (hT : ∀ a, T a ∈ SimpleBridges Y (K (p a).1) (K (p a).2)) (hdis : ∀ a b, a ≠ b → Disjoint (T a) (T b)) : (Finset.univ.image p).card ≤ 5 * n := by
  classical
  set E := Finset.univ.image p with hE
  have hex : ∀ q : Fin n × Fin n, ∃ X : Set ℂ, (q ∈ E → ∃ a, p a = q ∧ X = T a) := fun q => by
    by_cases h : q ∈ E
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 h; exact ⟨T a, fun _ => ⟨a, ha, rfl⟩⟩
    · exact ⟨∅, fun h' => absurd h' h⟩
  choose X hX using hex
  have hEl : ∀ q ∈ E, q.1 < q.2 := fun q hq => by obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hq; exact hp a
  -- a simple bridge in the sense of `PlanarBridges`
  have hbr : ∀ a, T a ∈ Bridges Y (K (p a).1) (K (p a).2) := fun a => by obtain ⟨γ, h1, h2, h3, h4, h5, -⟩ := hT a; exact ⟨γ, h1, h2, h3, h4, h5⟩
  have hcon : ∀ a, IsPreconnected (T a) := fun a => by obtain ⟨γ, h1, h2, -⟩ := hT a; rw [h2]; exact isPreconnected_Icc.image _ h1
  have hbridge : ∀ a, Plane.IsBridge (K (p a).1) (K (p a).2) (T a) ∧ Plane.IsBridge (K (p a).2) (K (p a).1) (T a) := fun a => by
    have hd := hKd _ _ (hp a).ne
    obtain ⟨a1, a2⟩ := Bridges.exists_half (hbr a) hd (hKY _).symm
    obtain ⟨b1, b2⟩ := Bridges.exists_half (Bridges.symm (hbr a)) hd.symm (hKY _).symm
    exact ⟨⟨Bridges.isCompact (hbr a), hcon a, a1, a2, b1, b2⟩, ⟨Bridges.isCompact (hbr a), hcon a, b1, b2, a1, a2⟩⟩
  have hoff : ∀ a k, k ≠ (p a).1 → k ≠ (p a).2 → Disjoint (T a) (K k) := fun a k h1 h2 => by
    refine disjoint_left.2 fun z hz hzk => ?_
    rcases (Bridges.ends (hbr a)).2.2 hz with (h | h) | h
    exacts [disjoint_left.1 (hKd _ _ h1) hzk h, disjoint_left.1 (hKd _ _ h2) hzk h, disjoint_left.1 (hKY k) hzk h]
  set E' := E ∪ E.image Prod.swap with hE'
  have hmem : ∀ q, q ∈ E' ↔ q ∈ E ∨ q.swap ∈ E := fun q => by
    simp only [hE', Finset.mem_union, Finset.mem_image]
    refine or_congr_right ⟨?_, fun h => ⟨_, h, Prod.swap_swap q⟩⟩
    rintro ⟨x, hx, rfl⟩; rwa [Prod.swap_swap]
  set X' : Fin n × Fin n → Set ℂ := fun q => if q ∈ E then X q else X q.swap with hX'
  have hXa : ∀ q ∈ E', ∃ a, X' q = T a ∧ ((p a = q ∧ q ∈ E) ∨ (p a = q.swap ∧ q.swap ∈ E)) := fun q hq => by
    by_cases h : q ∈ E
    · obtain ⟨a, h1, h2⟩ := hX q h
      exact ⟨a, by simp only [hX', h, ite_true]; exact h2, .inl ⟨h1, h⟩⟩
    · have h' := ((hmem q).1 hq).resolve_left h
      obtain ⟨a, h1, h2⟩ := hX _ h'
      exact ⟨a, by simp only [hX', h, ite_false]; exact h2, .inr ⟨h1, h'⟩⟩
  have hD : Plane.Drawing (Finset.univ : Finset (Fin n)) E' K X' := by
    refine ⟨fun x y h => (hmem _).2 (((hmem _).1 h).symm), fun x h => ?_, fun _ _ _ => Finset.mem_univ _, fun i _ => hK i, fun i _ => hKc i, fun i _ => hKn i, fun i _ j _ h => hKd i j h, fun x y h => ?_, fun x y h z _ h1 h2 => ?_, fun q hq q' hq' h1 h2 => ?_⟩
    · rcases (hmem _).1 h with h | h <;> exact lt_irrefl _ (hEl _ h)
    · obtain ⟨a, e, ⟨h1, -⟩ | ⟨h1, -⟩⟩ := hXa _ h
      · rw [e]; have := (hbridge a).1; rwa [h1] at this
      · rw [e]; have := (hbridge a).2; rwa [h1] at this
    · obtain ⟨a, e, ⟨h3, -⟩ | ⟨h3, -⟩⟩ := hXa _ h
      · rw [e]; exact hoff a z (by rw [h3]; exact h1) (by rw [h3]; exact h2)
      · rw [e]; exact hoff a z (by rw [h3]; exact h2) (by rw [h3]; exact h1)
    · obtain ⟨a, e, h3⟩ := hXa _ hq
      obtain ⟨b, e', h4⟩ := hXa _ hq'
      rw [e, e']
      refine hdis a b fun hab => ?_
      subst hab
      rcases h3 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rcases h4 with ⟨h4, -⟩ | ⟨h4, -⟩
      · exact h1 (h3.symm.trans h4)
      · exact h2 (h3.symm.trans h4)
      · exact h2 (by rw [← h4, h3, Prod.swap_swap])
      · exact h1 (Prod.swap_injective (h3.symm.trans h4))
  have h1 := Plane.Drawn.card_le ⟨K, X', hD⟩
  have h2 : Disjoint E (E.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq'
    exact absurd (hEl _ hq) (not_lt.2 (hEl _ hx).le)
  rw [hE', Finset.card_union_of_disjoint h2, Finset.card_image_of_injective _ Prod.swap_injective, Finset.card_univ, Fintype.card_fin] at h1
  omega

/-- The simple arcs between two different holes, not over infinity. -/
def _root_.MLC.Waves.simpleArcs (Y : Set ℂ) (K : Fin n → Set ℂ) (i₀ : Fin n) : Set (Set ℂ) := {T | ∃ p : HolePair n i₀, T ∈ SimpleBridges Y (K p.1.1) (K p.1.2)}

/-- **All simple arcs between different holes are in at most `7 n` classes, up to a family of width at most `81 π · 7 n`.** -/
theorem exists_linear_classes : ∃ s : Finset (HoleArc (P₀ ∘ uncayley) K i₀), s.card ≤ 7 * n ∧ (∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint a.arc b.arc ∧ ¬ a.Same b) ∧
    width {T | T ∈ simpleArcs Y K i₀ ∧ ∀ r ∈ s, T ∉ classArcs (P₀ ∘ uncayley) r.2.L r.2.M} ≤ (7 * n : ℕ) * ENNReal.ofReal (81 * π) := by
  classical
  have hG := S.goodCover
  -- one class is an equivalence relation
  have hrefl : ∀ a : HoleArc (P₀ ∘ uncayley) K i₀, a.Same a := fun ⟨p, u⟩ => Rep.Same.refl hG (S.two p) u
  have hsymm : ∀ {a b : HoleArc (P₀ ∘ uncayley) K i₀}, a.Same b → b.Same a := by
    rintro ⟨p, u⟩ ⟨q, v⟩ h
    obtain rfl : p = q := S.pair_eq h
    exact Rep.Same.symm hG (S.two p) (r := u) (r' := v) h
  have htrans : ∀ {a b c : HoleArc (P₀ ∘ uncayley) K i₀}, a.Same b → b.Same c → a.Same c := by
    rintro ⟨p, u⟩ ⟨q, v⟩ ⟨q', w⟩ h h'
    obtain rfl : p = q := S.pair_eq h
    obtain rfl : p = q' := S.pair_eq h'
    exact Rep.Same.trans hG (S.two p) (r := u) (r' := v) (r'' := w) h h'
  have hsub : ∀ {a b : HoleArc (P₀ ∘ uncayley) K i₀}, a.Same b → classArcs (P₀ ∘ uncayley) b.2.L b.2.M ⊆ classArcs (P₀ ∘ uncayley) a.2.L a.2.M := by
    rintro ⟨p, u⟩ ⟨q, v⟩ h
    obtain rfl : p = q := S.pair_eq h
    exact Rep.Same.classArcs_subset (r := u) (r' := v) h
  set F := simpleArcs Y K i₀ with hF
  -- a representative for every arc
  have hex : ∀ T, ∃ o : Option (HoleArc (P₀ ∘ uncayley) K i₀), (T ∈ F ∧ IsArc T → ∃ r, o = some r) ∧ ∀ r, o = some r → T ∈ SimpleBridges Y (K r.1.1.1) (K r.1.1.2) ∧ ∃ W, LiftOf (P₀ ∘ uncayley) T r.2.L r.2.M W ∧ IsArc W ∧ InjOn (P₀ ∘ uncayley) W := by
    intro T
    by_cases h : T ∈ F ∧ IsArc T
    · obtain ⟨⟨p, hp⟩, hTa⟩ := h
      obtain ⟨r, hr⟩ := S.exists_rep p.2.2.1 p.2.2.2 p.2.1.ne hp hTa
      exact ⟨some ⟨p, r⟩, fun _ => ⟨_, rfl⟩, fun q hq => by rw [← Option.some.inj hq]; exact ⟨hp, hr⟩⟩
    · exact ⟨none, fun h' => absurd h' h, fun r hr => absurd hr (Option.some_ne_none r).symm⟩
  choose ρ hρ hρl using hex
  set cls : Set ℂ → Option (Set (HoleArc (P₀ ∘ uncayley) K i₀)) := fun T => (ρ T).map fun r => {r' | r.Same r'} with hcls
  have hclass : ∀ {a b : HoleArc (P₀ ∘ uncayley) K i₀}, a.Same b → {r' | a.Same r'} = {r' | b.Same r'} := fun {a b} h => by
    ext c; exact ⟨fun hc => htrans (hsymm h) hc, fun hc => htrans h hc⟩
  have hpair : ∀ {T T' : Set ℂ} {a b}, ρ T = some a → ρ T' = some b → Disjoint T T' → cls T ≠ cls T' → Disjoint a.arc b.arc ∧ ¬ a.Same b := by
    intro T T' a b ha hb hd hne
    have hns : ¬ a.Same b := fun h => hne (by simp only [hcls, ha, hb, Option.map_some]; rw [hclass h])
    obtain ⟨-, _, l1, -⟩ := hρl T a ha
    obtain ⟨-, _, l2, -⟩ := hρl T' b hb
    exact ⟨(S.disjoint_or_same l1 l2 hd).resolve_right fun h => hns (hsymm h), hns⟩
  -- the arcs are not small
  have hdist : ∀ q : Fin n × Fin n, ∃ ε > (0 : ℝ), q.1 ≠ q.2 → ∀ x ∈ K q.1, ∀ y ∈ K q.2, ε ≤ dist x y := by
    intro q
    by_cases h : q.1 = q.2
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    obtain ⟨a, ha, hmin⟩ := (S.compact q.1).exists_isMinOn (S.nonempty q.1) (continuous_infDist_pt (K q.2)).continuousOn
    exact ⟨infDist a (K q.2), ((S.compact q.2).isClosed.notMem_iff_infDist_pos (S.nonempty q.2)).1 fun h' => disjoint_left.1 (S.disj _ _ h) ha h', fun _ x hx y hy => (hmin hx).trans (infDist_le_dist_of_mem hy)⟩
  choose δ hδ hδd using hdist
  obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option (Fin n × Fin n) => o.elim 1 δ
  set ε := (o.elim 1 δ : ℝ) with hε
  have hε0 : 0 < ε := by rw [hε]; cases o; exacts [one_pos, hδ _]
  have hFc : ∀ T ∈ F, IsCompact T ∧ ε ≤ diam T := by
    rintro T ⟨p, γ, h1, rfl, h3, h4, -⟩
    have hc := isCompact_Icc.image_of_continuousOn h1
    exact ⟨hc, (ho (some p.1)).trans ((hδd p.1 p.2.1.ne _ h3 _ h4).trans (dist_le_diam_of_mem hc.isBounded ⟨0, by simp, rfl⟩ ⟨1, by simp, rfl⟩))⟩
  obtain ⟨s, h1, h2, h3, h4⟩ := MLC.Waves.exists_finite_classes cls hε0 F hFc (7 * n) (by
    intro s hs hsd
    have hget : ∀ T : s, ∃ r, ρ T = some r := fun T => hρ T (hs T T.2)
    choose r hr using hget
    have hall := fun (T T' : s) (hne : T ≠ T') => hpair (hr T) (hr T') (hsd T T.2 T' T'.2 fun h => hne (Subtype.ext h)).1 (hsd T T.2 T' T'.2 fun h => hne (Subtype.ext h)).2
    have k1 := S.card_arcs_le H r (fun T T' hne => (hall T T' hne).1) fun T T' hne => (hall T T' hne).2
    have k2 := card_pairs_le S.compact S.nonempty H.conn S.disj S.off (fun T : s => (T : Set ℂ)) (fun T => ((r T).1.1.1, (r T).1.1.2)) (fun T => (r T).1.2.1) (fun T => (hρl _ _ (hr T)).1) fun T T' hne => (hsd T T.2 T' T'.2 fun h => hne (Subtype.ext h)).1
    rw [Fintype.card_coe] at k1
    omega)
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
    have h5 : b.Same a := by have h6 : a ∈ {r' | a.Same r'} := hrefl a; rw [e] at h6; exact h6
    obtain ⟨-, W, l1, l2, l3⟩ := hρl T a ha
    refine hT b (Finset.mem_biUnion.2 ⟨T', hT', by rw [Option.mem_toFinset, Option.mem_def]; exact hb⟩) (hsub h5 ?_)
    obtain ⟨x, hx, hxc⟩ := l1.first
    obtain ⟨y, hy, hyc⟩ := l1.second
    exact ⟨W, ⟨l1.sub, x, hx, y, hy, hxc, hyc⟩, l2, l3, l1.image⟩

end HoleSystem

end

end MLC.Waves
