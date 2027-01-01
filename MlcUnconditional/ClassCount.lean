import MlcUnconditional.ArcSides
import MlcUnconditional.TriangleCount

/-!
# The number of classes of disjoint arcs between two holes is bounded

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

`Y` is a bounded plane domain with the holes `K₁`, `K₂` and finitely many other connected pieces `E i` of the complement (the one outside is among them).

* `TwoHoles`: the marks over the two holes in the covering of `Y` by the half plane.
* `Rep`: a common perpendicular of a mark over `K₁` and a mark over `K₂` that is embedded in `Y`; `Rep.Same`: two of them belong to one class.
* `Rep.not_separating`: one of them does not separate the plane, together with the two holes.
* **`card_classes_le`**: if they are disjoint and of different classes, then they are at most `Graph.bound (N ^ 2 + 1)`, where `N` is the number of the pieces `E i`.

The proof: two of different classes separate two of the pieces, or do not separate at all. This colours the pairs, and there is no triangle of one colour, by `Plane.exists_common` and `Plane.exists_separating`.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

variable {Q : ℂ → ℂ} {𝓛 𝓜₁ 𝓜₂ : Set Seg} {K₁ K₂ : Set ℂ}

/-- The marks over two different holes. -/
structure TwoHoles (Q : ℂ → ℂ) (𝓛 𝓜₁ 𝓜₂ : Set Seg) (K₁ K₂ : Set ℂ) : Prop where
  sub₁ : 𝓜₁ ⊆ 𝓛
  sub₂ : 𝓜₂ ⊆ 𝓛
  foreign : ∀ L ∈ 𝓜₁, ∀ M ∈ 𝓜₂, Foreign Q M L
  all₁ : ∀ N ∈ 𝓜₁, ∀ g : Moebius, IsDeck Q g → ∃ h : g.Fits N, Moebius.seg h ∈ 𝓛
  all₂ : ∀ N ∈ 𝓜₂, ∀ g : Moebius, IsDeck Q g → ∃ h : g.Fits N, Moebius.seg h ∈ 𝓛
  move₁ : ∀ L ∈ 𝓜₁, ∀ L' ∈ 𝓜₁, ∃ g : Moebius, IsDeck Q g ∧ ∃ h : g.Fits L', Moebius.seg h = L
  move₂ : ∀ L ∈ 𝓜₂, ∀ L' ∈ 𝓜₂, ∃ g : Moebius, IsDeck Q g ∧ ∃ h : g.Fits L', Moebius.seg h = L
  over₁ : ∀ N ∈ 𝓜₁, Ioo N.a N.b ⊆ limitSet Q K₁
  over₂ : ∀ N ∈ 𝓜₂, Ioo N.a N.b ⊆ limitSet Q K₂

/-- An embedded common perpendicular. -/
structure Rep (Q : ℂ → ℂ) (𝓜₁ 𝓜₂ : Set Seg) where
  L : Seg
  M : Seg
  x : ℝ
  y : ℝ
  memL : L ∈ 𝓜₁
  memM : M ∈ 𝓜₂
  perp : Perp L M x y
  inj : InjOn Q (geod x y)

namespace Rep

/-- The arc in the surface. -/
def arc (r : Rep Q 𝓜₁ 𝓜₂) : Set ℂ := Q '' geod r.x r.y

/-- One class. -/
def Same (r r' : Rep Q 𝓜₁ 𝓜₂) : Prop := ∃ f : Moebius, IsDeck Q f ∧ ∃ (h : f.Fits r'.L) (h' : f.Fits r'.M), Moebius.seg h = r.L ∧ Moebius.seg h' = r.M

lemma twoPairs (h : TwoHoles Q 𝓛 𝓜₁ 𝓜₂ K₁ K₂) (r r' : Rep Q 𝓜₁ 𝓜₂) : TwoPairs Q 𝓛 r.L r.M r'.L r'.M :=
  ⟨h.sub₁ r.memL, h.sub₂ r.memM, h.sub₁ r'.memL, h.sub₂ r'.memM, h.foreign _ r.memL _ r.memM, h.foreign _ r'.memL _ r'.memM, fun N hN => by
    rcases hN with rfl | rfl | rfl | rfl
    exacts [h.all₁ _ r.memL, h.all₂ _ r.memM, h.all₁ _ r'.memL, h.all₂ _ r'.memM], h.move₁ _ r.memL _ r'.memL, h.move₂ _ r.memM _ r'.memM⟩

lemma nonempty (h : TwoHoles Q 𝓛 𝓜₁ 𝓜₂ K₁ K₂) (n₁ : K₁.Nonempty) (c₁ : IsCompact K₁) (r : Rep Q 𝓜₁ 𝓜₂) : r.arc.Nonempty := by
  by_contra he
  have h2 := exists_limit_at_end (Q := Q) c₁ n₁ r.perp.ne (h.over₁ _ r.memL r.perp.mem)
  rw [show Q '' geod r.x r.y = ∅ from not_nonempty_iff_eq_empty.1 he, closure_empty, empty_inter] at h2
  exact not_nonempty_empty h2

/-- **One arc does not separate.** -/
theorem not_separating (hG : GoodCover Q 𝓛) (h : TwoHoles Q 𝓛 𝓜₁ 𝓜₂ K₁ K₂) (c₁ : IsCompact K₁) (c₂ : IsCompact K₂) (n₁ : K₁.Nonempty) (n₂ : K₂.Nonempty) (hfull : IsPreconnected (K₁ ∪ K₂)ᶜ) (hQ : ∀ v ∈ upper, Q v ∉ K₁ ∪ K₂)
    (r r' : Rep Q 𝓜₁ 𝓜₂) (hdis : Disjoint r.arc r'.arc) : IsPreconnected (K₁ ∪ K₂ ∪ r.arc)ᶜ := by
  have t := twoPairs h r r'
  obtain ⟨g, hg, k, e⟩ := t.move
  obtain ⟨k₁, k₁m⟩ := h.all₂ _ r'.memM g hg
  obtain ⟨c, -⟩ := exists_chart hG t.first t.second t.first' t.second' t.foreign t.foreign' hg k e k₁ k₁m r.perp r'.perp r.inj r'.inj hdis
  have hcl := (isCompact_arc_union hG.cover.holo.continuousOn c₁ c₂ n₁ n₂ (h.over₁ _ r.memL r.perp.mem) (h.over₂ _ r.memM r.perp.mem')).isClosed
  refine isPreconnected_compl_arc c (by rw [union_comm]; exact hcl) hfull ?_ fun v hv => hQ _ (Moebius.onPlane_im hv)
  rintro _ ⟨z, hz, rfl⟩
  have hv : (toMark r.L).inv.onPlane z ∈ upper := Moebius.onPlane_im hz.1
  have e1 := toMark_right (L := r.L) hz.1
  exact ⟨_, hv, (norm_perp r.perp hv).2 (by rw [e1]; exact hz), by rw [Function.comp_apply, e1]⟩

end Rep

lemma iUnion_ne_zero (T : Fin 3 → Set ℂ) : ⋃ i ∈ {i | i ≠ 0}, T i = T 1 ∪ T 2 := by
  ext z; simp [Fin.exists_fin_succ]
lemma iUnion_ne_one (T : Fin 3 → Set ℂ) : ⋃ i ∈ {i | i ≠ 1}, T i = T 0 ∪ T 2 := by
  ext z; simp [Fin.exists_fin_succ]
lemma iUnion_ne_two (T : Fin 3 → Set ℂ) : ⋃ i ∈ {i | i ≠ 2}, T i = T 0 ∪ T 1 := by
  ext z; simp [Fin.exists_fin_succ]

/-- **The number of classes of disjoint arcs between two holes.** -/
theorem card_classes_le {P₀ : ℂ → ℂ} {Y : Set ℂ} (hP : IsDiscCov P₀ (ball 0 1) Y) (hY : IsOpen Y) (hYb : Bornology.IsBounded Y) (hG : GoodCover (P₀ ∘ uncayley) 𝓛) (h : TwoHoles (P₀ ∘ uncayley) 𝓛 𝓜₁ 𝓜₂ K₁ K₂)
    (c₁ : IsCompact K₁) (c₂ : IsCompact K₂) (n₁ : K₁.Nonempty) (n₂ : K₂.Nonempty) (p₁ : IsPreconnected K₁) (p₂ : IsPreconnected K₂) (f₁ : IsPreconnected K₁ᶜ) (f₂ : IsPreconnected K₂ᶜ) (hKK : Disjoint K₁ K₂) (hKY₁ : Disjoint K₁ Y) (hKY₂ : Disjoint K₂ Y)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (E : κ → Set ℂ) (hE : ∀ i, IsPreconnected (E i)) (hEn : ∀ i, (E i).Nonempty) (hEK : ∀ i, Disjoint (E i) (K₁ ∪ K₂)) (hEY : ∀ i, Disjoint (E i) Y) (hcov : ∀ z ∉ Y, z ∈ K₁ ∪ K₂ ∨ ∃ i, z ∈ E i)
    {α : Type*} [DecidableEq α] (s : Finset α) (r : α → Rep (P₀ ∘ uncayley) 𝓜₁ 𝓜₂) (hdis : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Disjoint (r a).arc (r b).arc) (hne : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ (r a).Same (r b)) :
    s.card ≤ Graph.bound (Fintype.card κ ^ 2 + 1) := by
  classical
  have hmaps := hP.halfPlane.2.1
  have key := fun (a b : α) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) {w : ℂ} (hw : w ∉ K₁ ∪ K₂ ∪ ((r a).arc ∪ (r b).arc)) (hD : connectedComponentIn (K₁ ∪ K₂ ∪ ((r a).arc ∪ (r b).arc))ᶜ w ⊆ Y) =>
    hne a ha b hb hab (sameClass_of_component hP hY hYb hG (Rep.twoPairs h (r a) (r b)) c₁ c₂ n₁ n₂ p₁ p₂ f₁ f₂ hKK hKY₁ hKY₂ (r a).perp (r b).perp (r a).inj (r b).inj (hdis a ha b hb hab)
      (h.over₁ _ (r a).memL (r a).perp.mem) (h.over₂ _ (r a).memM (r a).perp.mem') (h.over₁ _ (r b).memL (r b).perp.mem) (h.over₂ _ (r b).memM (r b).perp.mem') hw hD)
  clear hne
  generalize P₀ ∘ uncayley = Q at *
  have hQc : ContinuousOn Q upper := hG.cover.holo.continuousOn
  set H := K₁ ∪ K₂ with hH
  have hfull : IsPreconnected Hᶜ := Plane.isPreconnected_compl_union c₁.isClosed c₂.isClosed hKK f₁ f₂
  have harcY : ∀ a, (r a).arc ⊆ Y := by rintro a _ ⟨z, hz, rfl⟩; exact hmaps hz.1
  have hHY : Disjoint H Y := hKY₁.union_left hKY₂
  have harcH : ∀ a, Disjoint (r a).arc H := fun a => (hHY.mono_right (harcY a)).symm
  have hQH : ∀ v ∈ upper, Q v ∉ H := fun v hv hvH => disjoint_left.1 hHY hvH (hmaps hv)
  have hcomp : ∀ a, IsCompact ((r a).arc ∪ H) := fun a => isCompact_arc_union hQc c₁ c₂ n₁ n₂ (h.over₁ _ (r a).memL (r a).perp.mem) (h.over₂ _ (r a).memM (r a).perp.mem')
  have hconn : ∀ a, IsPreconnected ((r a).arc ∪ H) := fun a => isPreconnected_arc_union hQc c₁ c₂ n₁ n₂ p₁ p₂ (r a).perp.ne (h.over₁ _ (r a).memL (r a).perp.mem) (h.over₂ _ (r a).memM (r a).perp.mem')
  have harc : ∀ a, IsPreconnected (r a).arc := fun a => (isPreconnected_geod (r a).perp.ne).image _ (hQc.mono fun z hz => hz.1)
  choose e he using hEn
  -- the pieces are off the arcs
  have hEoff : ∀ i a b, Disjoint (E i) (H ∪ ((r a).arc ∪ (r b).arc)) := fun i a b => (hEK i).union_right (((hEY i).mono_right (harcY a)).union_right ((hEY i).mono_right (harcY b)))
  -- if the pair separates, it separates two pieces
  have hsep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ IsPreconnected (H ∪ ((r a).arc ∪ (r b).arc))ᶜ → ∃ p : κ × κ, e p.2 ∉ connectedComponentIn (H ∪ ((r a).arc ∪ (r b).arc))ᶜ (e p.1) := by
    intro a ha b hb hab hnot
    set C := H ∪ ((r a).arc ∪ (r b).arc) with hC
    -- a piece in every component
    have hpiece : ∀ w ∉ C, ∃ i, e i ∈ connectedComponentIn Cᶜ w := by
      intro w hw
      obtain ⟨u, hu, huY⟩ := not_subset.1 (key a b ha hb hab hw)
      have huC := connectedComponentIn_subset _ _ hu
      obtain ⟨i, hi⟩ := (hcov u huY).resolve_left fun h => huC (.inl h)
      exact ⟨i, Plane.subset_of_meets (hE i) (hEoff i a b) ⟨u, hi, hu⟩ (he i)⟩
    by_contra hno
    push Not at hno
    refine hnot ?_
    rcases (Cᶜ).eq_empty_or_nonempty with h0 | ⟨w₀, hw₀⟩
    · rw [h0]; exact isPreconnected_empty
    obtain ⟨i, hi⟩ := hpiece w₀ hw₀
    refine isPreconnected_of_forall (e i) fun w hw => ⟨connectedComponentIn Cᶜ w, connectedComponentIn_subset _ _, ?_, mem_connectedComponentIn hw, isPreconnected_connectedComponentIn⟩
    obtain ⟨j, hj⟩ := hpiece w hw
    rw [connectedComponentIn_eq hj]
    exact hno (j, i)
  -- the colours
  have hcol : ∀ a b, ∃ o : Option (κ × κ), (∀ p, o = some p → e p.2 ∉ connectedComponentIn (H ∪ ((r a).arc ∪ (r b).arc))ᶜ (e p.1)) ∧ (o = none → ¬ ∃ p : κ × κ, e p.2 ∉ connectedComponentIn (H ∪ ((r a).arc ∪ (r b).arc))ᶜ (e p.1)) := by
    intro a b
    by_cases h : ∃ p : κ × κ, e p.2 ∉ connectedComponentIn (H ∪ ((r a).arc ∪ (r b).arc))ᶜ (e p.1)
    · obtain ⟨p, hp⟩ := h
      exact ⟨some p, fun q hq => by rw [← Option.some.inj hq]; exact hp, fun h => absurd h (Option.some_ne_none p)⟩
    · exact ⟨none, fun q hq => absurd hq (Option.some_ne_none q).symm, fun _ => h⟩
  choose c hsome hnone' using hcol
  have hnone : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → c a b = none → IsPreconnected (H ∪ ((r a).arc ∪ (r b).arc))ᶜ := fun a ha b hb hab hp => by
    by_contra hnot
    exact hnone' a b hp (hsep a ha b hb hab hnot)
  refine Graph.card_le_of_no_triangle c _ Finset.univ (by rw [Finset.card_univ, Fintype.card_option, Fintype.card_prod, sq]) s (fun _ _ _ _ _ => Finset.mem_univ _) ?_
  rintro a ha b hb d hd hab had hbd ⟨e1, e2⟩
  -- the three arcs
  set T : Fin 3 → Set ℂ := ![(r a).arc, (r b).arc, (r d).arc] with hT
  have hTall : ∀ (p : Set ℂ → Prop), (∀ a, p (r a).arc) → ∀ i, p (T i) := fun p hp i => by fin_cases i; exacts [hp a, hp b, hp d]
  have hTd : ∀ i j, i ≠ j → Disjoint (T i) (T j) := by
    have h1 := hdis a ha b hb hab
    have h2 := hdis a ha d hd had
    have h3 := hdis b hb d hd hbd
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm
  have u0 : ⋃ i ∈ {i | i ≠ 0}, T i = (r b).arc ∪ (r d).arc := iUnion_ne_zero T
  have u1 : ⋃ i ∈ {i | i ≠ 1}, T i = (r a).arc ∪ (r d).arc := iUnion_ne_one T
  have u2 : ⋃ i ∈ {i | i ≠ 2}, T i = (r a).arc ∪ (r b).arc := iUnion_ne_two T
  rcases hcab : c a b with _ | p
  · refine Plane.exists_separating c₁ c₂ hKK n₁ n₂ (hTall (fun S => IsCompact (S ∪ H)) hcomp) (hTall (fun S => IsPreconnected (S ∪ H)) hconn) (hTall IsPreconnected harc) (hTall Set.Nonempty fun a => (r a).nonempty h n₁ c₁) (hTall (fun S => Disjoint S H) harcH) hTd fun k => ?_
    fin_cases k
    · show IsPreconnected (H ∪ ⋃ i ∈ {i | i ≠ 0}, T i)ᶜ
      rw [u0]; exact hnone b hb d hd hbd (by rw [← e2, hcab])
    · show IsPreconnected (H ∪ ⋃ i ∈ {i | i ≠ 1}, T i)ᶜ
      rw [u1]; exact hnone a ha d hd had (by rw [← e1, hcab])
    · show IsPreconnected (H ∪ ⋃ i ∈ {i | i ≠ 2}, T i)ᶜ
      rw [u2]; exact hnone a ha b hb hab hcab
  · have hone : ∀ i, IsPreconnected (H ∪ T i)ᶜ := by
      intro i
      fin_cases i
      · exact (r a).not_separating hG h c₁ c₂ n₁ n₂ hfull hQH (r b) (hdis a ha b hb hab)
      · exact (r b).not_separating hG h c₁ c₂ n₁ n₂ hfull hQH (r a) (hdis b hb a ha hab.symm)
      · exact (r d).not_separating hG h c₁ c₂ n₁ n₂ hfull hQH (r a) (hdis d hd a ha had.symm)
    have hcl : IsClosed (H ∪ ⋃ i, T i) := by
      have : H ∪ ⋃ i, T i = ⋃ i, (T i ∪ H) := by rw [← iUnion_union, union_comm]
      rw [this]; exact (isCompact_iUnion (hTall (fun S => IsCompact (S ∪ H)) hcomp)).isClosed
    have hoff : ∀ i, e i ∉ H ∪ ⋃ i, T i := by
      rintro i (h1 | h1)
      · exact disjoint_left.1 (hEK i) (he i) h1
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
        exact disjoint_left.1 (hEY i) (he i) (hTall (fun S => S ⊆ Y) harcY j hj)
    obtain ⟨k, hk⟩ := Plane.exists_common hcl (hTall IsPreconnected harc) (hTall (fun S => Disjoint S H) harcH) hTd hone (hoff p.1) (hoff p.2)
    fin_cases k
    · refine hsome b d p (by rw [← e2, hcab]) ?_
      rw [← u0]; exact hk
    · refine hsome a d p (by rw [← e1, hcab]) ?_
      rw [← u1]; exact hk
    · refine hsome a b p hcab ?_
      rw [← u2]; exact hk

end

end MLC.Waves
