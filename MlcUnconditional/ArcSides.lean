import MlcUnconditional.EnclosedHole

/-!
# One arc between two holes does not separate, and three do not separate two points pairwise

For stages 4 and 7 of `docs/plans/bounded_satellites.md`: the number of classes of arcs between two holes. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

Let `H` be the union of the two holes; its complement is connected.

* `exists_touch`, `component_of_not_touch`: a component of the complement of `F ∪ A` that does not come near `A` is a component of the complement of `F`.
* **`isPreconnected_compl_arc`**: the complement of `H` and one perpendicular is connected. In the chart at a hole the ray of argument `π / 4` leads from the upper side of the arc to the lower side.
* **`exists_common`**: let no one of three disjoint arcs separate. Then two points off all of them are not separated by some two of the arcs, for every two points.
* **`exists_separating`**: some two of three disjoint arcs separate. Otherwise the complement of all three together would be a common neighbour of three bridges.
-/

open Set Metric Filter Topology Complex

namespace MLC.Plane

variable {F A D : Set ℂ} {w p q : ℂ}

/-- A component with a point of its closure is connected, and stays in the component. -/
lemma component_closure {z : ℂ} (hz : z ∈ closure (connectedComponentIn Fᶜ w)) (hzF : z ∉ F) (hw : w ∉ F) : z ∈ connectedComponentIn Fᶜ w := by
  have h1 : IsPreconnected (insert z (connectedComponentIn Fᶜ w)) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hz subset_closure)
  exact subset_of_meets h1 (disjoint_left.2 (by rintro u (rfl | hu); exacts [hzF, connectedComponentIn_subset _ _ hu])) ⟨w, mem_insert_of_mem _ (mem_connectedComponentIn hw), mem_connectedComponentIn hw⟩ (mem_insert _ _)

/-- **A component that does not come near `A`** contains every connected set off `F` that it meets. -/
lemma component_of_not_touch (hF : IsClosed (F ∪ A)) (hw : w ∉ F ∪ A) (ht : ¬ (closure (connectedComponentIn (F ∪ A)ᶜ w) ∩ A).Nonempty) {C : Set ℂ} (hC : IsPreconnected C) (hCF : Disjoint C F) (hwC : w ∈ C) : C ⊆ connectedComponentIn (F ∪ A)ᶜ w := by
  refine hC.subset_of_closure_inter_subset hF.isOpen_compl.connectedComponentIn ⟨w, hwC, mem_connectedComponentIn hw⟩ ?_
  rintro z ⟨hz, hzC⟩
  exact component_closure hz (fun h => h.elim (disjoint_left.1 hCF hzC) fun h => ht ⟨z, hz, h⟩) hw

/-- **Three sets that do not separate.** If no one of three disjoint connected sets separates, together with `H`, then for all points `p`, `q` there is one of them such that the other two do not separate `p` from `q`. -/
theorem exists_common {H : Set ℂ} {T : Fin 3 → Set ℂ} (hcl : IsClosed (H ∪ ⋃ i, T i)) (hT : ∀ i, IsPreconnected (T i)) (hTH : ∀ i, Disjoint (T i) H) (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hone : ∀ i, IsPreconnected (H ∪ T i)ᶜ)
    (hp : p ∉ H ∪ ⋃ i, T i) (hq : q ∉ H ∪ ⋃ i, T i) : ∃ k, q ∈ connectedComponentIn (H ∪ ⋃ i ∈ {i | i ≠ k}, T i)ᶜ p := by
  set F := H ∪ ⋃ i, T i with hF
  have hsub : ∀ k, H ∪ ⋃ i ∈ {i | i ≠ k}, T i ⊆ F := fun k => union_subset_union_right _ (iUnion₂_subset fun i _ => subset_iUnion T i)
  by_contra hno
  push Not at hno
  -- if one of them is met by both closures, it joins the two components
  have hboth : ∀ k, ¬ ((closure (connectedComponentIn Fᶜ p) ∩ T k).Nonempty ∧ (closure (connectedComponentIn Fᶜ q) ∩ T k).Nonempty) := by
    rintro k ⟨⟨a, ha, haT⟩, b, hb, hbT⟩
    have h1 : ∀ {u v : ℂ}, v ∈ closure (connectedComponentIn Fᶜ u) → v ∈ T k → IsPreconnected (connectedComponentIn Fᶜ u ∪ T k) := fun {u v} hv hvT => by
      have h2 : IsPreconnected (insert v (connectedComponentIn Fᶜ u)) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hv subset_closure)
      have := h2.union v (mem_insert _ _) hvT (hT k)
      rwa [insert_union, insert_eq_of_mem (mem_union_right _ hvT)] at this
    have h2 := (h1 ha haT).union a (mem_union_right _ haT) (mem_union_right _ haT) (h1 hb hbT)
    have hoff : Disjoint (T k) (H ∪ ⋃ i ∈ {i | i ≠ k}, T i) := (hTH k).union_right (disjoint_iUnion₂_right.2 fun i hi => hdis k i (Ne.symm hi))
    refine hno k (h2.subset_connectedComponentIn (.inl (.inl (mem_connectedComponentIn hp))) ?_ (.inr (.inl (mem_connectedComponentIn hq))))
    rintro z ((hz | hz) | (hz | hz)) hz'
    exacts [connectedComponentIn_subset _ _ hz (hsub k hz'), disjoint_left.1 hoff hz hz', connectedComponentIn_subset _ _ hz (hsub k hz'), disjoint_left.1 hoff hz hz']
  -- every component comes near two of them
  have htwo : ∀ {u v : ℂ}, u ∉ F → v ∉ F → v ∉ connectedComponentIn Fᶜ u → ∀ k, ∃ i, i ≠ k ∧ (closure (connectedComponentIn Fᶜ u) ∩ T i).Nonempty := by
    intro u v hu hv huv k
    by_contra hnone
    push Not at hnone
    have e : F = (H ∪ T k) ∪ ⋃ i ∈ {i | i ≠ k}, T i := by
      ext z; simp only [hF, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro (h | ⟨i, h⟩)
        · exact .inl (.inl h)
        · by_cases hik : i = k
          · subst hik; exact .inl (.inr h)
          · exact .inr ⟨i, hik, h⟩
      · rintro ((h | h) | ⟨i, -, h⟩)
        exacts [.inl h, .inr ⟨k, h⟩, .inr ⟨i, h⟩]
    have hu' := hu; have hv' := hv
    rw [e] at hu' hv'
    refine huv ?_
    have h3 := component_of_not_touch (F := H ∪ T k) (A := ⋃ i ∈ {i | i ≠ k}, T i) (e ▸ hcl) hu' (by
      rw [← e]
      rintro ⟨z, hz, hz'⟩
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
      exact (hnone i hi).subset ⟨hz, hzi⟩) (hone k) disjoint_compl_left (fun h => hu' (.inl h))
    rw [← e] at h3
    exact h3 fun h => hv' (.inl h)
  have hpq : q ∉ connectedComponentIn Fᶜ p := fun h => hno 0 (connectedComponentIn_mono _ (compl_subset_compl.2 (hsub 0)) h)
  have hqp : p ∉ connectedComponentIn Fᶜ q := fun h => hpq (by rw [← connectedComponentIn_eq h]; exact mem_connectedComponentIn hq)
  have h1 := htwo hp hq hpq
  have h2 := htwo hq hp hqp
  obtain ⟨i, -, hi⟩ := h1 0
  obtain ⟨j, hji, hj⟩ := h1 i
  -- the third one
  have hthird : ∀ i j : Fin 3, j ≠ i → ∃ m : Fin 3, ∀ l, l ≠ m → l = i ∨ l = j := by decide
  obtain ⟨m, hm⟩ := hthird i j hji
  obtain ⟨l, hlm, hl⟩ := h2 m
  rcases hm l hlm with rfl | rfl
  exacts [hboth _ ⟨hi, hl⟩, hboth _ ⟨hj, hl⟩]

/-- **Two of three disjoint arcs separate.** -/
theorem exists_separating {K₁ K₂ : Set ℂ} {T : Fin 3 → Set ℂ} (h1 : IsCompact K₁) (h2 : IsCompact K₂) (hKK : Disjoint K₁ K₂) (n1 : K₁.Nonempty) (n2 : K₂.Nonempty) (hTc : ∀ i, IsCompact (T i ∪ (K₁ ∪ K₂))) (hTp : ∀ i, IsPreconnected (T i ∪ (K₁ ∪ K₂)))
    (hT : ∀ i, IsPreconnected (T i)) (hTn : ∀ i, (T i).Nonempty) (hTH : ∀ i, Disjoint (T i) (K₁ ∪ K₂)) (hdis : ∀ i j, i ≠ j → Disjoint (T i) (T j)) (hsep : ∀ k, IsPreconnected (K₁ ∪ K₂ ∪ ⋃ i ∈ {i | i ≠ k}, T i)ᶜ) : False := by
  set H := K₁ ∪ K₂ with hH
  set F := H ∪ ⋃ i, T i with hF
  have hFc : IsCompact F := by
    have : F = ⋃ i, (T i ∪ H) := by rw [← iUnion_union, union_comm]
    rw [this]; exact isCompact_iUnion hTc
  obtain ⟨k, hk⟩ : (Fᶜ).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
    exact noncompact_univ ℂ (h ▸ hFc)
  set D := connectedComponentIn Fᶜ k with hD
  have hkD : k ∈ D := mem_connectedComponentIn hk
  -- it comes near all of them
  have htouch : ∀ j, (closure D ∩ T j).Nonempty := by
    intro j
    by_contra hno
    have e : F = (H ∪ ⋃ i ∈ {i | i ≠ j}, T i) ∪ T j := by
      ext z; simp only [hF, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
      constructor
      · rintro (h | ⟨i, h⟩)
        · exact .inl (.inl h)
        · by_cases hij : i = j
          · subst hij; exact .inr h
          · exact .inl (.inr ⟨i, hij, h⟩)
      · rintro ((h | ⟨i, -, h⟩) | h)
        exacts [.inl h, .inr ⟨i, h⟩, .inr ⟨j, h⟩]
    have hk' := hk
    rw [mem_compl_iff, e] at hk'
    have h3 := component_of_not_touch (e ▸ hFc.isClosed) hk' (by rw [← e]; exact hno) (hsep j) disjoint_compl_left (fun h => hk' (.inl h))
    rw [← e] at h3
    obtain ⟨z, hz⟩ := hTn j
    refine connectedComponentIn_subset _ _ (h3 (show z ∈ (H ∪ ⋃ i ∈ {i | i ≠ j}, T i)ᶜ from ?_)) (.inr (mem_iUnion.2 ⟨j, hz⟩))
    rintro (h | h)
    · exact disjoint_left.1 (hTH j) hz h
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h
      exact disjoint_left.1 (hdis i j hi) hzi hz
  -- so three bridges have a common neighbour
  have hX : ∀ j, ∃ X, IsOpen X ∧ IsPreconnected X ∧ D ∪ T j ⊆ X ∧ Disjoint X (⋃ i ∈ {i : Fin 3 | i ≠ j}, (T i ∪ H)) := by
    intro j
    obtain ⟨v, hv, hvT⟩ := htouch j
    have h3 : IsPreconnected (D ∪ T j) := by
      have h4 : IsPreconnected (insert v D) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset hv subset_closure)
      have := h4.union v (mem_insert _ _) hvT (hT j)
      rwa [insert_union, insert_eq_of_mem (mem_union_right _ hvT)] at this
    refine exists_open_connected h3 (Set.Finite.isClosed_biUnion (toFinite _) fun i _ => (hTc i).isClosed) (disjoint_left.2 ?_)
    rintro z hz hz'
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
    rcases hz with hz | hz
    · exact connectedComponentIn_subset _ _ hz (hzi.elim (fun h => .inr (mem_iUnion.2 ⟨i, h⟩)) .inl)
    · exact hzi.elim (fun h => disjoint_left.1 (hdis i j hi) h hz) (disjoint_left.1 (hTH j) hz)
  choose X hXo hXc hXs hXd using hX
  refine not_three_bridges (E := fun i => T i ∪ H) (k := k) h1 h2 hKK n1 n2 hTc hTp (fun _ => subset_union_right) hXo hXc (fun j => hXs j (.inl hkD)) (fun j z hz => hXs j (.inr (hz.1.resolve_right hz.2))) fun i j hij => ?_
  exact (hXd j).mono_right fun z hz => mem_iUnion₂.2 ⟨i, hij, hz⟩

end MLC.Plane

namespace MLC.Waves

noncomputable section

open PolarChart

variable {Q : ℂ → ℂ} {A B H : Set ℂ} {ρ ρ' : ℝ}

/-- The least dilation. -/
lemma PolarChart.exists_least (h : PolarChart Q A B ρ ρ') : ∃ l, 1 < l ∧ Dil Q l ∧ ∀ l', Dil Q l' → 1 < l' → l ≤ l' := by
  obtain ⟨δ, hδ, hgap⟩ := h.exists_gap
  obtain ⟨l₀, hl₀, hd₀⟩ := h.dil
  set S : Set ℝ := {l | Dil Q l ∧ 1 < l} with hS
  have hne : S.Nonempty := ⟨l₀, hd₀, hl₀⟩
  have hbd : ∀ l ∈ S, 1 ≤ l := fun l hl => hl.2.le
  have hm : 1 ≤ sInf S := le_csInf hne hbd
  obtain ⟨l₁, hl₁, hlt⟩ := exists_lt_of_csInf_lt hne (show sInf S < sInf S * δ by nlinarith)
  refine ⟨l₁, hl₁.2, hl₁.1, fun l hl hl1 => ?_⟩
  by_contra hlt'
  push Not at hlt'
  have h1 := hgap (l₁ * l⁻¹) (hl₁.1.mul hl.inv) (by rw [← div_eq_mul_inv, one_lt_div hl.1]; exact hlt')
  rw [← div_eq_mul_inv, le_div_iff₀ hl.1] at h1
  have h2 : sInf S ≤ l := csInf_le ⟨_, hbd⟩ ⟨hl, hl1⟩
  nlinarith

/-- **One arc between two holes does not separate.** -/
theorem isPreconnected_compl_arc (c : PolarChart Q A B ρ ρ') (hAH : IsClosed (H ∪ A)) (hc : IsPreconnected Hᶜ) (hA : ∀ a ∈ A, ∃ v ∈ upper, ‖v‖ = ρ ∧ Q v = a) (hQ : ∀ v ∈ upper, Q v ∉ H) : IsPreconnected (H ∪ A)ᶜ := by
  obtain ⟨l, hl1, hl, hmin⟩ := c.exists_least
  have hρ := c.pos
  have hlρ : ρ < l * ρ := by nlinarith
  have hπ : (Real.pi / 4) ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  -- the free ray
  have hray : ∀ r ∈ Ioo ρ (l * ρ), Q (pt r (Real.pi / 4)) ∉ H ∪ A := by
    intro r hr h
    have hr0 := hρ.trans hr.1
    have hu := pt_mem hr0 hπ
    rcases h with h | h
    · exact hQ _ hu h
    · obtain ⟨l', hl', e⟩ := c.land _ hu (by
        rw [pt, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_pi_div_four]; positivity) h
      rw [norm_pt hr0] at e
      have h1 : 1 < l' := by by_contra h2; nlinarith [hr.1, not_lt.1 h2]
      nlinarith [hmin l' hl' h1, hr.2]
  obtain ⟨r₁, hr₁⟩ := exists_between hlρ
  set w₀ := Q (pt r₁ (Real.pi / 4)) with hw₀
  have hcQ : ContinuousOn Q upper := c.holo.continuousOn
  have hrayc : ∀ r ∈ Ioo ρ (l * ρ), w₀ ∈ connectedComponentIn (H ∪ A)ᶜ (Q (pt r (Real.pi / 4))) := by
    intro r hr
    have h1 : IsPreconnected ((fun s => Q (pt s (Real.pi / 4))) '' Ioo ρ (l * ρ)) := by
      refine isPreconnected_Ioo.image _ (hcQ.comp ?_ fun s hs => pt_mem (hρ.trans hs.1) hπ)
      exact (continuous_pt.comp (by fun_prop : Continuous fun s : ℝ => (s, Real.pi / 4))).continuousOn
    exact h1.subset_connectedComponentIn ⟨r, hr, rfl⟩ (by rintro _ ⟨s, hs, rfl⟩; exact hray s hs) ⟨r₁, hr₁, rfl⟩
  -- every component contains the ray
  have hall : ∀ w ∈ (H ∪ A)ᶜ, w₀ ∈ connectedComponentIn (H ∪ A)ᶜ w := by
    intro w hw
    set D := connectedComponentIn (H ∪ A)ᶜ w with hD
    have ht : (closure D ∩ A).Nonempty := by
      by_contra hno
      have h1 := Plane.component_of_not_touch hAH hw hno hc disjoint_compl_left (fun h => hw (.inl h))
      have hu := pt_mem hρ hπ
      exact connectedComponentIn_subset _ _ (h1 (hQ _ hu)) (.inr (c.arc _ hu (norm_pt hρ)))
    obtain ⟨a, haD, haA⟩ := ht
    obtain ⟨v, hv, hvρ, rfl⟩ := hA a haA
    -- points over `D` near `v`
    have hfr : ∃ᶠ u in 𝓝 v, Q u ∈ D := by
      intro hev
      have h1 : (𝓝 v).map Q = 𝓝 (Q v) := (((c.holo.analyticOnNhd isOpen_upper) v hv).hasStrictDerivAt).map_nhds_eq (c.ne v hv)
      have h2 : Q '' {u | Q u ∉ D} ∈ 𝓝 (Q v) := by
        rw [← h1]
        refine Filter.mem_map.2 ?_
        filter_upwards [hev] with u hu using ⟨u, hu, rfl⟩
      obtain ⟨_, ⟨u, hu, rfl⟩, huD⟩ := mem_closure_iff_nhds.1 haD _ h2
      exact hu huD
    have harg := arg_mem hv
    have h0 : 0 < min (arg v) (Real.pi / 4) := lt_min harg.1 hπ.1
    have h1 : max (arg v) (Real.pi / 4) < Real.pi := max_lt harg.2 hπ.2
    obtain ⟨α, hα0, hα1⟩ := exists_between h0
    obtain ⟨β, hβ0, hβ1⟩ := exists_between h1
    obtain ⟨ε, hε, hερ, hfree⟩ := c.free_side hα0 hβ1
    set η := min ε (min ((l - 1) * ρ) (ρ - ρ / l)) with hη
    have hl0 : 0 < l := by linarith
    have hη0 : 0 < η := lt_min hε (lt_min (by nlinarith) (by rw [sub_pos, div_lt_iff₀ hl0]; nlinarith))
    have hca : ContinuousAt arg v := continuousAt_arg (.inr (ne_of_gt hv))
    have e1 : ∀ᶠ u in 𝓝 v, |‖u‖ - ρ| < η := by
      have : ContinuousAt (fun u : ℂ => |‖u‖ - ρ|) v := by fun_prop
      exact this.eventually_lt_const (by show |‖v‖ - ρ| < η; rw [hvρ, sub_self, abs_zero]; exact hη0)
    have e2 : ∀ᶠ u in 𝓝 v, arg u ∈ Ioo α β := hca (Ioo_mem_nhds (hα1.trans_le (min_le_left _ _)) ((le_max_left _ _).trans_lt hβ0))
    obtain ⟨u, huD, hu1, hu2⟩ := (hfr.and_eventually (e1.and e2)).exists
    set r := ‖u‖ with hr
    have hr0 : 0 < r := by have := (abs_lt.1 (hu1.trans_le (min_le_left _ _))).1; linarith
    have hup : u = pt r (arg u) := (norm_mul_exp_arg_mul_I u).symm
    have hIcc : ∀ θ ∈ Icc α β, pt r θ ∈ upper := fun θ hθ => pt_mem hr0 ⟨hα0.trans_le hθ.1, hθ.2.trans_lt hβ1⟩
    have hrne : r ≠ ρ := fun e => by
      refine connectedComponentIn_subset _ _ huD (.inr (c.arc u ?_ e))
      rw [hup]; exact hIcc _ (Ioo_subset_Icc_self hu2)
    -- along the half circle to the ray
    have hside : Q (pt r (Real.pi / 4)) ∈ D := by
      have h2 : IsPreconnected ((fun θ => Q (pt r θ)) '' Icc α β) := by
        refine isPreconnected_Icc.image _ (hcQ.comp ?_ hIcc)
        exact (continuous_pt.comp (by fun_prop : Continuous fun θ : ℝ => (r, θ))).continuousOn
      have h3 : (fun θ => Q (pt r θ)) '' Icc α β ⊆ D := Plane.subset_of_meets h2 (disjoint_left.2 (by
        rintro _ ⟨θ, hθ, rfl⟩ (h | h)
        exacts [hQ _ (hIcc θ hθ) h, hfree r (hu1.trans_le (min_le_left _ _)) hrne θ hθ (.inl h)])) ⟨_, ⟨arg u, Ioo_subset_Icc_self hu2, rfl⟩, by
          show Q (pt r (arg u)) ∈ D; rw [← hup]; exact huD⟩
      exact h3 ⟨_, ⟨(hα1.trans_le (min_le_right _ _)).le, ((le_max_right _ _).trans_lt hβ0).le⟩, rfl⟩
    have h4 := abs_lt.1 (hu1.trans_le (min_le_right _ _))
    rcases lt_or_gt_of_ne hrne with hlt | hgt
    · -- the lower side: one dilation up
      have h5 : ρ / l < r := by have := h4.1; have := min_le_right ((l - 1) * ρ) (ρ - ρ / l); linarith
      have h6 : Q (pt (l * r) (Real.pi / 4)) = Q (pt r (Real.pi / 4)) := by
        rw [← hl.2 _ (pt_mem hr0 hπ)]; congr 1; simp only [pt]; push_cast; ring
      have h7 := hrayc (l * r) ⟨by rw [div_lt_iff₀ hl0] at h5; linarith, by nlinarith⟩
      rw [h6] at h7
      rwa [hD, connectedComponentIn_eq hside]
    · have h7 := hrayc r ⟨hgt, by have := h4.2; have := min_le_left ((l - 1) * ρ) (ρ - ρ / l); linarith⟩
      rwa [hD, connectedComponentIn_eq hside]
  refine isPreconnected_of_forall w₀ fun w hw => ⟨connectedComponentIn (H ∪ A)ᶜ w, connectedComponentIn_subset _ _, hall w hw, mem_connectedComponentIn hw, isPreconnected_connectedComponentIn⟩

end

end MLC.Waves
