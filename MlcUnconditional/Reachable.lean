import MlcUnconditional.LogGraphs
import MlcUnconditional.VerticalArc

/-!
# Which holes can be reached from outside

For stage 7 of `docs/plans/bounded_satellites.md`; the vertical arcs of `docs/independent`, Sections 10 and 11. No code of Kurik, no result of Jaswal.

`F` is the union of finitely many holes `K i` and of disjoint embedded perpendiculars between them. The hole `K b` can be *reached* if the outer component of the complement of `F` comes near it.

* `geodPath x y`: the geodesic as a path.
* **`mem_outer_of_noTurn`**: if the logarithm of `z - x₀`, `x₀ ∈ K b`, does not turn along the arcs that do not end at `K b`, for one choice of its branches at the other holes, then `x₀` is in the outer component for the system without `K b` and the arcs at it.
* **`reach_of_outer`**: then `K b` can be reached.
-/

open Set Filter Topology Metric Complex

namespace MLC.Waves

open MLC.Tiles MLC.Foundations

noncomputable section

/-! ### Geodesics as paths -/

/-- The geodesic from `x` to `y` as a path. -/
def geodPath (x y : ℝ) : ℝ → ℂ := fun t => (((x + y) / 2 - (y - x) / 2 * Real.cos (Real.pi * t) : ℝ) : ℂ) + ((|y - x| / 2 * Real.sin (Real.pi * t) : ℝ) : ℂ) * I

variable {x y : ℝ}

lemma continuous_geodPath : Continuous (geodPath x y) := by unfold geodPath; fun_prop

lemma geodPath_re (t : ℝ) : (geodPath x y t).re = (x + y) / 2 - (y - x) / 2 * Real.cos (Real.pi * t) := by simp only [geodPath, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]

lemma geodPath_im (t : ℝ) : (geodPath x y t).im = |y - x| / 2 * Real.sin (Real.pi * t) := by simp only [geodPath, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

lemma geodPath_mem (hxy : x ≠ y) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : geodPath x y t ∈ geod x y := by
  have hpi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [geodPath_im]
    exact mul_pos (half_pos (abs_pos.2 (sub_ne_zero.2 hxy.symm))) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi ht.1) (by nlinarith [ht.2]))
  · rw [geodPath_re, geodPath_im]
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * t)
    have h2 := sq_abs (y - x)
    linear_combination ((y - x) ^ 2 / 4) * h1 + (Real.sin (Real.pi * t) ^ 2 / 4) * h2

lemma injOn_geodPath (hxy : x ≠ y) : InjOn (geodPath x y) (Ioo 0 1) := fun t ht s hs e => by
  have hpi := Real.pi_pos
  have h1 := congrArg re e
  rw [geodPath_re, geodPath_re] at h1
  have h2 : (y - x) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 hxy.symm) two_ne_zero
  have h3 : Real.cos (Real.pi * t) = Real.cos (Real.pi * s) := mul_left_cancel₀ h2 (by linarith)
  exact mul_left_cancel₀ hpi.ne' (Real.injOn_cos ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩ h3)

lemma image_geodPath (hxy : x ≠ y) : geodPath x y '' Ioo 0 1 = geod x y := by
  have hpi := Real.pi_pos
  refine Subset.antisymm (by rintro _ ⟨t, ht, rfl⟩; exact geodPath_mem hxy ht) fun z hz => ?_
  obtain ⟨hz0, hz1⟩ := hz
  have hd : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  set q := ((x + y) / 2 - z.re) / ((y - x) / 2) with hq
  have hre : z.re = (x + y) / 2 - (y - x) / 2 * q := by rw [hq]; field_simp; ring
  have hq2 : (y - x) ^ 2 / 4 * (1 - q ^ 2) = z.im ^ 2 := by
    rw [hre] at hz1
    clear_value q
    linear_combination -hz1
  have hq1 : q ^ 2 < 1 := by
    by_contra h
    have h1 : 0 < z.im ^ 2 := pow_pos hz0 2
    nlinarith [sq_nonneg (y - x), not_lt.1 h]
  have hqI := abs_lt.1 ((sq_lt_one_iff_abs_lt_one q).1 hq1)
  have hc : Real.cos (Real.arccos q) = q := Real.cos_arccos hqI.1.le hqI.2.le
  have ha0 : 0 < Real.arccos q := Real.arccos_pos.2 hqI.2
  have ha1 : Real.arccos q < Real.pi := by
    refine lt_of_le_of_ne (Real.arccos_le_pi q) fun e => ?_
    rw [e, Real.cos_pi] at hc; linarith [hqI.1]
  refine ⟨Real.arccos q / Real.pi, ⟨div_pos ha0 hpi, (div_lt_one hpi).2 ha1⟩, ?_⟩
  have e1 : Real.pi * (Real.arccos q / Real.pi) = Real.arccos q := by field_simp
  apply Complex.ext
  · rw [geodPath_re, e1, hc, hre]
  · rw [geodPath_im, e1]
    have hs := Real.sin_pos_of_pos_of_lt_pi ha0 ha1
    have h1 := Real.sin_sq_add_cos_sq (Real.arccos q)
    rw [hc] at h1
    refine (sq_eq_sq₀ (by positivity) hz0.le).1 ?_
    rw [← hq2]
    have h2 := sq_abs (y - x)
    linear_combination (Real.sin (Real.arccos q) ^ 2 / 4) * h2 + ((y - x) ^ 2 / 4) * h1

lemma geodPath_upper (hxy : x ≠ y) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : geodPath x y t ∈ upper := (geodPath_mem hxy ht).1

lemma tendsto_geodPath_zero (hxy : x ≠ y) : Tendsto (geodPath x y) (𝓝[>] 0) (𝓝[upper] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := (continuous_geodPath (x := x) (y := y)).tendsto 0
    have e : geodPath x y 0 = x := by simp [geodPath]; ring
    rw [e] at this; exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)] with t ht using (geodPath_mem hxy ht).1

lemma rev_geodPath : rev (geodPath x y) = geodPath y x := by
  funext t
  apply Complex.ext
  · show (geodPath x y (1 - t)).re = _
    rw [geodPath_re, geodPath_re, mul_sub, mul_one, Real.cos_pi_sub]; ring
  · show (geodPath x y (1 - t)).im = _
    rw [geodPath_im, geodPath_im, mul_sub, mul_one, Real.sin_pi_sub, abs_sub_comm]

/-- **The image of a geodesic between two holes** is a path between them. -/
theorem isPath_geodPath {Q : ℂ → ℂ} {Y A B : Set ℂ} (hQc : ContinuousOn Q upper) (hQY : MapsTo Q upper Y) (hxy : x ≠ y) (hx : x ∈ limitSet Q A) (hy : y ∈ limitSet Q B) : IsPath Y A B (Q ∘ geodPath x y) := by
  have hA : Tendsto (fun z => infDist (Q z) A) (𝓝[upper] (x : ℂ)) (𝓝 0) := hx
  have hB : Tendsto (fun z => infDist (Q z) B) (𝓝[upper] (y : ℂ)) (𝓝 0) := hy
  have hm : MapsTo (geodPath x y) (Ioo 0 1) upper := fun t ht => geodPath_upper hxy ht
  have h2 : rev (Q ∘ geodPath x y) = Q ∘ geodPath y x := by
    have e : ∀ g : ℝ → ℂ, rev (Q ∘ g) = Q ∘ rev g := fun g => rfl
    rw [e, rev_geodPath]
  have h3 := hB.comp (tendsto_geodPath_zero hxy.symm)
  refine ⟨hQc.comp continuous_geodPath.continuousOn hm, hQY.comp hm, hA.comp (tendsto_geodPath_zero hxy), ?_⟩
  rw [h2]; exact h3

attribute [irreducible] geodPath

/-! ### Systems of arcs -/

variable {α ι : Type*} [Finite α] [Finite ι] {Q : ℂ → ℂ} {K : ι → Set ℂ} {L M : α → Seg} {xs ys : α → ℝ} {h h' : α → ι} {x₀ : ℂ} {ℓ : ℂ → ℂ} {b : ι} {Y : Set ℂ}

/-- The holes and the arcs. -/
def sysSet (Q : ℂ → ℂ) (K : ι → Set ℂ) (xs ys : α → ℝ) : Set ℂ := (⋃ i, K i) ∪ ⋃ a, Q '' geod (xs a) (ys a)

/-- The holes except `K b`, and the arcs that do not end at it. -/
def sysOff (Q : ℂ → ℂ) (K : ι → Set ℂ) (xs ys : α → ℝ) (h h' : α → ι) (b : ι) : Set ℂ := (⋃ i ∈ {i | i ≠ b}, K i) ∪ ⋃ a ∈ {a | h a ≠ b ∧ h' a ≠ b}, Q '' geod (xs a) (ys a)

omit [Finite α] [Finite ι] in
lemma sysOff_subset : sysOff Q K xs ys h h' b ⊆ sysSet Q K xs ys := union_subset_union (iUnion₂_subset fun i _ => subset_iUnion K i) (iUnion₂_subset fun a _ => subset_iUnion (fun a => Q '' geod (xs a) (ys a)) a)

/-- **The outer component from the logarithms.** -/
theorem mem_outer_of_noTurn (hQc : ContinuousOn Q upper) (hQY : MapsTo Q upper Y) (hYb : Bornology.IsBounded Y) (S : ArcSystem Q K L M xs ys h h') (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hKY : ∀ i, Disjoint (K i) Y)
    (hℓ : LogBranch x₀ (⋃ i ∈ {i | i ≠ b}, K i) ℓ) (hn : ∀ a, h a ≠ b → h' a ≠ b → NoTurn x₀ ℓ ℓ (Q ∘ geodPath (xs a) (ys a))) : IsCompact (sysOff Q K xs ys h h' b) ∧ x₀ ∈ outer (sysOff Q K xs ys h h' b) := by
  classical
  have hsub : ∀ i, i ≠ b → LogBranch x₀ (K i) ℓ := fun i hi => by
    obtain ⟨O, o1, o2, o3⟩ := hℓ.near
    exact ⟨O, o1, (subset_biUnion_of_mem (u := K) (show i ∈ {i | i ≠ b} from hi)).trans o2, o3⟩
  choose! lam l1 l2 l3 l4 using hn
  have hne : ∀ a, xs a ≠ ys a := fun a => (S.perp a).ne
  have hpath : ∀ a, IsPath Y (K (h a)) (K (h' a)) (Q ∘ geodPath (xs a) (ys a)) := fun a => isPath_geodPath hQc hQY (hne a) (S.first a) (S.second a)
  -- the graph
  set V := ⋃ i ∈ {i | i ≠ b}, K i with hV
  have hVc : IsCompact V := (toFinite _).isCompact_biUnion fun i _ => hK i
  set G₀ : Set (ℂ × ℂ) := (fun z => (z, ℓ z)) '' V with hG₀
  set G₁ : α → Set (ℂ × ℂ) := fun a => (fun t => ((Q ∘ geodPath (xs a) (ys a)) t, lam a t)) '' Ioo 0 1 with hG₁
  set G := G₀ ∪ ⋃ a ∈ {a | h a ≠ b ∧ h' a ≠ b}, G₁ a with hG
  have hG₀c : IsCompact G₀ := by
    obtain ⟨O, -, o2, o3, -⟩ := hℓ.near
    exact hVc.image_of_continuousOn (continuousOn_id.prodMk (o3.mono o2))
  have hGc : IsCompact G := by
    have e : G = G₀ ∪ ⋃ a ∈ {a | h a ≠ b ∧ h' a ≠ b}, (G₁ a ∪ (fun z => (z, ℓ z)) '' (K (h a) ∪ K (h' a))) := by
      refine Subset.antisymm (union_subset_union_right _ (iUnion₂_mono fun a _ => subset_union_left)) (union_subset subset_union_left (iUnion₂_subset fun a ha => union_subset ((subset_biUnion_of_mem (u := G₁) ha).trans subset_union_right) ?_))
      exact (image_mono (union_subset (subset_biUnion_of_mem (u := K) (show h a ∈ {i | i ≠ b} from ha.1)) (subset_biUnion_of_mem (u := K) (show h' a ∈ {i | i ≠ b} from ha.2)))).trans subset_union_left
    rw [e]
    exact hG₀c.union ((toFinite _).isCompact_biUnion fun a ha => isCompact_graph (hK _) (hKn _) (hK _) (hKn _) (hsub _ ha.1) (hsub _ ha.2) hYb (hpath a) (l1 a ha.1 ha.2) (l3 a ha.1 ha.2) (l4 a ha.1 ha.2))
  have himg : Prod.fst '' G = sysOff Q K xs ys h h' b := by
    rw [hG, image_union, image_iUnion₂, sysOff]
    congr 1
    · rw [hG₀, image_image]; exact image_id' V
    · refine iUnion₂_congr fun a _ => ?_
      rw [hG₁, image_image]
      show (Q ∘ geodPath (xs a) (ys a)) '' Ioo 0 1 = _
      rw [image_comp, image_geodPath (hne a)]
  have hoff : ∀ a, ∀ t ∈ Ioo (0 : ℝ) 1, (Q ∘ geodPath (xs a) (ys a)) t ∉ V := fun a t ht hm => by
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 hm
    exact disjoint_left.1 (hKY i) hi ((hpath a).maps ht)
  have hinj : InjOn Prod.fst G := by
    rintro _ hp _ hq e
    rcases hp with ⟨z, hz, rfl⟩ | hp <;> rcases hq with ⟨w, hw, rfl⟩ | hq
    · have e' : z = w := e
      rw [e']
    · obtain ⟨a, -, t, ht, rfl⟩ := mem_iUnion₂.1 hq
      have e' : z = (Q ∘ geodPath (xs a) (ys a)) t := e
      exact absurd (e' ▸ hz) (hoff a t ht)
    · obtain ⟨a, -, t, ht, rfl⟩ := mem_iUnion₂.1 hp
      have e' : (Q ∘ geodPath (xs a) (ys a)) t = w := e
      exact absurd (e' ▸ hw) (hoff a t ht)
    · obtain ⟨a, -, t, ht, rfl⟩ := mem_iUnion₂.1 hp
      obtain ⟨a', -, t', ht', rfl⟩ := mem_iUnion₂.1 hq
      have e' : Q (geodPath (xs a) (ys a) t) = Q (geodPath (xs a') (ys a') t') := e
      have m1 := geodPath_mem (hne a) ht
      have m2 := geodPath_mem (hne a') ht'
      by_cases haa : a = a'
      · subst haa
        have := injOn_geodPath (hne a) ht ht' (S.inj a m1 m2 e')
        rw [this]
      · exact absurd ⟨_, m2, e'.symm⟩ (disjoint_left.1 (S.disj a a' haa) ⟨_, m1, rfl⟩)
  have he : ∀ q ∈ G, exp q.2 = q.1 - x₀ := by
    rintro _ (⟨z, hz, rfl⟩ | hq)
    · obtain ⟨O, -, o2, -, o4⟩ := hℓ.near; exact o4 z (o2 hz)
    · obtain ⟨a, ha, t, ht, rfl⟩ := mem_iUnion₂.1 hq; exact l2 a ha.1 ha.2 t ht
  have h1 := mem_outer_of_graph hGc hinj he
  rw [himg] at h1
  exact ⟨himg ▸ hGc.image continuous_fst, h1⟩

/-- **A hole in the outer component of the rest can be reached.** -/
theorem reach_of_outer (hQ : DifferentiableOn ℂ Q upper) (hd : ∀ v ∈ upper, deriv Q v ≠ 0) (hQY : MapsTo Q upper Y) (S : ArcSystem Q K L M xs ys h h') (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hKc : ∀ i, IsPreconnected (K i)) (hKY : ∀ i, Disjoint (K i) Y) (hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hc : IsCompact (sysOff Q K xs ys h h' b)) (hx : x₀ ∈ K b) (h0 : x₀ ∈ outer (sysOff Q K xs ys h h' b)) : (closure (outer (sysSet Q K xs ys)) ∩ K b).Nonempty := by
  have hF : IsCompact (sysSet Q K xs ys) := S.isCompact hQ hK hKn
  have hQK : ∀ v ∈ upper, ∀ i, Q v ∉ K i := fun v hv i hi => disjoint_left.1 (hKY i) hi (hQY hv)
  by_contra hno
  set U := outer (sysSet Q K xs ys) with hU
  set V := outer (sysOff Q K xs ys h h' b) with hV
  have hUV : U ⊆ V := outer_anti sysOff_subset
  obtain ⟨w, hw⟩ := outer_nonempty hF
  -- `K b` is in `V`
  have hKV : K b ⊆ V := by
    have h1 : K b ⊆ (sysOff Q K xs ys h h' b)ᶜ := by
      rintro z hz (h2 | h2)
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h2; exact disjoint_left.1 (hKd i b hi) hzi hz
      · obtain ⟨a, -, v, hv, rfl⟩ := mem_iUnion₂.1 h2; exact hQK v hv.1 b hz
    rw [hV, ← outer_eq hc h0]; exact (hKc b).subset_connectedComponentIn hx h1
  -- `U` is closed in `V`
  have hcl : closure U ∩ V ⊆ U := by
    rintro z ⟨hz, hzV⟩
    by_cases hzF : z ∈ sysSet Q K xs ys
    · exfalso
      rcases hzF with h1 | h1
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
        by_cases hib : i = b
        · subst hib; exact hno ⟨z, hz, hi⟩
        · exact hzV.1 (.inl (mem_iUnion₂.2 ⟨i, hib, hi⟩))
      · obtain ⟨a, ha⟩ := mem_iUnion.1 h1
        have h2 := S.near_ends (w := w) hQ hd hK hKn hQK a (by
          have e : connectedComponentIn (sysSet Q K xs ys)ᶜ w = U := outer_eq hF hw
          change (closure (connectedComponentIn (sysSet Q K xs ys)ᶜ w) ∩ _).Nonempty
          rw [e]; exact ⟨z, hz, ha⟩)
        change (closure (connectedComponentIn (sysSet Q K xs ys)ᶜ w) ∩ _).Nonempty ∧ (closure (connectedComponentIn (sysSet Q K xs ys)ᶜ w) ∩ _).Nonempty at h2
        rw [outer_eq hF hw] at h2
        by_cases h3 : h a = b
        · rw [h3] at h2; exact hno h2.1
        by_cases h4 : h' a = b
        · rw [h4] at h2; exact hno h2.2
        exact hzV.1 (.inr (mem_iUnion₂.2 ⟨a, ⟨h3, h4⟩, ha⟩))
    · -- a point of the closure off `F` is in the component
      have h1 : connectedComponentIn (sysSet Q K xs ys)ᶜ z ∈ 𝓝 z := hF.isClosed.isOpen_compl.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzF)
      obtain ⟨u, hu1, hu2⟩ := mem_closure_iff_nhds.1 hz _ h1
      rw [hU, ← outer_eq hF hu2, ← connectedComponentIn_eq hu1]
      exact mem_connectedComponentIn hzF
  -- so it is all of `V`, and contains `K b`
  have hVU : V ⊆ U := by
    refine (isPreconnected_outer hc).subset_of_closure_inter_subset (isOpen_outer hF) ⟨w, hUV hw, hw⟩ hcl
  exact outer_subset _ (hVU (hKV hx)) (.inl (mem_iUnion.2 ⟨b, hx⟩))

end

end MLC.Waves
