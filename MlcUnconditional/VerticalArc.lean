import MlcUnconditional.EnclosedHole

/-!
# From outside one reaches a hole without crossing the arcs

For stage 7 of `docs/plans/bounded_satellites.md`: the first step of the alignment, after J. Kahn, *A priori bounds for some infinitely renormalizable quadratics: I*, [math/0609045](https://arxiv.org/abs/math/0609045), Lemma 5.4. No code of Kurik, no result of Jaswal.

Let `F` be a compact set in the plane that consists of holes and of disjoint embedded perpendiculars between them.

* **`near_hole`**: if a component of the complement of `F` comes near an inner point of a perpendicular, then it comes near the hole at its end. One follows the arc: next to a compact part of it there is a free strip on each side.
* **`exists_near_hole`**: so every component of the complement of `F` comes near a hole. In particular the unbounded one does: some hole can be reached from outside without crossing the arcs.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

open PolarChart

variable {L M : Seg} {x y : ℝ} {Q : ℂ → ℂ} {F K₁ : Set ℂ} {w : ℂ}

/-- **Along an arc to the hole.** -/
theorem near_hole (hQ : DifferentiableOn ℂ Q upper) (hd : ∀ v ∈ upper, deriv Q v ≠ 0) (hp : Perp L M x y) (hK₁ : IsCompact K₁) (n₁ : K₁.Nonempty) (hx : x ∈ limitSet Q K₁)
    (hiso : ∀ v ∈ geod x y, ∀ᶠ u in 𝓝 v, u ∈ upper → Q u ∈ F → u ∈ geod x y) (hAF : Q '' geod x y ⊆ F) (ht : (closure (connectedComponentIn Fᶜ w) ∩ Q '' geod x y).Nonempty) :
    (closure (connectedComponentIn Fᶜ w) ∩ K₁).Nonempty := by
  set D := connectedComponentIn Fᶜ w with hD
  set ρ := markRadius L x with hρd
  have hρ : 0 < ρ := markRadius_pos hp.mem
  set q : ℂ → ℂ := Q ∘ (toMark L).onPlane with hq
  have hμu : ∀ {v : ℂ}, v ∈ upper → (toMark L).onPlane v ∈ upper := fun hv => Moebius.onPlane_im hv
  have hμc : ContinuousOn (toMark L).onPlane upper := continuousOn_onPlane _
  have hqc : ContinuousOn q upper := hQ.continuousOn.comp hμc fun v hv => hμu hv
  -- points over `F` near the half circle are on it
  have hiso' : ∀ v ∈ upper, ‖v‖ = ρ → ∀ᶠ u in 𝓝 v, u ∈ upper → q u ∈ F → ‖u‖ = ρ := by
    intro v hv hvρ
    have h1 := (hμc.continuousAt (isOpen_upper.mem_nhds hv)).eventually (hiso _ ((norm_perp hp hv).1 hvρ))
    filter_upwards [h1] with u hu huu huF using (norm_perp hp huu).2 (hu (hμu huu) huF)
  -- a point over the arc, and points over `D` near it
  obtain ⟨_, haD, z, hz, rfl⟩ := ht
  have hzu : z ∈ upper := hz.1
  have hfr : ∃ᶠ u in 𝓝 z, u ∈ upper ∧ Q u ∈ D := by
    intro hev
    have h1 : (𝓝 z).map Q = 𝓝 (Q z) := (((hQ.analyticOnNhd isOpen_upper) z hzu).hasStrictDerivAt).map_nhds_eq (hd z hzu)
    have h2 : Q '' {u | u ∈ upper ∧ Q u ∉ D} ∈ 𝓝 (Q z) := by
      rw [← h1]
      refine Filter.mem_map.2 ?_
      filter_upwards [hev, isOpen_upper.mem_nhds hzu] with u hu huu
      exact ⟨u, ⟨huu, fun h => hu ⟨huu, h⟩⟩, rfl⟩
    obtain ⟨_, ⟨u, hu, rfl⟩, huD⟩ := mem_closure_iff_nhds.1 haD _ h2
    exact hu.2 huD
  set v := (toMark L).inv.onPlane z with hv
  have hvu : v ∈ upper := Moebius.onPlane_im hzu
  have hvρ : ‖v‖ = ρ := (norm_perp hp hvu).2 (by rw [toMark_right hzu]; exact hz)
  have hfr' : ∃ᶠ u in 𝓝 v, u ∈ upper ∧ q u ∈ D := by
    have h1 : Tendsto (toMark L).inv.onPlane (𝓝 z) (𝓝 v) := (continuousOn_onPlane _).continuousAt (isOpen_upper.mem_nhds hzu)
    exact h1.frequently (hfr.mono fun u hu => ⟨Moebius.onPlane_im hu.1, by rw [hq, Function.comp_apply, toMark_right hu.1]; exact hu.2⟩)
  -- for every small angle there is a point over `D` with this angle, as near to the end as we want
  have hfollow : ∀ η > 0, ∃ u ∈ upper, ‖u - ρ‖ < η ∧ q u ∈ D := by
    intro η hη
    have harg := arg_mem hvu
    -- a small angle
    have hc0 : ContinuousAt (fun p : ℝ × ℝ => ‖pt p.1 p.2 - ρ‖) (ρ, 0) := ((continuous_pt.sub continuous_const).norm : Continuous fun p : ℝ × ℝ => ‖pt p.1 p.2 - ρ‖).continuousAt
    have h0 : ∀ᶠ p in 𝓝 ((ρ, 0) : ℝ × ℝ), ‖pt p.1 p.2 - ρ‖ < η := hc0.eventually_lt_const (by simpa [pt] using hη)
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 h0
    set α := min (ε₀ / 2) (arg v / 2) with hα
    have hα0 : 0 < α := lt_min (by linarith) (by linarith [harg.1])
    have hαv : α < arg v := (min_le_right _ _).trans_lt (by linarith [harg.1])
    obtain ⟨β, hβ0, hβ1⟩ := exists_between harg.2
    -- the free strips
    have hstrip : ∀ᶠ r in 𝓝 ρ, ∀ θ ∈ Icc α β, pt r θ ∈ upper → q (pt r θ) ∈ F → ‖pt r θ‖ = ρ := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
      have hθ' : θ ∈ Ioo 0 Real.pi := ⟨hα0.trans_le hθ.1, hθ.2.trans_lt hβ1⟩
      exact (continuous_pt.continuousAt (x := (ρ, θ))).eventually (hiso' _ (pt_mem hρ hθ') (norm_pt hρ))
    obtain ⟨ε₁, hε₁, hfree⟩ := Metric.eventually_nhds_iff_ball.1 hstrip
    have e1 : ∀ᶠ u in 𝓝 v, ‖u‖ ∈ ball ρ (min ε₁ (min ε₀ ρ)) := by
      have : ContinuousAt (fun u : ℂ => ‖u‖) v := by fun_prop
      exact this (by show ball ρ _ ∈ 𝓝 ‖v‖; rw [hvρ]; exact ball_mem_nhds _ (lt_min hε₁ (lt_min hε₀ hρ)))
    have e2 : ∀ᶠ u in 𝓝 v, arg u ∈ Ioo α β := (continuousAt_arg (.inr (ne_of_gt hvu))) (Ioo_mem_nhds hαv hβ0)
    obtain ⟨u, ⟨huu, huD⟩, hu1, hu2⟩ := (hfr'.and_eventually (e1.and e2)).exists
    set r := ‖u‖ with hr
    have hd1 := lt_min_iff.1 (mem_ball.1 hu1)
    have hd2 := lt_min_iff.1 hd1.2
    have hr0 : 0 < r := by have := (abs_lt.1 (by simpa [Real.dist_eq] using hd2.2 : |r - ρ| < ρ)).1; linarith
    have hup : u = pt r (arg u) := (norm_mul_exp_arg_mul_I u).symm
    have hrne : r ≠ ρ := fun e => by
      refine connectedComponentIn_subset _ _ huD (hAF ⟨_, ?_, rfl⟩)
      exact (norm_perp hp huu).1 e
    have hIcc : ∀ θ ∈ Icc α β, pt r θ ∈ upper := fun θ hθ => pt_mem hr0 ⟨hα0.trans_le hθ.1, hθ.2.trans_lt hβ1⟩
    have h2 : IsPreconnected ((fun θ => q (pt r θ)) '' Icc α β) := by
      refine isPreconnected_Icc.image _ (hqc.comp ?_ hIcc)
      exact (continuous_pt.comp (by fun_prop : Continuous fun θ : ℝ => (r, θ))).continuousOn
    have h3 : (fun θ => q (pt r θ)) '' Icc α β ⊆ D := Plane.subset_of_meets h2 (disjoint_left.2 (by
      rintro _ ⟨θ, hθ, rfl⟩ h
      exact hrne (by rw [← norm_pt (θ := θ) hr0]; exact hfree r hd1.1 θ hθ (hIcc θ hθ) h))) ⟨_, ⟨arg u, Ioo_subset_Icc_self hu2, rfl⟩, by
        show q (pt r (arg u)) ∈ D; rw [← hup]; exact huD⟩
    have hαI : α ∈ Icc α β := ⟨le_rfl, (hαv.trans hβ0).le⟩
    refine ⟨pt r α, hIcc α hαI, hball (r, α) ?_, h3 ⟨α, hαI, rfl⟩⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨hd2.1, ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hα0]
    exact (min_le_left _ _).trans_lt (by linarith)
  -- the points tend to the end of the arc, so their images tend to the hole
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose u huu hun huD using fun n : ℕ => hfollow _ (hpos n)
  have hlim : Tendsto u atTop (𝓝 (ρ : ℂ)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hun n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨a1, a2, -, -⟩ := hp.ends
  have h1 : Tendsto (fun n => (toMark L).onPlane (u n)) atTop (𝓝[upper] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => hμu (huu n)⟩
    have h2 := (Moebius.continuousAt_onPlane a1).tendsto.comp hlim
    rwa [Moebius.onPlane_ofReal, a2] at h2
  obtain ⟨k, hk, φ, -, h2⟩ := exists_limit_in hK₁ n₁ ((show Tendsto _ _ _ from hx).comp h1)
  exact ⟨k, mem_closure_of_tendsto h2 (.of_forall fun n => huD _), hk⟩

/-- A system of disjoint embedded perpendiculars; the arc `a` starts at the hole `K (h a)`. -/
structure ArcSystem {α ι : Type*} (Q : ℂ → ℂ) (K : ι → Set ℂ) (L M : α → Seg) (x y : α → ℝ) (h h' : α → ι) : Prop where
  perp : ∀ a, Perp (L a) (M a) (x a) (y a)
  inj : ∀ a, InjOn Q (geod (x a) (y a))
  disj : ∀ a b, a ≠ b → Disjoint (Q '' geod (x a) (y a)) (Q '' geod (x b) (y b))
  first : ∀ a, x a ∈ limitSet Q (K (h a))
  second : ∀ a, y a ∈ limitSet Q (K (h' a))

/-- **A component that comes near an arc comes near the holes at both ends.** -/
theorem ArcSystem.near_ends {α ι : Type*} [Finite α] [Finite ι] {K : ι → Set ℂ} {L M : α → Seg} {x y : α → ℝ} {h h' : α → ι} (hQ : DifferentiableOn ℂ Q upper) (hd : ∀ v ∈ upper, deriv Q v ≠ 0) (S : ArcSystem Q K L M x y h h')
    (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hQK : ∀ v ∈ upper, ∀ i, Q v ∉ K i) (a : α) (ha : (closure (connectedComponentIn ((⋃ i, K i) ∪ ⋃ a, Q '' geod (x a) (y a))ᶜ w) ∩ Q '' geod (x a) (y a)).Nonempty) :
    (closure (connectedComponentIn ((⋃ i, K i) ∪ ⋃ a, Q '' geod (x a) (y a))ᶜ w) ∩ K (h a)).Nonempty ∧ (closure (connectedComponentIn ((⋃ i, K i) ∪ ⋃ a, Q '' geod (x a) (y a))ᶜ w) ∩ K (h' a)).Nonempty := by
  set H := ⋃ i, K i with hH
  set F := H ∪ ⋃ a, Q '' geod (x a) (y a) with hF
  have hQc := hQ.continuousOn
  have hHc : IsCompact H := isCompact_iUnion hK
  have harc : ∀ a, IsCompact (Q '' geod (x a) (y a) ∪ (K (h a) ∪ K (h' a))) := fun a => isCompact_arc_union hQc (hK _) (hK _) (hKn _) (hKn _) (S.first a) (S.second a)
  have hFc : IsCompact F := by
    have : F = H ∪ ⋃ a, (Q '' geod (x a) (y a) ∪ (K (h a) ∪ K (h' a))) := by
      refine Subset.antisymm (union_subset_union_right _ (iUnion_mono fun a => subset_union_left)) (union_subset subset_union_left (iUnion_subset fun a => union_subset ?_ ?_))
      · exact (subset_iUnion (fun a => Q '' geod (x a) (y a)) a).trans subset_union_right
      · exact (union_subset (subset_iUnion K _) (subset_iUnion K _)).trans subset_union_left
    rw [this]; exact hHc.union (isCompact_iUnion harc)
  -- the other parts of `F` stay away from the arc
  have hiso : ∀ v ∈ geod (x a) (y a), ∀ᶠ u in 𝓝 v, u ∈ upper → Q u ∈ F → u ∈ geod (x a) (y a) := by
    intro v hv
    have hQv : ContinuousAt Q v := hQc.continuousAt (isOpen_upper.mem_nhds hv.1)
    have hself : ∀ᶠ u in 𝓝 v, u ∈ upper → Q u ∈ Q '' geod (x a) (y a) → u ∈ geod (x a) (y a) := by
      -- the second arc is empty here
      have he : geod (x a) (x a) = ∅ := eq_empty_of_forall_notMem fun u hu => by
        have h1 : 0 < u.im := hu.1
        have h2 := hu.2
        nlinarith [mul_self_nonneg (u.re - x a), pow_pos h1 2]
      have hpos : ∀ i, 0 < infDist (Q v) (K i) := fun i => ((hK i).isClosed.notMem_iff_infDist_pos (hKn i)).1 (hQK v hv.1 i)
      have h1 := eventually_perp hQ hd (x₂ := x a) (y₂ := x a) (S.inj a) (by rw [he, image_empty]; exact disjoint_empty _) hv (by
        rintro e (rfl | rfl | rfl | rfl)
        exacts [⟨_, S.first a, hpos _⟩, ⟨_, S.second a, hpos _⟩, ⟨_, S.first a, hpos _⟩, ⟨_, S.first a, hpos _⟩])
      filter_upwards [h1] with u hu huu huA using hu huu (.inl huA)
    have hother : ∀ᶠ u in 𝓝 v, Q u ∉ H ∪ ⋃ b ∈ {b | b ≠ a}, (Q '' geod (x b) (y b) ∪ (K (h b) ∪ K (h' b))) := by
      refine hQv.eventually ((hHc.isClosed.union (Set.Finite.isClosed_biUnion (toFinite _) fun b _ => (harc b).isClosed)).isOpen_compl.mem_nhds ?_)
      rintro (h1 | h1)
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h1; exact hQK v hv.1 i hi
      · obtain ⟨b, hb, h1 | h1 | h1⟩ := mem_iUnion₂.1 h1
        · exact disjoint_left.1 (S.disj b a hb) h1 ⟨v, hv, rfl⟩
        · exact hQK v hv.1 _ h1
        · exact hQK v hv.1 _ h1
    filter_upwards [hself, hother] with u h1 h2 huu huF
    rcases huF with h3 | h3
    · exact absurd (.inl h3) h2
    · obtain ⟨b, hb⟩ := mem_iUnion.1 h3
      by_cases hba : b = a
      · subst hba; exact h1 huu hb
      · exact absurd (.inr (mem_iUnion₂.2 ⟨b, hba, .inl hb⟩)) h2
  have hsub : Q '' geod (x a) (y a) ⊆ F := (subset_iUnion (fun a => Q '' geod (x a) (y a)) a).trans subset_union_right
  refine ⟨near_hole hQ hd (S.perp a) (hK _) (hKn _) (S.first a) hiso hsub ha, ?_⟩
  refine near_hole hQ hd (S.perp a).symm (hK _) (hKn _) (S.second a) ?_ (by rw [geod_symm]; exact hsub) (by rw [geod_symm]; exact ha)
  rw [geod_symm]; exact hiso

lemma ArcSystem.isCompact {α ι : Type*} [Finite α] [Finite ι] {K : ι → Set ℂ} {L M : α → Seg} {x y : α → ℝ} {h h' : α → ι} (hQ : DifferentiableOn ℂ Q upper) (S : ArcSystem Q K L M x y h h') (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) : IsCompact ((⋃ i, K i) ∪ ⋃ a, Q '' geod (x a) (y a)) := by
  set H := ⋃ i, K i with hH
  set F := H ∪ ⋃ a, Q '' geod (x a) (y a) with hF
  have hQc := hQ.continuousOn
  have hHc : IsCompact H := isCompact_iUnion hK
  have harc : ∀ a, IsCompact (Q '' geod (x a) (y a) ∪ (K (h a) ∪ K (h' a))) := fun a => isCompact_arc_union hQc (hK _) (hK _) (hKn _) (hKn _) (S.first a) (S.second a)
  have hFc : IsCompact F := by
    have : F = H ∪ ⋃ a, (Q '' geod (x a) (y a) ∪ (K (h a) ∪ K (h' a))) := by
      refine Subset.antisymm (union_subset_union_right _ (iUnion_mono fun a => subset_union_left)) (union_subset subset_union_left (iUnion_subset fun a => union_subset ?_ ?_))
      · exact (subset_iUnion (fun a => Q '' geod (x a) (y a)) a).trans subset_union_right
      · exact (union_subset (subset_iUnion K _) (subset_iUnion K _)).trans subset_union_left
    rw [this]; exact hHc.union (isCompact_iUnion harc)
  exact hFc

/-- **Every component comes near a hole**, in particular the one outside. -/
theorem exists_near_hole {α ι : Type*} [Finite α] [Finite ι] {K : ι → Set ℂ} {L M : α → Seg} {x y : α → ℝ} {h h' : α → ι} (hQ : DifferentiableOn ℂ Q upper) (hd : ∀ v ∈ upper, deriv Q v ≠ 0) (S : ArcSystem Q K L M x y h h')
    (hK : ∀ i, IsCompact (K i)) (hKn : ∀ i, (K i).Nonempty) (hQK : ∀ v ∈ upper, ∀ i, Q v ∉ K i) (i₁ : ι) (hw : w ∉ (⋃ i, K i) ∪ ⋃ a, Q '' geod (x a) (y a)) :
    ∃ i, (closure (connectedComponentIn ((⋃ i, K i) ∪ ⋃ a, Q '' geod (x a) (y a))ᶜ w) ∩ K i).Nonempty := by
  set H := ⋃ i, K i with hH
  set F := H ∪ ⋃ a, Q '' geod (x a) (y a) with hF
  have hQc := hQ.continuousOn
  have hHc : IsCompact H := isCompact_iUnion hK
  have harc : ∀ a, IsCompact (Q '' geod (x a) (y a) ∪ (K (h a) ∪ K (h' a))) := fun a => isCompact_arc_union hQc (hK _) (hK _) (hKn _) (hKn _) (S.first a) (S.second a)
  have hFc : IsCompact F := by
    have : F = H ∪ ⋃ a, (Q '' geod (x a) (y a) ∪ (K (h a) ∪ K (h' a))) := by
      refine Subset.antisymm (union_subset_union_right _ (iUnion_mono fun a => subset_union_left)) (union_subset subset_union_left (iUnion_subset fun a => union_subset ?_ ?_))
      · exact (subset_iUnion (fun a => Q '' geod (x a) (y a)) a).trans subset_union_right
      · exact (union_subset (subset_iUnion K _) (subset_iUnion K _)).trans subset_union_left
    rw [this]; exact hHc.union (isCompact_iUnion harc)
  by_contra hno
  push Not at hno
  set D := connectedComponentIn Fᶜ w with hD
  have hwD : w ∈ D := mem_connectedComponentIn hw
  have hDo : IsOpen D := hFc.isClosed.isOpen_compl.connectedComponentIn
  -- it comes near `F`, so near an arc
  have htouch : (closure D ∩ F).Nonempty := by
    by_contra hn
    have h1 : closure D ⊆ D := Plane.subset_of_meets isPreconnected_connectedComponentIn.closure (disjoint_left.2 fun z hz hz' => hn ⟨z, hz, hz'⟩) ⟨w, subset_closure hwD, hwD⟩
    have h3 : D = univ := IsClopen.eq_univ ⟨closure_subset_iff_isClosed.1 h1, hDo⟩ ⟨w, hwD⟩
    obtain ⟨z, hz⟩ := hKn i₁
    exact connectedComponentIn_subset _ _ (h3 ▸ mem_univ z : z ∈ D) (.inl (mem_iUnion.2 ⟨i₁, hz⟩))
  obtain ⟨z, hz, hzF⟩ := htouch
  rcases hzF with hzH | hzA
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hzH
    exact (hno i).subset ⟨hz, hi⟩
  obtain ⟨a, ha⟩ := mem_iUnion.1 hzA
  exact (hno (h a)).subset (S.near_ends hQ hd hK hKn hQK a ⟨z, hz, ha⟩).1.some_mem

end

end MLC.Waves
