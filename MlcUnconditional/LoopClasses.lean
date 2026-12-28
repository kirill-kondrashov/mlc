import MlcUnconditional.ArcCollars

/-!
# Two arcs with a simply connected region between them belong to one class

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

`HoleBetween.lean` treats arcs between two different holes. Here the ends may be at one hole, so this covers the arcs from a hole to itself.

* `depth_symm`: seen from the other end the two sides of a perpendicular are exchanged.
* `pull_into`: a ray through the region that ends on a translate of the second arc is moved back into its collar.
* **`moves_of_region`**: if a simply connected region `D` lies on one side of each of two disjoint embedded perpendiculars, then a deck transformation moves the marks of one onto the marks of the other.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

open PolarChart

variable {L M L' M' : Seg} {x y x' y' σ s : ℝ} {Q : ℂ → ℂ} {D S : Set ℂ} {𝓛 : Set Seg}

/-- **From the other end the sides are exchanged.** -/
lemma depth_symm (hσ : σ * σ = 1) (hp : Perp L M x y) {u : ℂ} (hu : u ∈ upper) (h : 0 < depth L x σ u) : 0 < depth M y (-σ) u := by
  obtain ⟨a1, a2, a3, a4⟩ := hp.ends
  obtain ⟨b1, b2, b3, b4⟩ := hp.symm.ends
  obtain ⟨s1, s1'⟩ := Moebius.comp_step (m := (toMark M).inv) (g := toMark L) ⟨a1, a2⟩ (Moebius.inv_step ⟨b3, b4⟩)
  obtain ⟨s2, s2'⟩ := Moebius.comp_step (m := (toMark M).inv) (g := toMark L) ⟨a3, a4⟩ (Moebius.inv_step ⟨b1, b2⟩)
  have hv : (toMark L).inv.onPlane u ∈ upper := Moebius.onPlane_im hu
  have hv' : (toMark M).inv.onPlane u ∈ upper := Moebius.onPlane_im hu
  have h2 := norm_side (markRadius_pos hp.mem) (markRadius_pos hp.symm.mem) s1 s2 s1' s2' hv
  rw [Moebius.onPlane_comp hv, toMark_right hu] at h2
  have r1 := markRadius_pos hp.mem
  have r2 := markRadius_pos hp.symm.mem
  have hpos : ∀ {w : ℂ}, w ∈ upper → 0 < ‖w‖ := fun {w} hw => norm_pos_iff.2 fun h0 => by have h3 : 0 < w.im := hw; rw [h0] at h3; simp at h3
  have n1 := hpos hv
  have n2 := hpos hv'
  have hσ' : σ = 1 ∨ σ = -1 := mul_self_eq_one_iff.1 hσ
  unfold depth at h ⊢
  rcases hσ' with rfl | rfl
  · rw [one_mul, Real.log_pos_iff (by positivity), one_lt_div r1] at h
    have h3 := Real.log_neg (div_pos n2 r2) ((div_lt_one r2).2 (h2.1 h))
    linarith
  · have h4 : Real.log (‖(toMark L).inv.onPlane u‖ / markRadius L x) < 0 := by linarith
    rw [Real.log_neg_iff (div_pos n1 r1), div_lt_one r1] at h4
    have h3 := Real.log_pos ((one_lt_div r2).2 (h2.2 h4))
    linarith

lemma sees_symm (hσ : σ * σ = 1) (hp : Perp L M x y) (h : Sees Q D L x y σ) : Sees Q D M y x (-σ) := by
  obtain ⟨z, hz, hfr⟩ := h
  exact ⟨z, by rw [geod_symm]; exact hz, hfr.mono fun u hu => ⟨hu.1, depth_symm hσ hp hu.1 hu.2.1, hu.2.2⟩⟩

lemma neg_mul_neg_one (hσ : σ * σ = 1) : -σ * -σ = 1 := by rw [neg_mul_neg, hσ]

/-- **A ray that ends on a translate of an arc**, moved back into the collar of the arc. `c` is the ray. -/
lemma pull_into (hs : s * s = 1) (hp : Perp L' M' x' y') (hBS : Q '' geod x' y' ⊆ S) (hone : ¬ Sees Q D L' x' y' (-s)) {c : ℝ → ℂ} {t₁ : ℝ} (ht₁ : 0 < t₁) (hc : ContinuousAt c t₁) (hcu : ∀ t, c t ∈ upper) (hray : ∀ t ∈ Ioo 0 t₁, Q (c t) ∈ D ∧ Q (c t) ∉ S)
    {g : Moebius} (hg : IsDeck Q g) {z : ℂ} (hz : z ∈ geod x' y') (e : g.onPlane z = c t₁) {δ α β : ℝ} (hδ : 0 < δ) (h0 : α < arg ((toMark L').inv.onPlane z)) (h1 : arg ((toMark L').inv.onPlane z) < β) :
    ∃ t ∈ Ioo 0 t₁, g.inv.onPlane (c t) ∈ strip' L' x' s δ α β := by
  have hgz : g.inv.onPlane (c t₁) = z := by rw [← e]; exact Moebius.onPlane_inv hz.1
  have hgQ : ∀ w ∈ upper, Q (g.inv.onPlane w) = Q w := hg.inv
  have hback : Tendsto (fun t => g.inv.onPlane (c t)) (𝓝[<] t₁) (𝓝 z) := by
    have h2 : Tendsto g.inv.onPlane (𝓝 (c t₁)) (𝓝 (g.inv.onPlane (c t₁))) := (continuousOn_onPlane _).continuousAt (isOpen_upper.mem_nhds (hcu t₁))
    rw [← hgz]
    exact (h2.comp hc).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] t₁, t ∈ Ioo 0 t₁ := Ioo_mem_nhdsLT ht₁
  have : (𝓝[<] t₁).NeBot := nhdsLT_neBot t₁
  have hside : ∀ᶠ t in 𝓝[<] t₁, 0 < depth L' x' s (g.inv.onPlane (c t)) := by
    by_contra hno
    refine hone ⟨z, hz, hback.frequently ((Filter.not_eventually.1 hno).and_eventually hev |>.mono ?_)⟩
    rintro t ⟨h1, h2⟩
    have hu : g.inv.onPlane (c t) ∈ upper := Moebius.onPlane_im (hcu t)
    refine ⟨hu, ?_, by rw [hgQ _ (hcu t)]; exact (hray t h2).1⟩
    rw [depth_neg]
    have h3 : depth L' x' s (g.inv.onPlane (c t)) ≠ 0 := fun h0 => (hray t h2).2 (hBS ⟨_, (depth_eq_zero hs hp hu).1 h0, hgQ _ (hcu t)⟩)
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h1) h3)
  obtain ⟨t, ⟨h2, h3⟩, h4⟩ := ((hside.and hev).and (hback.eventually (eventually_strip' hs hp hz hδ h0 h1))).exists
  exact ⟨t, h3, h4 h2⟩

/-- **Two deck transformations are equal**, if a connected set over `D` goes from the image of a connected set under the first one to its image under the second one. -/
lemma deck_eq (hfree : ∀ g : Moebius, IsDeck Q g → (∃ v ∈ upper, g.onPlane v = v) → ∀ v ∈ upper, g.onPlane v = v) (hR : Region Q S D) {U C : Set ℂ} (hU : IsPreconnected U) (hUu : U ⊆ upper) (hUD : ∀ v ∈ U, Q v ∈ D) (hC : IsPreconnected C) (hCu : C ⊆ upper) (hCD : ∀ v ∈ C, Q v ∈ D)
    {g₁ g₂ : Moebius} (h₁ : IsDeck Q g₁) (h₂ : IsDeck Q g₂) {u₁ u₂ : ℂ} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (c₁ : g₁.inv.onPlane u₁ ∈ C) (c₂ : g₂.inv.onPlane u₂ ∈ C) : ∀ v ∈ upper, g₁.onPlane v = g₂.onPlane v := by
  have hgi : ∀ g : Moebius, ∀ w ∈ upper, g.onPlane (g.inv.onPlane w) = w := fun g w hw => by have := Moebius.onPlane_inv (g := g.inv) (z := w) hw; rwa [Moebius.inv_inv] at this
  have hW := hU.union u₁ hu₁ (⟨_, c₁, hgi g₁ _ (hUu hu₁)⟩ : u₁ ∈ g₁.onPlane '' C) (hC.image _ ((continuousOn_onPlane _).mono hCu))
  have hWu : U ∪ g₁.onPlane '' C ⊆ upper := union_subset hUu (by rintro _ ⟨v, hv, rfl⟩; exact Moebius.onPlane_im (hCu hv))
  have hWD : ∀ v ∈ U ∪ g₁.onPlane '' C, Q v ∈ D := by
    rintro v (hv | ⟨v, hv, rfl⟩)
    exacts [hUD v hv, by rw [h₁ v (hCu hv)]; exact hCD v hv]
  have e1 : Q (g₁.onPlane (g₂.inv.onPlane u₂)) = Q u₂ := by rw [h₁ _ (hCu c₂)]; exact h₂.inv _ (hUu hu₂)
  have e2 := hR.inj _ hW hWu hWD _ (.inr ⟨_, c₂, rfl⟩) _ (.inl hu₂) e1
  -- so `g₂⁻¹ ∘ g₁` has a fixed point
  have hfix : (g₂.inv.comp g₁).onPlane (g₂.inv.onPlane u₂) = g₂.inv.onPlane u₂ := by rw [Moebius.onPlane_comp (hCu c₂), e2]
  have hid := hfree _ (h₂.inv.comp h₁) ⟨_, hCu c₂, hfix⟩
  intro v hv
  have h3 := hid v hv
  rw [Moebius.onPlane_comp hv] at h3
  have h4 := hgi g₂ _ (Moebius.onPlane_im hv : g₁.onPlane v ∈ upper)
  rw [h3] at h4
  exact h4.symm

/-- A translate that meets the ray in the chart of `N` has an end in `N`. -/
lemma lands_ray (hG : GoodCover Q 𝓛) {N : Seg} {w : ℝ} (hN : N ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLM' : L' ≠ M') (hp' : Perp L' M' x' y') (hw : w ∈ Ioo N.a N.b) {t : ℝ} {g : Moebius} (hg : IsDeck Q g) {z : ℂ} (hz : z ∈ geod x' y') (e : g.onPlane z = col N w σ t (Real.pi / 4)) :
    (∃ h : g.Fits L', Moebius.seg h = N) ∨ ∃ h : g.Fits M', Moebius.seg h = N := by
  have hq := quarter
  have hr := radius_pos (σ := σ) hw t
  have hre : 0 < (pt (markRadius N w * Real.exp (σ * t)) (Real.pi / 4)).re := by
    rw [pt, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_pi_div_four]; positivity
  obtain ⟨a, ha, b, hb, hab, h1⟩ := exists_quad N (pt_mem hr hq) hre
  refine lands (hG.keeps g hg) hL' hM' hN ((hG.apart _ hL' _ hM').resolve_left hLM') hp' ha hb hab hz ?_
  rw [e]; unfold col; exact h1

/-- A region that comes near an arc through a ray sees it from some side. -/
lemma exists_sees (hp : Perp L' M' x' y') (hBS : Q '' geod x' y' ⊆ S) {c : ℝ → ℂ} {t₁ : ℝ} (ht₁ : 0 < t₁) (hc : ContinuousAt c t₁) (hcu : ∀ t, c t ∈ upper) (hray : ∀ t ∈ Ioo 0 t₁, Q (c t) ∈ D ∧ Q (c t) ∉ S)
    {g : Moebius} (hg : IsDeck Q g) {z : ℂ} (hz : z ∈ geod x' y') (e : g.onPlane z = c t₁) : ∃ s, s * s = 1 ∧ Sees Q D L' x' y' s := by
  have hgz : g.inv.onPlane (c t₁) = z := by rw [← e]; exact Moebius.onPlane_inv hz.1
  have hgQ : ∀ w ∈ upper, Q (g.inv.onPlane w) = Q w := hg.inv
  have hback : Tendsto (fun t => g.inv.onPlane (c t)) (𝓝[<] t₁) (𝓝 z) := by
    have h2 : Tendsto g.inv.onPlane (𝓝 (c t₁)) (𝓝 (g.inv.onPlane (c t₁))) := (continuousOn_onPlane _).continuousAt (isOpen_upper.mem_nhds (hcu t₁))
    rw [← hgz]
    exact (h2.comp hc).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] t₁, t ∈ Ioo 0 t₁ := Ioo_mem_nhdsLT ht₁
  have : (𝓝[<] t₁).NeBot := nhdsLT_neBot t₁
  have hu : ∀ t, g.inv.onPlane (c t) ∈ upper := fun t => Moebius.onPlane_im (hcu t)
  have hD : ∀ t ∈ Ioo 0 t₁, Q (g.inv.onPlane (c t)) ∈ D := fun t ht => by rw [hgQ _ (hcu t)]; exact (hray t ht).1
  by_cases h : ∃ᶠ t in 𝓝[<] t₁, 0 < depth L' x' 1 (g.inv.onPlane (c t))
  · exact ⟨1, one_mul 1, z, hz, hback.frequently ((h.and_eventually hev).mono fun t ht => ⟨hu t, ht.1, hD t ht.2⟩)⟩
  · refine ⟨-1, by norm_num, z, hz, hback.frequently (((Filter.not_frequently.1 h).and hev).frequently.mono fun t ht => ⟨hu t, ?_, hD t ht.2⟩)⟩
    rw [depth_neg]
    have h3 : depth L' x' 1 (g.inv.onPlane (c t)) ≠ 0 := fun h0 => (hray t ht.2).2 (hBS ⟨_, (depth_eq_zero (one_mul 1) hp (hu t)).1 h0, hgQ _ (hcu t)⟩)
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 ht.1) h3)

/-- Angles around finitely many given ones. -/
lemma exists_angles {a b : ℝ} (ha : a ∈ Ioo 0 Real.pi) (hb : b ∈ Ioo 0 Real.pi) : ∃ α β, 0 < α ∧ β < Real.pi ∧ α < a ∧ a < β ∧ α < b ∧ b < β := by
  obtain ⟨α, h1, h2⟩ := exists_between (lt_min ha.1 hb.1)
  obtain ⟨β, h3, h4⟩ := exists_between (max_lt ha.2 hb.2)
  exact ⟨α, β, h1, h4, (lt_min_iff.1 h2).1, (max_lt_iff.1 h3).1, (lt_min_iff.1 h2).2, (max_lt_iff.1 h3).2⟩

/-- **The connected set of two rays and a collar**: it is over `D` and contains both rays. -/
lemma exists_union (hσ : σ * σ = 1) (hp : Perp L M x y) (hR : Region Q S D) (hiso : ∀ z ∈ geod x y, ∀ᶠ u in 𝓝 z, u ∈ upper → Q u ∈ S → u ∈ geod x y) (hs : Sees Q D L x y σ) {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂)
    (r₁ : ∀ t ∈ Ioo 0 t₁, Q (col L x σ t (Real.pi / 4)) ∈ D) (r₂ : ∀ t ∈ Ioo 0 t₂, Q (col M y (-σ) t (Real.pi / 4)) ∈ D) :
    ∃ U : Set ℂ, IsPreconnected U ∧ U ⊆ upper ∧ (∀ v ∈ U, Q v ∈ D) ∧ (∀ t ∈ Ioo 0 t₁, col L x σ t (Real.pi / 4) ∈ U) ∧ ∀ t ∈ Ioo 0 t₂, col M y (-σ) t (Real.pi / 4) ∈ U := by
  have hq := quarter
  have hσ' := neg_mul_neg_one hσ
  have cu₁ : ∀ t, col L x σ t (Real.pi / 4) ∈ upper := fun t => col_mem hp.mem t hq
  have cu₂ : ∀ t, col M y (-σ) t (Real.pi / 4) ∈ upper := fun t => col_mem hp.symm.mem t hq
  have cc₁ := continuousOn_ray (σ := σ) hp.mem hq
  have cc₂ := continuousOn_ray (σ := -σ) hp.symm.mem hq
  have hz : col M y (-σ) 0 (Real.pi / 4) ∈ geod x y := by rw [geod_symm]; exact (col_mem_geod hσ' hp.symm 0 hq).2 rfl
  obtain ⟨α, β, a1, a2, a3, a4, a5, a6⟩ := exists_angles hq (arg_mem (Moebius.onPlane_im hz.1 : (toMark L).inv.onPlane (col M y (-σ) 0 (Real.pi / 4)) ∈ upper))
  obtain ⟨δ, hδ, hstr⟩ := collar hσ hp hR hiso hs a1 a2
  set F₁ : Set ℂ := (fun t => col L x σ t (Real.pi / 4)) '' Ioo 0 t₁ with hF₁
  set F₂ : Set ℂ := (fun t => col M y (-σ) t (Real.pi / 4)) '' Ioo 0 t₂ with hF₂
  have p₁ : IsPreconnected F₁ := isPreconnected_Ioo.image _ (cc₁.mono (subset_univ _))
  have p₂ : IsPreconnected F₂ := isPreconnected_Ioo.image _ (cc₂.mono (subset_univ _))
  have hm : 0 < min δ t₁ := lt_min hδ h1
  have m1 : col L x σ (min δ t₁ / 2) (Real.pi / 4) ∈ strip' L x σ δ α β := mem_strip' (by linarith) (by linarith [min_le_left δ t₁]) a3.le a4.le
  have m2 : col L x σ (min δ t₁ / 2) (Real.pi / 4) ∈ F₁ := ⟨_, ⟨by linarith, by linarith [min_le_right δ t₁]⟩, rfl⟩
  -- the second ray begins in the collar
  have hlim : Tendsto (fun t => col M y (-σ) t (Real.pi / 4)) (𝓝[>] 0) (𝓝 (col M y (-σ) 0 (Real.pi / 4))) := (cc₂.continuousAt univ_mem : ContinuousAt _ (0 : ℝ)).tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨t, ht, ht'⟩ := ((hlim.eventually (eventually_strip' hσ hp hz hδ a5 a6)).and (Ioo_mem_nhdsGT h2)).exists
  have hdep : 0 < depth L x σ (col M y (-σ) t (Real.pi / 4)) := by
    have h3 := depth_symm hσ' hp.symm (cu₂ t) (by rw [depth_col hσ' hp.symm.mem t hq]; exact ht'.1)
    rwa [neg_neg] at h3
  have hc1 := (isPreconnected_strip' (σ := σ) hp.mem (ε := δ) a1 a2).union _ m1 m2 p₁
  have hc2 := hc1.union _ (mem_union_left _ (ht hdep)) (⟨t, ht', rfl⟩ : col M y (-σ) t (Real.pi / 4) ∈ F₂) p₂
  refine ⟨_, hc2, union_subset (union_subset (strip'_subset hp.mem a1 a2) ?_) ?_, ?_, fun t ht => .inl (.inr ⟨t, ht, rfl⟩), fun t ht => .inr ⟨t, ht, rfl⟩⟩
  · rintro _ ⟨t, -, rfl⟩; exact cu₁ t
  · rintro _ ⟨t, -, rfl⟩; exact cu₂ t
  · rintro v ((hv | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
    exacts [hstr v hv, r₁ t ht, r₂ t ht]

/-- **One class.** -/
theorem moves_of_region (hG : GoodCover Q 𝓛) (hL : L ∈ 𝓛) (hM : M ∈ 𝓛) (hL' : L' ∈ 𝓛) (hM' : M' ∈ 𝓛) (hLM : L ≠ M) (hLM' : L' ≠ M') (hp : Perp L M x y) (hp' : Perp L' M' x' y') (hR : Region Q (Q '' geod x y ∪ Q '' geod x' y') D)
    (hiso : ∀ z ∈ geod x y, ∀ᶠ u in 𝓝 z, u ∈ upper → Q u ∈ Q '' geod x y ∪ Q '' geod x' y' → u ∈ geod x y) (hiso' : ∀ z ∈ geod x' y', ∀ᶠ u in 𝓝 z, u ∈ upper → Q u ∈ Q '' geod x y ∪ Q '' geod x' y' → u ∈ geod x' y')
    (hcl : ∀ v ∈ upper, Q v ∈ closure (Q '' geod x y ∪ Q '' geod x' y') → Q v ∈ Q '' geod x y ∪ Q '' geod x' y') (hσ : σ * σ = 1) (hs : Sees Q D L x y σ) (hone : ¬ Sees Q D L x y (-σ)) (hone' : ∀ s, s * s = 1 → Sees Q D L' x' y' s → ¬ Sees Q D L' x' y' (-s)) :
    ∃ g : Moebius, IsDeck Q g ∧ Moves g L' M' L M := by
  have hq := quarter
  have hσ' := neg_mul_neg_one hσ
  -- the two rays
  have hs2 := sees_symm hσ hp hs
  have hone2 : ¬ Sees Q D M y x (- -σ) := fun h => hone (by have := sees_symm (neg_mul_neg_one hσ') hp.symm h; rwa [neg_neg] at this)
  obtain ⟨t₁, t₁0, ray₁, z₁, hz₁, e₁⟩ := exists_next hG hL hσ hp hR hiso hcl hs hone
  have hsym : Q '' geod y x = Q '' geod x y := by rw [geod_symm]
  obtain ⟨t₂, t₂0, ray₂, z₂, hz₂, e₂⟩ := exists_next (B := Q '' geod x' y') hG hM hσ' hp.symm (by rw [hsym]; exact hR) (by rw [hsym, geod_symm]; exact hiso) (by rw [hsym]; exact hcl) hs2 hone2
  rw [hsym] at ray₂
  have cu₁ : ∀ t, col L x σ t (Real.pi / 4) ∈ upper := fun t => col_mem hp.mem t hq
  have cu₂ : ∀ t, col M y (-σ) t (Real.pi / 4) ∈ upper := fun t => col_mem hp.symm.mem t hq
  have cc₁ := continuousOn_ray (σ := σ) hp.mem hq
  have cc₂ := continuousOn_ray (σ := -σ) hp.symm.mem hq
  obtain ⟨g₁, a₁, -, d₁, -⟩ := hG.cover.deck z₁ hz₁.1 _ (cu₁ t₁) e₁
  obtain ⟨g₂, a₂, -, d₂, -⟩ := hG.cover.deck z₂ hz₂.1 _ (cu₂ t₂) e₂
  have b₁ : ContinuousAt (fun t => col L x σ t (Real.pi / 4)) t₁ := cc₁.continuousAt univ_mem
  have b₂ : ContinuousAt (fun t => col M y (-σ) t (Real.pi / 4)) t₂ := cc₂.continuousAt univ_mem
  -- the collar of the second arc
  obtain ⟨s, hss, hsee⟩ := exists_sees hp' subset_union_right t₁0 b₁ cu₁ ray₁ d₁ hz₁ a₁
  have hon := hone' s hss hsee
  obtain ⟨α, β, k1, k2, k3, k4, k5, k6⟩ := exists_angles (arg_mem (Moebius.onPlane_im hz₁.1 : (toMark L').inv.onPlane z₁ ∈ upper)) (arg_mem (Moebius.onPlane_im hz₂.1 : (toMark L').inv.onPlane z₂ ∈ upper))
  obtain ⟨δ, hδ, hstr⟩ := collar hss hp' hR hiso' hsee k1 k2
  obtain ⟨r₁, hr₁, m₁⟩ := pull_into hss hp' subset_union_right hon t₁0 b₁ cu₁ ray₁ d₁ hz₁ a₁ hδ k3 k4
  obtain ⟨r₂, hr₂, m₂⟩ := pull_into hss hp' subset_union_right hon t₂0 b₂ cu₂ ray₂ d₂ hz₂ a₂ hδ k5 k6
  obtain ⟨U, u1, u2, u3, u4, u5⟩ := exists_union hσ hp hR hiso hs t₁0 t₂0 (fun t ht => (ray₁ t ht).1) fun t ht => (ray₂ t ht).1
  have heq := deck_eq hG.free hR u1 u2 u3 (isPreconnected_strip' hp'.mem k1 k2) (strip'_subset hp'.mem k1 k2) hstr d₁ d₂ (u4 r₁ hr₁) (u5 r₂ hr₂) m₁ m₂
  -- the ends of the one translate
  have f₁ := lands_ray hG hL hL' hM' hLM' hp' hp.mem d₁ hz₁ a₁
  have f₂ := lands_ray hG hM hL' hM' hLM' hp' hp.symm.mem d₁ hz₂ ((heq z₂ hz₂.1).trans a₂)
  refine ⟨g₁, d₁, ?_⟩
  rcases f₁ with ⟨h, e⟩ | ⟨h, e⟩ <;> rcases f₂ with ⟨h', e'⟩ | ⟨h', e'⟩
  · exact absurd (e.symm.trans e') hLM
  · exact ⟨h, h', .inl ⟨e, e'⟩⟩
  · exact ⟨h', h, .inr ⟨e', e⟩⟩
  · exact absurd (e.symm.trans e') hLM

end

end MLC.Waves
