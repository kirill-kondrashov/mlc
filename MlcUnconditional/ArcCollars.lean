import MlcUnconditional.EnclosedHole

/-!
# Collars of embedded perpendiculars

For stages 4 and 7 of `docs/plans/bounded_satellites.md`: the arcs from a hole to itself. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

Let `geod x y` be a perpendicular of the marks `L`, `M` in the half plane that is embedded in the surface, with the image `A`; `L` and `M` may be over one hole. `B` is another set in the surface, and `D` a simply connected component of the complement of `A ∪ B`.

* `col L x σ t θ`: polar coordinates at the mark `L`; `t = 0` is the perpendicular, `t > 0` is one side of it, the other one for the other sign `σ`; `depth` is the coordinate `t`.
* `collar`: if `D` comes near the perpendicular from one side at one point, then a whole strip on this side is over `D`.
* **`exists_next`**: if `D` lies on one side of `A` only, then the ray of argument `π / 4` from the perpendicular through `D` leaves `D` at a point over `B`. So it does not come back to `A`, although both ends of `A` may be at the same hole.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

open PolarChart

/-- Polar coordinates at a mark, on one side of a perpendicular. -/
def col (L : Seg) (x σ t θ : ℝ) : ℂ := (toMark L).onPlane (pt (markRadius L x * Real.exp (σ * t)) θ)

/-- The first coordinate. -/
def depth (L : Seg) (x σ : ℝ) (u : ℂ) : ℝ := σ * Real.log (‖(toMark L).inv.onPlane u‖ / markRadius L x)

variable {L M : Seg} {x y σ : ℝ} {Q : ℂ → ℂ} {A B D : Set ℂ} {𝓛 : Set Seg}

lemma radius_pos (hx : x ∈ Ioo L.a L.b) (t : ℝ) : 0 < markRadius L x * Real.exp (σ * t) := mul_pos (markRadius_pos hx) (Real.exp_pos _)

lemma col_mem (hx : x ∈ Ioo L.a L.b) (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : col L x σ t θ ∈ upper := Moebius.onPlane_im (pt_mem (radius_pos hx t) hθ)

lemma inv_col (hx : x ∈ Ioo L.a L.b) (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : (toMark L).inv.onPlane (col L x σ t θ) = pt (markRadius L x * Real.exp (σ * t)) θ := Moebius.onPlane_inv (pt_mem (radius_pos hx t) hθ)

lemma depth_col (hσ : σ * σ = 1) (hx : x ∈ Ioo L.a L.b) (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : depth L x σ (col L x σ t θ) = t := by
  rw [depth, inv_col hx t hθ, norm_pt (radius_pos hx t), mul_div_cancel_left₀ _ (markRadius_pos hx).ne', Real.log_exp, ← mul_assoc, hσ, one_mul]

lemma col_depth (hσ : σ * σ = 1) (hx : x ∈ Ioo L.a L.b) {u : ℂ} (hu : u ∈ upper) : col L x σ (depth L x σ u) (arg ((toMark L).inv.onPlane u)) = u := by
  have h1 : (toMark L).inv.onPlane u ∈ upper := Moebius.onPlane_im hu
  have h2 : 0 < ‖(toMark L).inv.onPlane u‖ := norm_pos_iff.2 fun h => by have h3 : 0 < ((toMark L).inv.onPlane u).im := h1; rw [h] at h3; simp at h3
  have hr := markRadius_pos hx
  rw [col, depth, ← mul_assoc, hσ, one_mul, Real.exp_log (div_pos h2 hr), mul_div_cancel₀ _ hr.ne', pt_norm_arg, toMark_right hu]

lemma depth_eq_zero (hσ : σ * σ = 1) (hp : Perp L M x y) {u : ℂ} (hu : u ∈ upper) : depth L x σ u = 0 ↔ u ∈ geod x y := by
  have h1 : (toMark L).inv.onPlane u ∈ upper := Moebius.onPlane_im hu
  have hr := markRadius_pos hp.mem
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (by rw [hσ]; exact one_ne_zero)
  have h3 := norm_perp hp h1
  rw [toMark_right hu] at h3
  rw [← h3, depth, mul_eq_zero, or_iff_right hσ0]
  constructor
  · intro h
    have h4 : 0 ≤ ‖(toMark L).inv.onPlane u‖ / markRadius L x := by positivity
    rcases Real.log_eq_zero.1 h with h | h | h
    · exact absurd (norm_eq_zero.1 ((div_eq_zero_iff.1 h).resolve_right hr.ne')) fun h0 => by have h5 : 0 < ((toMark L).inv.onPlane u).im := h1; rw [h0] at h5; simp at h5
    · exact (div_eq_one_iff_eq hr.ne').1 h
    · linarith
  · intro h; rw [h, div_self hr.ne', Real.log_one]

lemma col_mem_geod (hσ : σ * σ = 1) (hp : Perp L M x y) (t : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : col L x σ t θ ∈ geod x y ↔ t = 0 := by
  rw [← depth_eq_zero hσ hp (col_mem hp.mem t hθ), depth_col hσ hp.mem t hθ]

lemma continuousOn_col (hx : x ∈ Ioo L.a L.b) : ContinuousOn (fun p : ℝ × ℝ => col L x σ p.1 p.2) (univ ×ˢ Ioo 0 Real.pi) := by
  refine (continuousOn_onPlane (toMark L)).comp (t := upper) ?_ fun p hp => pt_mem (radius_pos hx _) hp.2
  exact (continuous_pt.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (markRadius L x * Real.exp (σ * p.1), p.2))).continuousOn

lemma continuousAt_depth (hx : x ∈ Ioo L.a L.b) {u : ℂ} (hu : u ∈ upper) : ContinuousAt (depth L x σ) u := by
  have h1 : (toMark L).inv.onPlane u ∈ upper := Moebius.onPlane_im hu
  have h2 : ContinuousAt (toMark L).inv.onPlane u := (continuousOn_onPlane _).continuousAt (isOpen_upper.mem_nhds hu)
  have h3 : ‖(toMark L).inv.onPlane u‖ / markRadius L x ≠ 0 := div_ne_zero (norm_ne_zero_iff.2 fun h => by have h3 : 0 < ((toMark L).inv.onPlane u).im := h1; rw [h] at h3; simp at h3) (markRadius_pos hx).ne'
  exact ((h2.norm.div_const _).log h3).const_mul σ

lemma continuousAt_angle {u : ℂ} (hu : u ∈ upper) : ContinuousAt (fun u => arg ((toMark L).inv.onPlane u)) u :=
  ContinuousAt.comp (g := arg) (continuousAt_arg (upper_subset_slit (Moebius.onPlane_im hu))) ((continuousOn_onPlane _).continuousAt (isOpen_upper.mem_nhds hu))

/-- The two signs give the two sides. -/
lemma depth_neg (u : ℂ) : depth L x (-σ) u = -depth L x σ u := by simp [depth]

/-- A simply connected component of the complement of `A ∪ B`, seen from the half plane. -/
structure Region (Q : ℂ → ℂ) (S D : Set ℂ) : Prop where
  comp : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q v ∉ S) → (∃ v ∈ F, Q v ∈ D) → ∀ v ∈ F, Q v ∈ D
  inj : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q v ∈ D) → ∀ v ∈ F, ∀ w ∈ F, Q v = Q w → v = w

/-- `D` comes near the perpendicular from the side `σ`. -/
def Sees (Q : ℂ → ℂ) (D : Set ℂ) (L : Seg) (x y σ : ℝ) : Prop := ∃ z ∈ geod x y, ∃ᶠ u in 𝓝 z, u ∈ upper ∧ 0 < depth L x σ u ∧ Q u ∈ D

/-- **Free strips** on both sides. -/
lemma exists_free (hσ : σ * σ = 1) (hp : Perp L M x y) {S : Set ℂ} (hiso : ∀ z ∈ geod x y, ∀ᶠ u in 𝓝 z, u ∈ upper → Q u ∈ S → u ∈ geod x y) {α β : ℝ} (h0 : 0 < α) (h1 : β < Real.pi) :
    ∃ ε > 0, ∀ t, |t| < ε → t ≠ 0 → ∀ θ ∈ Icc α β, Q (col L x σ t θ) ∉ S := by
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ θ ∈ Icc α β, col L x σ t θ ∈ upper → Q (col L x σ t θ) ∈ S → col L x σ t θ ∈ geod x y := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
    have hθ' : θ ∈ Ioo 0 Real.pi := ⟨h0.trans_le hθ.1, hθ.2.trans_lt h1⟩
    have hc := (continuousOn_col (L := L) (x := x) (σ := σ) hp.mem).continuousAt (x := (0, θ)) ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ _, hθ'⟩)
    exact hc.eventually (hiso _ ((col_mem_geod hσ hp 0 hθ').2 rfl))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 h2
  refine ⟨ε, hε, fun t ht hne θ hθ hS => hne ?_⟩
  have hθ' : θ ∈ Ioo 0 Real.pi := ⟨h0.trans_le hθ.1, hθ.2.trans_lt h1⟩
  exact (col_mem_geod hσ hp t hθ').1 (h3 t (by rw [mem_ball, Real.dist_eq, sub_zero]; exact ht) θ hθ (col_mem hp.mem t hθ') hS)

/-- The strip. -/
def strip' (L : Seg) (x σ ε α β : ℝ) : Set ℂ := (fun p : ℝ × ℝ => col L x σ p.1 p.2) '' (Ioo 0 ε ×ˢ Icc α β)

lemma mem_strip' {t θ ε α β : ℝ} (h1 : 0 < t) (h2 : t < ε) (h3 : α ≤ θ) (h4 : θ ≤ β) : col L x σ t θ ∈ strip' L x σ ε α β := ⟨(t, θ), ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩

lemma exists_of_strip' {v : ℂ} {ε α β : ℝ} (h : v ∈ strip' L x σ ε α β) : ∃ t θ, 0 < t ∧ t < ε ∧ α ≤ θ ∧ θ ≤ β ∧ v = col L x σ t θ := by
  obtain ⟨⟨t, θ⟩, ⟨h1, h2⟩, h3⟩ := h; exact ⟨t, θ, h1.1, h1.2, h2.1, h2.2, h3.symm⟩

lemma isPreconnected_strip' (hx : x ∈ Ioo L.a L.b) {ε α β : ℝ} (h0 : 0 < α) (h1 : β < Real.pi) : IsPreconnected (strip' L x σ ε α β) :=
  (isPreconnected_Ioo.prod isPreconnected_Icc).image _ ((continuousOn_col hx).mono (prod_mono (subset_univ _) fun _ hθ => ⟨h0.trans_le hθ.1, hθ.2.trans_lt h1⟩))

lemma strip'_subset (hx : x ∈ Ioo L.a L.b) {ε α β : ℝ} (h0 : 0 < α) (h1 : β < Real.pi) : strip' L x σ ε α β ⊆ upper := by
  rintro _ ⟨⟨t, θ⟩, ⟨-, hθ⟩, rfl⟩; exact col_mem hx t ⟨h0.trans_le hθ.1, hθ.2.trans_lt h1⟩

/-- Points near an inner point of the perpendicular, on the side `σ`, are in the strip. -/
lemma eventually_strip' (hσ : σ * σ = 1) (hp : Perp L M x y) {z : ℂ} (hz : z ∈ geod x y) {ε α β : ℝ} (hε : 0 < ε) (h0 : α < arg ((toMark L).inv.onPlane z)) (h1 : arg ((toMark L).inv.onPlane z) < β) : ∀ᶠ u in 𝓝 z, 0 < depth L x σ u → u ∈ strip' L x σ ε α β := by
  have hd := (continuousAt_depth (σ := σ) hp.mem hz.1).eventually_lt_const (by rw [(depth_eq_zero hσ hp hz.1).2 hz]; exact hε : depth L x σ z < ε)
  have ha := (continuousAt_angle (L := L) hz.1).eventually (Ioo_mem_nhds h0 h1)
  filter_upwards [hd, ha, isOpen_upper.mem_nhds hz.1] with u h2 h3 hu h4
  exact ⟨(_, _), ⟨⟨h4, h2⟩, Ioo_subset_Icc_self h3⟩, col_depth hσ hp.mem hu⟩

/-- **The collar.** -/
theorem collar (hσ : σ * σ = 1) (hp : Perp L M x y) {S : Set ℂ} (hR : Region Q S D) (hiso : ∀ z ∈ geod x y, ∀ᶠ u in 𝓝 z, u ∈ upper → Q u ∈ S → u ∈ geod x y) (hs : Sees Q D L x y σ) {α β : ℝ} (h0 : 0 < α) (h1 : β < Real.pi) :
    ∃ ε > 0, ∀ v ∈ strip' L x σ ε α β, Q v ∈ D := by
  obtain ⟨z, hz, hfr⟩ := hs
  have ha := arg_mem (Moebius.onPlane_im hz.1 : (toMark L).inv.onPlane z ∈ upper)
  generalize harg : arg ((toMark L).inv.onPlane z) = φ at ha
  obtain ⟨α', hα0, hα1⟩ := exists_between (lt_min h0 ha.1)
  obtain ⟨β', hβ0, hβ1⟩ := exists_between (max_lt h1 ha.2)
  have hαα : α' ≤ α := hα1.le.trans (min_le_left _ _)
  have hαφ : α' < φ := hα1.trans_le (min_le_right _ _)
  have hββ : β ≤ β' := (le_max_left _ _).trans hβ0.le
  have hβφ : φ < β' := (le_max_right _ _).trans_lt hβ0
  obtain ⟨ε, hε, hfree⟩ := exists_free hσ hp hiso hα0 hβ1
  obtain ⟨u, ⟨hu, hud, huD⟩, hus⟩ := (hfr.and_eventually (eventually_strip' hσ hp hz hε (harg ▸ hαφ) (harg ▸ hβφ))).exists
  have hoff : ∀ v ∈ strip' L x σ ε α' β', Q v ∉ S := fun v hv => by
    obtain ⟨t, θ, t1, t2, t3, t4, rfl⟩ := exists_of_strip' hv
    exact hfree t (by rw [abs_of_pos t1]; exact t2) t1.ne' θ ⟨t3, t4⟩
  have h2 := hR.comp _ (isPreconnected_strip' hp.mem hα0 hβ1) (strip'_subset hp.mem hα0 hβ1) hoff ⟨u, hus hud, huD⟩
  exact ⟨ε, hε, fun v hv => h2 v (image_mono (prod_mono Subset.rfl (Icc_subset_Icc hαα hββ)) hv)⟩

/-- The points of the right quadrant of the chart are on geodesics with both ends in the mark. -/
lemma exists_quad (L : Seg) {v : ℂ} (hv : v ∈ upper) (hvr : 0 < v.re) : ∃ s ∈ Icc L.a L.b, ∃ t ∈ Icc L.a L.b, s < t ∧ (toMark L).onPlane v ∈ geod s t := by
  have hvi : 0 < v.im := hv
  set c := (v.re ^ 2 + v.im ^ 2) / v.re with hc
  have hc1 : c * v.re = v.re ^ 2 + v.im ^ 2 := div_mul_cancel₀ _ hvr.ne'
  have hc0 : 0 < c := by positivity
  set d := Real.sqrt (c ^ 2 - c * v.re) with hdd
  have hin : 0 < c ^ 2 - c * v.re := by
    have h1 : v.re < c := by rw [hc, lt_div_iff₀ hvr]; nlinarith
    nlinarith
  have hd0 : 0 < d := Real.sqrt_pos.2 hin
  have hd2 : d ^ 2 = c ^ 2 - c * v.re := Real.sq_sqrt hin.le
  have hdc : d < c := lt_of_pow_lt_pow_left₀ 2 hc0.le (by rw [hd2]; nlinarith)
  have hgeo : v ∈ geod (c - d) (c + d) := ⟨hv, by nlinarith⟩
  obtain ⟨a1, a2⟩ := toMark_mem (L := L) (show 0 < c - d by linarith)
  obtain ⟨b1, b2⟩ := toMark_mem (L := L) (show 0 < c + d by linarith)
  have h1 := Moebius.map_geod (g := toMark L) hgeo a1 b1
  have hne : (toMark L).onLine (c - d) ≠ (toMark L).onLine (c + d) := fun e => by have := Moebius.onLine_inj a1 b1 e; linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨_, a2, _, b2, h, h1⟩
  · exact ⟨_, b2, _, a2, h, geod_symm ▸ h1⟩

/-- A dilation with a factor on the chosen side. -/
lemma exists_time (hG : GoodCover Q 𝓛) (hL : L ∈ 𝓛) (hσ : σ * σ = 1) : ∃ T > 0, Dil (Q ∘ (toMark L).onPlane) (Real.exp (σ * T)) := by
  obtain ⟨f, f1, ⟨v, hv, hfv⟩, f3, f4⟩ := hG.stab L hL
  obtain ⟨h, hh⟩ := hG.keeps f f1 L hL L hL L.a (Moebius.left_mem L) f3 (by rw [f4]; exact Moebius.left_mem L)
  obtain ⟨l, hl, hl'⟩ := dil_of_fix f1 h hh
  have hl1 : l ≠ 1 := by
    rintro rfl
    have h1 := hl' ((toMark L).inv.onPlane v) (Moebius.onPlane_im hv)
    rw [toMark_right hv, ofReal_one, one_mul, toMark_right hv] at h1
    exact hfv h1
  have hlog : Real.log l ≠ 0 := fun h0 => by
    rcases Real.log_eq_zero.1 h0 with h | h | h
    exacts [hl.1.ne' h, hl1 h, by linarith [hl.1]]
  have e : ∀ s : ℝ, σ * (σ * s) = s := fun s => by rw [← mul_assoc, hσ, one_mul]
  rcases lt_or_gt_of_ne (mul_ne_zero (left_ne_zero_of_mul (by rw [hσ]; exact one_ne_zero)) hlog : σ * Real.log l ≠ 0) with h | h
  · refine ⟨σ * -Real.log l, by linarith, ?_⟩
    rw [e, Real.exp_neg, Real.exp_log hl.1]; exact hl.inv
  · refine ⟨σ * Real.log l, h, ?_⟩
    rw [e, Real.exp_log hl.1]; exact hl

lemma quarter : Real.pi / 4 ∈ Ioo 0 Real.pi := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma continuousOn_ray (hx : x ∈ Ioo L.a L.b) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : ContinuousOn (fun t => col L x σ t θ) univ :=
  ContinuousOn.comp (g := fun p : ℝ × ℝ => col L x σ p.1 p.2) (f := fun t : ℝ => (t, θ)) (t := univ ×ˢ Ioo 0 Real.pi) (continuousOn_col hx) (by fun_prop) fun t _ => ⟨mem_univ _, hθ⟩

attribute [irreducible] col depth strip'

/-- The ray through `D` up to the first point over the arcs. -/
theorem exists_first (hG : GoodCover Q 𝓛) (hL : L ∈ 𝓛) (hσ : σ * σ = 1) (hp : Perp L M x y) (hR : Region Q (Q '' geod x y ∪ B) D) (hiso : ∀ z ∈ geod x y, ∀ᶠ u in 𝓝 z, u ∈ upper → Q u ∈ Q '' geod x y ∪ B → u ∈ geod x y)
    (hcl : ∀ v ∈ upper, Q v ∈ closure (Q '' geod x y ∪ B) → Q v ∈ Q '' geod x y ∪ B) (hs : Sees Q D L x y σ) :
    ∃ t₁ > 0, (∀ t ∈ Ioo 0 t₁, Q (col L x σ t (Real.pi / 4)) ∈ D ∧ Q (col L x σ t (Real.pi / 4)) ∉ Q '' geod x y ∪ B) ∧ Q (col L x σ t₁ (Real.pi / 4)) ∈ Q '' geod x y ∪ B := by
  have hq := quarter
  have hcc : ContinuousOn (fun t => col L x σ t (Real.pi / 4)) univ := continuousOn_ray hp.mem hq
  have hcu : ∀ t, col L x σ t (Real.pi / 4) ∈ upper := fun t => col_mem hp.mem t hq
  have hQc : Continuous fun t => Q (col L x σ t (Real.pi / 4)) := continuousOn_univ.1 (hG.cover.holo.continuousOn.comp hcc fun t _ => hcu t)
  obtain ⟨ε, hε, hfree⟩ := exists_free hσ hp hiso (α := Real.pi / 4) (β := Real.pi / 4) hq.1 hq.2
  obtain ⟨ε', hε', hcol⟩ := collar hσ hp hR hiso hs (α := Real.pi / 4) (β := Real.pi / 4) hq.1 hq.2
  have hc0 : col L x σ 0 (Real.pi / 4) ∈ geod x y := (col_mem_geod hσ hp 0 hq).2 rfl
  -- the first time over the arcs
  set N : Set ℝ := {t | ε ≤ t ∧ Q (col L x σ t (Real.pi / 4)) ∈ Q '' geod x y ∪ B} with hN
  have hNc : IsClosed N := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have h1 : t ∈ Ici ε := isClosed_Ici.closure_subset_iff.2 (fun s (hs : s ∈ N) => hs.1) ht
    refine ⟨h1, hcl _ (hcu t) ?_⟩
    exact closure_mono (by rintro _ ⟨s, hs, rfl⟩; exact hs.2) (image_closure_subset_closure_image hQc ⟨t, ht, rfl⟩)
  have hNn : N.Nonempty := by
    obtain ⟨T, hT, hdil⟩ := exists_time hG hL hσ
    have h1 : Q (col L x σ T (Real.pi / 4)) = Q (col L x σ 0 (Real.pi / 4)) := by
      have h2 := hdil.2 (pt (markRadius L x) (Real.pi / 4)) (pt_mem (markRadius_pos hp.mem) hq)
      have h3 : ((Real.exp (σ * T) : ℝ) : ℂ) * pt (markRadius L x) (Real.pi / 4) = pt (markRadius L x * Real.exp (σ * T)) (Real.pi / 4) := by simp only [pt]; push_cast; ring
      rw [h3] at h2
      simp only [col]; rw [mul_zero, Real.exp_zero, mul_one]; exact h2
    refine ⟨T, ?_, by rw [h1]; exact .inl ⟨_, hc0, rfl⟩⟩
    by_contra hlt
    exact hfree T (by rw [abs_of_pos hT]; exact not_le.1 hlt) hT.ne' _ ⟨le_rfl, le_rfl⟩ (by rw [h1]; exact .inl ⟨_, hc0, rfl⟩)
  have hNb : BddBelow N := ⟨ε, fun t ht => ht.1⟩
  set t₁ := sInf N with ht₁
  have ht₁N : t₁ ∈ N := hNc.csInf_mem hNn hNb
  have ht₁0 : 0 < t₁ := hε.trans_le ht₁N.1
  have hoff : ∀ t ∈ Ioo 0 t₁, Q (col L x σ t (Real.pi / 4)) ∉ Q '' geod x y ∪ B := fun t ht h => by
    by_cases h1 : ε ≤ t
    · exact absurd (csInf_le hNb ⟨h1, h⟩) (not_le.2 ht.2)
    · exact hfree t (by rw [abs_of_pos ht.1]; exact not_le.1 h1) ht.1.ne' _ ⟨le_rfl, le_rfl⟩ h
  -- the ray is over `D` until then
  set F : Set ℂ := (fun t => col L x σ t (Real.pi / 4)) '' Ioo 0 t₁ with hF
  have hFp : IsPreconnected F := isPreconnected_Ioo.image _ (hcc.mono (subset_univ _))
  have hFu : F ⊆ upper := by rintro _ ⟨t, -, rfl⟩; exact hcu t
  have hray : ∀ t ∈ Ioo 0 t₁, Q (col L x σ t (Real.pi / 4)) ∈ D := by
    have hm : 0 < min ε' t₁ := lt_min hε' ht₁0
    have h1 := hR.comp F hFp hFu (by rintro _ ⟨t, ht, rfl⟩; exact hoff t ht) ⟨_, ⟨min ε' t₁ / 2, ⟨by linarith, by linarith [min_le_right ε' t₁]⟩, rfl⟩, hcol _ (mem_strip' (by linarith) (by linarith [min_le_left ε' t₁]) le_rfl le_rfl)⟩
    exact fun t ht => h1 _ ⟨t, ht, rfl⟩
  exact ⟨t₁, ht₁0, fun t ht => ⟨hray t ht, hoff t ht⟩, ht₁N.2⟩

/-- **The ray does not come back to the same arc**, if `D` lies on one side of it only. -/
theorem not_back (hG : GoodCover Q 𝓛) (hσ : σ * σ = 1) (hp : Perp L M x y) {S : Set ℂ} (hR : Region Q S D) (hAS : Q '' geod x y ⊆ S) (hiso : ∀ z ∈ geod x y, ∀ᶠ u in 𝓝 z, u ∈ upper → Q u ∈ S → u ∈ geod x y) (hs : Sees Q D L x y σ) (hone : ¬ Sees Q D L x y (-σ))
    {t₁ : ℝ} (ht₁0 : 0 < t₁) (hray : ∀ t ∈ Ioo 0 t₁, Q (col L x σ t (Real.pi / 4)) ∈ D) (hoff : ∀ t ∈ Ioo 0 t₁, Q (col L x σ t (Real.pi / 4)) ∉ S) {z : ℂ} (hz : z ∈ geod x y) (e : Q z = Q (col L x σ t₁ (Real.pi / 4))) : False := by
  have hq := quarter
  have hcc : ContinuousOn (fun t => col L x σ t (Real.pi / 4)) univ := continuousOn_ray hp.mem hq
  have hcu : ∀ t, col L x σ t (Real.pi / 4) ∈ upper := fun t => col_mem hp.mem t hq
  set F : Set ℂ := (fun t => col L x σ t (Real.pi / 4)) '' Ioo 0 t₁ with hF
  have hFp : IsPreconnected F := isPreconnected_Ioo.image _ (hcc.mono (subset_univ _))
  have hFu : F ⊆ upper := by rintro _ ⟨t, -, rfl⟩; exact hcu t
  -- a deck transformation from the perpendicular to the point
  obtain ⟨g, g1, g2, g3, -⟩ := hG.cover.deck z hz.1 _ (hcu t₁) e
  have hgi : ∀ w ∈ upper, g.onPlane (g.inv.onPlane w) = w := fun w hw => by have := Moebius.onPlane_inv (g := g.inv) (z := w) hw; rwa [Moebius.inv_inv] at this
  have hgz : g.inv.onPlane (col L x σ t₁ (Real.pi / 4)) = z := by rw [← g1]; exact Moebius.onPlane_inv hz.1
  have hgQ : ∀ w ∈ upper, Q (g.inv.onPlane w) = Q w := (show IsDeck Q g from g3).inv
  -- the points of the ray near its end, moved back
  have hback : Tendsto (fun t => g.inv.onPlane (col L x σ t (Real.pi / 4))) (𝓝[<] t₁) (𝓝 z) := by
    have h1 : Tendsto (fun t => col L x σ t (Real.pi / 4)) (𝓝 t₁) (𝓝 (col L x σ t₁ (Real.pi / 4))) := hcc.continuousAt univ_mem
    have h2 : Tendsto g.inv.onPlane (𝓝 (col L x σ t₁ (Real.pi / 4))) (𝓝 (g.inv.onPlane (col L x σ t₁ (Real.pi / 4)))) := (continuousOn_onPlane _).continuousAt (isOpen_upper.mem_nhds (hcu t₁))
    rw [← hgz]
    exact (h2.comp h1).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[<] t₁, t ∈ Ioo 0 t₁ := Ioo_mem_nhdsLT ht₁0
  have : (𝓝[<] t₁).NeBot := nhdsLT_neBot t₁
  -- they are not on the other side
  have hside : ∀ᶠ t in 𝓝[<] t₁, 0 < depth L x σ (g.inv.onPlane (col L x σ t (Real.pi / 4))) := by
    by_contra hno
    refine hone ⟨z, hz, hback.frequently ((Filter.not_eventually.1 hno).and_eventually hev |>.mono ?_)⟩
    rintro t ⟨h1, h2⟩
    have hu : g.inv.onPlane (col L x σ t (Real.pi / 4)) ∈ upper := Moebius.onPlane_im (hcu t)
    refine ⟨hu, ?_, by rw [hgQ _ (hcu t)]; exact hray t h2⟩
    rw [depth_neg]
    have h3 : depth L x σ (g.inv.onPlane (col L x σ t (Real.pi / 4))) ≠ 0 := fun h0 => hoff t h2 (hAS ⟨_, (depth_eq_zero hσ hp hu).1 h0, hgQ _ (hcu t)⟩)
    exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 h1) h3)
  -- the angles
  have ha := arg_mem (Moebius.onPlane_im hz.1 : (toMark L).inv.onPlane z ∈ upper)
  generalize harg : arg ((toMark L).inv.onPlane z) = φ at ha
  obtain ⟨α, hα0, hα1⟩ := exists_between (lt_min hq.1 ha.1)
  obtain ⟨β, hβ0, hβ1⟩ := exists_between (max_lt hq.2 ha.2)
  have hαq : α ≤ Real.pi / 4 := hα1.le.trans (min_le_left _ _)
  have hαφ : α < φ := hα1.trans_le (min_le_right _ _)
  have hβq : Real.pi / 4 ≤ β := (le_max_left _ _).trans hβ0.le
  have hβφ : φ < β := (le_max_right _ _).trans_lt hβ0
  obtain ⟨δ, hδ, hstr⟩ := collar hσ hp hR hiso hs hα0 hβ1
  obtain ⟨t, ⟨h1, h2⟩, h3⟩ := ((hside.and hev).and (hback.eventually (eventually_strip' hσ hp hz hδ (harg ▸ hαφ) (harg ▸ hβφ)))).exists
  have hmem := h3 h1
  -- the strip and the ray together are connected and over `D`
  have hm : 0 < min δ t₁ := lt_min hδ ht₁0
  have hcommon : col L x σ (min δ t₁ / 2) (Real.pi / 4) ∈ strip' L x σ δ α β := mem_strip' (by linarith) (by linarith [min_le_left δ t₁]) hαq hβq
  have hcommon' : col L x σ (min δ t₁ / 2) (Real.pi / 4) ∈ F := ⟨_, ⟨by linarith, by linarith [min_le_right δ t₁]⟩, rfl⟩
  have hconn := (isPreconnected_strip' (σ := σ) hp.mem (ε := δ) hα0 hβ1).union _ hcommon hcommon' hFp
  have hover : ∀ v ∈ strip' L x σ δ α β ∪ F, Q v ∈ D := by
    rintro v (hv | ⟨r, hr, rfl⟩)
    exacts [hstr v hv, hray r hr]
  have hfix := hR.inj _ hconn (union_subset (strip'_subset hp.mem hα0 hβ1) hFu) hover _ (.inl hmem) _ (.inr ⟨t, h2, rfl⟩) (hgQ _ (hcu t))
  have hfix' : g.onPlane (col L x σ t (Real.pi / 4)) = col L x σ t (Real.pi / 4) := (congrArg g.onPlane hfix).symm.trans (hgi _ (hcu t))
  -- so the deck transformation is the identity, and the ray meets the perpendicular again
  have hid := g2 _ (hcu t) hfix'
  rw [hid z hz.1] at g1
  exact ht₁0.ne' ((col_mem_geod hσ hp t₁ hq).1 (g1 ▸ hz))


/-- **The ray through `D` leaves it over `B`.** -/
theorem exists_next (hG : GoodCover Q 𝓛) (hL : L ∈ 𝓛) (hσ : σ * σ = 1) (hp : Perp L M x y) (hR : Region Q (Q '' geod x y ∪ B) D) (hiso : ∀ z ∈ geod x y, ∀ᶠ u in 𝓝 z, u ∈ upper → Q u ∈ Q '' geod x y ∪ B → u ∈ geod x y)
    (hcl : ∀ v ∈ upper, Q v ∈ closure (Q '' geod x y ∪ B) → Q v ∈ Q '' geod x y ∪ B) (hs : Sees Q D L x y σ) (hone : ¬ Sees Q D L x y (-σ)) :
    ∃ t₁ > 0, (∀ t ∈ Ioo 0 t₁, Q (col L x σ t (Real.pi / 4)) ∈ D ∧ Q (col L x σ t (Real.pi / 4)) ∉ Q '' geod x y ∪ B) ∧ Q (col L x σ t₁ (Real.pi / 4)) ∈ B := by
  obtain ⟨t₁, h0, h1, h2⟩ := exists_first hG hL hσ hp hR hiso hcl hs
  refine ⟨t₁, h0, h1, h2.resolve_left ?_⟩
  rintro ⟨z, hz, e⟩
  exact not_back hG hσ hp hR subset_union_left hiso hs hone h0 (fun t ht => (h1 t ht).1) (fun t ht => (h1 t ht).2) hz e

end

end MLC.Waves
