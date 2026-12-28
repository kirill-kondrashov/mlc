import MlcUnconditional.SurfaceCores
import MlcUnconditional.HalfPlaneCover

/-!
# The marked intervals over the holes

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

Let `Q` be a holomorphic map of the upper half plane, and `𝒦` a family of sets (the holes). `overHole Q K` is the open set of the real points near which `Q` tends to `K`. A *mark* is a bounded interval that is a component of some `overHole Q K`, `K ∈ 𝒦`, and whose ends are fixed by some deck transformation other than the identity: `marks Q 𝒦`.

* `over_moved`: a deck transformation moves `overHole Q K` into itself.
* **`keeps_marks`**: every deck transformation keeps the family of the marks, if no mark has all other real points over the holes (this excludes rings).
* **`markedCover_marks`**: so a covering of a plane domain by the half plane is a `MarkedCover` with the family of its marks.

There are marks over the holes: `HoleMarks.lean`.
-/

open Set Metric Filter Topology

namespace MLC.Waves

noncomputable section

namespace Moebius

variable {g h : Moebius} {x y s e : ℝ}

/-- The inverse. -/
def inv (g : Moebius) : Moebius := ⟨g.s, -g.q, -g.r, g.p, by linear_combination g.det⟩

lemma den_inv (hx : g.den x ≠ 0) : g.inv.den (g.onLine x) = 1 / g.den x := by
  have hd := g.det
  rw [eq_div_iff hx, den, onLine]
  simp only [inv]
  field_simp
  simp only [den]
  linear_combination hd

lemma den_inv_ne (hx : g.den x ≠ 0) : g.inv.den (g.onLine x) ≠ 0 := by rw [den_inv hx]; exact one_div_ne_zero hx

lemma onLine_inv (hx : g.den x ≠ 0) : g.inv.onLine (g.onLine x) = x := by
  have hd := g.det
  rw [onLine, den_inv hx, div_eq_iff (one_div_ne_zero hx), onLine]
  simp only [inv]
  field_simp
  simp only [den]
  linear_combination x * hd

lemma inv_inv : g.inv.inv = g := by cases g; simp [inv]

lemma onPlane_inv {z : ℂ} (hz : 0 < z.im) : g.inv.onPlane (g.onPlane z) = z := by
  have h1 := den_ne (g := g) hz
  have h2 := den_ne (g := g.inv) (onPlane_im (g := g) hz)
  have h3 : g.onPlane z * (g.r * z + g.s) = g.p * z + g.q := div_mul_cancel₀ _ h1
  rw [onPlane, div_eq_iff h2]
  simp only [inv]; push_cast
  linear_combination h3

/-- Different points have different images. -/
lemma onLine_inj (hx : g.den x ≠ 0) (hy : g.den y ≠ 0) (h : g.onLine x = g.onLine y) : x = y := by
  rw [← onLine_inv hx, h, onLine_inv hy]

lemma continuousAt_onLine (hx : g.den x ≠ 0) : ContinuousAt g.onLine x := by
  have h1 : Continuous fun x : ℝ => g.p * x + g.q := by fun_prop
  exact h1.continuousAt.div g.continuous_den.continuousAt hx

lemma continuousAt_onPlane (hx : g.den x ≠ 0) : ContinuousAt g.onPlane (x : ℂ) := by
  have h1 : Continuous fun z : ℂ => (g.p : ℂ) * z + g.q := by fun_prop
  have h2 : Continuous fun z : ℂ => (g.r : ℂ) * z + g.s := by fun_prop
  exact h1.continuousAt.div h2.continuousAt (by have : ((g.den x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx
                                                simpa [den] using this)

lemma onPlane_ofReal : g.onPlane (x : ℂ) = (g.onLine x : ℂ) := by simp [onPlane, onLine, den]

/-- **Between a point and a pole every value on one side is taken.** -/
lemma exists_hit (hx : g.den x ≠ 0) (hs : g.den s = 0) (he : 0 < (e - g.onLine x) * (s - x)) : ∃ θ ∈ Ioo (0 : ℝ) 1, g.den (x + θ * (s - x)) ≠ 0 ∧ g.onLine (x + θ * (s - x)) = e := by
  set d := g.den x with hd
  set δ := e - g.onLine x with hδ
  have hd2 : 0 < d ^ 2 := by positivity
  have hsx : s - x ≠ 0 := right_ne_zero_of_mul he.ne'
  have hr : g.r * (s - x) = -d := by simp only [den] at hs hd; linarith
  -- the ratio
  set D := (s - x) ^ 2 + δ * (s - x) * d ^ 2 with hD
  have hs2 : 0 < (s - x) ^ 2 := by positivity
  have hD0 : 0 < D := by have := mul_pos he hd2; rw [hD]; linarith
  set θ := δ * (s - x) * d ^ 2 / D with hθ
  have hθ1 : θ * D = δ * (s - x) * d ^ 2 := div_mul_cancel₀ _ hD0.ne'
  have hden : g.den (x + θ * (s - x)) = d * (1 - θ) := by
    have : g.den (x + θ * (s - x)) = d + θ * (g.r * (s - x)) := by rw [hd]; simp only [den]; ring
    rw [this, hr]; ring
  have hθ2 : θ < 1 := by rw [hθ, div_lt_one hD0, hD]; linarith
  have hθ0 : 0 < θ := div_pos (mul_pos he hd2) hD0
  have hne : g.den (x + θ * (s - x)) ≠ 0 := by rw [hden]; exact mul_ne_zero hx (by linarith)
  refine ⟨θ, ⟨hθ0, hθ2⟩, hne, ?_⟩
  have h1 := onLine_sub hne hx
  have h2 : (x + θ * (s - x) - x) / (g.den (x + θ * (s - x)) * g.den x) = δ := by
    rw [div_eq_iff (mul_ne_zero hne hx), hden]
    refine mul_right_cancel₀ hsx ?_
    have h3 : θ * ((s - x) ^ 2 + δ * (s - x) * d ^ 2) = δ * (s - x) * d ^ 2 := hθ1
    linear_combination h3
  rw [h2] at h1; rw [hδ] at h1; linarith

end Moebius

variable {Q : ℂ → ℂ} {K : Set ℂ} {𝒦 : Set (Set ℂ)} {g : Moebius} {L M : Seg}

/-- A Möbius map under which `Q` is invariant. -/
def IsDeck (Q : ℂ → ℂ) (g : Moebius) : Prop := ∀ v ∈ upper, Q (g.onPlane v) = Q v

lemma IsDeck.inv (h : IsDeck Q g) : IsDeck Q g.inv := fun v hv => by
  have h1 : 0 < (g.inv.onPlane v).im := Moebius.onPlane_im hv
  have h2 := h _ h1
  have h3 := Moebius.onPlane_inv (g := g.inv) (z := v) hv
  rw [Moebius.inv_inv] at h3
  rw [h3] at h2
  exact h2.symm

lemma IsDeck.comp {m : Moebius} (hm : IsDeck Q m) (h : IsDeck Q g) : IsDeck Q (m.comp g) := fun v hv => by
  rw [Moebius.onPlane_comp hv, hm _ (Moebius.onPlane_im hv), h v hv]

/-- The real points at which `Q` tends to `K`. -/
def limitSet (Q : ℂ → ℂ) (K : Set ℂ) : Set ℝ := {x | Tendsto (fun z => infDist (Q z) K) (𝓝[upper] (x : ℂ)) (𝓝 0)}

/-- The open part of it. -/
def overHole (Q : ℂ → ℂ) (K : Set ℂ) : Set ℝ := interior (limitSet Q K)

lemma limitSet_moved (h : IsDeck Q g) {x : ℝ} (hx : g.den x ≠ 0) (hxK : x ∈ limitSet Q K) : g.onLine x ∈ limitSet Q K := by
  have h1 : ContinuousAt g.inv.onPlane (g.onLine x : ℂ) := Moebius.continuousAt_onPlane (Moebius.den_inv_ne hx)
  have h2 : Tendsto g.inv.onPlane (𝓝[upper] (g.onLine x : ℂ)) (𝓝[upper] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := h1.tendsto
      rw [Moebius.onPlane_ofReal, Moebius.onLine_inv hx] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using Moebius.onPlane_im hz
  refine ((show Tendsto _ _ _ from hxK).comp h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Function.comp_apply, h.inv z hz]

/-- **Deck transformations move the set over a hole into itself.** -/
lemma over_moved (h : IsDeck Q g) {x : ℝ} (hx : g.den x ≠ 0) (hxK : x ∈ overHole Q K) : g.onLine x ∈ overHole Q K := by
  rw [overHole, mem_interior_iff_mem_nhds] at hxK ⊢
  have h1 : ContinuousAt g.inv.onLine (g.onLine x) := Moebius.continuousAt_onLine (Moebius.den_inv_ne hx)
  have h2 : ∀ᶠ y in 𝓝 (g.onLine x), g.inv.onLine y ∈ limitSet Q K := h1.eventually (by rw [Moebius.onLine_inv hx]; exact hxK)
  have h3 : ∀ᶠ y in 𝓝 (g.onLine x), g.inv.den y ≠ 0 := g.inv.continuous_den.continuousAt.eventually_ne (Moebius.den_inv_ne hx)
  filter_upwards [h2, h3] with y hy hy'
  have h4 := limitSet_moved h (x := g.inv.onLine y) (by have := Moebius.den_inv_ne hy'; rwa [Moebius.inv_inv] at this) hy
  have h5 := Moebius.onLine_inv hy'
  rw [Moebius.inv_inv] at h5
  rwa [h5] at h4

lemma over_of_moved (h : IsDeck Q g) {x : ℝ} (hx : g.den x ≠ 0) (hxK : g.onLine x ∈ overHole Q K) : x ∈ overHole Q K := by
  have := over_moved h.inv (Moebius.den_inv_ne hx) hxK
  rwa [Moebius.onLine_inv hx] at this

/-- **The marked intervals.** -/
def marks (Q : ℂ → ℂ) (𝒦 : Set (Set ℂ)) : Set Seg := {L | (∃ K ∈ 𝒦, Ioo L.a L.b ⊆ overHole Q K) ∧ (∀ K ∈ 𝒦, L.a ∉ overHole Q K ∧ L.b ∉ overHole Q K) ∧
  ∃ h : Moebius, IsDeck Q h ∧ (∃ v ∈ upper, h.onPlane v ≠ v) ∧ h.den L.a ≠ 0 ∧ h.den L.b ≠ 0 ∧ h.onLine L.a = L.a ∧ h.onLine L.b = L.b}

/-- An interval that is moved into a mark at an inner point is moved onto it. -/
lemma moved_of_inner (hg : IsDeck Q g) (hL : L ∈ marks Q 𝒦) (hM : M ∈ marks Q 𝒦) {x : ℝ} (hx : x ∈ Ioo L.a L.b) (hd : g.den x ≠ 0) (hxM : g.onLine x ∈ Icc M.a M.b) : ∃ h : g.Fits L, Moebius.seg h = M := by
  obtain ⟨⟨K, hK, hLK⟩, hLe, -⟩ := hL
  obtain ⟨⟨K', hK', hMK⟩, hMe, -⟩ := hM
  have h1 : g.onLine x ∈ overHole Q K := over_moved hg hd (hLK hx)
  have h2 : g.onLine x ∈ Ioo M.a M.b := ⟨lt_of_le_of_ne hxM.1 fun e => (hMe K hK).1 (e ▸ h1), lt_of_le_of_ne hxM.2 fun e => (hMe K hK).2 (e ▸ h1)⟩
  -- there is no pole in the interval
  have hne : ∀ s ∈ Icc L.a L.b, g.den s ≠ 0 := by
    intro s hs hs0
    have hin : ∀ θ ∈ Ioo (0 : ℝ) 1, x + θ * (s - x) ∈ Ioo L.a L.b := fun θ hθ => by
      constructor <;> nlinarith [hx.1, hx.2, hs.1, hs.2, hθ.1, hθ.2]
    have hsx : s ≠ x := fun e => hd (e ▸ hs0)
    rcases lt_or_gt_of_ne hsx with hlt | hlt
    · obtain ⟨θ, hθ, t1, t2⟩ := Moebius.exists_hit (e := M.a) hd hs0 (mul_pos_of_neg_of_neg (by linarith [h2.1]) (by linarith))
      exact (hMe K hK).1 (t2 ▸ over_moved hg t1 (hLK (hin θ hθ)))
    · obtain ⟨θ, hθ, t1, t2⟩ := Moebius.exists_hit (e := M.b) hd hs0 (mul_pos (by linarith [h2.2]) (by linarith))
      exact (hMe K hK).2 (t2 ▸ over_moved hg t1 (hLK (hin θ hθ)))
  have hfit := Moebius.fits_of_ne hne
  refine ⟨hfit, ?_⟩
  have da := hne _ (Moebius.left_mem L)
  have db := hne _ (Moebius.right_mem L)
  -- the open image is over `K`
  have himg : ∀ y ∈ Ioo (g.onLine L.a) (g.onLine L.b), y ∈ overHole Q K := by
    intro y hy
    have hc : ContinuousOn g.onLine (Icc L.a L.b) := fun t ht => (Moebius.continuousAt_onLine (hne t ht)).continuousWithinAt
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Ioo L.lt.le hc hy
    exact over_moved hg (hne t (Ioo_subset_Icc_self ht)) (hLK ht)
  have hx1 : g.onLine L.a < g.onLine x := lt_of_le_of_ne (hfit.mono (Moebius.left_mem L) (Ioo_subset_Icc_self hx) hx.1.le) fun e => hx.1.ne (Moebius.onLine_inj da hd e)
  have hx2 : g.onLine x < g.onLine L.b := lt_of_le_of_ne (hfit.mono (Ioo_subset_Icc_self hx) (Moebius.right_mem L) hx.2.le) fun e => hx.2.ne (Moebius.onLine_inj hd db e)
  have ha : g.onLine L.a ∉ overHole Q K' := fun h => (hLe K' hK').1 (over_of_moved hg da h)
  have hb : g.onLine L.b ∉ overHole Q K' := fun h => (hLe K' hK').2 (over_of_moved hg db h)
  refine Seg.ext ?_ ?_
  · refine le_antisymm (not_lt.1 fun h => ha (hMK ⟨h, hx1.trans h2.2⟩)) (not_lt.1 fun h => (hMe K hK).1 (himg _ ⟨h, h2.1.trans hx2⟩))
  · refine le_antisymm (not_lt.1 fun h => (hMe K hK).2 (himg _ ⟨hx1.trans h2.2, h⟩)) (not_lt.1 fun h => hb (hMK ⟨h2.1.trans hx2, h⟩))

/-- Not all other real points are over the holes. -/
def NotRing (Q : ℂ → ℂ) (𝒦 : Set (Set ℂ)) : Prop := ∀ M ∈ marks Q 𝒦, ∃ t : ℝ, t ∉ Icc M.a M.b ∧ ∀ K ∈ 𝒦, t ∉ overHole Q K

/-- A mark is moved onto a mark, if the right ends correspond. -/
lemma moved_of_right (hg : IsDeck Q g) (hL : L ∈ marks Q 𝒦) (hM : M ∈ marks Q 𝒦) (hd : g.den L.b ≠ 0) (h : g.onLine L.b = M.b) : ∃ h : g.Fits L, Moebius.seg h = M := by
  -- a point near the end
  have h1 : ∀ᶠ x in 𝓝[<] L.b, g.den x ≠ 0 := (g.continuous_den.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ x in 𝓝[<] L.b, M.a < g.onLine x := ((Moebius.continuousAt_onLine hd).eventually (lt_mem_nhds (by rw [h]; exact M.lt))).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ x in 𝓝[<] L.b, 0 < g.den x * g.den L.b := by
    have hc : Continuous fun x => g.den x * g.den L.b := g.continuous_den.mul continuous_const
    exact (hc.continuousAt.eventually (lt_mem_nhds (show 0 < g.den L.b * g.den L.b from mul_self_pos.2 hd))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, x1, x2, x3, x4⟩ := (h1.and (h2.and (h3.and (Ioo_mem_nhdsLT L.lt)))).exists
  refine moved_of_inner hg hL hM x4 x1 ⟨x2.le, ?_⟩
  have h4 := Moebius.onLine_sub x1 hd
  have h5 : (x - L.b) / (g.den x * g.den L.b) < 0 := div_neg_of_neg_of_pos (by linarith [x4.2]) x3
  linarith

lemma moved_of_left (hg : IsDeck Q g) (hL : L ∈ marks Q 𝒦) (hM : M ∈ marks Q 𝒦) (hd : g.den L.a ≠ 0) (h : g.onLine L.a = M.a) : ∃ h : g.Fits L, Moebius.seg h = M := by
  have h1 : ∀ᶠ x in 𝓝[>] L.a, g.den x ≠ 0 := (g.continuous_den.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ x in 𝓝[>] L.a, g.onLine x < M.b := ((Moebius.continuousAt_onLine hd).eventually (gt_mem_nhds (by rw [h]; exact M.lt))).filter_mono nhdsWithin_le_nhds
  have h3 : ∀ᶠ x in 𝓝[>] L.a, 0 < g.den x * g.den L.a := by
    have hc : Continuous fun x => g.den x * g.den L.a := g.continuous_den.mul continuous_const
    exact (hc.continuousAt.eventually (lt_mem_nhds (show 0 < g.den L.a * g.den L.a from mul_self_pos.2 hd))).filter_mono nhdsWithin_le_nhds
  obtain ⟨x, x1, x2, x3, x4⟩ := (h1.and (h2.and (h3.and (Ioo_mem_nhdsGT L.lt)))).exists
  refine moved_of_inner hg hL hM x4 x1 ⟨?_, x2.le⟩
  have h4 := Moebius.onLine_sub x1 hd
  have h5 : 0 < (x - L.a) / (g.den x * g.den L.a) := div_pos (by linarith [x4.1]) x3
  linarith

/-- **Opposite ends of marks do not correspond.** -/
lemma not_opposite (hNR : NotRing Q 𝒦) (hg : IsDeck Q g) (hL : L ∈ marks Q 𝒦) (hM : M ∈ marks Q 𝒦) (hd : g.den L.b ≠ 0) (h : g.onLine L.b = M.a) : False := by
  have hL0 := hL
  have hM0 := hM
  obtain ⟨⟨K, hK, hLK⟩, hLe, -⟩ := hL
  obtain ⟨-, hMe, f, hf, ⟨v, hv, hfv⟩, fa, fb, fa', fb'⟩ := hM
  -- `k = g⁻¹ f g` keeps `L`, so it fixes both ends of `L`
  set k := g.inv.comp (f.comp g) with hk
  have hkd : IsDeck Q k := hg.inv.comp (hf.comp hg)
  have key : ∀ {x : ℝ}, g.den x ≠ 0 → f.den (g.onLine x) ≠ 0 → f.onLine (g.onLine x) = g.onLine x → k.den x ≠ 0 ∧ k.onLine x = x := by
    intro x h1 h2 h3
    have h4 : (f.comp g).den x ≠ 0 := by rw [Moebius.den_comp h1]; exact mul_ne_zero h2 h1
    have h5 : (f.comp g).onLine x = g.onLine x := by rw [Moebius.onLine_comp h1 h2, h3]
    have h6 : g.inv.den ((f.comp g).onLine x) ≠ 0 := by rw [h5]; exact Moebius.den_inv_ne h1
    exact ⟨by rw [hk, Moebius.den_comp h4]; exact mul_ne_zero h6 h4, by rw [hk, Moebius.onLine_comp h4 h6, h5, Moebius.onLine_inv h1]⟩
  obtain ⟨kb, kb'⟩ := key hd (by rw [h]; exact fa) (by rw [h]; exact fa')
  obtain ⟨kf, kL⟩ := moved_of_right hkd hL0 hL0 kb kb'
  have ka := kf.ne (Moebius.left_mem L)
  have ka' : k.onLine L.a = L.a := congrArg Seg.a kL
  -- `k` is not the identity
  have hkv : ∃ w ∈ upper, k.onPlane w ≠ w := by
    have hw : 0 < (g.inv.onPlane v).im := Moebius.onPlane_im hv
    refine ⟨g.inv.onPlane v, hw, fun e => hfv ?_⟩
    have e1 : g.onPlane (g.inv.onPlane v) = v := by have := Moebius.onPlane_inv (g := g.inv) (z := v) hv; rwa [Moebius.inv_inv] at this
    have e2 : 0 < (g.onPlane (g.inv.onPlane v)).im := Moebius.onPlane_im hw
    rw [hk, Moebius.onPlane_comp hw, Moebius.onPlane_comp hw, e1] at e
    have e3 := congrArg g.onPlane e
    rw [e1] at e3
    have e4 := Moebius.onPlane_inv (g := g.inv) (z := f.onPlane v) (Moebius.onPlane_im hv)
    rw [Moebius.inv_inv] at e4
    rw [← e4]; exact e3
  obtain ⟨w, hw, hkw⟩ := hkv
  by_cases h0 : g.inv.den M.b = 0
  · -- `k` fixes infinity
    have e1 : g.p = g.r * M.b := by simp only [Moebius.den, Moebius.inv] at h0; linarith
    have e2 : f.p * M.b + f.q = M.b * (f.r * M.b + f.s) := by
      have := fb'; rw [Moebius.onLine, div_eq_iff fb] at this; exact this
    have kr : k.r = 0 := by
      simp only [hk, Moebius.comp, Moebius.inv]
      rw [e1]; linear_combination (-(g.r ^ 2)) * e2
    have e3 : k.p * L.a + k.q = L.a * k.s := by
      have := ka'; rw [Moebius.onLine, div_eq_iff ka, Moebius.den, kr, zero_mul, zero_add] at this; exact this
    have e4 : k.p * L.b + k.q = L.b * k.s := by
      have := kb'; rw [Moebius.onLine, div_eq_iff kb, Moebius.den, kr, zero_mul, zero_add] at this; exact this
    have e5 : k.p = k.s := mul_left_cancel₀ (sub_ne_zero.2 L.lt.ne) (by linear_combination e3 - e4)
    have e6 : k.q = 0 := by rw [e5] at e3; linarith
    have e7 := Moebius.den_ne (g := k) hw
    refine hkw ?_
    rw [Moebius.onPlane, div_eq_iff e7, kr, e6, e5]; push_cast; ring
  · -- `k` fixes the point `u` over `M.b`
    set u := g.inv.onLine M.b with hu
    have u1 : g.den u ≠ 0 := by have := Moebius.den_inv_ne h0; rwa [Moebius.inv_inv] at this
    have u2 : g.onLine u = M.b := by have := Moebius.onLine_inv h0; rwa [Moebius.inv_inv] at this
    obtain ⟨ku, ku'⟩ := key u1 (by rw [u2]; exact fb) (by rw [u2]; exact fb')
    have ub : u ≠ L.b := fun e => by rw [e, h] at u2; exact M.lt.ne u2
    by_cases ua : u = L.a
    · -- the two intervals cover the line
      rw [ua] at u1 u2
      obtain ⟨p, hp, hp0⟩ : ∃ p ∈ Icc L.a L.b, g.den p = 0 := by
        by_contra hno
        push Not at hno
        have := (Moebius.fits_of_ne hno).mono (Moebius.left_mem L) (Moebius.right_mem L) L.lt.le
        rw [u2, h] at this
        exact absurd M.lt (not_lt.2 this)
      have pa : L.a < p := lt_of_le_of_ne hp.1 fun e => u1 (e ▸ hp0)
      have pb : p < L.b := lt_of_le_of_ne hp.2 fun e => hd (e ▸ hp0)
      obtain ⟨t, ht, ht'⟩ := hNR M hM0
      refine ht' K hK ?_
      rcases lt_or_ge t M.a with h1 | h1
      · obtain ⟨θ, hθ, a1, a2⟩ := Moebius.exists_hit (e := t) hd hp0 (mul_pos_of_neg_of_neg (by rw [h]; linarith) (by linarith))
        exact a2 ▸ over_moved hg a1 (hLK ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩)
      · have h2 : M.b < t := not_le.1 fun h2 => ht ⟨h1, h2⟩
        obtain ⟨θ, hθ, a1, a2⟩ := Moebius.exists_hit (e := t) u1 hp0 (mul_pos (by rw [u2]; linarith) (by linarith))
        exact a2 ▸ over_moved hg a1 (hLK ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩)
    · exact hkw (Moebius.eq_id_of_fixed L.lt.ne (Ne.symm ua) (Ne.symm ub) ka kb ku ka' kb' ku' w hw)

/-- **Deck transformations keep the marks.** -/
theorem keeps_marks (hNR : NotRing Q 𝒦) (hg : IsDeck Q g) : Keeps g (marks Q 𝒦) := by
  intro L hL M hM x hx hd hxM
  obtain ⟨⟨K', hK', hMK⟩, hMe, -⟩ := id hM
  have hLe := hL.2.1
  rcases eq_or_lt_of_le hx.1 with e | h1
  · -- the left end
    subst e
    have h2 : g.onLine L.a ∉ overHole Q K' := fun h => (hLe K' hK').1 (over_of_moved hg hd h)
    rcases eq_or_lt_of_le hxM.1 with e | h3
    · exact moved_of_left hg hL hM hd e.symm
    rcases eq_or_lt_of_le hxM.2 with e | h4
    · -- the inverse moves the right end of `M` to the left end of `L`
      exfalso
      refine not_opposite hNR hg.inv hM hL (by rw [← e]; exact Moebius.den_inv_ne hd) ?_
      rw [← e]; exact Moebius.onLine_inv hd
    · exact absurd (hMK ⟨h3, h4⟩) h2
  rcases eq_or_lt_of_le hx.2 with e | h2
  · -- the right end
    subst e
    have h2 : g.onLine L.b ∉ overHole Q K' := fun h => (hLe K' hK').2 (over_of_moved hg hd h)
    rcases eq_or_lt_of_le hxM.2 with e | h3
    · exact moved_of_right hg hL hM hd e
    rcases eq_or_lt_of_le hxM.1 with e | h4
    · exact (not_opposite hNR hg hL hM hd e.symm).elim
    · exact absurd (hMK ⟨h4, h3⟩) h2
  · exact moved_of_inner hg hL hM ⟨h1, h2⟩ hd hxM

/-- **A covering by the half plane with its marks.** -/
theorem markedCover_marks (hQ : DifferentiableOn ℂ Q upper) (hNR : NotRing Q 𝒦)
    (hdeck : ∀ z ∈ upper, ∀ w ∈ upper, Q z = Q w → ∃ m : Moebius, m.onPlane z = w ∧ (∀ v ∈ upper, Q (m.onPlane v) = Q v) ∧ ((∃ v ∈ upper, m.onPlane v = v) → ∀ v ∈ upper, m.onPlane v = v)) : MarkedCover Q (marks Q 𝒦) :=
  ⟨hQ, fun z hz w hw e => by
    obtain ⟨m, m1, m2, m3⟩ := hdeck z hz w hw e
    exact ⟨m, m1, fun v hv hfix => m3 ⟨v, hv, hfix⟩, m2, keeps_marks hNR m2⟩⟩

end

end MLC.Waves
