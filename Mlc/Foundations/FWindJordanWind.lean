import Mlc.Foundations.FWindJordanCurve
import Mlc.Foundations.FWindSep
/-!
# Winding numbers of Jordan curves

For a Jordan curve `Γ` (continuous on `[0,1]`, `Γ 0 = Γ 1`, injective on `[0,1)`):

* `exists_log_of_windingNumber_eq`: if `Γ` has the same winding number around `x` and `y`, then
  `z ↦ (z - x)/(z - y)` has a continuous logarithm on the curve;
* `windingNumber_ne_zero_iff` (**winding numbers detect the bounded components**): for `z` off
  `Γ`, `windingNumber Γ z ≠ 0` if and only if the component of `z` in `ℂ ∖ Γ` is bounded;
* `exists_windingNumber_ne_zero`: some point has nonzero winding number (Jordan's theorem in the
  winding-number form, without the value `±1`).

Proof of `⇐`: if the winding number vanished, the logarithm above (with `y` far away) and
Eilenberg's criterion would put `z` in the unbounded component.
-/

open Complex Set Topology Metric Function
open scoped Real

local notation "𝕀" => unitInterval

noncomputable section

namespace MLC.Foundations.Wind

/-- Points of a Jordan curve have one parameter in `[0,1)`, or the two parameters `0, 1`. -/
theorem jordan_param_eq {Γ : C(𝕀, ℂ)} (hloop : Γ 0 = Γ 1) (hinj : InjOn Γ (Ico 0 1))
    {s t : 𝕀} (h : Γ s = Γ t) : s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  have r : ∀ u : 𝕀, u ≠ 1 → u ∈ Ico (0 : 𝕀) 1 := fun u hu => ⟨u.2.1, lt_of_le_of_ne u.2.2 hu⟩
  by_cases hs : s = 1 <;> by_cases ht : t = 1
  · left; rw [hs, ht]
  · subst hs
    have := hinj (r t ht) ⟨le_rfl, zero_lt_one⟩ (by rw [← h, hloop])
    right; right; exact ⟨rfl, this⟩
  · subst ht
    have := hinj (r s hs) ⟨le_rfl, zero_lt_one⟩ (by rw [h, hloop])
    right; left; exact ⟨this, rfl⟩
  · left; exact hinj (r s hs) (r t ht) h

/-- Equal winding numbers around `x` and `y` give a continuous logarithm of `(z - x)/(z - y)`
on a Jordan curve. -/
theorem exists_log_of_windingNumber_eq {Γ : C(𝕀, ℂ)} (hloop : Γ 0 = Γ 1)
    (hinj : InjOn Γ (Ico 0 1)) {x y : ℂ} (hx : x ∉ range Γ) (hy : y ∉ range Γ)
    (hw : windingNumber Γ x = windingNumber Γ y) :
    ∃ L : C(range Γ, ℂ), ∀ z : range Γ, exp (L z) = (z - x) / (z - y) := by
  have hx' : ∀ t, Γ t ≠ x := fun t h => hx ⟨t, h⟩
  have hy' : ∀ t, Γ t ≠ y := fun t h => hy ⟨t, h⟩
  obtain ⟨L₁, hL₁⟩ := exists_lift Γ hx'
  obtain ⟨L₂, hL₂⟩ := exists_lift Γ hy'
  let Λ : 𝕀 → ℂ := fun t => L₁ t - L₂ t
  have hΛ : ∀ t, exp (Λ t) = (Γ t - x) / (Γ t - y) := fun t => by
    simp only [Λ, exp_sub, hL₁, hL₂]
  have hΛ01 : Λ 0 = Λ 1 := by
    have e1 := logChange_eq_of_lift Γ x L₁.continuous hL₁
    have e2 := logChange_eq_of_lift Γ y L₂.continuous hL₂
    rw [logChange_eq_windingNumber Γ hx' hloop] at e1
    rw [logChange_eq_windingNumber Γ hy' hloop, ← hw] at e2
    simp only [Λ]; linear_combination e1 - e2
  -- descend to the curve
  let g : 𝕀 → range Γ := fun t => ⟨Γ t, t, rfl⟩
  have hg : Continuous g := by fun_prop
  have hgq : IsQuotientMap g := hg.isClosedMap.isQuotientMap hg (fun z => by
    obtain ⟨t, ht⟩ := z.2; exact ⟨t, Subtype.ext ht⟩)
  have hwd : ∀ s t, g s = g t → Λ s = Λ t := fun s t h => by
    rcases jordan_param_eq hloop hinj (congrArg Subtype.val h) with h' | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h']
    · rw [h1, h2, hΛ01]
    · rw [h1, h2, hΛ01]
  let L : range Γ → ℂ := fun z => Λ (Classical.choose z.2)
  have hLg : L ∘ g = Λ := funext fun t => hwd _ _ (Subtype.ext (Classical.choose_spec (g t).2))
  have hL : Continuous L := by
    rw [hgq.continuous_iff, hLg]
    exact L₁.continuous.sub L₂.continuous
  refine ⟨⟨L, hL⟩, fun z => ?_⟩
  obtain ⟨t, ht⟩ := z.2
  have hz : z = g t := Subtype.ext ht.symm
  change exp (L z) = _
  rw [hz, show L (g t) = Λ t from congrFun hLg t, hΛ]

/-- **Winding numbers detect the bounded components of the complement of a Jordan curve.** -/
theorem windingNumber_ne_zero_iff {Γ : C(𝕀, ℂ)} (hloop : Γ 0 = Γ 1)
    (hinj : InjOn Γ (Ico 0 1)) {z : ℂ} (hz : z ∉ range Γ) :
    windingNumber Γ z ≠ 0 ↔ Bornology.IsBounded (connectedComponentIn (range Γ)ᶜ z) := by
  have hK : IsCompact (range Γ) := isCompact_range Γ.continuous
  constructor
  · intro hw
    by_contra hnb
    exact hw (windingNumber_eq_zero_of_not_isBounded Γ hloop isPreconnected_connectedComponentIn
      hnb (fun w hw t h => (connectedComponentIn_subset _ _ hw) ⟨t, h⟩)
      (mem_connectedComponentIn hz))
  · intro hb hw0
    obtain ⟨M, hM⟩ := hb.subset_closedBall 0
    obtain ⟨M', hM'⟩ := hK.isBounded.subset_closedBall 0
    set y : ℂ := ((|M| + |M'| + 1 : ℝ) : ℂ) with hydef
    have hyn : ‖y‖ = |M| + |M'| + 1 := by
      rw [hydef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hy : y ∉ range Γ := fun h => by
      have := hM' h; rw [mem_closedBall, dist_zero_right, hyn] at this
      linarith [le_abs_self M', abs_nonneg M]
    have hy0 : windingNumber Γ y = 0 := by
      refine windingNumber_eq_zero_of_norm_lt Γ hloop (w := 0) (fun t => ?_)
      have := hM' ⟨t, rfl⟩
      rw [mem_closedBall, dist_zero_right] at this
      rw [sub_zero, zero_sub, norm_neg, hyn]
      linarith [le_abs_self M', abs_nonneg M]
    have hlog := exists_log_of_windingNumber_eq hloop hinj hz hy (hw0.trans hy0.symm)
    have hyC := (mem_connectedComponentIn_iff_exists_log hK hz hy).mpr hlog
    have := hM hyC
    rw [mem_closedBall, dist_zero_right, hyn] at this
    linarith [le_abs_self M, abs_nonneg M']

/-- **Jordan curves wind around some point**: a Jordan curve has nonzero winding number around
some point of its complement (any point of a bounded component). -/
theorem exists_windingNumber_ne_zero {Γ : C(𝕀, ℂ)} (hloop : Γ 0 = Γ 1)
    (hinj : InjOn Γ (Ico 0 1)) : ∃ z ∉ range Γ, windingNumber Γ z ≠ 0 := by
  have hK : IsCompact (range Γ) := isCompact_range Γ.continuous
  have hnp := jordan_curve_not_isPreconnected Γ hloop hinj
  -- two points in different components
  obtain ⟨M, hM⟩ := hK.isBounded.subset_closedBall 0
  set x : ℂ := ((|M| + 1 : ℝ) : ℂ) with hxdef
  have hxn : ‖x‖ = |M| + 1 := by
    rw [hxdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hx : x ∉ range Γ := fun h => by
    have := hM h; rw [mem_closedBall, dist_zero_right, hxn] at this; linarith [le_abs_self M]
  obtain ⟨y, hy, hxy⟩ : ∃ y ∉ range Γ, y ∉ connectedComponentIn (range Γ)ᶜ x := by
    by_contra h
    push_neg at h
    apply hnp
    have : (range Γ)ᶜ = connectedComponentIn (range Γ)ᶜ x :=
      Subset.antisymm (fun y hy => h y hy) (connectedComponentIn_subset _ _)
    rw [this]; exact isPreconnected_connectedComponentIn
  refine ⟨y, hy, (windingNumber_ne_zero_iff hloop hinj hy).mpr ?_⟩
  -- the component of `y` is bounded: otherwise it would contain far points, joined to `x`
  by_contra hnb
  obtain ⟨w, hw, hwM⟩ : ∃ w ∈ connectedComponentIn (range Γ)ᶜ y, |M| < ‖w‖ := by
    by_contra h; push_neg at h
    exact hnb (isBounded_iff_forall_norm_le.mpr ⟨_, h⟩)
  have hM' : range Γ ⊆ closedBall 0 |M| :=
    hM.trans (closedBall_subset_closedBall (le_abs_self M))
  have hxw := mem_connectedComponentIn_of_norm_gt (abs_nonneg M) hM' (z := x) (w := w)
    (by rw [hxn]; linarith) hwM
  apply hxy
  rw [connectedComponentIn_eq hxw, ← connectedComponentIn_eq hw]
  exact mem_connectedComponentIn hy

end MLC.Foundations.Wind
