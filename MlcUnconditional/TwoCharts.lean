import MlcUnconditional.PolarChart

/-!
# Two perpendiculars without a hole between them

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal; no Jordan curve theorem.

Let `A`, `B` be two disjoint perpendiculars between the same two holes. In the polar charts at the two holes, `Q₁` and `Q₂`, they are half circles around `0`, of radii `ρ`, `ρ'` and `r`, `r'`. The real Möbius maps `τ`, `τ'` go from the first chart to the second one, over the same points, and turn the half circle `ρ` into `r` and `ρ'` into `r'`, with the ends exchanged.

* `norm_side`: such a map exchanges the outside and the inside.
* **`charts_eq`**: if the ring between `ρ` and `ρ'` is free near the first hole, and that between `r'` and `r` near the second one, and the part of the surface on that side is simply connected, then `τ = τ'`: the two perpendiculars belong to one class.
-/

open Set Metric Filter Topology Complex

namespace MLC.Waves

noncomputable section

open PolarChart

/-- **The outside and the inside are exchanged.** -/
lemma norm_side {τ : Moebius} {ρ r : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (d1 : τ.den ρ ≠ 0) (d2 : τ.den (-ρ) ≠ 0) (e1 : τ.onLine ρ = -r) (e2 : τ.onLine (-ρ) = r) {v : ℂ} (hv : v ∈ upper) :
    (ρ < ‖v‖ → ‖τ.onPlane v‖ < r) ∧ (‖v‖ < ρ → r < ‖τ.onPlane v‖) := by
  have hj : τ.den ρ * τ.den (-ρ) < 0 := by
    have h1 := Moebius.onLine_sub d1 d2
    rw [e1, e2] at h1
    by_contra h2
    have h3 : 0 ≤ (ρ - -ρ) / (τ.den ρ * τ.den (-ρ)) := div_nonneg (by linarith) (not_lt.1 h2)
    linarith
  have hJ : 0 < normSq (τ.r * v + τ.s) := normSq_pos.2 (Moebius.den_ne hv)
  -- the product of the distances to the ends
  have key : (‖τ.onPlane v‖ ^ 2 - r ^ 2) * (normSq (τ.r * v + τ.s) * (τ.den ρ * τ.den (-ρ))) = ‖v‖ ^ 2 - ρ ^ 2 := by
    have s1 := Moebius.onPlane_sub (g := τ) hv d1
    have s2 := Moebius.onPlane_sub (g := τ) hv d2
    rw [e1] at s1
    rw [e2] at s2
    have d1c : (τ.den ρ : ℂ) ≠ 0 := by exact_mod_cast d1
    have d2c : (τ.den (-ρ) : ℂ) ≠ 0 := by exact_mod_cast d2
    have hJc := Moebius.den_ne (g := τ) hv
    have p1 : (τ.onPlane v - ((-r : ℝ) : ℂ)) * ((τ.r * v + τ.s) * τ.den ρ) = v - ρ := by rw [s1, div_mul_cancel₀ _ (mul_ne_zero hJc d1c)]
    have p2 : (τ.onPlane v - (r : ℂ)) * ((τ.r * v + τ.s) * τ.den (-ρ)) = v - ((-ρ : ℝ) : ℂ) := by rw [s2, div_mul_cancel₀ _ (mul_ne_zero hJc d2c)]
    have p3 := congrArg re (congrArg₂ (fun a b => a * (starRingEnd ℂ) b) p1 p2)
    have q1 : ((τ.onPlane v - ((-r : ℝ) : ℂ)) * ((τ.r * v + τ.s) * τ.den ρ) * (starRingEnd ℂ) ((τ.onPlane v - (r : ℂ)) * ((τ.r * v + τ.s) * τ.den (-ρ)))).re = (‖τ.onPlane v‖ ^ 2 - r ^ 2) * (normSq (τ.r * v + τ.s) * (τ.den ρ * τ.den (-ρ))) := by
      have e3 : (τ.onPlane v - ((-r : ℝ) : ℂ)) * ((τ.r * v + τ.s) * τ.den ρ) * (starRingEnd ℂ) ((τ.onPlane v - (r : ℂ)) * ((τ.r * v + τ.s) * τ.den (-ρ))) = ((τ.onPlane v + r) * (starRingEnd ℂ) (τ.onPlane v - r)) * ((normSq (τ.r * v + τ.s) * (τ.den ρ * τ.den (-ρ)) : ℝ) : ℂ) := by
        push_cast
        rw [← mul_conj]
        simp only [map_mul, map_sub, conj_ofReal]; ring
      rw [e3, re_mul_ofReal]
      congr 1
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [mul_re, add_re, add_im, conj_re, conj_im, sub_re, sub_im, ofReal_re, ofReal_im]; ring
    have q2 : ((v - (ρ : ℂ)) * (starRingEnd ℂ) (v - ((-ρ : ℝ) : ℂ))).re = ‖v‖ ^ 2 - ρ ^ 2 := by
      rw [← normSq_eq_norm_sq, normSq_apply]
      simp only [mul_re, conj_re, conj_im, sub_re, sub_im, ofReal_re, ofReal_im]; ring
    rw [q1, q2] at p3
    exact p3
  have hneg : normSq (τ.r * v + τ.s) * (τ.den ρ * τ.den (-ρ)) < 0 := mul_neg_of_pos_of_neg hJ hj
  constructor
  · intro h
    have h1 : 0 < ‖v‖ ^ 2 - ρ ^ 2 := by nlinarith
    rw [← key] at h1
    have h2 : ‖τ.onPlane v‖ ^ 2 - r ^ 2 < 0 := by
      by_contra h3
      exact absurd h1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (not_lt.1 h3) hneg.le))
    exact lt_of_pow_lt_pow_left₀ 2 hr.le (by linarith)
  · intro h
    have h1 : ‖v‖ ^ 2 - ρ ^ 2 < 0 := by nlinarith [norm_nonneg v]
    rw [← key] at h1
    have h2 : 0 < ‖τ.onPlane v‖ ^ 2 - r ^ 2 := by
      by_contra h3
      exact absurd h1 (not_lt.2 (mul_nonneg_of_nonpos_of_nonpos (not_lt.1 h3) hneg.le))
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

/-- A polar rectangle. -/
def rect (r₀ r₁ θ₀ θ₁ : ℝ) : Set ℂ := (fun p : ℝ × ℝ => pt p.1 p.2) '' (Ioo r₀ r₁ ×ˢ Icc θ₀ θ₁)

lemma isPreconnected_rect (r₀ r₁ θ₀ θ₁ : ℝ) : IsPreconnected (rect r₀ r₁ θ₀ θ₁) := (isPreconnected_Ioo.prod isPreconnected_Icc).image _ continuous_pt.continuousOn

lemma rect_subset {r₀ r₁ θ₀ θ₁ : ℝ} (h0 : 0 ≤ r₀) (h1 : 0 < θ₀) (h2 : θ₁ < Real.pi) : rect r₀ r₁ θ₀ θ₁ ⊆ upper := by
  rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
  exact pt_mem (h0.trans_lt hr.1) ⟨h1.trans_le hθ.1, hθ.2.trans_lt h2⟩

lemma pt_norm_arg (v : ℂ) : pt ‖v‖ (arg v) = v := norm_mul_exp_arg_mul_I v

lemma arg_mem {v : ℂ} (hv : v ∈ upper) : arg v ∈ Ioo 0 Real.pi := by
  have hv' : 0 < v.im := hv
  exact ⟨lt_of_le_of_ne (arg_nonneg_iff.2 hv'.le) fun h0 => hv'.ne' (arg_eq_zero_iff.1 h0.symm).2, lt_of_le_of_ne (arg_le_pi v) fun h0 => hv'.ne' (arg_eq_pi_iff.1 h0).2⟩

/-- Points that tend to an inner point of an edge from the right side are in the rectangle. -/
lemma eventually_mem_rect {ι : Type*} {𝓕 : Filter ι} {u : ι → ℂ} {p : ℂ} (hp : p ∈ upper) (hu : Tendsto u 𝓕 (𝓝 p)) {r₀ r₁ θ₀ θ₁ : ℝ} (hr0 : ‖p‖ = r₀) (hr1 : r₀ < r₁) (h0 : θ₀ < arg p) (h1 : arg p < θ₁) (hside : ∀ᶠ i in 𝓕, r₀ < ‖u i‖) : ∀ᶠ i in 𝓕, u i ∈ rect r₀ r₁ θ₀ θ₁ := by
  have a1 : Tendsto (fun i => ‖u i‖) 𝓕 (𝓝 ‖p‖) := (continuous_norm.tendsto p).comp hu
  have a2 : Tendsto (fun i => arg (u i)) 𝓕 (𝓝 (arg p)) := (continuousAt_arg (upper_subset_slit hp)).tendsto.comp hu
  filter_upwards [hside, a1.eventually (gt_mem_nhds (by rw [hr0]; exact hr1)), a2.eventually (lt_mem_nhds h0), a2.eventually (gt_mem_nhds h1)] with i b1 b2 b3 b4
  exact ⟨(‖u i‖, arg (u i)), ⟨⟨b1, b2⟩, b3.le, b4.le⟩, pt_norm_arg _⟩

/-- **Two perpendiculars without a hole between them belong to one class.** -/
theorem charts_eq {Q₁ Q₂ : ℂ → ℂ} {A B D : Set ℂ} {ρ ρ' r r' : ℝ} (c₁ : PolarChart Q₁ A B ρ ρ') (c₂ : PolarChart Q₂ A B r r')
    (hρ : ρ < ρ') (hr : r' < r) (free₁ : ∀ v ∈ upper, 0 < v.re → ρ < ‖v‖ → ‖v‖ < ρ' → Q₁ v ∉ A ∪ B) (free₂ : ∀ v ∈ upper, 0 < v.re → r' < ‖v‖ → ‖v‖ < r → Q₂ v ∉ A ∪ B)
    {τ τ' : Moebius} (hτ : ∀ v ∈ upper, Q₂ (τ.onPlane v) = Q₁ v) (hτ' : ∀ v ∈ upper, Q₂ (τ'.onPlane v) = Q₁ v)
    (d1 : τ.den ρ ≠ 0) (d2 : τ.den (-ρ) ≠ 0) (e1 : τ.onLine ρ = -r) (e2 : τ.onLine (-ρ) = r) (d1' : τ'.den ρ' ≠ 0) (d2' : τ'.den (-ρ') ≠ 0) (e1' : τ'.onLine ρ' = -r') (e2' : τ'.onLine (-ρ') = r')
    (hfree : ∀ g : Moebius, IsDeck Q₁ g → (∃ v ∈ upper, g.onPlane v = v) → ∀ v ∈ upper, g.onPlane v = v)
    (hcomp : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q₁ v ∉ A ∪ B) → (∃ v ∈ F, Q₁ v ∈ D) → ∀ v ∈ F, Q₁ v ∈ D)
    (hinj : ∀ F : Set ℂ, IsPreconnected F → F ⊆ upper → (∀ v ∈ F, Q₁ v ∈ D) → ∀ v ∈ F, ∀ w ∈ F, Q₁ v = Q₁ w → v = w)
    {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (hside : ∃ᶠ s in 𝓝[>] ρ, Q₁ (pt s θ) ∈ D) : ∀ v ∈ upper, τ.onPlane v = τ'.onPlane v := by
  have hpi := Real.pi_pos
  have hq : Real.pi / 4 ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have hre : ∀ {s : ℝ}, 0 < s → 0 < (pt s (Real.pi / 4)).re := fun hs => by
    rw [pt, re_ofReal_mul, exp_ofReal_mul_I_re]; exact mul_pos hs (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  -- the inverse of the first map
  have hinvτ : ∀ w ∈ upper, τ.onPlane (τ.inv.onPlane w) = w := fun w hw => by have := Moebius.onPlane_inv (g := τ.inv) (z := w) hw; rwa [Moebius.inv_inv] at this
  have hτi : ∀ w ∈ upper, Q₁ (τ.inv.onPlane w) = Q₂ w := fun w hw => by rw [← hτ _ (Moebius.onPlane_im hw), hinvτ w hw]
  have hcτ : ∀ {g : Moebius} {v : ℂ}, v ∈ upper → ContinuousAt g.onPlane v := fun {g v} hv => by
    have h1 : Continuous fun z : ℂ => (g.p : ℂ) * z + g.q := by fun_prop
    have h2 : Continuous fun z : ℂ => (g.r : ℂ) * z + g.s := by fun_prop
    exact h1.continuousAt.div h2.continuousAt (Moebius.den_ne hv)
  have side := fun {v : ℂ} (hv : v ∈ upper) => norm_side c₁.pos c₂.pos d1 d2 e1 e2 hv
  have side' := fun {v : ℂ} (hv : v ∈ upper) => norm_side c₁.pos' c₂.pos' d1' d2' e1' e2' hv
  -- the point on the first half circle over the point `π / 4` of its image
  set q := pt r (Real.pi / 4) with hqd
  have hqu : q ∈ upper := pt_mem c₂.pos hq
  set p₀ := τ.inv.onPlane q with hp₀
  have hp₀u : p₀ ∈ upper := Moebius.onPlane_im hqu
  have hp₀n : ‖p₀‖ = ρ := by
    have h1 := side hp₀u
    rw [hinvτ q hqu, norm_pt c₂.pos] at h1
    rcases lt_trichotomy ‖p₀‖ ρ with h | h | h
    · exact absurd (h1.2 h) (lt_irrefl _)
    · exact h
    · exact absurd (h1.1 h) (lt_irrefl _)
  -- the point on the second half circle
  set p₁ := pt ρ' (Real.pi / 4) with hp₁
  have hp₁u : p₁ ∈ upper := pt_mem c₁.pos' hq
  set q₁ := τ'.onPlane p₁ with hq₁
  have hq₁u : q₁ ∈ upper := Moebius.onPlane_im hp₁u
  have hq₁n : ‖q₁‖ = r' := by
    have n1 : Tendsto (fun s => ‖τ'.onPlane (pt s (Real.pi / 4))‖) (𝓝 ρ') (𝓝 ‖q₁‖) := by
      have h1 : ContinuousAt (fun s : ℝ => pt s (Real.pi / 4)) ρ' := (continuous_pt.comp (by fun_prop : Continuous fun s : ℝ => (s, Real.pi / 4))).continuousAt
      exact (continuous_norm.tendsto _).comp ((hcτ hp₁u).tendsto.comp h1)
    have hbig : ∀ᶠ s in 𝓝 ρ', 0 < s := lt_mem_nhds c₁.pos'
    refine le_antisymm ?_ ?_
    · refine le_of_tendsto (n1.mono_left (nhdsWithin_le_nhds (s := Ioi ρ'))) ?_
      filter_upwards [self_mem_nhdsWithin, hbig.filter_mono nhdsWithin_le_nhds] with s hs hs0
      exact ((side' (pt_mem hs0 hq)).1 (by rw [norm_pt hs0]; exact hs)).le
    · refine ge_of_tendsto (n1.mono_left (nhdsWithin_le_nhds (s := Iio ρ'))) ?_
      filter_upwards [self_mem_nhdsWithin, hbig.filter_mono nhdsWithin_le_nhds] with s hs hs0
      exact ((side' (pt_mem hs0 hq)).2 (by rw [norm_pt hs0]; exact hs)).le
  -- the angles
  have ha0 := arg_mem hp₀u
  have ha1 := arg_mem hq₁u
  obtain ⟨α, hα0, hα1, hα2, hα3⟩ : ∃ α, 0 < α ∧ α < Real.pi / 4 ∧ α < arg p₀ ∧ α < θ := by
    refine ⟨min (Real.pi / 4) (min (arg p₀) θ) / 2, ?_, ?_, ?_, ?_⟩
    · have := lt_min hq.1 (lt_min ha0.1 hθ.1); linarith
    all_goals
      have h0 := lt_min hq.1 (lt_min ha0.1 hθ.1)
      have h1 := min_le_left (Real.pi / 4) (min (arg p₀) θ)
      have h2 := min_le_right (Real.pi / 4) (min (arg p₀) θ)
      have h3 := min_le_left (arg p₀) θ
      have h4 := min_le_right (arg p₀) θ
      linarith
  obtain ⟨β, hβ0, hβ1, hβ2, hβ3⟩ : ∃ β, β < Real.pi ∧ Real.pi / 4 < β ∧ arg p₀ < β ∧ θ < β := by
    refine ⟨(max (Real.pi / 4) (max (arg p₀) θ) + Real.pi) / 2, ?_, ?_, ?_, ?_⟩
    · have := max_lt hq.2 (max_lt ha0.2 hθ.2); linarith
    all_goals
      have h0 := max_lt hq.2 (max_lt ha0.2 hθ.2)
      have h1 := le_max_left (Real.pi / 4) (max (arg p₀) θ)
      have h2 := le_max_right (Real.pi / 4) (max (arg p₀) θ)
      have h3 := le_max_left (arg p₀) θ
      have h4 := le_max_right (arg p₀) θ
      linarith
  obtain ⟨α', hα0', hα1', hα2'⟩ : ∃ α, 0 < α ∧ α < Real.pi / 4 ∧ α < arg q₁ := by
    refine ⟨min (Real.pi / 4) (arg q₁) / 2, ?_, ?_, ?_⟩
    · have := lt_min hq.1 ha1.1; linarith
    all_goals
      have h0 := lt_min hq.1 ha1.1
      have h1 := min_le_left (Real.pi / 4) (arg q₁)
      have h2 := min_le_right (Real.pi / 4) (arg q₁)
      linarith
  obtain ⟨β', hβ0', hβ1', hβ2'⟩ : ∃ β, β < Real.pi ∧ Real.pi / 4 < β ∧ arg q₁ < β := by
    refine ⟨(max (Real.pi / 4) (arg q₁) + Real.pi) / 2, ?_, ?_, ?_⟩
    · have := max_lt hq.2 ha1.2; linarith
    all_goals
      have h0 := max_lt hq.2 ha1.2
      have h1 := le_max_left (Real.pi / 4) (arg q₁)
      have h2 := le_max_right (Real.pi / 4) (arg q₁)
      linarith
  obtain ⟨ε, hε, -, hN⟩ := c₁.free_side hα0 hβ0
  obtain ⟨ε', hε', -, hN'⟩ := c₂.swap.free_side hα0' hβ0'
  -- the four free pieces
  set R₁ := (fun p : ℝ × ℝ => pt p.1 p.2) '' (Ioo ρ ρ' ×ˢ Ioo 0 (Real.pi / 2)) with hR₁
  set R₂ := (fun p : ℝ × ℝ => pt p.1 p.2) '' (Ioo r' r ×ˢ Ioo 0 (Real.pi / 2)) with hR₂
  set N₁ := rect ρ (ρ + ε) α β with hN₁
  set N₂ := rect r' (r' + ε') α' β' with hN₂
  have hquad : ∀ {s φ : ℝ}, 0 < s → φ ∈ Ioo 0 (Real.pi / 2) → pt s φ ∈ upper ∧ 0 < (pt s φ).re ∧ ‖pt s φ‖ = s := fun {s φ} hs hφ => by
    refine ⟨pt_mem hs ⟨hφ.1, by linarith [hφ.2]⟩, ?_, norm_pt hs⟩
    rw [pt, re_ofReal_mul, exp_ofReal_mul_I_re]; exact mul_pos hs (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1], hφ.2⟩)
  have cR₁ : IsPreconnected R₁ := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_pt.continuousOn
  have cR₂ : IsPreconnected R₂ := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_pt.continuousOn
  have uR₁ : R₁ ⊆ upper := by rintro _ ⟨⟨s, φ⟩, ⟨hs, hφ⟩, rfl⟩; exact (hquad (c₁.pos.trans hs.1) hφ).1
  have uR₂ : R₂ ⊆ upper := by rintro _ ⟨⟨s, φ⟩, ⟨hs, hφ⟩, rfl⟩; exact (hquad (c₂.pos'.trans hs.1) hφ).1
  have uN₁ : N₁ ⊆ upper := rect_subset c₁.pos.le hα0 hβ0
  have uN₂ : N₂ ⊆ upper := rect_subset c₂.pos'.le hα0' hβ0'
  have fR₁ : ∀ v ∈ R₁, Q₁ v ∉ A ∪ B := by
    rintro _ ⟨⟨s, φ⟩, ⟨hs, hφ⟩, rfl⟩
    obtain ⟨a1, a2, a3⟩ := hquad (c₁.pos.trans hs.1) hφ
    exact free₁ _ a1 a2 (by simp only; rw [a3]; exact hs.1) (by simp only; rw [a3]; exact hs.2)
  have fR₂ : ∀ v ∈ R₂, Q₂ v ∉ A ∪ B := by
    rintro _ ⟨⟨s, φ⟩, ⟨hs, hφ⟩, rfl⟩
    obtain ⟨a1, a2, a3⟩ := hquad (c₂.pos'.trans hs.1) hφ
    exact free₂ _ a1 a2 (by simp only; rw [a3]; exact hs.1) (by simp only; rw [a3]; exact hs.2)
  have fN₁ : ∀ v ∈ N₁, Q₁ v ∉ A ∪ B := by
    rintro _ ⟨⟨s, φ⟩, ⟨hs, hφ⟩, rfl⟩
    exact hN s (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2]) hs.1.ne' φ hφ
  have fN₂ : ∀ v ∈ N₂, Q₂ v ∉ A ∪ B := by
    rintro _ ⟨⟨s, φ⟩, ⟨hs, hφ⟩, rfl⟩
    rw [union_comm]
    exact hN' s (by rw [abs_of_pos (by linarith [hs.1])]; linarith [hs.2]) hs.1.ne' φ hφ
  -- they are joined
  have hptc : ∀ s₀ : ℝ, Tendsto (fun s : ℝ => pt s (Real.pi / 4)) (𝓝 s₀) (𝓝 (pt s₀ (Real.pi / 4))) := fun s₀ => (continuous_pt.comp (by fun_prop : Continuous fun s : ℝ => (s, Real.pi / 4))).tendsto s₀
  have hq' : Real.pi / 4 ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
  obtain ⟨x₁, hx₁, hx₁'⟩ : (R₁ ∩ N₁).Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min hρ (by linarith : ρ < ρ + ε))
    exact ⟨pt s (Real.pi / 4), ⟨(s, Real.pi / 4), ⟨⟨hs1, hs2.trans_le (min_le_left _ _)⟩, hq'⟩, rfl⟩, (s, Real.pi / 4), ⟨⟨hs1, hs2.trans_le (min_le_right _ _)⟩, hα1.le, hβ1.le⟩, rfl⟩
  obtain ⟨x₂, hx₂, hx₂'⟩ : (R₂ ∩ N₂).Nonempty := by
    obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min hr (by linarith : r' < r' + ε'))
    exact ⟨pt s (Real.pi / 4), ⟨(s, Real.pi / 4), ⟨⟨hs1, hs2.trans_le (min_le_left _ _)⟩, hq'⟩, rfl⟩, (s, Real.pi / 4), ⟨⟨hs1, hs2.trans_le (min_le_right _ _)⟩, hα1'.le, hβ1'.le⟩, rfl⟩
  obtain ⟨x₃, hx₃, hx₃'⟩ : (N₁ ∩ τ.inv.onPlane '' R₂).Nonempty := by
    have h1 : Tendsto (fun s : ℝ => τ.inv.onPlane (pt s (Real.pi / 4))) (𝓝[<] r) (𝓝 p₀) := ((hcτ hqu).tendsto.comp (hptc r)).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ s in 𝓝[<] r, s ∈ Ioo r' r := Ioo_mem_nhdsLT hr
    have h3 : ∀ᶠ s in 𝓝[<] r, ρ < ‖τ.inv.onPlane (pt s (Real.pi / 4))‖ := by
      filter_upwards [h2] with s hs
      have hs0 := c₂.pos'.trans hs.1
      have hsu := pt_mem hs0 hq
      have h4 := side (v := τ.inv.onPlane (pt s (Real.pi / 4))) (Moebius.onPlane_im hsu)
      rw [hinvτ _ hsu, norm_pt hs0] at h4
      by_contra h5
      rcases eq_or_lt_of_le (not_lt.1 h5) with h6 | h6
      · -- on the half circle itself the image is in `A`
        have h7 := c₁.arc _ (Moebius.onPlane_im hsu) h6
        rw [hτi _ hsu] at h7
        exact fR₂ _ ⟨(s, Real.pi / 4), ⟨hs, hq'⟩, rfl⟩ (.inl h7)
      · exact absurd (h4.2 h6) (not_lt.2 hs.2.le)
    obtain ⟨s, hs, hs'⟩ := ((eventually_mem_rect hp₀u h1 hp₀n (by linarith : ρ < ρ + ε) hα2 hβ2 h3).and h2).exists
    exact ⟨_, hs, _, ⟨(s, Real.pi / 4), ⟨hs', hq'⟩, rfl⟩, rfl⟩
  have hcinv : ContinuousOn τ.inv.onPlane upper := fun v hv => (hcτ hv).continuousWithinAt
  set F := (R₁ ∪ N₁) ∪ τ.inv.onPlane '' (R₂ ∪ N₂) with hF
  have cF : IsPreconnected F := (cR₁.union x₁ hx₁ hx₁' (isPreconnected_rect _ _ _ _)).union x₃ (.inr hx₃) (image_mono subset_union_left hx₃') ((cR₂.union x₂ hx₂ hx₂' (isPreconnected_rect _ _ _ _)).image _ (hcinv.mono (union_subset uR₂ uN₂)))
  have uF : F ⊆ upper := by
    rintro v ((hv | hv) | ⟨w, hw | hw, rfl⟩)
    exacts [uR₁ hv, uN₁ hv, Moebius.onPlane_im (uR₂ hw), Moebius.onPlane_im (uN₂ hw)]
  have fF : ∀ v ∈ F, Q₁ v ∉ A ∪ B := by
    rintro v ((hv | hv) | ⟨w, hw | hw, rfl⟩)
    · exact fR₁ v hv
    · exact fN₁ v hv
    · rw [hτi w (uR₂ hw)]; exact fR₂ w hw
    · rw [hτi w (uN₂ hw)]; exact fN₂ w hw
  have hFD : ∀ v ∈ F, Q₁ v ∈ D := by
    refine hcomp F cF uF fF ?_
    have h1 : ∀ᶠ s in 𝓝[>] ρ, s ∈ Ioo ρ (ρ + ε) := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨s, hs, hs'⟩ := (hside.and_eventually h1).exists
    exact ⟨pt s θ, .inl (.inr ⟨(s, θ), ⟨hs', hα3.le, hβ3.le⟩, rfl⟩), hs⟩
  -- a point over which both maps agree
  obtain ⟨v, hvR, hvN⟩ : ∃ v ∈ R₁, τ'.onPlane v ∈ N₂ := by
    have h1 : Tendsto (fun s : ℝ => τ'.onPlane (pt s (Real.pi / 4))) (𝓝[<] ρ') (𝓝 q₁) := ((hcτ hp₁u).tendsto.comp (hptc ρ')).mono_left nhdsWithin_le_nhds
    have h2 : ∀ᶠ s in 𝓝[<] ρ', s ∈ Ioo ρ ρ' := Ioo_mem_nhdsLT hρ
    have h3 : ∀ᶠ s in 𝓝[<] ρ', r' < ‖τ'.onPlane (pt s (Real.pi / 4))‖ := by
      filter_upwards [h2] with s hs
      have hs0 := c₁.pos.trans hs.1
      exact (side' (pt_mem hs0 hq)).2 (by rw [norm_pt hs0]; exact hs.2)
    obtain ⟨s, hs, hs'⟩ := ((eventually_mem_rect hq₁u h1 hq₁n (by linarith : r' < r' + ε') hα2' hβ2' h3).and h2).exists
    exact ⟨_, ⟨(s, Real.pi / 4), ⟨hs', hq'⟩, rfl⟩, hs⟩
  have hvu := uR₁ hvR
  have hwu := uN₂ hvN
  have h1 : v = τ.inv.onPlane (τ'.onPlane v) := hinj F cF uF hFD v (.inl (.inl hvR)) _ (.inr ⟨_, .inr hvN, rfl⟩) (by rw [hτi _ hwu, hτ' v hvu])
  -- so the deck transformation between them is the identity
  have hdeck : IsDeck Q₁ (τ.inv.comp τ') := fun u hu => by rw [Moebius.onPlane_comp hu, hτi _ (Moebius.onPlane_im hu), hτ' u hu]
  have h2 := hfree _ hdeck ⟨v, hvu, by rw [Moebius.onPlane_comp hvu]; exact h1.symm⟩
  intro u hu
  have h3 := h2 u hu
  rw [Moebius.onPlane_comp hu] at h3
  rw [← hinvτ _ (Moebius.onPlane_im (g := τ') hu), h3]

end

end MLC.Waves
