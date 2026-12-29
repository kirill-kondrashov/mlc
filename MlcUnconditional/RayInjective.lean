import MlcUnconditional.RayCurves
import MlcUnconditional.OuterRays

/-!
# The annular covering is injective on short arcs

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, "Width of the annular cover". No code of Kurik, no result of Jaswal.

* `ray_start`: a half circle starts at the bush.
* **`ray_inj`**: let two arcs of half circles from the positive half line be short, and let their ends have the same image under the annular covering. Then the ends differ by a dilation under which the covering is invariant.
-/

open Set Filter Topology Metric Complex MeasureTheory intervalIntegral
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles

noncomputable section

variable {x : ℝ}

lemma ray_start {P₁ : ℂ → ℂ} {Y K : Set ℂ} {l : ℝ} (hl : RingEnd (P₁ ∘ uncayley) Y K l) (hx : 0 < x) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ θ in 𝓝[>] (0 : ℝ), infDist ((P₁ ∘ uncayley) (rayPt x θ)) K < ε := by
  obtain ⟨θ₀, hθ₀, h1⟩ := exists_low_near hl hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hθ₀ Real.pi_pos)] with θ hθ
  have hθ' : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, hθ.2.trans_le (min_le_right _ _)⟩
  exact h1 _ (rayPt_mem hx hθ') (by rw [arg_rayPt hx hθ']; exact hθ.2.trans_le (min_le_left _ _))

/-- The Euclidean length of a short arc. -/
lemma speed_lt {ρ : ℂ → ℝ≥0∞} {Y : Set ℂ} {R : ℂ → ℂ} (hR : DifferentiableOn ℂ R upper) {lam : ℝ} (hlam : 0 < lam) (hx : 0 < x) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (h : ∫⁻ τ in Ioc 0 θ, rayLen ρ Y lam R x τ < ENNReal.ofReal (1 / 4)) : IntervalIntegrable (raySpeed R x) volume 0 θ ∧ ∫ τ in (0 : ℝ)..θ, raySpeed R x τ < 1 / (4 * lam) := by
  have hw0 : ∀ θ, 0 ≤ raySpeed R x θ := raySpeed_nonneg hx
  have hsub : Ioc 0 θ ⊆ Ioo 0 Real.pi := fun t ht => ⟨ht.1, ht.2.trans_lt hθ.2⟩
  have h1 : ENNReal.ofReal lam * ∫⁻ τ in Ioc 0 θ, ENNReal.ofReal (raySpeed R x τ) ≤ ∫⁻ τ in Ioc 0 θ, rayLen ρ Y lam R x τ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun θ => mul_le_mul_left (le_add_left le_rfl) _
  have h2 : ∫⁻ τ in Ioc 0 θ, ENNReal.ofReal (raySpeed R x τ) < ENNReal.ofReal (1 / (4 * lam)) := by
    have h3 := h1.trans_lt h
    have h4 : ENNReal.ofReal (1 / 4) = ENNReal.ofReal lam * ENNReal.ofReal (1 / (4 * lam)) := by rw [← ENNReal.ofReal_mul hlam.le]; congr 1; field_simp
    rw [h4] at h3
    exact lt_of_mul_lt_mul_left' h3
  have hm : AEStronglyMeasurable (raySpeed R x) (volume.restrict (Ioc 0 θ)) := ((continuousOn_raySpeed hR hx).mono hsub).aestronglyMeasurable measurableSet_Ioc
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hθ.1.le).2 ⟨hm, by
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hw0)]; exact h2.trans ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [integral_of_le hθ.1.le, integral_eq_lintegral_of_nonneg_ae (.of_forall hw0) hm]
  have := (ENNReal.toReal_lt_toReal (h2.trans ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).2 h2
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

/-- **Injectivity modulo dilations.** -/
theorem ray_inj {k : ℕ} {Y E₀ : Set ℂ} {K : Fin k → Set ℂ} {z₀ : ℂ} {Pa : Fin k → ℂ → ℂ} {P : ℂ → ℂ} (H : HoledDomain Y E₀ K z₀ Pa) (hE₀ : IsClosed E₀) (hP : Dom Y P) {i : Fin k} (hnt : (K i).Nontrivial)
    (hloop : ∀ (T : Set ℂ) (j : Fin k), IsCompact T → Disjoint (K j) (K i ∪ T) → Disjoint (K j) (Tiles.outer (K i ∪ T)) → diam (K i) ≤ k * diam T) {ρ : ℂ → ℝ≥0∞} {lam : ℝ} (hlam : 0 < lam) (hlam' : (k : ℝ) < 2 * lam * diam (K i))
    {x x' θ θ' : ℝ} (hx : 0 < x) (hx' : 0 < x') (hθ : θ ∈ Ioo 0 Real.pi) (hθ' : θ' ∈ Ioo 0 Real.pi) (h1 : ∫⁻ τ in Ioc 0 θ, rayLen ρ Y lam (Pa i ∘ uncayley) x τ < ENNReal.ofReal (1 / 4)) (h2 : ∫⁻ τ in Ioc 0 θ', rayLen ρ Y lam (Pa i ∘ uncayley) x' τ < ENNReal.ofReal (1 / 4))
    (he : (Pa i ∘ uncayley) (rayPt x θ) = (Pa i ∘ uncayley) (rayPt x' θ')) : ∃ c : ℝ, 0 < c ∧ rayPt x θ = c * rayPt x' θ' ∧ ∀ z ∈ upper, (Pa i ∘ uncayley) (c * z) = (Pa i ∘ uncayley) z := by
  classical
  set R := Pa i ∘ uncayley with hRdef
  have hRi := H.ringCov i
  have hcov := hRi.cov
  have hRd : DifferentiableOn ℂ R upper := hcov.halfPlane.1
  have hRm : MapsTo R upper Y := hcov.halfPlane.2.1
  obtain ⟨l, hl⟩ := hRi.ring
  have hI := Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)
  obtain ⟨i1, w1⟩ := speed_lt hRd hlam hx hθ h1
  obtain ⟨i2, w2⟩ := speed_lt hRd hlam hx' hθ' h2
  have hz : rayPt x θ ∈ upper := rayPt_mem hx hθ
  have hz' : rayPt x' θ' ∈ upper := rayPt_mem hx' hθ'
  -- arguments of the two arcs
  have hA : ∀ {α : ℝ}, α ∈ Ioo 0 Real.pi → ∀ t ∈ Ioc (0 : ℝ) (1 / 2), 2 * α * t ∈ Ioo 0 Real.pi ∧ 2 * α * t ≤ α := fun {α} hα t ht => by
    have h3 : 2 * α * t ≤ α := by nlinarith [hα.1, ht.2]
    exact ⟨⟨mul_pos (mul_pos two_pos hα.1) ht.1, h3.trans_lt hα.2⟩, h3⟩
  -- the path from the bush to itself
  set σ : ℝ → ℂ := fun t => if t ≤ 1 / 2 then R (rayPt x (2 * θ * t)) else R (rayPt x' (2 * θ' * (1 - t))) with hσd
  have hσ1 : ∀ t ≤ (1 / 2 : ℝ), σ t = R (rayPt x (2 * θ * t)) := fun t ht => by simp only [hσd]; rw [ite_eq_left ht]
  have hσ2 : ∀ t, (1 / 2 : ℝ) ≤ t → σ t = R (rayPt x' (2 * θ' * (1 - t))) := fun t ht => by
    rcases eq_or_lt_of_le ht with h3 | h3
    · rw [hσ1 t h3.ge, ← h3, show 2 * θ * (1 / 2) = θ by ring, he]; congr 2; ring
    · simp only [hσd]; rw [ite_eq_right (not_le.2 h3)]
  have hr1 : ∀ t ∈ Ioo (0 : ℝ) 1, (1 / 2 : ℝ) ≤ t → 1 - t ∈ Ioc (0 : ℝ) (1 / 2) := fun t ht h => ⟨by linarith [ht.2], by linarith⟩
  have hσc : ContinuousOn σ (Ioo 0 1) := by
    refine continuousOn_join (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ?_ ?_
    · refine ContinuousOn.congr ?_ fun t ht => hσ1 t ht.2
      exact (continuousOn_halfCircle hRd hx).comp (f := fun t : ℝ => 2 * θ * t) (by fun_prop) fun t ht => (hA hθ t ht).1
    · refine ContinuousOn.congr ?_ fun t ht => hσ2 t ht.1
      exact (continuousOn_halfCircle hRd hx').comp (f := fun t : ℝ => 2 * θ' * (1 - t)) (by fun_prop) fun t ht => (hA hθ' _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).1
  have hσm : MapsTo σ (Ioo 0 1) Y := fun t ht => by
    rcases le_total t (1 / 2) with h | h
    · rw [hσ1 t h]; exact hRm (rayPt_mem hx (hA hθ t ⟨ht.1, h⟩).1)
    · rw [hσ2 t h]; exact hRm (rayPt_mem hx' (hA hθ' _ (hr1 t ht h)).1)
  have htend : ∀ {α : ℝ}, 0 < α → Tendsto (fun t : ℝ => 2 * α * t) (𝓝[>] 0) (𝓝[>] 0) := fun {α} hα => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h2 := (by fun_prop : Continuous fun t : ℝ => 2 * α * t).tendsto 0
      rw [mul_zero] at h2; exact h2.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_pos (mul_pos two_pos hα) ht
  have hhalf := Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)
  have hσ : IsPath Y (K i) (K i) σ := by
    refine ⟨hσc, hσm, ?_, ?_⟩ <;> rw [Metric.tendsto_nhds] <;> intro ε hε
    · filter_upwards [(htend hθ.1).eventually (ray_start hl hx hε), hhalf] with t ht ht'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg, hσ1 t ht'.2.le]; exact ht
    · filter_upwards [(htend hθ'.1).eventually (ray_start hl hx' hε), hhalf] with t ht ht'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg, rev, hσ2 _ (by linarith [ht'.2]), sub_sub_cancel]; exact ht
  -- its diameter
  have hdiam : diam (σ '' Ioo 0 1) ≤ 1 / (4 * lam) + 1 / (4 * lam) := by
    have hq : R (rayPt x' θ') = R (rayPt x θ) := he.symm
    -- the distance of a point of an arc to its end
    have hone : ∀ {y α : ℝ}, 0 < y → α ∈ Ioo 0 Real.pi → IntervalIntegrable (raySpeed R y) volume 0 α → ∫ τ in (0 : ℝ)..α, raySpeed R y τ < 1 / (4 * lam) → ∀ a ∈ Ioo 0 Real.pi, ∀ b ∈ Ioo 0 Real.pi, a ≤ b → b ≤ α → dist (R (rayPt y a)) (R (rayPt y b)) ≤ 1 / (4 * lam) := fun {y α} hy hα hi hw a ha b hb hab hbα =>
      (ray_dist hRd hy ha hb hab).trans ((integral_mono_interval ha.1.le hab hbα (.of_forall (raySpeed_nonneg hy)) hi).trans hw.le)
    have hL : 0 ≤ 1 / (4 * lam) := by positivity
    refine diam_le_of_forall_dist_le (by positivity) ?_
    have hp : ∀ t ∈ Ioo (0 : ℝ) 1, dist (σ t) (R (rayPt x θ)) ≤ 1 / (4 * lam) := fun t ht => by
      rcases le_total t (1 / 2) with h | h
      · have h3 := hA hθ t ⟨ht.1, h⟩
        rw [hσ1 t h]; exact hone hx hθ i1 w1 _ h3.1 _ hθ h3.2 le_rfl
      · have h3 := hA hθ' _ (hr1 t ht h)
        rw [hσ2 t h, ← hq]; exact hone hx' hθ' i2 w2 _ h3.1 _ hθ' h3.2 le_rfl
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact (dist_triangle_right _ _ _).trans (add_le_add (hp a ha) (hp b hb))
  have htr : Trivial Y (K i) σ := trivial_of_small H hE₀ hP hnt hloop hσ (by
    calc (k : ℝ) * diam (σ '' Ioo 0 1) ≤ k * (1 / (4 * lam) + 1 / (4 * lam)) := by gcongr
      _ = k / (2 * lam) := by field_simp; ring
      _ < diam (K i) := by rw [div_lt_iff₀ (by positivity)]; linarith)
  -- the lift to the universal covering
  obtain ⟨m, -, -, -, hm, -, -, -⟩ := exists_hasMarks hP hRi hRi hσ
  have hmu : ∀ {z : ℂ}, z ∈ upper → m.onPlane z ∈ upper := fun h => Moebius.onPlane_im h
  obtain ⟨g, g1, g2, -⟩ := hP.cov.halfPlane.2.2.2 _ (hmu hz') _ (hmu hz) (by rw [hm _ hz', hm _ hz]; exact he.symm)
  set s : ℝ → ℂ := fun t => if t ≤ 1 / 2 then m.onPlane (rayPt x (2 * θ * t)) else g.onPlane (m.onPlane (rayPt x' (2 * θ' * (1 - t)))) with hsd
  have hs1 : ∀ t ≤ (1 / 2 : ℝ), s t = m.onPlane (rayPt x (2 * θ * t)) := fun t ht => by simp only [hsd]; rw [ite_eq_left ht]
  have hs2 : ∀ t, (1 / 2 : ℝ) ≤ t → s t = g.onPlane (m.onPlane (rayPt x' (2 * θ' * (1 - t)))) := fun t ht => by
    rcases eq_or_lt_of_le ht with h3 | h3
    · rw [hs1 t h3.ge, ← h3, show 2 * θ * (1 / 2) = θ by ring, show 2 * θ' * (1 - 1 / 2) = θ' by ring, g1]
    · simp only [hsd]; rw [ite_eq_right (not_le.2 h3)]
  have hmc := (Branch.onPlane_diff m).continuousOn
  have hgc := (Branch.onPlane_diff g).continuousOn
  have l1 : IsLift P σ s := by
    refine ⟨continuousOn_join (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) ?_ ?_, fun t ht => ?_, fun t ht => ?_⟩
    · refine ContinuousOn.congr ?_ fun t ht => hs1 t ht.2
      exact hmc.comp ((continuous_rayPt x).comp (by fun_prop : Continuous fun t : ℝ => 2 * θ * t)).continuousOn fun t ht => rayPt_mem hx (hA hθ t ht).1
    · refine ContinuousOn.congr ?_ fun t ht => hs2 t ht.1
      have h3 : MapsTo (fun t : ℝ => rayPt x' (2 * θ' * (1 - t))) (Ico (1 / 2) 1) upper := fun t ht => rayPt_mem hx' (hA hθ' _ ⟨by linarith [ht.2], by linarith [ht.1]⟩).1
      exact hgc.comp (hmc.comp ((continuous_rayPt x').comp (by fun_prop : Continuous fun t : ℝ => 2 * θ' * (1 - t))).continuousOn h3) fun t ht => hmu (h3 ht)
    · rcases le_total t (1 / 2) with h | h
      · rw [hs1 t h]; exact hmu (rayPt_mem hx (hA hθ t ⟨ht.1, h⟩).1)
      · rw [hs2 t h]; exact Moebius.onPlane_im (hmu (rayPt_mem hx' (hA hθ' _ (hr1 t ht h)).1))
    · rcases le_total t (1 / 2) with h | h
      · rw [hs1 t h, hσ1 t h]; exact hm _ (rayPt_mem hx (hA hθ t ⟨ht.1, h⟩).1)
      · have h3 := rayPt_mem hx' (hA hθ' _ (hr1 t ht h)).1
        rw [hs2 t h, hσ2 t h, g2 _ (hmu h3)]; exact hm _ h3
  -- it begins and ends at the mark `m`
  have hsmall : ∀ {α : ℝ}, 0 < α → ∀ δ > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * α * t < δ := fun {α} hα δ hδ => by
    filter_upwards [(htend hα).eventually (Ioo_mem_nhdsGT hδ)] with t ht using ht.2
  have b0 : Begins s m := fun δ hδ => by
    filter_upwards [hsmall hθ.1 δ hδ, hhalf] with t ht ht'
    have h3 := (hA hθ t ⟨ht'.1, ht'.2.le⟩).1
    rw [hs1 t ht'.2.le]
    exact ⟨_, ⟨rayPt_mem hx h3, by rw [arg_rayPt hx h3]; exact ht⟩, rfl⟩
  obtain ⟨m', n', hm', hn', b1, b2⟩ := l1.exists_marks hP hRi hRi hσ
  have h3 := (trivial_iff hP hRi ⟨s, l1, hm', hn', b1, b2⟩).1 htr
  have b3 : Begins (rev s) m := (begins_iff hRi hm hm' b0 b1 _).2 ((h3 _).2 b2)
  -- the transformation in the coordinate of the mark
  set hh : Moebius := m.inv.comp (g.comp m) with hhd
  have hhe : ∀ z ∈ upper, hh.onPlane z = m.inv.onPlane (g.onPlane (m.onPlane z)) := fun z hz => by
    rw [hhd, Moebius.onPlane_comp hz, Moebius.onPlane_comp hz]
  have hhm : ∀ z ∈ upper, m.onPlane (hh.onPlane z) = g.onPlane (m.onPlane z) := fun z hz => by
    rw [hhe z hz]
    have := Moebius.onPlane_inv (g := m.inv) (z := g.onPlane (m.onPlane z)) (Moebius.onPlane_im (hmu hz)); rwa [Moebius.inv_inv] at this
  have hhR : ∀ z ∈ upper, R (hh.onPlane z) = R z := fun z hz => by
    have h4 : hh.onPlane z ∈ upper := Moebius.onPlane_im hz
    show (Pa i ∘ uncayley) _ = _
    rw [← hm _ h4, hhm z hz, g2 _ (hmu hz), hm _ hz]
  obtain ⟨θs, hθs, hsep⟩ := hl.sep
  set O : Set ℂ := {z | z ∈ upper ∧ arg z < θs ∧ arg (hh.onPlane z) < θs} with hO
  have hOo : IsOpen O := by
    have ha : ContinuousOn arg upper := fun z hz => (continuousAt_arg (.inr (ne_of_gt hz))).continuousWithinAt
    have e : O = (upper ∩ arg ⁻¹' Iio θs) ∩ (upper ∩ (fun z => arg (hh.onPlane z)) ⁻¹' Iio θs) := by
      ext z; simp only [hO, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_Iio]; tauto
    rw [e]
    exact (ha.isOpen_inter_preimage isOpen_upper isOpen_Iio).inter ((ha.comp (Branch.onPlane_diff hh).continuousOn fun z hz => Moebius.onPlane_im hz).isOpen_inter_preimage isOpen_upper isOpen_Iio)
  have hOn : O.Nonempty := by
    obtain ⟨t, ⟨⟨w, ⟨hw, hwa⟩, hwe⟩, t2⟩, t3⟩ := (((b3 θs hθs).and (hsmall hθ'.1 θs hθs)).and hhalf).exists
    have h4 := (hA hθ' t ⟨t3.1, t3.2.le⟩).1
    have h5 := rayPt_mem hx' h4
    refine ⟨rayPt x' (2 * θ' * t), h5, by rw [arg_rayPt hx' h4]; exact t2, ?_⟩
    have h6 : m.onPlane w = g.onPlane (m.onPlane (rayPt x' (2 * θ' * t))) := by
      have h7 : rev s t = g.onPlane (m.onPlane (rayPt x' (2 * θ' * t))) := by rw [rev, hs2 _ (by linarith [t3.2]), sub_sub_cancel]
      rw [← h7]; exact hwe
    rw [hhe _ h5, ← h6, Moebius.onPlane_inv hw]; exact hwa
  obtain ⟨e1, e2, e3⟩ := moebius_of_arg hOo (fun z hz => hz.1) hOn fun z hz => hsep _ (Moebius.onPlane_im hz.1) _ hz.1 hz.2.2 hz.2.1 (hhR z hz.1)
  have hs0 : hh.s ≠ 0 := right_ne_zero_of_mul (e3.symm ▸ one_ne_zero)
  have hdil : ∀ z, hh.onPlane z = ((hh.p ^ 2 : ℝ) : ℂ) * z := fun z => by
    rw [Moebius.onPlane, e1, e2]
    have h4 : (hh.s : ℂ) ≠ 0 := by exact_mod_cast hs0
    have h5 : (hh.p : ℂ) * hh.s = 1 := by exact_mod_cast e3
    rw [ofReal_zero, add_zero, zero_mul, zero_add, div_eq_iff h4]
    push_cast; linear_combination (-(hh.p : ℂ) * z) * h5
  have hp0 : hh.p ≠ 0 := left_ne_zero_of_mul (e3.symm ▸ one_ne_zero)
  refine ⟨hh.p ^ 2, by positivity, ?_, fun z hz => by rw [← hdil]; exact hhR z hz⟩
  rw [← hdil, hhe _ hz', g1, Moebius.onPlane_inv hz]

end

end MLC.Waves
