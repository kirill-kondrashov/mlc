import Mlc.Research.DyadicTips

/-!
# Lemma T at the dyadic parameters of `(5/12, 7/12)`

The nest of `RayNest` around a dyadic angle `θ₀ ∈ (5/12, 7/12)`. The rays `1/3`, `2/3` land at a fixed point `z`, so the rays `-1/6`, `1/6`
land together at `-z`; the inner pairs are the images under `-1` of the pairs `(t_{2l}, 1 - t_{2l})` of the strip around `z` (`StripData`).

* **`nonempty_parameterRealization_dyadic_half`**: Lemma T holds at the landing point of every dyadic parameter ray in
  `(5/12, 7/12)`. For `θ₀ = 1/2` this is the tip `-2`: a second proof of `nonempty_parameterRealization_neg_two`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c z : ℂ}

lemma ThirdsAt.not_zero (hc : c ∈ MandelbrotSet) (h : ThirdsAt c z) : ¬ Lands c 0 z := by
  intro h0
  have hψ := isInvBottcher_psiU hc
  have hne : -z ≠ z := fun e => h.ne_zero (self_eq_neg.1 e.symm)
  have e1 := tendsto_extRay_of_dynRay h.1
  have e2 := tendsto_extRay_of_dynRay h.2.1
  exact hψ.not_ptSide_opposite (by norm_num) (by norm_num) e1 e2
    (hψ.ptSide_of_landing (φ := 1 / 2) (by norm_num) e1 (by norm_num) (by norm_num)
      (tendsto_extRay_of_dynRay (tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h0 0))) hne)
    (hψ.ptSide_of_landing (φ := 5 / 6) (by norm_num) e2 (by norm_num) (by norm_num)
      (tendsto_extRay_of_dynRay (tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h.1 0))) hne)

/-- The data of a nest around a dyadic angle in `(5/12, 7/12)`. -/
theorem nestBase_dyadic_half {x₂ : ℂ} (l₁ : Tendsto (paraRay (5 / 12)) (𝓝[>] 1) (𝓝 x₂))
    (l₂ : Tendsto (paraRay (7 / 12)) (𝓝[>] 1) (𝓝 x₂))
    (hT : ∀ c ∈ MandelbrotSet, c ∈ closure (wake (5 / 12) (7 / 12) x₂) → ∃ z, ThirdsAt c z) {θ₀ : ℝ} {k : ℕ} {t : ℤ}
    (ht : (2 : ℝ) ^ k * θ₀ = t) (h1 : 5 / 12 < θ₀) (h2 : θ₀ < 7 / 12) :
    NestBase θ₀ (1 / 6) (1 / 6) (5 / 12) (7 / 12) x₂ k 1 1 2 := by
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ⟨t, by rw [ht]; ring⟩, ⟨6 * t - 1, ?_⟩, ⟨6 * t + 1, ?_⟩,
    h1, h2, by norm_num, l₁, l₂, fun c hc hcW => ?_, dyadic_apart ht (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by linarith)⟩
  · rw [ht]; push_cast; ring
  · rw [ht]; push_cast; ring
  obtain ⟨z, hz⟩ := hT c hc (subset_closure hcW)
  have hq : c ≠ 1 / 4 := by
    rintro rfl
    have h1 : Tendsto (paraRay 1) (𝓝[>] 1) (𝓝 (1 / 4)) := by
      refine paraRay_zero_lands.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have := paraRay_add_int 0 1 (show (1 : ℝ) < s from hs)
      simpa using this.symm
    exact not_mem_wake_of_tendsto_opposite l₁ l₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ h1 hcW
  obtain ⟨β, hβ, hβrep⟩ := exists_beta hc hq
  refine ⟨β, -z, z, tendsto_dynRay_add_int t (by rw [ht]; ring) hβ, hβrep, ?_, ?_, ?_, ?_, hz.2.2.2, ?_⟩
  · exact tendsto_dynRay_add_int (t - 1) (by rw [ht]; push_cast; ring) (Lands.neg hc hz.1 0)
  · exact tendsto_dynRay_add_int (t - 1) (by rw [ht]; push_cast; ring) (Lands.neg hc hz.2.1 0)
  · exact tendsto_dynRay_add_int (2 * t - 1) (by rw [ht]; push_cast; ring) hz.2.1
  · exact tendsto_dynRay_add_int (2 * t) (by rw [ht]; push_cast; ring) hz.1
  · rw [Function.iterate_one, fc_neg, hz.2.2.1]
    exact fun e => hz.ne_zero (self_eq_neg.1 e)

/-- The gap `e_l = 1/(12 · 4^l)`: `t_{2l} = 1/3 + e_l`. -/
def stripE (l : ℕ) : ℝ := 1 / (12 * 4 ^ l)

lemma stripE_pos (l : ℕ) : 0 < stripE l := by unfold stripE; positivity

lemma stripE_le (l : ℕ) : stripE l ≤ 1 / 12 := by
  unfold stripE
  have : (1 : ℝ) ≤ 4 ^ l := one_le_pow₀ (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

lemma innerAngle_even (l : ℕ) : innerAngle (2 * l) = 1 / 3 + stripE l := by
  unfold innerAngle stripE
  rw [pow_mul, show ((-1 / 2 : ℝ)) ^ 2 = 1 / 4 by norm_num, one_div_pow]
  field_simp

/-- The angle `t_{2l}` falls on `5/6` after `2l + 1` doublings. -/
lemma pow_mul_strip (l : ℕ) : ∃ i : ℤ, (2 : ℝ) ^ (2 * l + 1) * (1 / 3 + stripE l) = 1 / 3 + 1 / 2 + i := by
  obtain ⟨m, hm⟩ := exists_four_pow l
  refine ⟨2 * m, ?_⟩
  have h4 : (0 : ℝ) < 4 ^ l := by positivity
  have e : (4 : ℝ) ^ l * stripE l = 1 / 12 := by unfold stripE; field_simp
  rw [pow_succ, pow_mul, show ((2 : ℝ)) ^ 2 = 4 by norm_num]
  push_cast
  linear_combination 2 * e + 2 / 3 * hm

/-- **The inner pairs around a dyadic angle** in `(5/12, 7/12)`. -/
theorem nestInner_dyadic_half {x₂ : ℂ}
    (hT : ∀ c ∈ MandelbrotSet, c ∈ closure (wake (5 / 12) (7 / 12) x₂) → ∃ z, ThirdsAt c z)
    (hside : ∀ c ∈ MandelbrotSet, c ∈ wake (5 / 12) (7 / 12) x₂ → c ∉ misiurewiczTail 2 →
      SideIn (thetaN 2) (1 - thetaN 2) (thetaN 2) (1 - thetaN 2) c) {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t) :
    NestInner θ₀ (1 / 6) (1 / 6) (5 / 12) (7 / 12) x₂ k 2 (fun l => 1 / 6 - stripE l) (fun l => 1 / 6 - stripE l)
      (fun l => 2 * l + 2) (misiurewiczTail 2) := by
  have hE := stripE_pos
  have hE' := stripE_le
  have e₁ : ∀ l, (2 : ℝ) ^ k * θ₀ - (1 / 6 - stripE l) = (1 / 3 + stripE l) + 1 / 2 + ((t - 1 : ℤ) : ℝ) := fun l => by
    rw [ht]; push_cast; ring
  have e₂ : ∀ l, (2 : ℝ) ^ k * θ₀ + (1 / 6 - stripE l) = (1 - (1 / 3 + stripE l)) + 1 / 2 + ((t - 1 : ℤ) : ℝ) := fun l => by
    rw [ht]; push_cast; ring
  -- the images after `2l + 2` doublings
  have im₁ : ∀ l, ∃ i : ℤ, (2 : ℝ) ^ (2 * l + 2) * (2 ^ k * θ₀ - (1 / 6 - stripE l)) = 2 / 3 + i := fun l => by
    obtain ⟨i, hi⟩ := pow_mul_strip l
    refine ⟨2 * i + 1 + 2 ^ (2 * l + 1) + 2 ^ (2 * l + 2) * (t - 1), ?_⟩
    rw [e₁, show 2 * l + 2 = (2 * l + 1) + 1 by ring, pow_succ]
    push_cast
    linear_combination 2 * hi
  have im₂ : ∀ l, ∃ i : ℤ, (2 : ℝ) ^ (2 * l + 2) * (2 ^ k * θ₀ + (1 / 6 - stripE l)) = 1 / 3 + i := fun l => by
    obtain ⟨i, hi⟩ := pow_mul_strip l
    refine ⟨-2 * i - 2 + 2 ^ (2 * l + 2) + 2 ^ (2 * l + 1) + 2 ^ (2 * l + 2) * (t - 1), ?_⟩
    rw [e₂, show 2 * l + 2 = (2 * l + 1) + 1 by ring, pow_succ]
    push_cast
    linear_combination -2 * hi
  have hz' := fun c hc (hcW : c ∈ wake (5 / 12) (7 / 12) x₂) => hT c hc (subset_closure hcW)
  refine ⟨finite_misiurewiczTail _, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_,
    fun c hc hcW l => ?_, fun c hc hcW l v hv => ?_, fun c hc hcW hcZ l => ?_, fun c hc hcW hcZ v hv₁ hv₂ x hxK hx => ?_⟩
  · linarith [hE' l]
  · linarith [hE l]
  · linarith [hE' l]
  · linarith [hE l]
  · obtain ⟨i, hi⟩ := im₁ l
    exact ⟨3 * i + 2, by rw [hi]; push_cast; ring⟩
  · obtain ⟨i, hi⟩ := im₂ l
    exact ⟨3 * i + 1, by rw [hi]; push_cast; ring⟩
  · obtain ⟨z, hz⟩ := hz' c hc hcW
    obtain ⟨i, hi⟩ := im₁ l
    obtain ⟨i', hi'⟩ := im₂ l
    exact ⟨z, tendsto_dynRay_add_int i hi hz.2.1, tendsto_dynRay_add_int i' hi' hz.1, hz.2.2.2⟩
  · -- the landing points are different
    obtain ⟨z, hz⟩ := hz' c hc hcW
    have hfz := hz.2.2.1
    have hvz : v = -z := tendsto_nhds_unique hv (tendsto_dynRay_add_int (t - 1) (by rw [ht]; push_cast; ring) (Lands.neg hc hz.1 0))
    obtain ⟨i, hi⟩ := pow_mul_strip l
    have hit : (fc c)^[2 * l + 1] v = z := by
      rw [hvz, Function.iterate_succ_apply, fc_neg, hfz, Function.iterate_fixed hfz]
    have hzz : z ≠ -z := fun e => hz.ne_zero (self_eq_neg.1 e)
    constructor
    · intro hl
      have a1 := Lands.iterate hc hl (2 * l + 1)
      rw [hit] at a1
      refine hzz (tendsto_nhds_unique a1 (tendsto_dynRay_add_int (i + 2 ^ (2 * l) + 2 ^ (2 * l + 1) * (t - 1)) ?_ (Lands.neg hc hz.1 0)))
      rw [e₁]; push_cast; rw [mul_add, mul_add, hi]; ring
    · intro hl
      have a1 := Lands.iterate hc hl (2 * l + 1)
      rw [hit] at a1
      refine hzz (tendsto_nhds_unique a1 (tendsto_dynRay_add_int
        (-i - 2 + 2 ^ (2 * l + 1) + 2 ^ (2 * l) + 2 ^ (2 * l + 1) * (t - 1)) ?_ (Lands.neg hc hz.2.1 0)))
      rw [e₂]; push_cast; rw [mul_add, mul_add, mul_sub, hi]; ring
  · obtain ⟨w, hw₁, hw₂, -⟩ := sideIn_iff_ptSide.1 (inner_land_together hc (hside c hc hcW hcZ) (2 * l))
    rw [innerAngle_even] at hw₁ hw₂
    exact ⟨-w, by rw [e₁]; exact Lands.neg hc (tendsto_dynRay_of_extRay hw₁) _,
      by rw [e₂]; exact Lands.neg hc (tendsto_dynRay_of_extRay hw₂) _⟩
  · obtain ⟨z, hz⟩ := hz' c hc hcW
    have hψ := isInvBottcher_psiU hc
    choose w hw₁ hw₂ hw using fun j => sideIn_iff_ptSide.1 (inner_land_together hc (hside c hc hcW hcZ) j)
    have D : StripData c (psiU c) w z := ⟨hψ, hc, hw₁, hw₂, tendsto_extRay_of_dynRay hz.1, tendsto_extRay_of_dynRay hz.2.1,
      hz.2.2.1, hz.ne_zero⟩
    have hvz : v = -z := tendsto_nhds_unique hv₁
      (tendsto_dynRay_add_int (t - 1) (by rw [ht]; push_cast; ring) (Lands.neg hc hz.1 0))
    subst hvz
    by_contra hcon
    push Not at hcon
    have hy : PtSide (psiU c) (1 / 3) (1 - 1 / 3) z (-x) := by
      have := PtSide.add_int (PtSide.neg hψ hc hx) (-t)
      rwa [neg_neg, show (2 : ℝ) ^ k * θ₀ - 1 / 6 + 1 / 2 + ((-t : ℤ) : ℝ) = 1 / 3 by rw [ht]; push_cast; ring,
        show (2 : ℝ) ^ k * θ₀ + 1 / 6 + 1 / 2 + ((-t : ℤ) : ℝ) = 1 - 1 / 3 by rw [ht]; push_cast; ring] at this
    have hyK : -x ∈ K c := by rw [← fc_mem_K_iff, fc_neg]; exact fc_mem_K_iff.2 hxK
    have hin : ∀ i, InS (psiU c) w (2 * i + 1) (-x) := fun i =>
      PtSide.mono_symm hψ hc (by linarith [(innerAngle_bounds (2 * i + 1)).1]) (innerAngle_odd_lt i) (by norm_num)
        D.third₁ (by have := D.third₂; rwa [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num] at this) (hw₂ _) hy
    have hnot : ∀ i, ¬ InS (psiU c) w (2 * i) (-x) := fun i hi => by
      have h2 : PtSide (psiU c) (innerAngle (2 * i)) (1 - innerAngle (2 * i)) (w (2 * i)) (-x) := hi
      rw [innerAngle_even] at h2
      have h3 := hw₁ (2 * i)
      rw [innerAngle_even] at h3
      refine hcon i (-w (2 * i)) (by rw [e₁]; exact Lands.neg hc (tendsto_dynRay_of_extRay h3) _) ?_
      have := PtSide.add_int (PtSide.neg hψ hc h2) (t - 1)
      rwa [neg_neg, ← e₁, ← e₂] at this
    -- `f^{2i+1}(w_{2i}) = -z`
    have hit : ∀ i, (fc c)^[2 * i + 1] (w (2 * i)) = -z := fun i => by
      have h3 := hw₁ (2 * i)
      rw [innerAngle_even] at h3
      obtain ⟨m, hm⟩ := pow_mul_strip i
      exact tendsto_nhds_unique (Lands.iterate hc (tendsto_dynRay_of_extRay h3) (2 * i + 1))
        (tendsto_dynRay_add_int m (by rw [hm]; push_cast; ring) (Lands.neg hc hz.1 0))
    have e := D.eq_of_strip hz.one_lt_norm hyK hin fun i => by
      refine (D.cover _ ?_).resolve_left (hnot i)
      rintro (h | ⟨s, hs, h | h⟩)
      · -- `w_{2i}` is inside the next pair
        refine hnot (i + 1) ?_
        have hEs : stripE (i + 1) < stripE i := by
          unfold stripE
          exact one_div_lt_one_div_of_lt (by positivity) (by rw [pow_succ]; nlinarith [pow_pos (show (0 : ℝ) < 4 by norm_num) i])
        have b1 := innerAngle_even i
        have b2 := innerAngle_even (i + 1)
        have b3 := hE' i
        have b4 := hE (i + 1)
        rw [h]
        refine hψ.ptSide_of_landing (by linarith) (hw₁ _) (φ := innerAngle (2 * i)) (by linarith) (by linarith) (hw₁ _) fun he => ?_
        have g1 := hit (i + 1)
        rw [← he, show 2 * (i + 1) + 1 = 2 + (2 * i + 1) by ring, Function.iterate_add_apply, hit i] at g1
        have g2 : (fc c)^[2] (-z) = z := by
          show fc c (fc c (-z)) = z
          rw [fc_neg, hz.2.2.1, hz.2.2.1]
        exact hz.ne_zero (self_eq_neg.1 (g2.symm.trans g1))
      · exact hψ.extRay_not_mem _ hs (h ▸ hyK)
      · exact hψ.extRay_not_mem _ hs (h ▸ hyK)
    exact PtSide.not_mem hy (Or.inl e)

/-- **Lemma T at the dyadic parameters of `(5/12, 7/12)`.** -/
theorem nonempty_parameterRealization_dyadic_half {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t) (h1 : 5 / 12 < θ₀)
    (h2 : θ₀ < 7 / 12) : ∃ c₀ : ℂ, Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀) ∧
      ∀ B : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ B) := by
  obtain ⟨x, hx, -, hT⟩ := exists_tipWakes
  have hx2 := hx 2 le_rfl
  have l₁ := hx2.land₁
  have l₂ := hx2.land₂
  have hs := hx2.side
  have e1 : thetaN 2 = 5 / 12 := thetaN_two
  have e2 : 1 - thetaN 2 = 7 / 12 := by rw [e1]; norm_num
  rw [e1] at l₁
  rw [e2] at l₂
  rw [e2, e1] at hT
  have hs' : ∀ c ∈ MandelbrotSet, c ∈ wake (5 / 12) (7 / 12) (x 2) → c ∉ misiurewiczTail 2 →
      SideIn (thetaN 2) (1 - thetaN 2) (thetaN 2) (1 - thetaN 2) c := fun c hc hcW => hs c hc (by rw [e2, e1]; exact hcW)
  have B := nestBase_dyadic_half l₁ l₂ hT ht h1 h2
  obtain ⟨J, y, H⟩ := B.exists_nest
  obtain ⟨c₀, hc₀⟩ := exists_paraRay_landing_of_per le_rfl B.per
  refine ⟨c₀, hc₀, fun b => H.nonempty_parameterRealization (nestInner_dyadic_half hT hs' ht) hc₀ (fun e => ?_) b⟩
  -- `c₀` is not the landing point of `5/12`
  subst e
  have hM := mem_mandelbrot_of_tendsto hc₀
  obtain ⟨z, hz⟩ := hT _ hM (root_mem_closure_wake l₁ (by norm_num) (by norm_num))
  have hfz := hz.2.2.1
  have hq : x 2 ≠ 1 / 4 := by
    intro e
    rw [e, fc_eq] at hfz
    have h2 : (z - 1 / 2) ^ 2 = 0 := by linear_combination hfz
    have h3 : z = 1 / 2 := by linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 h2
    have h4 := hz.one_lt_norm
    rw [h3] at h4
    norm_num at h4
  obtain ⟨β, hβ, e₁, e₂⟩ := iterate_of_dyadic hq ht hc₀
  have t3 : Lands (x 2) (2 ^ 2 * (5 / 12)) z := tendsto_dynRay_add_int 1 (by norm_num) hz.2.1
  have hd := dynRay_lands_at_paraRay_landing (k := 2) (p := 2) (m := 5) (by norm_num) (by norm_num) l₁ t3 hz.2.2.2
  have e₃ : (fc (x 2))^[2] (x 2) = z := tendsto_nhds_unique (Lands.iterate hM hd 2) t3
  have hzβ : z = β := by
    have a1 : (fc (x 2))^[k + 2] (x 2) = z := by
      rw [Function.iterate_add_apply, e₃]; exact Function.iterate_fixed hfz k
    have a2 : (fc (x 2))^[2 + k] (x 2) = β := by
      rw [Function.iterate_add_apply, e₁]; exact Function.iterate_fixed e₂ 2
    rw [← a1, ← a2, add_comm]
  exact hz.not_zero hM (hzβ ▸ hβ)

/-- The tip `-2` again, from the general theorem. -/
theorem nonempty_parameterRealization_tip (B : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (-2) B) := by
  obtain ⟨c₀, hc₀, h⟩ := nonempty_parameterRealization_dyadic_half (θ₀ := 1 / 2) (k := 1) (t := 1) (by norm_num) (by norm_num)
    (by norm_num)
  rw [tendsto_nhds_unique paraRay_half_lands hc₀]
  exact h B

end

end MLC.Quadratic
