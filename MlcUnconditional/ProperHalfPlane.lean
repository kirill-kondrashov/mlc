import MlcUnconditional.FiniteBlaschke
import MlcUnconditional.RealRational
import MlcUnconditional.HalfPlaneCover
import MlcUnconditional.CoveringGain

/-!
# Proper self-maps of the half plane

For step 5b of `docs/plans/covering_lemma.md`. No code of Kurik, no result of Jaswal.

**`exists_ratMap`**: a holomorphic self-map of the disc whose modulus tends to `1` at the circle is `a z + b - ∑ c_j / (z - ξ_j)` in the coordinate of the half plane, with `a, c_j ≥ 0`; the number of the poles is at most the number of the points in a fibre. So the Covering Lemma for these explicit maps holds for all proper self-maps.
-/

open Set Metric Filter Complex Polynomial TauCeti
open scoped ComplexConjugate

namespace MLC.Blaschke

noncomputable section

open Waves Covering

lemma uncayley_eq {z : ℂ} (hz : z ∈ upper) : uncayley z = (z - I / 2) / (z + I / 2) := by
  have h1 := uncayley_den hz
  have h2 : 2 * I * z - 1 = 2 * I * (z + I / 2) := by linear_combination (-1 : ℂ) * I_sq
  have h3 : 2 * I * z + 1 = 2 * I * (z - I / 2) := by linear_combination I_sq
  rw [uncayley, h2, h3, mul_div_mul_left _ _ (by simp)]

lemma add_ne_zero' {z : ℂ} (hz : z ∈ upper) : z + I / 2 ≠ 0 := fun h => by
  have h1 := congrArg im h
  have h2 : 0 < z.im := hz
  simp at h1
  linarith

lemma sub_conj_ne_zero {z a : ℂ} (hz : z ∈ upper) (ha : 0 < a.im) : z - conj a ≠ 0 := fun h => by
  have h1 := congrArg im h
  have h2 : 0 < z.im := hz
  simp at h1
  linarith

/-- A Blaschke factor in the half plane. -/
lemma factor_uncayley {a : ℂ} (ha : a ∈ upper) : ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ z ∈ upper, blaschkeFactor (uncayley a) (uncayley z) = κ * ((z - a) / (z - conj a)) := by
  have h1 := add_ne_zero' ha
  have h1' : conj a - I / 2 ≠ 0 := fun h => h1 (by
    have := congrArg conj h
    simpa [map_div₀, conj_two, neg_div] using this)
  refine ⟨-((conj a - I / 2) / (a + I / 2)), ?_, fun z hz => ?_⟩
  · have h2 : conj a - I / 2 = conj (a + I / 2) := by simp [map_div₀, conj_two, neg_div, sub_eq_add_neg]
    rw [norm_neg, norm_div, h2, norm_conj, div_self (norm_ne_zero_iff.2 h1)]
  · have h3 := add_ne_zero' hz
    have h4 := sub_conj_ne_zero hz ha
    have hb : ‖uncayley a‖ < 1 := mem_ball_zero_iff.1 (uncayley_mem ha)
    have hzb : ‖uncayley z‖ < 1 := mem_ball_zero_iff.1 (uncayley_mem hz)
    have h5 : conj (uncayley a) = (conj a + I / 2) / (conj a - I / 2) := by
      rw [uncayley_eq ha]; simp [map_div₀, conj_two, neg_div, sub_eq_add_neg]
    have h6 := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hzb.le hb
    rw [blaschkeFactor_of_norm_lt_one hb, div_eq_iff h6, h5, uncayley_eq ha, uncayley_eq hz]
    have e1 : (z - I / 2) / (z + I / 2) - (a - I / 2) / (a + I / 2) = I * (z - a) / ((z + I / 2) * (a + I / 2)) := by
      rw [div_sub_div _ _ h3 h1]; congr 1; ring
    have e2 : 1 - (conj a + I / 2) / (conj a - I / 2) * ((z - I / 2) / (z + I / 2)) = -(I * (z - conj a)) / ((conj a - I / 2) * (z + I / 2)) := by
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero h1' h3), sub_mul, div_mul_cancel₀ _ (mul_ne_zero h1' h3)]; ring
    rw [e1, e2]
    generalize conj a - I / 2 = r at *
    generalize a + I / 2 = t at *
    generalize z + I / 2 = s at *
    generalize z - conj a = k at *
    field_simp

/-- The product in the half plane. -/
lemma prod_uncayley (L : List ℂ) (hL : ∀ a ∈ L, a ∈ upper) : ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ z ∈ upper, prod (L.map uncayley) (uncayley z) = κ * ((pol L).eval z / ((pol L).map (starRingEnd ℂ)).eval z) := by
  induction L with
  | nil => exact ⟨1, by simp, fun z _ => by simp [prod, pol]⟩
  | cons a L ih =>
    obtain ⟨κ, h1, h2⟩ := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    obtain ⟨κ', h3, h4⟩ := factor_uncayley (hL a List.mem_cons_self)
    refine ⟨κ' * κ, by rw [norm_mul, h1, h3, one_mul], fun z hz => ?_⟩
    have h5 := h2 z hz
    simp only [prod, List.map_cons, List.prod_cons] at h5 ⊢
    rw [h5, h4 z hz, pol_cons]
    simp only [Polynomial.map_mul, Polynomial.map_sub, map_X, map_C, eval_mul, eval_sub, eval_X, eval_C]
    rw [mul_div_mul_comm]; ring

lemma conj_eval_ne_zero {L : List ℂ} (hL : ∀ a ∈ L, 0 < a.im) {z : ℂ} (hz : 0 < z.im) : ((pol L).map (starRingEnd ℂ)).eval z ≠ 0 := by
  rw [eval_conj_pol]
  exact (_root_.map_ne_zero _).2 (norm_pos_iff.1 (norm_eval_le hL hz).2)

lemma conj_mpol_ne_zero {L : List ℂ} {v : ℂ} (hv : ‖v‖ = 1) (hL : ∀ a ∈ L, 0 < a.im) {z : ℂ} (hz : 0 < z.im) : ((mpol v L).map (starRingEnd ℂ)).eval z ≠ 0 := by
  rw [mpol, Polynomial.map_mul, map_C, eval_mul, eval_C]
  exact mul_ne_zero ((_root_.map_ne_zero _).2 (norm_pos_iff.1 (by rw [hv]; exact one_pos))) (conj_eval_ne_zero hL hz)

/-- **A proper self-map of the disc, in the half plane.** The numbers `L`, `v`. -/
theorem exists_mpol {F : ℂ → ℂ} (hF : Inner F) (hm : MapsTo F (ball 0 1) (ball 0 1)) : ∃ (L : List ℂ) (v : ℂ), L ≠ [] ∧ (∀ a ∈ L, 0 < a.im) ∧ ‖v‖ = 1 ∧ ∀ z ∈ upper, F (uncayley z) = (mpol v L).eval z / ((mpol v L).map (starRingEnd ℂ)).eval z := by
  obtain ⟨L₀, u, hL₀, hu, h⟩ := hF.exists_blaschke
  have hC := bijOn_cayley (ζ₁ := 1) norm_one
  set L := L₀.map (cayley 1) with hLd
  have hLu : ∀ a ∈ L, a ∈ upper := fun a ha => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    exact hC.mapsTo (mem_ball_zero_iff.2 (hL₀ b hb))
  have hL₀e : L.map uncayley = L₀ := by
    rw [hLd, List.map_map]
    conv_rhs => rw [← List.map_id L₀]
    exact List.map_congr_left fun b hb => uncayley_cayley (mem_ball_zero_iff.2 (hL₀ b hb))
  obtain ⟨κ, hκ, hprod⟩ := prod_uncayley L hLu
  rw [hL₀e] at hprod
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (u * κ) (n := 2) (by norm_num)
  have hv1 : ‖v‖ = 1 := by
    have h1 : ‖v‖ ^ 2 = 1 := by rw [← norm_pow, hv, norm_mul, hu, hκ, one_mul]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hv0 : conj v ≠ 0 := (_root_.map_ne_zero _).2 (norm_pos_iff.1 (by rw [hv1]; exact one_pos))
  have hvv : v * conj v = 1 := by rw [mul_conj, normSq_eq_norm_sq, hv1]; norm_num
  refine ⟨L, v, fun h0 => ?_, hLu, hv1, fun z hz => ?_⟩
  · have h1 : L₀ = [] := by rwa [hLd, List.map_eq_nil_iff] at h0
    have h2 := hm (mem_ball_self one_pos : (0 : ℂ) ∈ ball (0 : ℂ) 1)
    rw [h 0 (mem_ball_self one_pos), h1, mem_ball_zero_iff] at h2
    simp [prod, hu] at h2
  · have h3 := conj_eval_ne_zero hLu hz
    rw [h _ (uncayley_mem hz), hprod z hz]
    simp only [mpol, Polynomial.map_mul, map_C, eval_mul, eval_C]
    rw [mul_div_mul_comm, ← mul_assoc, ← hv]
    congr 1
    rw [eq_div_iff hv0]; linear_combination v * hvv

/-- **The number of the points in a fibre.** -/
theorem length_le_encard {L : List ℂ} {v : ℂ} (hne : L ≠ []) (hL : ∀ a ∈ L, 0 < a.im) (hv : ‖v‖ = 1) : ∃ w ∈ ball (0 : ℂ) 1, (L.length : ℕ∞) ≤ {z : ℂ | z ∈ upper ∧ (mpol v L).eval z / ((mpol v L).map (starRingEnd ℂ)).eval z = w}.encard := by
  classical
  set M := mpol v L with hM
  set M' := M.map (starRingEnd ℂ) with hM'
  -- the critical points
  set W := derivative M * M' - M * derivative M' with hW
  have hW0 : W ≠ 0 := fun h0 => by
    have h1 := congrArg (fun P => P.eval ((0 : ℝ) : ℂ)) h0
    simp only [hW, eval_sub, eval_mul, eval_zero] at h1
    have h2 := eval_conj M ((0 : ℝ) : ℂ)
    have h3 := eval_conj (derivative M) ((0 : ℝ) : ℂ)
    rw [conj_ofReal] at h2 h3
    rw [← derivative_map] at h3
    rw [hM', h2, h3] at h1
    have h4 := (phase_nonneg hL 0).2 hne
    rw [← im_mpol hv 0] at h4
    have h5 := congrArg im h1
    simp only [sub_im, mul_im, conj_im, conj_re, zero_im] at h4 h5
    linarith
  -- a value that is not critical
  obtain ⟨w, hw, hwc⟩ : ∃ w ∈ ball (0 : ℂ) 1, w ∉ (fun z => M.eval z / M'.eval z) '' (W.roots.toFinset : Set ℂ) := by
    by_contra hno
    push Not at hno
    have h1 : (ball (0 : ℂ) 1).Finite := (W.roots.toFinset.finite_toSet.image _).subset hno
    exact (infinite_of_mem_nhds (0 : ℂ) (isOpen_ball.mem_nhds (mem_ball_self one_pos))) h1
  refine ⟨w, hw, ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hnormM : ∀ z, ‖M.eval z‖ = ‖(pol L).eval z‖ := fun z => by rw [hM, mpol, eval_mul, eval_C, norm_mul, hv, one_mul]
  have hnormM' : ∀ z, ‖M'.eval z‖ = ‖(pol L).eval (conj z)‖ := fun z => by
    have h1 := eval_conj M (conj z)
    rw [conj_conj] at h1
    rw [hM', h1, norm_conj, hnormM]
  set R := M - C w * M' with hR
  obtain ⟨m1, m2⟩ := monic_pol L
  have hcM : M.coeff L.length = v := by rw [hM, mpol, coeff_C_mul, ← m2, m1.coeff_natDegree, mul_one]
  have hcR : R.coeff L.length ≠ 0 := by
    rw [hR, coeff_sub, coeff_C_mul, hM', coeff_map, hcM]
    intro h
    have h1 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_mul, norm_conj, hv, mul_one] at h1
    linarith
  have hR0 : R ≠ 0 := fun h => hcR (by rw [h, coeff_zero])
  -- its solutions are in the half plane
  have hroot : ∀ z, R.eval z = 0 → z ∈ upper ∧ M.eval z / M'.eval z = w := by
    intro z hz
    have h1 : M.eval z = w * M'.eval z := by simpa [hR, sub_eq_zero] using hz
    have hzu : 0 < z.im := by
      by_contra hle
      have h2 : ‖M'.eval z‖ ≤ ‖M.eval z‖ ∧ 0 < ‖M.eval z‖ := by
        rw [hnormM, hnormM']
        rcases (not_lt.1 hle).lt_or_eq with h | h
        · have := norm_eval_le hL (z := conj z) (by simpa using h)
          rwa [conj_conj] at this
        · obtain ⟨x, rfl⟩ : ∃ x : ℝ, z = x := ⟨z.re, Complex.ext (by simp) (by simpa using h)⟩
          rw [conj_ofReal]
          exact ⟨le_rfl, norm_pos_iff.2 (eval_ne_zero_real hL x)⟩
      have h3 := congrArg norm h1
      rw [norm_mul] at h3
      nlinarith [norm_nonneg (M'.eval z), norm_nonneg w]
    have h4 : M'.eval z ≠ 0 := norm_pos_iff.1 (by rw [hnormM']; exact (norm_eval_le hL hzu).2)
    exact ⟨hzu, by rw [div_eq_iff h4, h1]⟩
  have hnod : R.roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro z
    rw [count_roots]
    by_contra h
    obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hR0).1 (not_le.1 h)
    refine hwc ⟨z, ?_, (hroot z h1).2⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hW0, IsRoot.def, hW]
    have h3 : M.eval z = w * M'.eval z := by simpa [hR, sub_eq_zero] using h1
    have h4 : (derivative M).eval z = w * (derivative M').eval z := by simpa [hR, sub_eq_zero] using h2
    simp only [eval_sub, eval_mul, h3, h4]; ring
  have hsub : (R.roots.toFinset : Set ℂ) ⊆ {z : ℂ | z ∈ upper ∧ M.eval z / M'.eval z = w} := fun z hz => hroot z ((mem_roots hR0).1 (Multiset.mem_toFinset.1 hz))
  refine le_trans ?_ (encard_le_encard hsub)
  rw [encard_coe_eq_coe_finsetCard, Multiset.toFinset_card_of_nodup hnod, ← (IsAlgClosed.splits R).natDegree_eq_card_roots]
  exact_mod_cast le_natDegree_of_ne_zero hcR

/-- **Proper self-maps of the half plane.** -/
theorem exists_ratMap {F : ℂ → ℂ} (hF : Inner F) (hm : MapsTo F (ball 0 1) (ball 0 1)) : ∃ (ι : Type) (_ : Fintype ι) (a b : ℝ) (c ξ : ι → ℝ), 0 ≤ a ∧ (∀ j, 0 ≤ c j) ∧ 0 < a + ∑ j, c j ∧
    (∀ z ∈ upper, cayley 1 (F (uncayley z)) = ratMap a b c ξ z) ∧ ∀ d : ℕ, (∀ w : ℂ, {z | z ∈ ball (0 : ℂ) 1 ∧ F z = w}.encard ≤ d) → Fintype.card ι ≤ d := by
  classical
  obtain ⟨L, v, hne, hL, hv, hFM⟩ := exists_mpol hF hm
  obtain ⟨S, q₁, q₀, c, hSc, hS, hfrac⟩ := exists_partial_fractions hv hL hne
  have hform : ∀ z ∈ upper, cayley 1 (F (uncayley z)) = ratMap (-q₁ / 2) (-q₀ / 2) (fun j : S => c j / 2) (fun j : S => (j : ℂ).re) z := by
    intro z hz
    have hz' : 0 < z.im := hz
    have hB := bpol_ne_zero hv hL hne hz'
    have h1 : F (uncayley z) ∈ ball (0 : ℂ) 1 := hm (uncayley_mem hz)
    have h2 : cayley 1 (F (uncayley z)) ∈ upper := (bijOn_cayley (ζ₁ := 1) norm_one).mapsTo h1
    -- invert the coordinate
    have h3 : cayley 1 (F (uncayley z)) = -((apol v L).eval z / (bpol v L).eval z) / 2 := by
      have hm0 := conj_mpol_ne_zero (v := v) hv hL hz'
      rw [hFM z hz]
      simp only [bpol, apol, eval_mul, eval_C, eval_add, eval_sub] at hB ⊢
      set m := (mpol v L).eval z
      set m' := ((mpol v L).map (starRingEnd ℂ)).eval z
      have h6 : m - m' ≠ 0 := right_ne_zero_of_mul hB
      have h7 : m / m' - 1 = (m - m') / m' := by rw [sub_div, div_self hm0]
      rw [cayley, h7]
      field_simp
      linear_combination (-(m + m')) * I_sq
    rw [h3, hfrac z hz', ratMap]
    have h4 : ∑ j : S, (((c j / 2 : ℝ) : ℂ) / (z - ((j : ℂ).re : ℂ))) = (∑ ξ ∈ S, (c ξ : ℂ) / (z - ξ)) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h5 : (((j : ℂ).re : ℝ) : ℂ) = j := Complex.ext (by simp) (by simpa using (hS j j.2).1.symm)
      rw [h5]; push_cast; ring
    rw [h4]; push_cast; ring
  -- the heights
  have him : ∀ T : ℝ, 0 < T → 0 < -q₁ / 2 * T + ∑ j : S, c j / 2 * (T / ((j : ℂ).re ^ 2 + T ^ 2)) := by
    intro T hT
    have hz : (T : ℂ) * I ∈ upper := by show 0 < ((T : ℂ) * I).im; simpa using hT
    have h1 : 0 < (cayley 1 (F (uncayley (T * I)))).im := (bijOn_cayley (ζ₁ := 1) norm_one).mapsTo (hm (uncayley_mem hz))
    rw [hform _ hz, ratMap] at h1
    have h2 : (∑ j : S, (((c j / 2 : ℝ) : ℂ) / ((T : ℂ) * I - ((j : ℂ).re : ℂ)))).im = -∑ j : S, c j / 2 * (T / ((j : ℂ).re ^ 2 + T ^ 2)) := by
      rw [im_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [div_im]
      simp [normSq_apply]
      ring
    rw [sub_im, h2] at h1
    simpa using h1
  have hc : ∀ j : S, 0 ≤ c j / 2 := fun j => (half_pos (hS j j.2).2).le
  have ha : 0 ≤ -q₁ / 2 := by
    by_contra hneg
    push Not at hneg
    set a := -q₁ / 2 with ha
    set s := ∑ j : S, c j / 2 with hs
    have hs0 : 0 ≤ s := Finset.sum_nonneg fun j _ => hc j
    set T := max 1 (s / -a) with hT
    have hT1 : 1 ≤ T := le_max_left _ _
    have hT2 : s ≤ -a * T := by
      have := le_max_right 1 (s / -a)
      rwa [div_le_iff₀ (by linarith), mul_comm] at this
    have h1 := him T (by linarith)
    have h2 : ∑ j : S, c j / 2 * (T / ((j : ℂ).re ^ 2 + T ^ 2)) ≤ s := by
      refine Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hc j) ?_
      rw [div_le_one (by positivity)]
      nlinarith [sq_nonneg (j : ℂ).re]
    linarith
  refine ⟨S, inferInstance, -q₁ / 2, -q₀ / 2, fun j => c j / 2, fun j => (j : ℂ).re, ha, hc, ?_, hform, fun d hd => ?_⟩
  · have h1 := him 1 one_pos
    refine h1.trans_le ?_
    rw [mul_one]
    refine add_le_add_right (Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (hc j) ?_) _
    rw [div_le_one (by positivity)]
    nlinarith [sq_nonneg (j : ℂ).re]
  · obtain ⟨w, hw, h1⟩ := length_le_encard hne hL hv
    have h2 : {z : ℂ | z ∈ upper ∧ (mpol v L).eval z / ((mpol v L).map (starRingEnd ℂ)).eval z = w}.encard ≤ {z | z ∈ ball (0 : ℂ) 1 ∧ F z = w}.encard := by
      refine encard_le_encard_of_injOn (f := uncayley) ?_ fun z hz z' hz' e => by rw [← cayley_uncayley hz.1, e, cayley_uncayley hz'.1]
      rintro z ⟨hz, e⟩
      exact ⟨uncayley_mem hz, by rw [hFM z hz, e]⟩
    have h3 : (L.length : ℕ∞) ≤ d := h1.trans (h2.trans (hd w))
    have h4 : L.length ≤ d := by exact_mod_cast h3
    rw [Fintype.card_coe]
    exact hSc.trans h4

end

end MLC.Blaschke
