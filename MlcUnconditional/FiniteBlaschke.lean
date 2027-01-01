import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Proper holomorphic self-maps of the disc are finite Blaschke products

For step 5b of `docs/plans/covering_lemma.md`. No code of Kurik, no result of Jaswal. Tau Ceti has the Blaschke products and their properties, but not this classification (searched on 2026-12-28).

* `Inner F`: `F` is holomorphic in the unit disc, `|F| ≤ 1`, and `|F| → 1` at the circle.
* `Inner.divide`: a zero can be divided out by a Blaschke factor.
* **`Inner.exists_blaschke`**: `F` is a unimodular constant times a finite product of Blaschke factors.

No multiplicities are counted: the number of factors that can be divided out is bounded by the value of `F` at one point.
-/

open Set Metric Filter Topology Complex TauCeti
open scoped ComplexConjugate

namespace MLC.Blaschke

/-- A holomorphic function in the disc whose modulus tends to `1` at the circle. -/
structure Inner (F : ℂ → ℂ) : Prop where
  holo : DifferentiableOn ℂ F (ball 0 1)
  le_one : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ ≤ 1
  lim : ∀ r < (1 : ℝ), ∃ s < (1 : ℝ), 0 ≤ s ∧ ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → r < ‖F z‖

/-- The product of the Blaschke factors of a list. -/
noncomputable def prod (L : List ℂ) (z : ℂ) : ℂ := (L.map fun a => blaschkeFactor a z).prod

variable {F G : ℂ → ℂ} {a : ℂ}

/-- A holomorphic function that is at most almost `1` near the circle is at most `1`. -/
lemma norm_le_one_of_lim (hG : DifferentiableOn ℂ G (ball 0 1)) (h : ∀ r > (1 : ℝ), ∃ s < (1 : ℝ), ∀ z : ℂ, s < ‖z‖ → ‖z‖ < 1 → ‖G z‖ ≤ r) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖G z‖ ≤ 1 := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨s, hs, h1⟩ := h r hr
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  obtain ⟨t, ht, ht1⟩ := exists_between (max_lt hs (max_lt hz1 one_pos))
  have ht0 : 0 < t := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ht)
  have hsub : closedBall (0 : ℂ) t ⊆ ball 0 1 := closedBall_subset_ball ht1
  refine norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) t) isBounded_ball ?_ (fun w hw => ?_) (subset_closure (mem_ball_zero_iff.2 ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ht))))
  · refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ ht0.ne']; exact hG.mono hsub
  · rw [frontier_ball _ ht0.ne', mem_sphere_zero_iff_norm] at hw
    exact h1 w (by rw [hw]; exact (le_max_left _ _).trans_lt ht) (by rw [hw]; exact ht1)

/-- A Blaschke factor is of this kind. -/
lemma inner_factor (ha : ‖a‖ < 1) : Inner (blaschkeFactor a) := by
  have hc : ContinuousOn (fun z => ‖blaschkeFactor a z‖) (closedBall 0 1) := (analyticOnNhd_blaschkeFactor a).continuousOn.norm
  refine ⟨(analyticOnNhd_blaschkeFactor a).differentiableOn.mono ball_subset_closedBall, fun z hz => norm_blaschkeFactor_le_one ha.le (mem_ball_zero_iff.1 hz).le, fun r hr => ?_⟩
  by_contra hno
  push Not at hno
  -- points near the circle with a small value
  have h1 : ∀ n : ℕ, ∃ z : ℂ, 1 - 1 / ((n : ℝ) + 1) < ‖z‖ ∧ ‖z‖ < 1 ∧ ‖blaschkeFactor a z‖ ≤ r := fun n => by
    have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
    exact hno _ (by linarith) (by linarith)
  choose z h1 h2 h3 using h1
  obtain ⟨w, hw, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n => mem_closedBall_zero_iff.2 (h2 n).le
  have h4 : ‖w‖ = 1 := by
    refine le_antisymm (mem_closedBall_zero_iff.1 hw) ?_
    have h5 : Tendsto (fun n => 1 - 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 (1 - 0)) := (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).const_sub 1
    rw [sub_zero] at h5
    exact le_of_tendsto_of_tendsto' h5 hlim.norm fun n => (h1 (φ n)).le
  have h5 : Tendsto (fun n => ‖blaschkeFactor a (z (φ n))‖) atTop (𝓝 ‖blaschkeFactor a w‖) := (hc w hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, .of_forall fun n => mem_closedBall_zero_iff.2 (h2 _).le⟩)
  have h6 := le_of_tendsto' h5 fun n => h3 (φ n)
  rw [norm_blaschkeFactor_eq_one ha.le h4] at h6
  linarith

/-- **A zero can be divided out.** -/
theorem Inner.divide (h : Inner F) (ha : ‖a‖ < 1) (h0 : F a = 0) : ∃ G, Inner G ∧ ∀ z ∈ ball (0 : ℂ) 1, F z = blaschkeFactor a z * G z := by
  have ha' : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha
  have hden : ∀ z ∈ ball (0 : ℂ) 1, 1 - conj a * z ≠ 0 := fun z hz => one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_ball_zero_iff.1 hz).le ha
  set G : ℂ → ℂ := fun z => dslope F a z * (1 - conj a * z) with hG
  have hFG : ∀ z ∈ ball (0 : ℂ) 1, F z = blaschkeFactor a z * G z := fun z hz => by
    have h1 := sub_smul_dslope F a z
    rw [h0, sub_zero, smul_eq_mul] at h1
    rw [blaschkeFactor_of_norm_lt_one ha, hG, div_mul_eq_mul_div, eq_div_iff (hden z hz), ← h1]; ring
  have hGd : DifferentiableOn ℂ G (ball 0 1) := ((differentiableOn_dslope (isOpen_ball.mem_nhds ha')).2 h.holo).mul (by fun_prop)
  have hB := inner_factor ha
  have hG1 : ∀ z ∈ ball (0 : ℂ) 1, ‖G z‖ ≤ 1 := fun z hz => norm_le_one_of_lim hGd (fun r hr => by
    obtain ⟨s, hs, hs0, h1⟩ := hB.lim r⁻¹ (inv_lt_one_of_one_lt₀ hr)
    refine ⟨s, hs, fun z hz1 hz2 => ?_⟩
    have hz := mem_ball_zero_iff.2 hz2
    have h2 := h1 z hz1 hz2
    have h3 := h.le_one z hz
    rw [hFG z hz, norm_mul] at h3
    have hr0 : 0 < r := by linarith
    have h4 : r⁻¹ * ‖G z‖ ≤ 1 := (mul_le_mul_of_nonneg_right h2.le (norm_nonneg _)).trans h3
    rwa [inv_mul_le_iff₀ hr0, mul_one] at h4) hz
  refine ⟨G, ⟨hGd, hG1, fun r hr => ?_⟩, hFG⟩
  obtain ⟨s, hs, hs0, h1⟩ := h.lim r hr
  refine ⟨s, hs, hs0, fun z hz1 hz2 => ?_⟩
  have hz := mem_ball_zero_iff.2 hz2
  have h2 := h1 z hz1 hz2
  rw [hFG z hz, norm_mul] at h2
  exact h2.trans_le (mul_le_of_le_one_left (norm_nonneg _) (hB.le_one z hz))

/-- Without zeros the function is a constant. -/
theorem Inner.eq_const (h : Inner F) (h0 : ∀ z ∈ ball (0 : ℂ) 1, F z ≠ 0) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, F z = u := by
  have h1 : ∀ z ∈ ball (0 : ℂ) 1, ‖F z‖ = 1 := fun z hz => by
    refine le_antisymm (h.le_one z hz) ?_
    have h2 : ‖(F z)⁻¹‖ ≤ 1 := norm_le_one_of_lim (G := fun z => (F z)⁻¹) (h.holo.inv h0) (fun r hr => by
      obtain ⟨s, hs, -, h3⟩ := h.lim r⁻¹ (inv_lt_one_of_one_lt₀ hr)
      refine ⟨s, hs, fun w hw1 hw2 => ?_⟩
      rw [norm_inv]
      exact inv_le_of_inv_le₀ (by linarith) (h3 w hw1 hw2).le) hz
    rw [norm_inv] at h2
    exact not_lt.1 fun h3 => absurd h2 (not_le.2 ((one_lt_inv₀ (norm_pos_iff.2 (h0 z hz))).2 h3))
  have hb : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  exact ⟨F 0, h1 0 hb, fun z hz => eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball _ _).isPreconnected isOpen_ball h.holo hb (fun w hw => by simp only [mem_ofPred_eq, Function.comp_apply]; rw [h1 w hw, h1 0 hb]) hz⟩

/-- The factors with parameters in a smaller disc are uniformly less than `1` at a given point. -/
lemma exists_factor_le {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) {t : ℂ} (ht : ‖t‖ < 1) : ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ a : ℂ, ‖a‖ ≤ s → ‖blaschkeFactor a t‖ ≤ q := by
  obtain ⟨f, hf⟩ : ∃ f : ℂ → ℝ, f = fun a => ‖(t - a) / (1 - conj a * t)‖ := ⟨_, rfl⟩
  have hfb : ∀ a : ℂ, ‖a‖ ≤ s → ‖blaschkeFactor a t‖ = f a := fun a ha => by rw [blaschkeFactor_of_norm_lt_one (ha.trans_lt hs), hf]
  have hden : ∀ a ∈ closedBall (0 : ℂ) s, 1 - conj a * t ≠ 0 := fun a ha => one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (z := t) ht.le ((mem_closedBall_zero_iff.1 ha).trans_lt hs)
  have hc : ContinuousOn f (closedBall 0 s) := by
    have h1 : Continuous fun a : ℂ => t - a := continuous_const.sub continuous_id
    have h2 : Continuous fun a : ℂ => 1 - conj a * t := continuous_const.sub (Complex.continuous_conj.mul continuous_const)
    rw [hf]; exact (h1.continuousOn.div h2.continuousOn hden).norm
  obtain ⟨a₀, ha₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) s).exists_isMaxOn ⟨0, mem_closedBall_self hs0⟩ hc
  have ha₀' := mem_closedBall_zero_iff.1 ha₀
  refine ⟨f a₀, by rw [hf]; exact norm_nonneg _, ?_, fun a ha => ?_⟩
  · rw [← hfb a₀ ha₀']; exact norm_blaschkeFactor_lt_one (ha₀'.trans_lt hs) ht
  · rw [hfb a ha]; exact hmax (mem_closedBall_zero_iff.2 ha)

lemma norm_prod_le {L : List ℂ} {s q : ℝ} {t : ℂ} (hq0 : 0 ≤ q) (hq : ∀ a : ℂ, ‖a‖ ≤ s → ‖blaschkeFactor a t‖ ≤ q) (hL : ∀ a ∈ L, ‖a‖ ≤ s) : ‖prod L t‖ ≤ q ^ L.length := by
  induction L with
  | nil => simp [prod]
  | cons a L ih =>
    have h2 := ih fun b hb => hL b (List.mem_cons_of_mem _ hb)
    have h3 := hq a (hL a List.mem_cons_self)
    simp only [prod, List.map_cons, List.prod_cons, norm_mul, List.length_cons] at h2 ⊢
    rw [pow_succ']
    exact mul_le_mul h3 h2 (norm_nonneg _) hq0

/-- **A holomorphic self-map of the disc whose modulus tends to `1` at the circle is a finite Blaschke product.** -/
theorem Inner.exists_blaschke (h : Inner F) : ∃ (L : List ℂ) (u : ℂ), (∀ a ∈ L, ‖a‖ < 1) ∧ ‖u‖ = 1 ∧ ∀ z ∈ ball (0 : ℂ) 1, F z = u * prod L z := by
  classical
  obtain ⟨s, hs, hs0, hsF⟩ := h.lim 0 one_pos
  have hz0 : ∀ a ∈ ball (0 : ℂ) 1, F a = 0 → ‖a‖ ≤ s := fun a ha h0 => by
    by_contra hlt
    have := hsF a (not_le.1 hlt) (mem_ball_zero_iff.1 ha)
    rw [h0, norm_zero] at this
    exact lt_irrefl _ this
  -- a point where the function does not vanish
  obtain ⟨t, ht, ht1⟩ := exists_between hs
  have hzt : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_of_nonneg (hs0.trans ht.le)]
  have htb : (t : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (by rw [hzt]; exact ht1)
  have hFt : 0 < ‖F t‖ := hsF _ (by rw [hzt]; exact ht) (by rw [hzt]; exact ht1)
  -- the factors at this point are at most `q < 1`
  obtain ⟨q, hq0, hq1, hq⟩ := exists_factor_le hs0 hs (mem_ball_zero_iff.1 htb)
  -- the decompositions with `k` factors
  set D : ℕ → Prop := fun k => ∃ (L : List ℂ) (G : ℂ → ℂ), L.length = k ∧ (∀ a ∈ L, ‖a‖ ≤ s) ∧ Inner G ∧ ∀ z ∈ ball (0 : ℂ) 1, F z = prod L z * G z with hD
  have hbound : ∀ k, D k → ‖F t‖ ≤ q ^ k := by
    rintro k ⟨L, G, rfl, hL, hG, hFG⟩
    have h1 := fun L hL => norm_prod_le (L := L) hq0 hq hL
    rw [hFG _ htb, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hG.le_one _ htb)).trans (h1 L hL)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hFt hq1
  have hDN : ∀ k, D k → k ≤ N := fun k hk => by
    by_contra hlt
    have h1 := (hbound k hk).trans (pow_le_pow_of_le_one hq0 hq1.le (not_le.1 hlt).le)
    linarith
  have hD0 : D 0 := ⟨[], F, rfl, by simp, h, fun z _ => by simp [prod]⟩
  set k := Nat.findGreatest D N with hk
  have hDk : D k := Nat.findGreatest_spec (Nat.zero_le N) hD0
  have hmaxk : ¬ D (k + 1) := fun h1 => by
    have := Nat.le_findGreatest (hDN _ h1) h1
    omega
  obtain ⟨L, G, hLk, hL, hG, hFG⟩ := hDk
  -- nothing is left to divide out
  have hG0 : ∀ z ∈ ball (0 : ℂ) 1, G z ≠ 0 := by
    intro a ha h0
    have ha1 := mem_ball_zero_iff.1 ha
    obtain ⟨G', hG', hGG⟩ := hG.divide ha1 h0
    refine hmaxk ⟨a :: L, G', by simp [hLk], ?_, hG', fun z hz => ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · exact hz0 _ ha (by rw [hFG _ ha, h0, mul_zero])
      · exact hL b hb
    · rw [hFG z hz, hGG z hz]; simp only [prod, List.map_cons, List.prod_cons]; ring
  obtain ⟨u, hu, hGu⟩ := hG.eq_const hG0
  exact ⟨L, u, fun a ha => (hL a ha).trans_lt hs, hu, fun z hz => by rw [hFG z hz, hGu z hz, mul_comm]⟩

end MLC.Blaschke
