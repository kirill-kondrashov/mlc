module

public import MlcTwoPoint.Harnack
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The one-pair lemma and the two-point criterion

The one-pair lemma (Lemma 2.3 of the preprint, stated here on the unit disc): for holomorphic
maps `g i` of the unit disc into `B(0,8)` that eventually omit each fixed point outside a set `M`,
if `g i 0 ∈ ∂M` and `‖v i‖` stays within hyperbolic distance `L` of the origin, then
`‖g i 0 - g i (v i)‖ → 0`.

The two-point criterion (criterion (3.4) of the preprint): for a nonincreasing sequence of bounded
sets `N j`, one such pair with `‖x j - y j‖ ≥ η diam (N j)` at infinitely many `j` forces
`diam (N j) → 0`.
-/

public section

open Set Metric Filter Topology

namespace MlcTwoPoint

/-- The Harnack estimate in multiplicative form: `‖g v - b‖ ≤ R (‖g 0 - b‖ / R) ^ κ`
whenever `0 < κ ≤ (1 - ‖v‖) / (1 + ‖v‖)`. -/
theorem norm_sub_le_rpow {g : ℂ → ℂ} {b : ℂ} {R : ℝ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (homit : ∀ z ∈ ball (0 : ℂ) 1, g z ≠ b) (hR : ∀ z ∈ ball (0 : ℂ) 1, ‖g z - b‖ < R)
    {v : ℂ} (hv : ‖v‖ < 1) {κ : ℝ} (hκv : κ ≤ (1 - ‖v‖) / (1 + ‖v‖)) :
    ‖g v - b‖ ≤ R * (‖g 0 - b‖ / R) ^ κ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hvb : v ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hv
  have hRpos : 0 < R := lt_of_le_of_lt (norm_nonneg _) (hR 0 h0)
  have hx : 0 < ‖g 0 - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (homit 0 h0))
  have hy : 0 < ‖g v - b‖ := norm_pos_iff.2 (sub_ne_zero.2 (homit v hvb))
  set t := ‖g 0 - b‖ / R with ht
  set u := ‖g v - b‖ / R with hu
  have htpos : 0 < t := div_pos hx hRpos
  have hupos : 0 < u := div_pos hy hRpos
  have ht1 : t < 1 := (div_lt_one hRpos).2 (hR 0 h0)
  have hH := harnack_log hg homit hR hv
  have hlt : Real.log (R / ‖g 0 - b‖) = -Real.log t := by
    rw [ht, ← Real.log_inv, inv_div]
  have hlu : Real.log (R / ‖g v - b‖) = -Real.log u := by
    rw [hu, ← Real.log_inv, inv_div]
  rw [hlt, hlu] at hH
  have hlogt : Real.log t < 0 := Real.log_neg htpos ht1
  have hκ' : (1 - ‖v‖) / (1 + ‖v‖) * Real.log t ≤ κ * Real.log t :=
    mul_le_mul_of_nonpos_right hκv hlogt.le
  have hlog : Real.log u ≤ κ * Real.log t := by linarith
  have hu' : u ≤ t ^ κ := by
    rw [Real.rpow_def_of_pos htpos, mul_comm]
    calc u = Real.exp (Real.log u) := (Real.exp_log hupos).symm
      _ ≤ Real.exp (κ * Real.log t) := Real.exp_le_exp.2 hlog
  calc ‖g v - b‖ = R * u := by rw [hu]; field_simp
    _ ≤ R * t ^ κ := mul_le_mul_of_nonneg_left hu' hRpos.le

/-- From a bound `log ((1 + ‖v‖) / (1 - ‖v‖)) ≤ L` on the hyperbolic distance to the origin we get
the Harnack exponent `exp (-L) ≤ (1 - ‖v‖) / (1 + ‖v‖)`. -/
theorem exp_neg_le_of_log_le {v : ℂ} {L : ℝ} (hv : ‖v‖ < 1)
    (hL : Real.log ((1 + ‖v‖) / (1 - ‖v‖)) ≤ L) :
    Real.exp (-L) ≤ (1 - ‖v‖) / (1 + ‖v‖) := by
  have h1 : 0 < 1 - ‖v‖ := by linarith
  have h2 : 0 < 1 + ‖v‖ := by linarith [norm_nonneg v]
  have hq : 0 < (1 + ‖v‖) / (1 - ‖v‖) := div_pos h2 h1
  have := (Real.log_le_iff_le_exp hq).1 hL
  rw [Real.exp_neg, ← inv_div]
  exact inv_anti₀ hq this

/-- **The one-pair lemma** on the unit disc, along an arbitrary filter. -/
theorem tendsto_norm_sub_of_eventually_omits {ι : Type*} {l : Filter ι} {M : Set ℂ}
    {g : ι → ℂ → ℂ} {v : ι → ℂ} {L : ℝ}
    (hg : ∀ i, DifferentiableOn ℂ (g i) (ball 0 1))
    (hmaps : ∀ i, MapsTo (g i) (ball 0 1) (ball 0 8))
    (homit : ∀ b ∉ M, ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) 1, g i z ≠ b)
    (hv : ∀ᶠ i in l, ‖v i‖ < 1 ∧ Real.log ((1 + ‖v i‖) / (1 - ‖v i‖)) ≤ L)
    (hx : ∀ᶠ i in l, g i 0 ∈ frontier M) :
    Tendsto (fun i => ‖g i 0 - g i (v i)‖) l (𝓝 0) := by
  set κ := Real.exp (-L) with hκdef
  have hκ : 0 < κ := Real.exp_pos _
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min 1 (min (ε / 2) (17 * (ε / 34) ^ (1 / κ))) with hδdef
  have hδ : 0 < δ := by
    have : 0 < (ε / 34) ^ (1 / κ) := Real.rpow_pos_of_pos (by linarith) _
    simp only [hδdef, lt_min_iff]
    exact ⟨one_pos, by linarith, by linarith⟩
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδκ : δ ≤ 17 * (ε / 34) ^ (1 / κ) := (min_le_right _ _).trans (min_le_right _ _)
  -- the power estimate at scale `δ`
  have hpow : ∀ d : ℝ, 0 ≤ d → d < δ → 17 * (d / 17) ^ κ ≤ ε / 2 := by
    intro d hd hdδ
    have h1 : d / 17 ≤ (ε / 34) ^ (1 / κ) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    have h2 : (d / 17) ^ κ ≤ ((ε / 34) ^ (1 / κ)) ^ κ :=
      Real.rpow_le_rpow (by positivity) h1 hκ.le
    rw [one_div, Real.rpow_inv_rpow (by linarith) hκ.ne'] at h2
    linarith
  -- a finite set of omitted points near the compact part of the frontier
  set K := frontier M ∩ closedBall (0 : ℂ) 8 with hKdef
  have hK : IsCompact K := (isCompact_closedBall 0 8).inter_left isClosed_frontier
  have hnear : ∀ z ∈ K, ∃ b ∈ Mᶜ, dist z b < δ / 2 := by
    intro z hz
    have hz' : z ∈ closure Mᶜ := by
      have := hz.1
      rw [frontier_eq_closure_inter_closure] at this
      exact this.2
    exact Metric.mem_closure_iff.1 hz' (δ / 2) (half_pos hδ)
  classical
  set bf : ℂ → ℂ := fun z => if h : ∃ b ∈ Mᶜ, dist z b < δ / 2 then h.choose else 0 with hbf
  have hbf_spec : ∀ z ∈ K, bf z ∈ Mᶜ ∧ dist z (bf z) < δ / 2 := by
    intro z hz
    have h := hnear z hz
    simp only [hbf, h, ↓reduceDIte]
    exact h.choose_spec
  obtain ⟨t, htK, hcover⟩ :=
    hK.elim_nhds_subcover (fun z => ball z (δ / 2)) (fun z _ => ball_mem_nhds z (half_pos hδ))
  have hall : ∀ᶠ i in l, ∀ z ∈ t, ∀ w ∈ ball (0 : ℂ) 1, g i w ≠ bf z :=
    (Filter.eventually_all_finset t).2 fun z hz => homit _ (hbf_spec z (htK z hz)).1
  filter_upwards [hall, hv, hx] with i hi hvi hxi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hx8 : g i 0 ∈ ball (0 : ℂ) 8 := hmaps i h0
  have hxK : g i 0 ∈ K := ⟨hxi, ball_subset_closedBall hx8⟩
  obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (hcover hxK)
  obtain ⟨hbM, hzb⟩ := hbf_spec z (htK z hzt)
  set b := bf z
  have hxb : ‖g i 0 - b‖ < δ := by
    have := dist_triangle (g i 0) z b
    rw [mem_ball] at hxz
    rw [← dist_eq_norm]
    linarith
  have hb9 : ‖b‖ < 9 := by
    have hx8' : ‖g i 0‖ < 8 := mem_ball_zero_iff.1 hx8
    have := norm_sub_norm_le b (g i 0)
    rw [norm_sub_rev] at this
    linarith
  have hR : ∀ w ∈ ball (0 : ℂ) 1, ‖g i w - b‖ < 17 := by
    intro w hw
    have := mem_ball_zero_iff.1 (hmaps i hw)
    calc ‖g i w - b‖ ≤ ‖g i w‖ + ‖b‖ := norm_sub_le _ _
      _ < 17 := by linarith
  have hest := norm_sub_le_rpow (hg i) (hi z hzt) hR hvi.1 (exp_neg_le_of_log_le hvi.1 hvi.2)
  have hy : ‖g i (v i) - b‖ ≤ ε / 2 := by
    have := hpow _ (norm_nonneg _) hxb
    linarith
  calc ‖g i 0 - g i (v i)‖ ≤ ‖g i 0 - b‖ + ‖g i (v i) - b‖ := by
        rw [norm_sub_rev (g i (v i)) b]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε := by linarith

/-- **The two-point criterion for shrinking.** -/
theorem tendsto_diam_of_two_point {M : Set ℂ} {N : ℕ → Set ℂ} (hN : Antitone N)
    (hbdd : Bornology.IsBounded (N 0)) {S : Set ℕ} (hS : S.Infinite)
    {g : ℕ → ℂ → ℂ} {v : ℕ → ℂ} {η L : ℝ} (hη : 0 < η)
    (hg : ∀ j, DifferentiableOn ℂ (g j) (ball 0 1))
    (hmaps : ∀ j, MapsTo (g j) (ball 0 1) (ball 0 8))
    (homit : ∀ b ∉ M, ∀ᶠ j in atTop, ∀ z ∈ ball (0 : ℂ) 1, g j z ≠ b)
    (hv : ∀ j ∈ S, ‖v j‖ < 1 ∧ Real.log ((1 + ‖v j‖) / (1 - ‖v j‖)) ≤ L)
    (hx : ∀ j ∈ S, g j 0 ∈ frontier M)
    (hsep : ∀ j ∈ S, η * diam (N j) ≤ ‖g j 0 - g j (v j)‖) :
    Tendsto (fun j => diam (N j)) atTop (𝓝 0) := by
  set l := atTop ⊓ 𝓟 S
  have hT : Tendsto (fun j => ‖g j 0 - g j (v j)‖) l (𝓝 0) :=
    tendsto_norm_sub_of_eventually_omits hg hmaps
      (fun b hb => (homit b hb).filter_mono inf_le_left)
      (mem_inf_of_right (mem_principal.2 fun j hj => hv j hj))
      (mem_inf_of_right (mem_principal.2 fun j hj => hx j hj))
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev : ∀ᶠ j in l, ‖g j 0 - g j (v j)‖ < η * ε := by
    have := (Metric.tendsto_nhds.1 hT) (η * ε) (mul_pos hη hε)
    filter_upwards [this] with j hj
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hj
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (eventually_inf_principal.1 hev)
  obtain ⟨j0, hj0S, hj0⟩ := hS.exists_gt n1
  refine ⟨j0, fun n hn => ?_⟩
  have hd0 : diam (N j0) < ε := by
    have h1 := hsep j0 hj0S
    have h2 := hn1 j0 hj0.le hj0S
    by_contra hcon
    rw [not_lt] at hcon
    nlinarith
  have hmono : diam (N n) ≤ diam (N j0) :=
    Metric.diam_mono (hN hn) (hbdd.subset (hN (Nat.zero_le _)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg diam_nonneg]
  linarith

end MlcTwoPoint
