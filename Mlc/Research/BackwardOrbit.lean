import Mathlib

/-!
# Backward orbits at a repelling fixed point

* **`tendsto_backward_of_isPreconnected`**: let bounded holomorphic functions `g k` on a connected open set `U` satisfy `F ∘ g (k + 1) = g k`. If the
  backward orbit `g k z₀` of one point tends to a repelling fixed point `a` of `F`, then the backward orbits of all the points of `U` tend to `a`.
* **`eq_of_mapClusterPt_backward`**: if `g k (u k) = w` for all `k`, and the `u k` accumulate at a point of `U`, then `w = a`.
* **`exists_mem_of_mapClusterPt_repelling`**: a bounded orbit that accumulates only at finitely many repelling fixed points falls on one of them.

They are used for Lemma (H) of `docs/plans/preperiodic_rays.md`, section 8.12. The proofs use the lemma of Schwarz (a bounded family is uniformly Lipschitz at
a point) and no theorem on normal families. By hand: classical.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

/-! ## Backward orbits at a repelling point -/

/-- A backward orbit that stays near a repelling fixed point tends to it. -/
lemma tendsto_backward {F : ℂ → ℂ} {a : ℂ} {μ r : ℝ} (hμ : 1 < μ) (hF : ∀ x, ‖x - a‖ ≤ r → μ * ‖x - a‖ ≤ ‖F x - a‖) {u : ℕ → ℂ}
    (hu : ∀ k, F (u (k + 1)) = u k) (h : ∀ᶠ k in atTop, ‖u k - a‖ ≤ r) : Tendsto u atTop (𝓝 a) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hμ0 : 0 < μ := by linarith
  have key : ∀ j, ‖u (j + N) - a‖ ≤ r * μ⁻¹ ^ j := fun j => by
    induction j with
    | zero => simpa using hN N le_rfl
    | succ j ih =>
      have h1 := hF _ (hN (j + N + 1) (by omega))
      rw [hu] at h1
      have h2 : ‖u (j + N + 1) - a‖ ≤ μ⁻¹ * (r * μ⁻¹ ^ j) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
      rw [show j + 1 + N = j + N + 1 by omega, pow_succ]
      linarith
  rw [← tendsto_add_atTop_iff_nat N, tendsto_iff_norm_sub_tendsto_zero]
  have h3 : Tendsto (fun j : ℕ => r * μ⁻¹ ^ j) atTop (𝓝 (r * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_pos.2 hμ0).le (inv_lt_one_of_one_lt₀ hμ)).const_mul r
  rw [mul_zero] at h3
  exact squeeze_zero (fun _ => norm_nonneg _) key h3

/-- A bounded family of holomorphic functions is uniformly Lipschitz at a point. -/
lemma exists_uniform_lipschitz {U : Set ℂ} (hU : IsOpen U) {g : ℕ → ℂ → ℂ} (hg : ∀ k, DifferentiableOn ℂ (g k) U) {B : ℝ}
    (hB : ∀ k, ∀ z ∈ U, ‖g k z‖ ≤ B) {z : ℂ} (hz : z ∈ U) :
    ∃ δ > 0, ∃ L : ℝ, 0 ≤ L ∧ ball z δ ⊆ U ∧ ∀ k, ∀ w ∈ ball z δ, ‖g k w - g k z‖ ≤ L * ‖w - z‖ := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hU z hz
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 z hz)
  refine ⟨δ, hδ, 2 * B / δ, by positivity, hsub, fun k w hw => ?_⟩
  have h1 := Complex.dist_le_div_mul_dist_of_mapsTo_ball (R₂ := 2 * B) ((hg k).mono hsub) (fun x hx => by
    rw [mem_closedBall, dist_eq_norm]
    have h2 := norm_sub_le (g k x) (g k z)
    linarith [hB k x (hsub hx), hB k z hz]) hw
  rwa [dist_eq_norm, dist_eq_norm] at h1

/-- **Backward orbits in a domain.** Let the bounded holomorphic functions `g k` on a connected open set give backward orbits of `F`. If one of these orbits
tends to a repelling fixed point, then all do: the set of the points with this property is open and closed. -/
theorem tendsto_backward_of_isPreconnected {F : ℂ → ℂ} {a : ℂ} {μ r : ℝ} (hμ : 1 < μ) (hr : 0 < r)
    (hF : ∀ x, ‖x - a‖ ≤ r → μ * ‖x - a‖ ≤ ‖F x - a‖) {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {g : ℕ → ℂ → ℂ}
    (hg : ∀ k, DifferentiableOn ℂ (g k) U) {B : ℝ} (hB : ∀ k, ∀ z ∈ U, ‖g k z‖ ≤ B) (hstep : ∀ k, ∀ z ∈ U, F (g (k + 1) z) = g k z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (h₀ : Tendsto (fun k => g k z₀) atTop (𝓝 a)) {z : ℂ} (hz : z ∈ U) : Tendsto (fun k => g k z) atTop (𝓝 a) := by
  -- near every point of `U` the property is constant
  have key : ∀ x ∈ U, ∃ δ > 0, ball x δ ⊆ U ∧ ∀ w ∈ ball x δ, (Tendsto (fun k => g k w) atTop (𝓝 a) ↔ Tendsto (fun k => g k x) atTop (𝓝 a)) := by
    intro x hx
    obtain ⟨δ, hδ, L, hL, hsub, hlip⟩ := exists_uniform_lipschitz hU hg hB hx
    refine ⟨min δ (r / (2 * (L + 1))), by positivity, (ball_subset_ball (min_le_left _ _)).trans hsub, fun w hw => ?_⟩
    rw [mem_ball, dist_eq_norm, lt_min_iff] at hw
    have hwU : w ∈ U := hsub (by rw [mem_ball, dist_eq_norm]; exact hw.1)
    have h1 : ∀ k, ‖g k w - g k x‖ ≤ r / 2 := fun k => by
      refine (hlip k w (by rw [mem_ball, dist_eq_norm]; exact hw.1)).trans ?_
      have h2 := (lt_div_iff₀ (by positivity)).1 hw.2
      nlinarith [norm_nonneg (w - x)]
    have hnear : ∀ {y : ℕ → ℂ}, Tendsto y atTop (𝓝 a) → ∀ᶠ k in atTop, ‖y k - a‖ < r / 2 := fun {y} hy => by
      have := hy.eventually (ball_mem_nhds a (half_pos hr))
      simpa only [mem_ball, dist_eq_norm] using this
    constructor <;> intro h
    · refine tendsto_backward hμ hF (fun k => hstep k x hx) ?_
      filter_upwards [hnear h] with k hk
      have h2 := norm_sub_le_norm_sub_add_norm_sub (g k x) (g k w) a
      have h3 := h1 k
      rw [norm_sub_rev] at h3
      linarith
    · refine tendsto_backward hμ hF (fun k => hstep k w hwU) ?_
      filter_upwards [hnear h] with k hk
      have h2 := norm_sub_le_norm_sub_add_norm_sub (g k w) (g k x) a
      linarith [h1 k]
  set S : Set ℂ := {x | x ∈ U ∧ Tendsto (fun k => g k x) atTop (𝓝 a)} with hS
  set T : Set ℂ := {x | x ∈ U ∧ ¬ Tendsto (fun k => g k x) atTop (𝓝 a)} with hT
  have hSo : IsOpen S := Metric.isOpen_iff.2 fun x hx => by
    obtain ⟨δ, hδ, h1, h2⟩ := key x hx.1
    exact ⟨δ, hδ, fun w hw => ⟨h1 hw, (h2 w hw).2 hx.2⟩⟩
  have hTo : IsOpen T := Metric.isOpen_iff.2 fun x hx => by
    obtain ⟨δ, hδ, h1, h2⟩ := key x hx.1
    exact ⟨δ, hδ, fun w hw => ⟨h1 hw, fun h => hx.2 ((h2 w hw).1 h)⟩⟩
  exact (hUc.subset_left_of_subset_union hSo hTo (disjoint_left.2 fun x h1 h2 => h2.2 h1.2) (fun x hx => by
    by_cases h : Tendsto (fun k => g k x) atTop (𝓝 a)
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩) ⟨z₀, hz₀, hz₀, h₀⟩ hz).2

/-- **A point whose orbit comes back** to a point of the domain of the backward branches is the repelling point itself. -/
theorem eq_of_mapClusterPt_backward {a w v : ℂ} {U : Set ℂ} (hU : IsOpen U) {g : ℕ → ℂ → ℂ} (hg : ∀ k, DifferentiableOn ℂ (g k) U) {B : ℝ}
    (hB : ∀ k, ∀ z ∈ U, ‖g k z‖ ≤ B) (hv : v ∈ U) (hlim : Tendsto (fun k => g k v) atTop (𝓝 a)) {u : ℕ → ℂ} (hu : ∀ k, g k (u k) = w)
    (hcl : MapClusterPt v atTop u) : w = a := by
  obtain ⟨δ, hδ, L, hL, -, hlip⟩ := exists_uniform_lipschitz hU hg hB hv
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  have hr : 0 < min δ (ε / (2 * (L + 1))) := by positivity
  have h1 : ∃ᶠ k in atTop, u k ∈ ball v (min δ (ε / (2 * (L + 1)))) := hcl.frequently (ball_mem_nhds v hr)
  have h2 : ∀ᶠ k in atTop, g k v ∈ ball a (ε / 2) := hlim.eventually (ball_mem_nhds a (half_pos hε))
  obtain ⟨k, hk1, hk2⟩ := (h1.and_eventually h2).exists
  rw [mem_ball, dist_eq_norm] at hk2
  have hk3 := (mem_ball.1 hk1)
  rw [dist_eq_norm, lt_min_iff] at hk3
  have h3 := hlip k (u k) (by rw [mem_ball, dist_eq_norm]; exact hk3.1)
  rw [hu] at h3
  have h4 := (lt_div_iff₀ (by positivity)).1 hk3.2
  have h5 := norm_sub_le_norm_sub_add_norm_sub w (g k v) a
  nlinarith [norm_nonneg (u k - v)]

/-- **An orbit that accumulates only at repelling fixed points falls on one of them.** -/
theorem exists_mem_of_mapClusterPt_repelling {F : ℂ → ℂ} (hFc : Continuous F) {X : Set ℂ} (hX : X.Finite)
    (hexp : ∀ a ∈ X, F a = a ∧ ∃ μ > 1, ∃ r > 0, ∀ x, ‖x - a‖ ≤ r → μ * ‖x - a‖ ≤ ‖F x - a‖) {u : ℕ → ℂ} (hu : ∀ k, u (k + 1) = F (u k)) {B : ℝ}
    (hB : ∀ k, ‖u k‖ ≤ B) (hcl : ∀ v, MapClusterPt v atTop u → v ∈ X) : ∃ k, u k ∈ X := by
  have hcompact : ∀ {S : Set ℂ}, IsClosed S → (∃ᶠ k in atTop, u k ∈ S) → ∃ v ∈ S, MapClusterPt v atTop u := fun {S} hS hf => by
    obtain ⟨v, hv, h1⟩ := ((isCompact_closedBall (0 : ℂ) B).inter_right hS).exists_mapClusterPt_of_frequently
      (hf.mono fun k hk => ⟨by simpa using hB k, hk⟩)
    exact ⟨v, hv.2, h1⟩
  obtain ⟨a, -, ha⟩ := hcompact isClosed_univ (Eventually.frequently (Eventually.of_forall fun _ => mem_univ _))
  have haX := hcl a ha
  obtain ⟨hfix, μ, hμ, r₁, hr₁, hE⟩ := hexp a haX
  -- a ball with no other point of `X`
  obtain ⟨r₂, hr₂, hiso⟩ := Metric.isOpen_iff.1 (hX.subset (sdiff_subset (t := {a}))).isClosed.isOpen_compl a (fun h => h.2 rfl)
  obtain ⟨r, hr, hrr₁, hrr₂⟩ : ∃ r > 0, r ≤ r₁ ∧ r < r₂ := ⟨min r₁ (r₂ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  obtain ⟨δ₁, hδ₁, hcont⟩ := Metric.continuousAt_iff.1 hFc.continuousAt r hr
  rw [hfix] at hcont
  obtain ⟨δ, hδ, hδδ₁, hδr⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ r := ⟨min δ₁ r, by positivity, min_le_left _ _, min_le_right _ _⟩
  have hann : ∀ᶠ k in atTop, ¬ (δ ≤ dist (u k) a ∧ dist (u k) a ≤ r) := by
    by_contra hcon
    obtain ⟨v, ⟨h1, h2⟩, hv⟩ := hcompact (S := {z | δ ≤ dist z a ∧ dist z a ≤ r})
      ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter (isClosed_le (continuous_id.dist continuous_const) continuous_const))
      (by simpa [Filter.Frequently] using hcon)
    refine hiso (show v ∈ ball a r₂ from mem_ball.2 (h2.trans_lt hrr₂)) ⟨hcl v hv, fun e => ?_⟩
    rw [mem_singleton_iff.1 e, dist_self] at h1
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 hann
  obtain ⟨n, hn, hnδ⟩ := (frequently_atTop.1 (ha.frequently (ball_mem_nhds a hδ))) N
  have hstay : ∀ j, dist (u (n + j)) a < δ := fun j => by
    induction j with
    | zero => exact hnδ
    | succ j ih =>
      have h1 : dist (u (n + j + 1)) a < r := by rw [hu]; exact hcont (ih.trans_le hδδ₁)
      by_contra h2
      exact hN (n + j + 1) (by omega) ⟨not_lt.1 h2, h1.le⟩
  have hgrow : ∀ j, μ ^ j * ‖u n - a‖ ≤ ‖u (n + j) - a‖ := fun j => by
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hE (u (n + j)) (by rw [← dist_eq_norm]; exact ((hstay j).le.trans hδr).trans hrr₁)
      rw [← hu] at h1
      calc μ ^ (j + 1) * ‖u n - a‖ = μ * (μ ^ j * ‖u n - a‖) := by ring
        _ ≤ μ * ‖u (n + j) - a‖ := by gcongr
        _ ≤ _ := h1
  refine ⟨n, ?_⟩
  by_cases h0 : u n = a
  · rw [h0]; exact haX
  have hpos : 0 < ‖u n - a‖ := norm_pos_iff.2 (sub_ne_zero.2 h0)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (δ / ‖u n - a‖) hμ
  have h1 := (div_lt_iff₀ hpos).1 hj
  have h2 := hstay j
  rw [dist_eq_norm] at h2
  linarith [hgrow j]

end

end MLC.Quadratic
