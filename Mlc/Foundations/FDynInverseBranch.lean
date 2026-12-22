import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# An orbit that stays in an expanding domain is its fixed point

Let `h` be entire, `S ⊆ U` open sets, `U` connected, `h : S → U` bijective without critical point, and `β ∈ S` a repelling
fixed point. Let `g ≥ 0` be a potential, `g ∘ h = 2 g`, with bounded sublevels. **If the orbit of `y` stays in `S` and in a
compact subset of `U`, then `y = β`** (`eq_fixed_of_orbit_mem`).

Proof. Let `G : U → S` be the inverse branch. It halves `g`, so the iterates `G^k` are bounded near every point of `U`,
uniformly in `k`, and by the Schwarz lemma they are equicontinuous there. The set of the `w ∈ U` with `G^k w → β` is open
(`β` attracts for `G`) and, by equicontinuity, closed in `U`; hence it is `U`. If `h^{k_j} y → p ∈ U`, then
`y = G^{k_j} (h^{k_j} y)` is close to `G^{k_j} p`, which tends to `β`.

No Montel theorem and no Riemann map are used.
-/

open Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

variable {h G : ℂ → ℂ} {S U : Set ℂ} {g : ℂ → ℝ} {β : ℂ}

/-- An injective entire map without critical point on the open set `S` has a holomorphic inverse on `h '' S`. -/
lemma exists_differentiable_inverse (hh : Differentiable ℂ h) (hSo : IsOpen S) (hUo : IsOpen U)
    (hinj : InjOn h S) (himg : h '' S = U) (hcrit : ∀ w ∈ S, deriv h w ≠ 0) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G U ∧ (∀ w ∈ U, G w ∈ S ∧ h (G w) = w) ∧ ∀ w ∈ S, G (h w) = w := by
  have hex : ∀ w ∈ U, ∃ s ∈ S, h s = w := fun w hw => by rwa [← himg] at hw
  choose! G hGS hG using hex
  have hleft : ∀ w ∈ S, G (h w) = w := fun w hw => by
    have hU : h w ∈ U := himg ▸ mem_image_of_mem h hw
    exact hinj (hGS _ hU) hw (hG _ hU)
  have hopen : ∀ O : Set ℂ, IsOpen O → IsOpen (h '' (S ∩ O)) := by
    intro O hO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨w, hw, rfl⟩
    have hs := (hh.analyticAt w).hasStrictDerivAt
    rw [← hs.map_nhds_eq (hcrit w hw.1)]
    exact image_mem_map ((hSo.inter hO).mem_nhds hw)
  have hcont : ContinuousOn G U := by
    rw [continuousOn_open_iff hUo]
    intro O hO
    convert hopen O hO using 1
    ext w
    constructor
    · rintro ⟨hw, hwO⟩; exact ⟨G w, ⟨hGS w hw, hwO⟩, hG w hw⟩
    · rintro ⟨s, ⟨hs, hsO⟩, rfl⟩
      exact ⟨himg ▸ mem_image_of_mem h hs, by simpa [hleft s hs] using hsO⟩
  refine ⟨G, fun w hw => ?_, fun w hw => ⟨hGS w hw, hG w hw⟩, hleft⟩
  have hd : HasDerivAt h (deriv h (G w)) (G w) := (hh (G w)).hasDerivAt
  exact (hd.of_local_left_inverse (hcont.continuousAt (hUo.mem_nhds hw)) (hcrit _ (hGS w hw))
    (by filter_upwards [hUo.mem_nhds hw] with v hv using hG v hv)).differentiableAt.differentiableWithinAt

/-- **An orbit that stays in the expanding domain is the fixed point.** -/
theorem eq_fixed_of_orbit_mem (hh : Differentiable ℂ h) (hSo : IsOpen S) (hUo : IsOpen U)
    (hUc : IsPreconnected U) (hSU : S ⊆ U) (hinj : InjOn h S) (himg : h '' S = U)
    (hcrit : ∀ w ∈ S, deriv h w ≠ 0) (hgc : Continuous g) (hg0 : ∀ w, 0 ≤ g w)
    (hgh : ∀ w, g (h w) = 2 * g w) (hgb : ∀ B : ℝ, ∃ R : ℝ, ∀ w, g w ≤ B → ‖w‖ ≤ R)
    (hβ : β ∈ S) (hfix : h β = β) (hrep : 1 < ‖deriv h β‖) {y : ℂ} (hy : ∀ k, h^[k] y ∈ S)
    {L : Set ℂ} (hL : IsCompact L) (hLU : L ⊆ U) (hyL : ∀ k, h^[k] y ∈ L) : y = β := by
  obtain ⟨G, hGd, hG, hleft⟩ := exists_differentiable_inverse hh hSo hUo hinj himg hcrit
  have hGU : MapsTo G U U := fun w hw => hSU (hG w hw).1
  have hkU : ∀ k, MapsTo G^[k] U U := fun k => hGU.iterate k
  have hkd : ∀ k, DifferentiableOn ℂ G^[k] U := by
    intro k
    induction k with
    | zero => exact differentiableOn_id
    | succ k ih => rw [Function.iterate_succ']; exact hGd.comp ih (hkU k)
  have hkg : ∀ k, ∀ w ∈ U, g (G^[k] w) ≤ g w := by
    intro k w hw
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := hgh (G (G^[k] w))
      rw [(hG _ (hkU k hw)).2] at this
      linarith [hg0 (G (G^[k] w))]
  have hβU := hSU hβ
  have hGβ : G β = β := by have := hleft β hβ; rwa [hfix] at this
  -- equicontinuity
  have hequi : ∀ w ∈ U, ∃ r > 0, ∃ C : ℝ, 0 < C ∧ ball w r ⊆ U ∧
      ∀ k, ∀ v ∈ ball w r, dist (G^[k] v) (G^[k] w) ≤ C * dist v w := by
    intro w hw
    obtain ⟨r₁, hr₁, h₁⟩ := Metric.isOpen_iff.1 hUo w hw
    obtain ⟨r₂, hr₂, h₂⟩ := Metric.isOpen_iff.1 (isOpen_lt hgc (continuous_const (y := g w + 1))) w
      (by show g w < g w + 1; linarith)
    obtain ⟨R, hR⟩ := hgb (g w + 1)
    have hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
    have hRk : ∀ k, ∀ v ∈ ball w (min r₁ r₂), ‖G^[k] v‖ ≤ R := fun k v hv =>
      hR _ ((hkg k v (h₁ (ball_subset_ball (min_le_left _ _) hv))).trans
        (le_of_lt (h₂ (ball_subset_ball (min_le_right _ _) hv))))
    have hR0 : 0 ≤ R := (norm_nonneg _).trans (hRk 0 w (mem_ball_self hr))
    have hsub : ball w (min r₁ r₂) ⊆ U := (ball_subset_ball (min_le_left _ _)).trans h₁
    refine ⟨_, hr, (2 * R + 1) / min r₁ r₂, by positivity, hsub, fun k v hv => ?_⟩
    refine Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hkd k).mono hsub) (fun u hu => ?_) hv
    have h1 := hRk k u hu
    have h2 := hRk k w (mem_ball_self hr)
    simp only [mem_closedBall, dist_eq_norm]
    linarith [norm_sub_le (G^[k] u) (G^[k] w)]
  -- the fixed point attracts for `G`
  obtain ⟨δ, hδ, hδU, hatt⟩ : ∃ δ > 0, ball β δ ⊆ U ∧
      ∀ w ∈ ball β δ, Tendsto (fun k => G^[k] w) atTop (𝓝 β) := by
    have hdG : HasDerivAt G (deriv h β)⁻¹ β := by
      have hd : HasDerivAt h (deriv h β) (G β) := by rw [hGβ]; exact (hh β).hasDerivAt
      exact hd.of_local_left_inverse (hGd.continuousOn.continuousAt (hUo.mem_nhds hβU)) (hcrit β hβ)
        (by filter_upwards [hUo.mem_nhds hβU] with v hv using (hG v hv).2)
    obtain ⟨q, hq1, hq2⟩ := exists_between (inv_lt_one_of_one_lt₀ hrep)
    have hq0 : 0 ≤ q := (inv_nonneg.2 (norm_nonneg _)).trans hq1.le
    have hev : ∀ᶠ w in 𝓝 β, ‖G w - β‖ ≤ q * ‖w - β‖ := by
      have := hdG.isLittleO.def (sub_pos.2 hq1)
      filter_upwards [this] with w hw
      rw [hGβ, smul_eq_mul] at hw
      calc ‖G w - β‖ = ‖(G w - β - (w - β) * (deriv h β)⁻¹) + (w - β) * (deriv h β)⁻¹‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
        _ ≤ (q - ‖deriv h β‖⁻¹) * ‖w - β‖ + ‖w - β‖ * ‖deriv h β‖⁻¹ := by
            rw [norm_mul, norm_inv]; gcongr
        _ = q * ‖w - β‖ := by ring
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hev.and (hUo.eventually_mem hβU))
    refine ⟨δ, hδ, fun w hw => (hball w hw).2, fun w hw => ?_⟩
    have hk : ∀ k, G^[k] w ∈ ball β δ ∧ ‖G^[k] w - β‖ ≤ q ^ k * ‖w - β‖ := by
      intro k
      induction k with
      | zero => exact ⟨hw, by simp⟩
      | succ k ih =>
        have h1 := (hball _ ih.1).1
        have h2 : ‖G^[k + 1] w - β‖ ≤ q * ‖G^[k] w - β‖ := by
          rwa [Function.iterate_succ_apply']
        refine ⟨?_, ?_⟩
        · rw [mem_ball, dist_eq_norm]
          have h3 : ‖G^[k] w - β‖ < δ := by simpa [dist_eq_norm] using ih.1
          nlinarith [norm_nonneg (G^[k] w - β)]
        · calc _ ≤ q * ‖G^[k] w - β‖ := h2
            _ ≤ q * (q ^ k * ‖w - β‖) := by gcongr; exact ih.2
            _ = _ := by ring
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun k => (hk k).2) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq2).mul_const ‖w - β‖
  -- the basin is all of `U`
  set A : Set ℂ := {w | w ∈ U ∧ Tendsto (fun k => G^[k] w) atTop (𝓝 β)} with hA
  have hAo : IsOpen A := by
    rw [isOpen_iff_mem_nhds]
    rintro w ⟨hw, hwt⟩
    obtain ⟨k, hk⟩ := (hwt.eventually (ball_mem_nhds β hδ)).exists
    have hc : ContinuousAt G^[k] w := (hkd k).continuousOn.continuousAt (hUo.mem_nhds hw)
    filter_upwards [hUo.mem_nhds hw, hc.eventually (isOpen_ball.mem_nhds hk)]
      with v hv hvk
    refine ⟨hv, (tendsto_add_atTop_iff_nat k).1 ?_⟩
    simpa only [Function.iterate_add_apply] using hatt _ hvk
  have hUA : U ⊆ A := by
    refine hUc.subset_of_closure_inter_subset hAo ⟨β, hβU, hβU, hatt β (mem_ball_self hδ)⟩ ?_
    rintro w ⟨hwA, hw⟩
    refine ⟨hw, ?_⟩
    obtain ⟨r, hr, C, hC, hrU, heq⟩ := hequi w hw
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨a, haA, ha⟩ := Metric.mem_closure_iff.1 hwA (min r (ε / (2 * C))) (by positivity)
    rw [dist_comm] at ha
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 haA.2 (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := heq k a (lt_of_lt_of_le ha (min_le_left _ _))
    have h2 : C * dist a w < ε / 2 := by
      have := lt_of_lt_of_le ha (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity)] at this
      linarith
    have h3 := dist_triangle_left (G^[k] w) β (G^[k] a)
    linarith [hN k hk]
  -- the orbit
  have hback : ∀ k, G^[k] (h^[k] y) = y := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hleft _ (hy k), ih]
  obtain ⟨p, hpL, φ, hφ, hp⟩ := hL.tendsto_subseq hyL
  obtain ⟨r, hr, C, hC, -, heq⟩ := hequi p (hLU hpL)
  have h1 : Tendsto (fun j => G^[φ j] p) atTop (𝓝 β) := (hUA (hLU hpL)).2.comp hφ.tendsto_atTop
  have h2 : Tendsto (fun j => G^[φ j] p) atTop (𝓝 y) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h0 : Tendsto (fun j => C * dist (h^[φ j] y) p) atTop (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.1 hp).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
    filter_upwards [hp.eventually (ball_mem_nhds p hr)] with j hj
    have := heq (φ j) (h^[φ j] y) hj
    rwa [hback, dist_comm] at this
  exact tendsto_nhds_unique h2 h1

end

end MLC.Quadratic
