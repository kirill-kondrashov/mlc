import Mlc.Foundations.FDynExteriorLanding

/-!
# From the exterior of `M` to a parameter of `M`

Let `c₀ ∈ M`, and let the rays `ϑ_i`, `i < p`, of `f_{c₀}` land at the points `Z_i` of a repelling cycle of `f_{c₀}`,
`f(Z_i) = Z_{i+1}`, with `f(Z_0) ≠ Z_0`. For `c` near `c₀` the rays continue below the critical level and land at a cycle
of `f_c` near `Z` (`eventually_exists_continued`), which is still not a fixed point. By `fc_eq_self_of_exterior` the
angles `ϑ_i` are then not all in `(ξ/2, ξ/2 + 1/2)` if `c = R_ξ(r)` is outside `M` (`eventually_not_exterior`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

lemma continuous_fc_joint : Continuous fun q : ℂ × ℂ => fc q.1 q.2 := by unfold fc; fun_prop

/-- **A periodic ray that lands at a repelling point continues for every `c` near `c₀`**, inside `M` or not: the continued
ray lands at a repelling point of `f_c^p` as close to the landing point as we want. -/
theorem eventually_exists_continued {c₀ z₀ : ℂ} (hc₀ : c₀ ∈ MandelbrotSet) {ϑ : ℝ} {p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ p * ϑ = ϑ + m) (hz : Tendsto (fun s : ℝ => dynRay c₀ ϑ s) (𝓝[>] 1) (𝓝 z₀))
    (hrep : 1 < ‖deriv ((fc c₀)^[p]) z₀‖) {P : ℂ × ℂ → Prop} (hP : ∀ᶠ q in 𝓝 (c₀, z₀), P q) :
    ∀ᶠ c in 𝓝 c₀, ∃ (E : ℝ → ℂ) (w : ℂ), ContinuousOn E (Ioi 1) ∧ Tendsto E (𝓝[>] 1) (𝓝 w) ∧
      (∀ s : ℝ, Real.exp (green_function c 0) < s → E s = dynRay c ϑ s) ∧
      (∀ s : ℝ, 1 < s → green_function c (E s) = Real.log s) ∧ (fc c)^[p] w = w ∧
      1 < ‖deriv ((fc c)^[p]) w‖ ∧ P (c, w) := by
  have hD : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), 1 < ‖deriv ((fc q.1)^[p]) q.2‖ := by
    have e : ∀ q : ℂ × ℂ, deriv ((fc q.1)^[p]) q.2 = iterDeriv p q := fun q => by rw [MLC.Foundations.Form.deriv_iterate_fc]; rfl
    simp only [e]
    refine (continuous_iterDeriv p).norm.continuousAt.eventually (lt_mem_nhds ?_)
    show 1 < ‖iterDeriv p (c₀, z₀)‖
    rw [← e]; exact hrep
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hD.and hP)
  have hm' : (2 : ℝ) ^ p * (2 ^ 0 * ϑ) = 2 ^ 0 * ϑ + m := by simpa using hm
  have hz' : Tendsto (fun s : ℝ => dynRay c₀ (2 ^ 0 * ϑ) s) (𝓝[>] 1) (𝓝 z₀) := by simpa using hz
  obtain ⟨δ, hδ, s₁, -, H⟩ := exists_extended_pair hc₀ (k := 0) hp hm' hm' hz' hz' hrep hz hz (by simp) hε
  filter_upwards [ball_mem_nhds c₀ (lt_min hδ hε)] with c hc
  have hc' : ‖c - c₀‖ < min δ ε := by simpa [dist_eq_norm] using hc
  obtain ⟨-, E, -, w, hEc, -, hEl, -, hEr, -, hEg, -, -, -, hw, hfix⟩ := H c (hc'.trans_le (min_le_left _ _))
  obtain ⟨h1, h2⟩ := hball (c, w) (by
    rw [mem_ball, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt (hc'.trans_le (min_le_right _ _)) hw)
  exact ⟨E, w, hEc, hEl, hEr, hEg, by simpa using hfix, h1, h2⟩

/-- **Repelling landing points continue for every `c` near `c₀`.** Let the rays `ϑ_i`, `i < n`, of `f_{c₀}`, `c₀ ∈ M`, have the period `p` and land at
repelling points `Z_i` with `f(Z_i) = Z_{σ i}`. For `c` near `c₀`, inside `M` or not, the continued rays land at points `w_i` with
`f_c(w_i) = w_{σ i}`, and `w_i = w_j` if and only if `Z_i = Z_j`. -/
theorem eventually_continued_points {c₀ : ℂ} (hc₀ : c₀ ∈ MandelbrotSet) {p n : ℕ} (hp : 1 ≤ p) {σ : ℕ → ℕ} (hσ : ∀ i < n, σ i < n) {ϑ : ℕ → ℝ}
    {Z : ℕ → ℂ} (hm : ∀ i < n, ∃ m : ℤ, (2 : ℝ) ^ p * ϑ i = ϑ i + m)
    (hl : ∀ i < n, Tendsto (fun s : ℝ => dynRay c₀ (ϑ i) s) (𝓝[>] 1) (𝓝 (Z i)))
    (hrep : ∀ i < n, 1 < ‖deriv ((fc c₀)^[p]) (Z i)‖) (hZ : ∀ i < n, fc c₀ (Z i) = Z (σ i)) :
    ∀ᶠ c in 𝓝 c₀, ∃ (E : ℕ → ℝ → ℂ) (w : ℕ → ℂ), (∀ i < n, ContinuousOn (E i) (Ioi 1) ∧ Tendsto (E i) (𝓝[>] 1) (𝓝 (w i)) ∧
      (∀ s : ℝ, Real.exp (green_function c 0) < s → E i s = dynRay c (ϑ i) s) ∧
      (∀ s : ℝ, 1 < s → green_function c (E i s) = Real.log s) ∧ (fc c)^[p] (w i) = w i ∧
      1 < ‖deriv ((fc c)^[p]) (w i)‖ ∧ fc c (w i) = w (σ i)) ∧ ∀ i < n, ∀ j < n, w i = w j ↔ Z i = Z j := by
  -- disks with at most one fixed point of `f^p`
  have hexp : ∀ i < n, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ c in 𝓝 c₀, ∀ x y : ℂ, ‖x - Z i‖ ≤ ρ → ‖y - Z i‖ ≤ ρ →
      (fc c)^[p] x = x → (fc c)^[p] y = y → x = y := by
    intro i hi
    obtain ⟨μ, hμ, ρ, hρ, δ, hδ, H⟩ := iterate_expansion (hrep i hi)
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [ball_mem_nhds c₀ hδ] with c hc x y hx hy hfx hfy
    exact eq_of_fixed_of_expand hμ (H c (by simpa [dist_eq_norm] using hc)) hx hy hfx hfy
  choose! ρ hρ huniq using hexp
  -- one radius `t`, smaller than half of the distances of the points
  obtain ⟨t, ht1, ht0⟩ : ∃ t : ℝ, (∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, t < ρ i ∧ (Z i ≠ Z j → t + t < ‖Z i - Z j‖)) ∧ 0 < t := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, t < ρ i ∧ (Z i ≠ Z j → t + t < ‖Z i - Z j‖) := by
      refine nhdsWithin_le_nhds ((Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 fun j _ => ?_)
      refine (gt_mem_nhds (hρ i (Finset.mem_range.1 hi))).and ?_
      by_cases h : Z i = Z j
      · exact Eventually.of_forall fun _ h' => absurd h h'
      · have h2 : Tendsto (fun t : ℝ => t + t) (𝓝 0) (𝓝 (0 + 0)) := tendsto_id.add tendsto_id
        rw [add_zero] at h2
        filter_upwards [h2.eventually (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 h)))] with t ht _ using ht
    exact (h1.and self_mem_nhdsWithin).exists
  -- the continued rays
  have hcont : ∀ i < n, ∀ᶠ c in 𝓝 c₀, ∃ (E : ℝ → ℂ) (w : ℂ), ContinuousOn E (Ioi 1) ∧ Tendsto E (𝓝[>] 1) (𝓝 w) ∧
      (∀ s : ℝ, Real.exp (green_function c 0) < s → E s = dynRay c (ϑ i) s) ∧
      (∀ s : ℝ, 1 < s → green_function c (E s) = Real.log s) ∧ (fc c)^[p] w = w ∧
      1 < ‖deriv ((fc c)^[p]) w‖ ∧ (‖w - Z i‖ < t ∧ ‖fc c w - Z (σ i)‖ < t) := by
    intro i hi
    obtain ⟨m, hmi⟩ := hm i hi
    refine eventually_exists_continued hc₀ hp hmi (hl i hi) (hrep i hi) (P := fun q => ‖q.2 - Z i‖ < t ∧
      ‖fc q.1 q.2 - Z (σ i)‖ < t) ?_
    exact ((continuous_snd.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds (by simpa using ht0))).and
      ((continuous_fc_joint.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds (by simpa [hZ i hi] using ht0)))
  have hall : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ Finset.range n, _ :=
    (Finset.eventually_all (Finset.range n)).2 fun i hi =>
      (hcont i (Finset.mem_range.1 hi)).and (huniq i (Finset.mem_range.1 hi))
  filter_upwards [hall] with c hc
  have hc' : ∀ i, i < n → _ := fun i hi => (hc i (Finset.mem_range.2 hi)).1
  have hu : ∀ i, i < n → _ := fun i hi => (hc i (Finset.mem_range.2 hi)).2
  choose! E w hEc hEl hEr hEg hfix hd hw hfw using hc'
  have htρ : ∀ i < n, t < ρ i := fun i hi => (ht1 i (Finset.mem_range.2 hi) i (Finset.mem_range.2 hi)).1
  refine ⟨E, w, fun i hi => ⟨hEc i hi, hEl i hi, hEr i hi, hEg i hi, hfix i hi, hd i hi, ?_⟩, fun i hi j hj => ⟨fun e => ?_, fun e => ?_⟩⟩
  · have hi' := hσ i hi
    refine hu _ hi' _ _ ((hfw i hi).trans (htρ _ hi')).le ((hw _ hi').trans (htρ _ hi')).le ?_ (hfix _ hi')
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix _ hi]
  · by_contra hne
    have h1 := (ht1 i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj)).2 hne
    have h2 : ‖Z i - Z j‖ ≤ ‖w i - Z i‖ + ‖w j - Z j‖ := by
      rw [e, show Z i - Z j = -(w j - Z i) + (w j - Z j) by ring]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    linarith [hw i hi, hw j hj]
  · exact hu i hi _ _ ((hw i hi).trans (htρ i hi)).le (by rw [e]; exact ((hw j hj).trans (by rw [← sub_pos]; have := (ht1 i (Finset.mem_range.2 hi) j (Finset.mem_range.2 hj)).1; linarith)).le)
      (hfix i hi) (hfix j hj)

/-- **A repelling cycle of landing points continues for every `c` near `c₀`.** Let the rays `ϑ_i`, `i < p`, of `f_{c₀}`, `c₀ ∈ M`, land at the
points `Z_i` of a repelling cycle, `f(Z_i) = Z_{i+1}`. For `c` near `c₀`, inside `M` or not, the continued rays land at points `w_i` with
`f_c(w_i) = w_{i+1}`, and `w_i = w_j` if and only if `Z_i = Z_j`. -/
theorem eventually_continued_cycle {c₀ : ℂ} (hc₀ : c₀ ∈ MandelbrotSet) {p : ℕ} (hp : 1 ≤ p) {ϑ : ℕ → ℝ} {Z : ℕ → ℂ}
    (hm : ∀ i < p, ∃ m : ℤ, (2 : ℝ) ^ p * ϑ i = ϑ i + m)
    (hl : ∀ i < p, Tendsto (fun s : ℝ => dynRay c₀ (ϑ i) s) (𝓝[>] 1) (𝓝 (Z i)))
    (hrep : ∀ i < p, 1 < ‖deriv ((fc c₀)^[p]) (Z i)‖) (hZ : ∀ i < p, fc c₀ (Z i) = Z ((i + 1) % p)) :
    ∀ᶠ c in 𝓝 c₀, ∃ (E : ℕ → ℝ → ℂ) (w : ℕ → ℂ), (∀ i < p, ContinuousOn (E i) (Ioi 1) ∧ Tendsto (E i) (𝓝[>] 1) (𝓝 (w i)) ∧
      (∀ s : ℝ, Real.exp (green_function c 0) < s → E i s = dynRay c (ϑ i) s) ∧
      (∀ s : ℝ, 1 < s → green_function c (E i s) = Real.log s) ∧ (fc c)^[p] (w i) = w i ∧
      1 < ‖deriv ((fc c)^[p]) (w i)‖ ∧ fc c (w i) = w ((i + 1) % p)) ∧ ∀ i < p, ∀ j < p, w i = w j ↔ Z i = Z j :=
  eventually_continued_points hc₀ hp (fun i _ => Nat.mod_lt (i + 1) hp) hm hl hrep hZ

/-- **A cycle of landing points that is not a fixed point is not near the exterior sector.** Let the rays `ϑ_i`, `i < p`, of
`f_{c₀}`, `c₀ ∈ M`, land at the points `Z_i` of a repelling cycle with `f(Z_0) ≠ Z_0`. For `c = R_ξ(r)` near `c₀`, the
angles `ϑ_i` are not all in `(ξ/2, ξ/2 + 1/2)`. -/
theorem eventually_not_exterior {c₀ : ℂ} (hc₀ : c₀ ∈ MandelbrotSet) {p : ℕ} (hp : 1 ≤ p) {ϑ : ℕ → ℝ} {Z : ℕ → ℂ}
    (hm : ∀ i < p, ∃ m : ℤ, (2 : ℝ) ^ p * ϑ i = ϑ i + m)
    (hl : ∀ i < p, Tendsto (fun s : ℝ => dynRay c₀ (ϑ i) s) (𝓝[>] 1) (𝓝 (Z i)))
    (hrep : ∀ i < p, 1 < ‖deriv ((fc c₀)^[p]) (Z i)‖) (hZ : ∀ i < p, fc c₀ (Z i) = Z ((i + 1) % p))
    (hne : fc c₀ (Z 0) ≠ Z 0) :
    ∀ᶠ c in 𝓝 c₀, ∀ ξ r : ℝ, 1 < r → paraRay ξ r = c → ¬ ∀ i < p, ξ / 2 < ϑ i ∧ ϑ i < ξ / 2 + 1 / 2 := by
  have hmod : ∀ j, j % p < p := fun j => Nat.mod_lt _ hp
  filter_upwards [eventually_continued_cycle hc₀ hp hm hl hrep hZ] with c hc ξ r hr hcξ hang
  obtain ⟨E, w, H, hiff⟩ := hc
  have h0 : 0 < p := hp
  have hstep : ∀ j, fc c (w (j % p)) = w ((j + 1) % p) := fun j => by
    rw [(H _ (hmod j)).2.2.2.2.2.2, Nat.mod_add_mod]
  have := fc_eq_self_of_exterior hr hcξ (θ := fun j => ϑ (j % p)) (E := fun j => E (j % p)) (z := fun j => w (j % p))
    (fun j => hang _ (hmod j)) (fun j => (H _ (hmod j)).1) (fun j => (H _ (hmod j)).2.1) (fun j => (H _ (hmod j)).2.2.1)
    (fun j => (H _ (hmod j)).2.2.2.1) hstep (p := p) (by simp) (by simp) (by simpa using (H 0 h0).2.2.2.2.2.1)
  have e := hstep 0
  simp only [Nat.zero_mod] at e this
  rw [e] at this
  refine hne ?_
  rw [hZ 0 h0]
  exact (hiff _ (hmod _) 0 h0).1 this

end

end MLC.Quadratic
