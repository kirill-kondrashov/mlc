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
  -- disks with at most one fixed point of `f^p`
  have hexp : ∀ i < p, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ c in 𝓝 c₀, ∀ x y : ℂ, ‖x - Z i‖ ≤ ρ → ‖y - Z i‖ ≤ ρ →
      (fc c)^[p] x = x → (fc c)^[p] y = y → x = y := by
    intro i hi
    obtain ⟨μ, hμ, ρ, hρ, δ, hδ, H⟩ := iterate_expansion (hrep i hi)
    refine ⟨ρ, hρ, ?_⟩
    filter_upwards [ball_mem_nhds c₀ hδ] with c hc x y hx hy hfx hfy
    exact eq_of_fixed_of_expand hμ (H c (by simpa [dist_eq_norm] using hc)) hx hy hfx hfy
  choose! ρ hρ huniq using hexp
  -- the continued rays
  have hcont : ∀ i < p, ∀ᶠ c in 𝓝 c₀, ∃ (E : ℝ → ℂ) (w : ℂ), ContinuousOn E (Ioi 1) ∧ Tendsto E (𝓝[>] 1) (𝓝 w) ∧
      (∀ s : ℝ, Real.exp (green_function c 0) < s → E s = dynRay c (ϑ i) s) ∧
      (∀ s : ℝ, 1 < s → green_function c (E s) = Real.log s) ∧ (fc c)^[p] w = w ∧
      1 < ‖deriv ((fc c)^[p]) w‖ ∧ (‖w - Z i‖ ≤ ρ i ∧ ‖fc c w - Z ((i + 1) % p)‖ ≤ ρ ((i + 1) % p) ∧
        (i = 0 → fc c w ≠ w)) := by
    intro i hi
    obtain ⟨m, hmi⟩ := hm i hi
    refine eventually_exists_continued hc₀ hp hmi (hl i hi) (hrep i hi) (P := fun q => ‖q.2 - Z i‖ ≤ ρ i ∧
      ‖fc q.1 q.2 - Z ((i + 1) % p)‖ ≤ ρ ((i + 1) % p) ∧ (i = 0 → fc q.1 q.2 ≠ q.2)) ?_
    have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, Z i), ‖q.2 - Z i‖ < ρ i :=
      (continuous_snd.sub continuous_const).norm.continuousAt.eventually (gt_mem_nhds (by simpa using hρ i hi))
    have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, Z i), ‖fc q.1 q.2 - Z ((i + 1) % p)‖ < ρ ((i + 1) % p) :=
      (continuous_fc_joint.sub continuous_const).norm.continuousAt.eventually
        (gt_mem_nhds (by simpa [hZ i hi] using hρ _ (hmod (i + 1))))
    have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, Z i), i = 0 → fc q.1 q.2 ≠ q.2 := by
      by_cases h0 : i = 0
      · subst h0
        filter_upwards [(isOpen_ne_fun continuous_fc_joint continuous_snd).mem_nhds hne] with q hq _ using hq
      · exact Eventually.of_forall fun q h => absurd h h0
    filter_upwards [h1, h2, h3] with q a b d using ⟨a.le, b.le, d⟩
  have hall : ∀ᶠ c in 𝓝 c₀, ∀ i ∈ Finset.range p, _ :=
    (Finset.eventually_all (Finset.range p)).2 fun i hi =>
      (hcont i (Finset.mem_range.1 hi)).and (huniq i (Finset.mem_range.1 hi))
  filter_upwards [hall] with c hc ξ r hr hcξ hang
  have hc' : ∀ i, i < p → _ := fun i hi => (hc i (Finset.mem_range.2 hi)).1
  have hu : ∀ i, i < p → _ := fun i hi => (hc i (Finset.mem_range.2 hi)).2
  choose! E w hEc hEl hEr hEg hfix hd hw hfw hw0 using hc'
  have h0 : 0 < p := hp
  have hstep : ∀ j, fc c (w (j % p)) = w ((j + 1) % p) := by
    intro j
    have hi := hmod j
    have hi' := hmod (j + 1)
    have e : (j % p + 1) % p = (j + 1) % p := Nat.mod_add_mod j p 1
    have h1 := hfw _ hi
    rw [e] at h1
    refine hu _ hi' _ _ h1 (hw _ hi') ?_ (hfix _ hi')
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix _ hi]
  refine hw0 0 h0 rfl ?_
  have := fc_eq_self_of_exterior hr hcξ (θ := fun j => ϑ (j % p)) (E := fun j => E (j % p)) (z := fun j => w (j % p))
    (fun j => hang _ (hmod j)) (fun j => hEc _ (hmod j)) (fun j => hEl _ (hmod j)) (fun j => hEr _ (hmod j))
    (fun j => hEg _ (hmod j)) hstep (p := p) (by simp) (by simp) (by simpa using hd 0 h0)
  simpa using this

end

end MLC.Quadratic
