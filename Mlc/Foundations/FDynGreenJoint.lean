import Mlc.Foundations.FDynBottcherOutside

/-!
# Joint continuity of the Green function at escaping points

The Green function `G_c(z)` is the uniform limit of the potentials `2⁻ⁿ log max 1 ‖f_cⁿ z‖`
once the orbit is beyond the escape radius. This gives continuity of `(c, z) ↦ G_c(z)` at every
`(c₀, z₀)` with `z₀ ∉ K_{c₀}`, and hence the stability of the region
`U_c = {G_c > G_c(0)}` under small changes of `c` (for `c₀ ∉ M`).
-/

open Complex Filter Topology Set

namespace MLC.Quadratic

noncomputable section

lemma continuous_orbit_joint (n : ℕ) : Continuous (fun p : ℂ × ℂ => orbit p.1 p.2 n) := by
  induction n with
  | zero => simpa using continuous_snd
  | succ n ih =>
    have : (fun p : ℂ × ℂ => orbit p.1 p.2 (n + 1)) =
        fun p : ℂ × ℂ => orbit p.1 p.2 n ^ 2 + p.1 := by
      funext p; simp [orbit_succ, fc]
    rw [this]; exact (ih.pow 2).add continuous_fst

lemma continuous_potential_seq_joint (n : ℕ) :
    Continuous (fun p : ℂ × ℂ => potential_seq p.1 p.2 n) := by
  unfold potential_seq
  refine continuous_const.mul (Continuous.log ?_ fun p => ?_)
  · exact continuous_const.max (continuous_norm.comp (continuous_orbit_joint n))
  · exact ne_of_gt (lt_of_lt_of_le one_pos (le_max_left _ _))

lemma continuous_R : Continuous (fun c : ℂ => R c) := by
  unfold R; fun_prop

/-- **The Green function is jointly continuous at escaping points.** -/
theorem continuousAt_green_of_not_mem_K {c₀ z₀ : ℂ} (h : z₀ ∉ K c₀) :
    ContinuousAt (fun p : ℂ × ℂ => green_function p.1 p.2) (c₀, z₀) := by
  obtain ⟨k₀, hk₀⟩ := exists_norm_orbit_gt h (R c₀)
  set N : Set (ℂ × ℂ) := {p | R p.1 < ‖orbit p.1 p.2 k₀‖} with hN
  have hNo : IsOpen N := isOpen_lt (continuous_R.comp continuous_fst)
    (continuous_norm.comp (continuous_orbit_joint k₀))
  have hmem : (c₀, z₀) ∈ N := hk₀
  have hesc : ∀ p ∈ N, ∀ k, k₀ ≤ k → ‖orbit p.1 p.2 k‖ > escape_bound p.1 := by
    intro p hp k hk
    apply norm_orbit_gt_escape_bound_of_ge p.1 p.2 k₀ k hk
    rw [escape_bound_eq_R]; exact hp
  -- `2 ‖c‖ / R² ≤ 1`
  have hM : ∀ c : ℂ, 2 * ‖c‖ / (escape_bound c) ^ 2 ≤ 1 := by
    intro c
    rw [escape_bound_eq_R]
    have h1 : 1 + ‖c‖ ≤ R c := le_max_right _ _
    have h2 : (0 : ℝ) < R c ^ 2 := by have := R_ge_two c; positivity
    rw [div_le_one h2]
    nlinarith [norm_nonneg c]
  have hunif : TendstoUniformlyOn (fun k (p : ℂ × ℂ) => potential_seq p.1 p.2 k)
      (fun p => green_function p.1 p.2) atTop N := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    filter_upwards [eventually_ge_atTop (max k₀ m)] with k hk p hp
    have hd := dist_potential_seq_green_function_le_of_escaping p.1 p.2 k
      (hesc p hp k (le_trans (le_max_left _ _) hk))
    rw [dist_comm]
    refine lt_of_le_of_lt hd ?_
    have h2k : (1 / 2 ^ k : ℝ) * (2 * ‖p.1‖ / (escape_bound p.1) ^ 2) ≤ (1 / 2) ^ k := by
      calc _ ≤ (1 / 2 ^ k : ℝ) * 1 := by gcongr; exact hM p.1
        _ = (1 / 2) ^ k := by rw [mul_one, one_div_pow]
    refine lt_of_le_of_lt h2k (lt_of_le_of_lt ?_ hm)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_trans (le_max_right _ _) hk)
  have hcont : ContinuousOn (fun p : ℂ × ℂ => green_function p.1 p.2) N :=
    hunif.continuousOn (Eventually.of_forall fun k =>
      (continuous_potential_seq_joint k).continuousOn).frequently
  exact hcont.continuousAt (hNo.mem_nhds hmem)

/-- **Stability of `U_c`.** For `c₀ ∉ M` and `z₀ ∈ U_{c₀}`, `z ∈ U_c` for all `(c, z)` near
`(c₀, z₀)`. -/
theorem eventually_mem_Uc {c₀ z₀ : ℂ} (hc₀ : c₀ ∉ MandelbrotSet) (hz₀ : z₀ ∈ Uc c₀) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (c₀, z₀), p.2 ∈ Uc p.1 := by
  have h1 : ContinuousAt (fun p : ℂ × ℂ => green_function p.1 p.2) (c₀, z₀) :=
    continuousAt_green_of_not_mem_K (Uc_notMem_K hz₀)
  have h2 : ContinuousAt (fun p : ℂ × ℂ => green_function p.1 0) (c₀, z₀) := by
    have := continuousAt_green_of_not_mem_K (c₀ := c₀) (z₀ := 0) hc₀
    have hh : ContinuousAt (fun p : ℂ × ℂ => green_function p.1 p.2)
        ((fun p : ℂ × ℂ => (p.1, (0 : ℂ))) (c₀, z₀)) := this
    exact ContinuousAt.comp (f := fun p : ℂ × ℂ => (p.1, (0 : ℂ))) (x := (c₀, z₀)) hh
      (by fun_prop)
  exact h2.eventually_lt h1 hz₀

end

end MLC.Quadratic
