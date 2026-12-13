import Mlc.Foundations.FDynBottcherGlobal

/-!
# Level sets of the Green function

For `t > 0` the set `{G_c > t}` is connected. A bounded component `W` of it would have `G_c = t`
on its frontier, and the maximum principle for the polynomials `f_cⁿ` on `W` gives
`‖f_cⁿ z‖ ≤ exp (2ⁿ t + M)` there; the potentials `2⁻ⁿ log ‖f_cⁿ‖` converge to `G_c`, hence
`G_c ≤ t` on `W`, a contradiction.

This is the topological input (with `FDynPullbackConnected`) for the Böttcher coordinate of a
quadratic polynomial `c ∉ M` on `{G_c > G_c(0)}`.
-/

open Set Filter Topology Metric

namespace MLC.Quadratic

noncomputable section

/-! ## Estimates for `G_c` from above -/

/-- `G_c(w) ≤ log (‖w‖ + 3‖c‖)` for `‖w‖ > R c`. -/
lemma green_le_log_of_norm {c w : ℂ} (hw : R c < ‖w‖) :
    green_function c w ≤ Real.log (‖w‖ + 3 * ‖c‖) := by
  have hwd : w ∈ bottcherDom c := hw
  have hw0 : w ≠ 0 := ne_zero_of_mem_dom hwd
  have hb0 : bottcher c w ≠ 0 := mul_ne_zero hw0 (Complex.exp_ne_zero _)
  have hbpos : 0 < ‖bottcher c w‖ := norm_pos_iff.mpr hb0
  have hR2 := R_ge_two c
  have hwpos : 0 < ‖w‖ := by linarith
  have h2 := norm_bottcher_sub_le hwd
  have h3 : 3 * ‖c‖ / ‖w‖ ≤ 3 * ‖c‖ := div_le_self (by positivity) (by linarith)
  have h4 : ‖bottcher c w‖ ≤ ‖w‖ + 3 * ‖c‖ := by
    calc ‖bottcher c w‖ = ‖w + (bottcher c w - w)‖ := by ring_nf
      _ ≤ ‖w‖ + ‖bottcher c w - w‖ := norm_add_le _ _
      _ ≤ ‖w‖ + 3 * ‖c‖ := by linarith
  rw [← log_norm_bottcher hwd]
  exact Real.log_le_log hbpos h4

/-- `G_c` is bounded on the disc of radius `R c`. -/
lemma exists_green_bound (c : ℂ) : ∃ M₀ : ℝ, ∀ w : ℂ, ‖w‖ ≤ R c → green_function c w ≤ M₀ := by
  obtain ⟨M₀, hM⟩ := ((isCompact_closedBall (0 : ℂ) (R c)).image
    (continuous_green_function c)).bddAbove
  exact ⟨M₀, fun w hw => hM ⟨w, by simpa using hw, rfl⟩⟩

/-- A point where `G_c` exceeds `M₀` has norm at least `exp (G_c w) - 3‖c‖`. -/
lemma exp_green_sub_le_norm {c w : ℂ} {M₀ : ℝ} (hM : ∀ w : ℂ, ‖w‖ ≤ R c → green_function c w ≤ M₀)
    (hw : M₀ < green_function c w) : Real.exp (green_function c w) - 3 * ‖c‖ ≤ ‖w‖ := by
  have hR : R c < ‖w‖ := by
    by_contra h
    exact absurd (hM w (not_lt.mp h)) (not_le.mpr hw)
  have hR2 := R_ge_two c
  have h1 := green_le_log_of_norm hR
  have hpos : 0 < ‖w‖ + 3 * ‖c‖ := by have := norm_nonneg c; linarith
  have h2 := Real.exp_le_exp.mpr h1
  rw [Real.exp_log hpos] at h2
  linarith

/-! ## The maximum principle for `G_c` -/

/-- **Maximum principle for `G_c` at a positive level.** If `W` is bounded and `G_c = t > 0` on
its frontier, then `G_c ≤ t` on its closure. -/
theorem green_le_of_frontier {c : ℂ} {t : ℝ} (ht : 0 < t) {W : Set ℂ}
    (hWb : Bornology.IsBounded W) (hfr : ∀ y ∈ frontier W, green_function c y = t) {z : ℂ}
    (hz : z ∈ closure W) : green_function c z ≤ t := by
  obtain ⟨M₀, hM₀⟩ := exists_green_bound c
  set M : ℝ := 2 * ‖c‖ / (escape_bound c) ^ 2 with hMdef
  have hM0 : 0 ≤ M := by positivity
  -- an `n₀` after which the orbit of every frontier point is beyond the escape radius
  obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, max M₀ (R c + 3 * ‖c‖) < 2 ^ n₀ * t := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (max M₀ (R c + 3 * ‖c‖) / t) (by norm_num : (1 : ℝ) < 2)
    exact ⟨n, by rwa [div_lt_iff₀ ht] at hn⟩
  have hbound : ∀ m, n₀ ≤ m → ∀ y ∈ frontier W, ‖orbit c y m‖ ≤ Real.exp (2 ^ m * t + M) := by
    intro m hm y hy
    have hGy := hfr y hy
    have hGm : green_function c (orbit c y m) = 2 ^ m * t := by
      rw [green_function_iterate, hGy]
    have h2m : (2 : ℝ) ^ n₀ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hm
    have hbig : max M₀ (R c + 3 * ‖c‖) < 2 ^ m * t := lt_of_lt_of_le hn₀ (by nlinarith)
    have hlt : M₀ < green_function c (orbit c y m) := by rw [hGm]; exact lt_of_le_of_lt (le_max_left _ _) hbig
    have h1 := exp_green_sub_le_norm hM₀ hlt
    have hRlt : R c < ‖orbit c y m‖ := by
      by_contra h
      exact absurd (hM₀ _ (not_lt.mp h)) (not_le.mpr hlt)
    have hesc : ‖orbit c y m‖ > escape_bound c := by rw [escape_bound_eq_R]; exact hRlt
    have hd := dist_potential_seq_green_function_le_of_escaping c y m hesc
    have hge1 : (1 : ℝ) ≤ ‖orbit c y m‖ := by have := R_ge_two c; linarith
    have hps : potential_seq c y m = (1 / 2 ^ m) * Real.log ‖orbit c y m‖ := by
      rw [potential_seq, max_eq_right hge1]
    have h3 : potential_seq c y m ≤ t + (1 / 2 ^ m) * M := by
      have := (abs_le.mp (by simpa [Real.dist_eq] using hd)).2
      rw [hGy] at this
      have e : (1 / 2 ^ m : ℝ) * M = (2 ^ m)⁻¹ * (2 * ‖c‖ / escape_bound c ^ 2) := by
        rw [hMdef, one_div]
      linarith
    rw [hps] at h3
    have h2m0 : (0 : ℝ) < 2 ^ m := by positivity
    have h4 : Real.log ‖orbit c y m‖ ≤ 2 ^ m * t + M := by
      have : (1 / 2 ^ m : ℝ) * Real.log ‖orbit c y m‖ ≤ (1 / 2 ^ m) * (2 ^ m * t + M) := by
        calc _ ≤ t + (1 / 2 ^ m) * M := h3
          _ = _ := by field_simp
      exact le_of_mul_le_mul_left this (by positivity)
    exact (Real.log_le_iff_le_exp (by linarith)).mp h4
  have hpot : ∀ m, n₀ ≤ m → potential_seq c z m ≤ t + M * (1 / 2) ^ m := by
    intro m hm
    have hmax : ‖orbit c z m‖ ≤ Real.exp (2 ^ m * t + M) :=
      Complex.norm_le_of_forall_mem_frontier_norm_le hWb
        ((differentiable_orbit c m).diffContOnCl) (hbound m hm) hz
    have hexp : (1 : ℝ) ≤ Real.exp (2 ^ m * t + M) :=
      Real.one_le_exp (by positivity)
    have hlog : Real.log (max 1 ‖orbit c z m‖) ≤ 2 ^ m * t + M := by
      rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
      exact max_le hexp hmax
    rw [potential_seq]
    calc (1 / 2 ^ m : ℝ) * Real.log (max 1 ‖orbit c z m‖)
        ≤ (1 / 2 ^ m) * (2 ^ m * t + M) := by gcongr
      _ = t + M * (1 / 2) ^ m := by
        rw [one_div_pow]; field_simp
  have hlim : Tendsto (fun m : ℕ => t + M * (1 / 2 : ℝ) ^ m) atTop (𝓝 (t + M * 0)) :=
    tendsto_const_nhds.add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul M)
  rw [mul_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto (green_function_eq_lim c z) hlim
    (eventually_atTop.mpr ⟨n₀, hpot⟩)

/-- **`{G_c > t}` is connected** for `t > 0`. -/
theorem isConnected_green_gt (c : ℂ) {t : ℝ} (ht : 0 < t) :
    IsConnected {z : ℂ | t < green_function c z} := by
  set U : Set ℂ := {z : ℂ | t < green_function c z} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_green_function c)
  set R₁ : ℝ := max (48 * (1 + ‖c‖)) (Real.exp t + 1) with hR₁
  have hR₁0 : 0 ≤ R₁ := le_trans (by positivity) (le_max_left _ _)
  set E : Set ℂ := {z : ℂ | R₁ < ‖z‖} with hE
  have hEU : E ⊆ U := fun w hw => by
    by_contra h
    exact absurd (norm_le_of_green_le c (not_lt.mp h)) (not_le.mpr hw)
  have hEc : IsConnected E := isConnected_norm_gt hR₁0
  obtain ⟨z₀, hz₀⟩ := hEc.nonempty
  have hEcomp : E ⊆ connectedComponentIn U z₀ :=
    hEc.isPreconnected.subset_connectedComponentIn hz₀ hEU
  have hall : U ⊆ connectedComponentIn U z₀ := by
    intro z hz
    set W := connectedComponentIn U z with hW
    have hWo : IsOpen W := hUo.connectedComponentIn
    by_cases hWE : (W ∩ E).Nonempty
    · obtain ⟨y, hyW, hyE⟩ := hWE
      have e1 : connectedComponentIn U z = connectedComponentIn U y :=
        connectedComponentIn_eq hyW
      have e2 : connectedComponentIn U z₀ = connectedComponentIn U y :=
        connectedComponentIn_eq (hEcomp hyE)
      rw [e2, ← e1]
      exact mem_connectedComponentIn hz
    · exfalso
      have hWsub : W ⊆ closedBall (0 : ℂ) R₁ := fun w hw => by
        rw [mem_closedBall, dist_zero_right]
        by_contra h
        exact hWE ⟨w, hw, not_le.mp h⟩
      have hWb : Bornology.IsBounded W := (isBounded_closedBall).subset hWsub
      have hGW : ∀ w ∈ closure W, t ≤ green_function c w := fun w hw => by
        have hcl : closure W ⊆ {w | t ≤ green_function c w} :=
          closure_minimal (fun w hw => (show t < green_function c w from
            connectedComponentIn_subset U z hw).le)
            (isClosed_le continuous_const (continuous_green_function c))
        exact hcl hw
      have hfr : ∀ y ∈ frontier W, green_function c y = t := by
        intro y hy
        have hyc : y ∈ closure W := hy.1
        have hyW : y ∉ W := by
          intro h; exact hy.2 (by rw [hWo.interior_eq]; exact h)
        refine le_antisymm ?_ (hGW y hyc)
        by_contra hgt
        have hyU : y ∈ U := not_le.mp hgt
        have hn : (connectedComponentIn U y ∩ W).Nonempty := by
          have := mem_closure_iff.mp hyc _ hUo.connectedComponentIn (mem_connectedComponentIn hyU)
          exact this
        obtain ⟨y', hy1, hy2⟩ := hn
        have e1 : connectedComponentIn U z = connectedComponentIn U y' := connectedComponentIn_eq hy2
        have e2 : connectedComponentIn U y = connectedComponentIn U y' := connectedComponentIn_eq hy1
        exact hyW (by rw [hW, e1, ← e2]; exact mem_connectedComponentIn hyU)
      have := green_le_of_frontier ht hWb hfr (subset_closure (mem_connectedComponentIn hz))
      exact absurd hz (not_lt.mpr this)
  have hz₀U : z₀ ∈ U := hEU hz₀
  have : U = connectedComponentIn U z₀ := Subset.antisymm hall (connectedComponentIn_subset _ _)
  rw [this]
  exact isConnected_connectedComponentIn_iff.mpr hz₀U

end

end MLC.Quadratic
