import Mlc.Research.RaySystemInner
import Mathlib.Topology.TietzeExtension

/-!
# A weight that `f_c` expands along a graph of rays

For a system of finitely many rays of `f_c` there is a continuous function `ν > 0` on the plane with `ν(f(y)) < |f'(y)| ν(y)` at all points `y` of the graph
of a potential `≤ ρ` (`RaySystem.exists_weight`). It is `C(y) exp(-K max(0, G(y) - s₀))`. Here `C` is constant on each star, and at the landing points
`C(f(a)) < |2a| C(a)` holds because they are repelling. So the inequality holds for `K = 0` at the potentials `< s₀`, and the exponential gives it at the other
ones, because `f` doubles the potential `G`.

Section 4.4 of `docs/plans/finite_renormalization.md`.
-/

open Complex Filter Topology Set Metric

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c : ℂ} {A : I → ℂ} {E : I → ℝ → ℂ} {ρ : ℝ}

namespace RaySystem

/-- A weight that depends only on the landing point. -/
lemma exists_point_weight [Finite I] (h : RaySystem c σ θ E A) :
    ∃ W : I → ℝ, (∀ i, 0 < W i) ∧ (∀ i j, A i = A j → W i = W j) ∧ ∀ i, W (σ i) < ‖2 * A i‖ * W i := by
  obtain ⟨w, h0, h1⟩ := h.rep
  have hne : ∀ i, Nonempty {j // A j = A i} := fun i => ⟨⟨i, rfl⟩⟩
  have hmin : ∀ i, ∃ j, A j = A i ∧ (⨅ k : {j // A j = A i}, w k) = w j := fun i => by
    obtain ⟨j, hj⟩ := exists_eq_ciInf_of_finite (f := fun k : {j // A j = A i} => w k)
    exact ⟨j, j.2, hj.symm⟩
  have hcongr : ∀ a b, a = b → (⨅ k : {j // A j = a}, w k) = ⨅ k : {j // A j = b}, w k := by rintro a _ rfl; rfl
  refine ⟨fun i => ⨅ k : {j // A j = A i}, w k, fun i => ?_, fun i j e => hcongr _ _ e, fun i => ?_⟩
  · obtain ⟨j, -, e⟩ := hmin i
    simp only [e]; exact h0 j
  · obtain ⟨j, hj, e⟩ := hmin i
    simp only [e]
    have h2 : A (σ j) = A (σ i) := by rw [← h.fixed, ← h.fixed, hj]
    calc (⨅ k : {j // A j = A (σ i)}, w k) ≤ w (σ j) := ciInf_le (Set.finite_range _).bddBelow (⟨σ j, h2⟩ : {k // A k = A (σ i)})
      _ < ‖2 * A i‖ * w j := by rw [← hj]; exact h1 j

/-- **A continuous function that is constant on each star**, with given positive values. -/
lemma exists_star_function [Finite I] (h : RaySystem c σ θ E A) {W : I → ℝ} (hW : ∀ i, 0 < W i) (hWA : ∀ i j, A i = A j → W i = W j) :
    ∃ C : ℂ → ℝ, Continuous C ∧ (∀ z, 0 < C z) ∧ ∀ i, C (A i) = W i ∧ ∀ s, 1 < s → C (E i s) = W i := by
  have hcl : IsClosed (sysSet E A) := h.isClosed_sysSet
  choose idx hidx using fun y : sysSet E A => y.2
  have hstar : ∀ (y : sysSet E A) (i : I), ((y : ℂ) = A i ∨ ∃ s, 1 < s ∧ (y : ℂ) = E i s) → A (idx y) = A i := fun y i hy => by
    obtain ⟨j, hj, e⟩ := h.sub_eq_of_mem (i := idx y) (P := {i}) ⟨idx y, rfl, hidx y⟩ ⟨i, rfl, hy⟩
    rw [← e, show j = i from hj]
  let g₀ : C(sysSet E A, ℝ) := ⟨fun y => Real.log (W (idx y)), by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun y => ?_)
    have h1 : (y : ℂ) ∉ sysSub E A {j | A j ≠ A (idx y)} := fun h2 => by
      obtain ⟨j, hj, e⟩ := h.sub_eq_of_mem (i := idx y) ⟨idx y, rfl, hidx y⟩ h2
      exact hj e
    filter_upwards [continuous_subtype_val.continuousAt.eventually ((h.isClosed_sub _).isOpen_compl.mem_nhds h1)] with y' hy'
    have h2 : A (idx y') = A (idx y) := by
      by_contra hne
      exact hy' ⟨idx y', hne, hidx y'⟩
    rw [hWA _ _ h2]⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hcl g₀
  have hval : ∀ (y : ℂ) (i : I), (y = A i ∨ ∃ s, 1 < s ∧ y = E i s) → Real.exp (g y) = W i := fun y i hy => by
    have h1 : g y = Real.log (W (idx ⟨y, i, hy⟩)) := DFunLike.congr_fun hg ⟨y, i, hy⟩
    rw [h1, Real.exp_log (hW _), hWA _ _ (hstar ⟨y, i, hy⟩ i hy)]
  exact ⟨fun z => Real.exp (g z), Real.continuous_exp.comp g.continuous, fun z => Real.exp_pos _, fun i => ⟨hval _ i (Or.inl rfl),
    fun s hs => hval _ i (Or.inr ⟨s, hs, rfl⟩)⟩⟩

/-- **A weight that `f_c` expands along the graph.** -/
theorem exists_weight [Finite I] (h : RaySystem c σ θ E A) (ρ : ℝ) :
    ∃ ν : ℂ → ℝ, Continuous ν ∧ (∀ z, 0 < ν z) ∧ ∀ y ∈ sysGraph σ θ c, green_function c y ≤ ρ → ν (fc c y) < ‖2 * y‖ * ν y := by
  obtain ⟨W, hW, hWA, hWσ⟩ := h.exists_point_weight
  obtain ⟨C, hCc, hC, hCv⟩ := h.exists_star_function hW hWA
  have hGc := continuous_green_function c
  have hfc := continuous_fc c
  rw [h.graph_eq]
  have hy0 : ∀ y ∈ sysSet E A, y ≠ 0 := by
    rintro y ⟨i, rfl | ⟨s, hs, rfl⟩⟩
    · exact h.alpha_ne i
    · exact h.ne i s hs
  -- the points where `C` alone does not work
  set Z : Set ℂ := {y | y ∈ sysSet E A ∧ green_function c y ≤ ρ ∧ ‖2 * y‖ * C y ≤ C (fc c y)} with hZ
  have hZc : IsCompact Z := by
    refine (isCompact_closedBall (0 : ℂ) (max (48 * (1 + ‖c‖)) (Real.exp ρ + 1))).of_isClosed_subset ?_ fun y hy => by
      rw [mem_closedBall_zero_iff]; exact norm_le_of_green_le c hy.2.1
    exact h.isClosed_sysSet.inter ((isClosed_le hGc continuous_const).inter
      (isClosed_le ((continuous_const.mul continuous_id).norm.mul hCc) (hCc.comp hfc)))
  have hZG : ∀ y ∈ Z, 0 < green_function c y := by
    rintro y ⟨⟨i, rfl | ⟨s, hs, rfl⟩⟩, -, h2⟩
    · rw [h.fixed, (hCv _).1, (hCv _).1] at h2
      exact absurd (hWσ i) (not_lt.2 h2)
    · rw [h.green i hs]; exact Real.log_pos hs
  obtain ⟨s₀, hs₀, hs₀Z⟩ : ∃ s₀ > 0, ∀ y ∈ Z, s₀ ≤ green_function c y := by
    rcases Z.eq_empty_or_nonempty with e | hne
    · exact ⟨1, one_pos, by simp [e]⟩
    · obtain ⟨y, hy, hmin⟩ := hZc.exists_isMinOn hne hGc.continuousOn
      exact ⟨_, hZG y hy, fun z hz => hmin hz⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ y ∈ Z, C (fc c y) / (‖2 * y‖ * C y) ≤ B := by
    have hcont : ContinuousOn (fun y => C (fc c y) / (‖2 * y‖ * C y)) Z := (hCc.comp hfc).continuousOn.div
      ((continuous_const.mul continuous_id).norm.mul hCc).continuousOn fun y hy =>
        mul_ne_zero (norm_ne_zero_iff.2 (mul_ne_zero two_ne_zero (hy0 y hy.1))) (hC y).ne'
    obtain ⟨B, hB⟩ := hZc.bddAbove_image hcont
    exact ⟨B, fun y hy => hB ⟨y, hy, rfl⟩⟩
  set K := |B| / s₀ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨fun z => C z * Real.exp (-(K * max 0 (green_function c z - s₀))), by fun_prop, fun z => mul_pos (hC z) (Real.exp_pos _), fun y hy hyρ => ?_⟩
  have hG0 := green_function_nonneg c y
  have hG2 : green_function c (fc c y) = 2 * green_function c y := by
    have := PuzzleBase.green_iterate (c := c) 1 y; simpa using this
  have h2y : 0 < ‖2 * y‖ := norm_pos_iff.2 (mul_ne_zero two_ne_zero (hy0 y hy))
  show C (fc c y) * Real.exp (-(K * max 0 (green_function c (fc c y) - s₀))) < ‖2 * y‖ * (C y * Real.exp (-(K * max 0 (green_function c y - s₀))))
  rw [hG2, ← mul_assoc]
  by_cases hyZ : ‖2 * y‖ * C y ≤ C (fc c y)
  · have hyZ' : y ∈ Z := ⟨hy, hyρ, hyZ⟩
    have h1 := hs₀Z y hyZ'
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    have h3 : C (fc c y) ≤ B * (‖2 * y‖ * C y) := (div_le_iff₀ (mul_pos h2y (hC y))).1 (hB y hyZ')
    have h4 : B < Real.exp (K * green_function c y) := by
      calc B ≤ |B| := le_abs_self B
        _ = K * s₀ := by rw [hK]; field_simp
        _ ≤ K * green_function c y := by gcongr
        _ < Real.exp (K * green_function c y) := by linarith [Real.add_one_le_exp (K * green_function c y)]
    have e : Real.exp (-(K * (green_function c y - s₀))) = Real.exp (K * green_function c y) * Real.exp (-(K * (2 * green_function c y - s₀))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e, ← mul_assoc]
    refine mul_lt_mul_of_pos_right (h3.trans_lt ?_) (Real.exp_pos _)
    rw [mul_comm]
    exact mul_lt_mul_of_pos_left h4 (mul_pos h2y (hC y))
  · refine mul_lt_mul (not_le.1 hyZ) (Real.exp_le_exp.2 ?_) (Real.exp_pos _) (mul_pos h2y (hC y)).le
    have : max 0 (green_function c y - s₀) ≤ max 0 (2 * green_function c y - s₀) := max_le_max le_rfl (by linarith)
    nlinarith

/-- The weight for an iterate: `f^p` expands it along the preimage of the graph under `f^n`. -/
theorem exists_weight_iterate [Finite I] (h : RaySystem c σ θ E A) {p : ℕ} (hp : 1 ≤ p) (n : ℕ) (ρ : ℝ)
    (hcrit : ∀ x, (fc c)^[n] x ∈ sysGraph σ θ c → ∀ i, (fc c)^[i] x ≠ 0) :
    ∃ ν : ℂ → ℝ, Continuous ν ∧ (∀ z, 0 < ν z) ∧ ∀ x, (fc c)^[n] x ∈ sysGraph σ θ c → 2 ^ p * green_function c x ≤ ρ / 2 ^ n →
      ν ((fc c)^[p] x) < ‖deriv (fc c)^[p] x‖ * ν x := by
  obtain ⟨ν, hν, hpos, hexp⟩ := h.exists_weight ρ
  have hd : ∀ m x, HasDerivAt (fc c)^[m] (deriv (fc c)^[m] x) x := fun m x => ((differentiable_id.pow 2).add_const c |>.iterate m x).hasDerivAt
  have hd1 : ∀ x, deriv (fc c) x = 2 * x := fun x => by
    have : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * x) x := by simpa using (hasDerivAt_pow 2 x).add_const c
    exact this.deriv
  have hchain : ∀ m k x, deriv (fc c)^[m + k] x = deriv (fc c)^[m] ((fc c)^[k] x) * deriv (fc c)^[k] x := fun m k x => by
    rw [Function.iterate_add]; exact ((hd m _).comp x (hd k x)).deriv
  have hne : ∀ m x, (∀ i, (fc c)^[i] x ≠ 0) → deriv (fc c)^[m] x ≠ 0 := fun m x hx e => by
    obtain ⟨i, -, h0⟩ := (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff c _ _).1 e
    exact hx i h0
  have hinv : ∀ y ∈ sysGraph σ θ c, fc c y ∈ sysGraph σ θ c := by rw [h.graph_eq]; exact h.inv_sysSet
  -- the weight on the graph for `f^p`
  have key : ∀ p, 1 ≤ p → ∀ y ∈ sysGraph σ θ c, 2 ^ p * green_function c y ≤ ρ → ν ((fc c)^[p] y) < ‖deriv (fc c)^[p] y‖ * ν y := by
    intro p hp
    induction p, hp using Nat.le_induction with
    | base =>
      intro y hy hyρ
      have hG0 := green_function_nonneg c y
      have := hexp y hy (by linarith)
      rwa [Function.iterate_one, hd1]
    | succ p hp ih =>
      intro y hy hyρ
      have hG0 := green_function_nonneg c y
      have hG2 : green_function c (fc c y) = 2 * green_function c y := by
        have := PuzzleBase.green_iterate (c := c) 1 y; simpa using this
      have h1 := ih _ (hinv y hy) (by rw [hG2]; calc 2 ^ p * (2 * green_function c y) = 2 ^ (p + 1) * green_function c y := by ring
                                                  _ ≤ ρ := hyρ)
      have h2 := hexp y hy (le_trans (le_mul_of_one_le_left hG0 (one_le_pow₀ one_le_two)) hyρ)
      rw [Function.iterate_succ_apply, hchain p 1 y, Function.iterate_one, norm_mul, hd1, mul_assoc]
      exact h1.trans_le (mul_le_mul_of_nonneg_left h2.le (norm_nonneg _))
  -- pull back by `f^n`: extend from the closed set
  have hcl : IsClosed ((fc c)^[n] ⁻¹' sysGraph σ θ c) := by
    rw [h.graph_eq]; exact h.isClosed_sysSet.preimage (continuous_iterate_fc c n)
  let g₀ : C((fc c)^[n] ⁻¹' sysGraph σ θ c, ℝ) := ⟨fun x => Real.log (ν ((fc c)^[n] x) / ‖deriv (fc c)^[n] (x : ℂ)‖), by
    have hdc : Continuous fun x : ℂ => deriv (fc c)^[n] x :=
      (((differentiable_id.pow 2).add_const c).iterate n).contDiff.continuous_deriv (n := 1) le_rfl
    refine Continuous.log ?_ fun x => (div_pos (hpos _) (norm_pos_iff.2 (hne n x (hcrit x x.2)))).ne'
    exact (hν.comp ((continuous_iterate_fc c n).comp continuous_subtype_val)).div (hdc.comp continuous_subtype_val).norm
      fun x => (norm_pos_iff.2 (hne n x (hcrit x x.2))).ne'⟩
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hcl g₀
  have hval : ∀ x, (fc c)^[n] x ∈ sysGraph σ θ c → Real.exp (g x) = ν ((fc c)^[n] x) / ‖deriv (fc c)^[n] x‖ := fun x hx => by
    have h1 : g x = Real.log (ν ((fc c)^[n] x) / ‖deriv (fc c)^[n] x‖) := DFunLike.congr_fun hg ⟨x, hx⟩
    rw [h1, Real.exp_log (div_pos (hpos _) (norm_pos_iff.2 (hne n x (hcrit x hx))))]
  refine ⟨fun z => Real.exp (g z), Real.continuous_exp.comp g.continuous, fun z => Real.exp_pos _, fun x hx hxρ => ?_⟩
  have hcomm : (fc c)^[n] ((fc c)^[p] x) = (fc c)^[p] ((fc c)^[n] x) := by
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]
  have hinvp : ∀ m, ∀ y ∈ sysGraph σ θ c, (fc c)^[m] y ∈ sysGraph σ θ c := fun m y hy => by
    induction m with
    | zero => exact hy
    | succ m ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
  have hx' : (fc c)^[n] ((fc c)^[p] x) ∈ sysGraph σ θ c := by rw [hcomm]; exact hinvp p _ hx
  show Real.exp (g ((fc c)^[p] x)) < ‖deriv (fc c)^[p] x‖ * Real.exp (g x)
  rw [hval _ hx', hval _ hx, hcomm]
  have h1 := key p hp _ hx (by
    rw [PuzzleBase.green_iterate]
    have := mul_le_mul_of_nonneg_left hxρ (by positivity : (0 : ℝ) ≤ 2 ^ n)
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)] at this
    linarith)
  have e := hchain n p x
  rw [add_comm, hchain p n x] at e
  have e := congrArg norm e
  rw [norm_mul, norm_mul] at e
  have p1 : 0 < ‖deriv (fc c)^[n] x‖ := norm_pos_iff.2 (hne n x (hcrit x hx))
  have p2 : 0 < ‖deriv (fc c)^[n] ((fc c)^[p] x)‖ := norm_pos_iff.2 (hne n _ fun i h0 => hcrit x hx (i + p) (by rwa [Function.iterate_add_apply]))
  rw [div_lt_iff₀ p2, mul_div_assoc', div_mul_eq_mul_div, lt_div_iff₀ p1]
  calc ν ((fc c)^[p] ((fc c)^[n] x)) * ‖deriv (fc c)^[n] x‖
      < ‖deriv (fc c)^[p] ((fc c)^[n] x)‖ * ν ((fc c)^[n] x) * ‖deriv (fc c)^[n] x‖ := mul_lt_mul_of_pos_right h1 p1
    _ = ‖deriv (fc c)^[p] x‖ * ν ((fc c)^[n] x) * ‖deriv (fc c)^[n] ((fc c)^[p] x)‖ := by linear_combination ν ((fc c)^[n] x) * e

end RaySystem

end

end MLC.Quadratic
