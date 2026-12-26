import Mlc.Research.InnerCycle
import Mlc.Research.MisiurewiczGood

/-!
# Lemma T at `-7/4`, the root of the primitive component of period `3`

**`M` has arbitrarily small open connected neighbourhoods at `-7/4`** (`exists_open_connected_neg_seven_quarters`), so Lemma T holds there
(`nonempty_parameterRealization_neg_seven_quarters`). The theorem on the local connectivity is classical (Schleicher, *On fibers and local connectivity of
Mandelbrot and Multibrot sets*, <https://arxiv.org/abs/math/9902155>, Section 5); the proof is another one.

Proof. Let `W` be the wake of `3/7`, `4/7`, and `W_k ⊃ W` the wakes of the nest of `airplane_outer_fibre`, with the roots `x_k`. The set
`N = ((M ∩ cl W_k) ∖ W) ∪ N'`, with `N' ⊂ M ∩ cl W` of `airplane_inner_nhd`, is connected, since both parts contain `-7/4`, and it is small. It is a
neighbourhood in `M` of each of its points except `x_k`. The parameters `x_k` are good (`airplane_root_good`), so `exists_open_connected_of_class` applies
to the class of `-7/4` and the good parameters.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

/-- **The roots `x_k` of the nest at `-7/4` are good parameters.** -/
theorem airplane_root_good {k : ℕ} {x : ℂ} (h₁ : Tendsto (paraRay (airA k)) (𝓝[>] 1) (𝓝 x)) (hT : TailLands x (airA 0) (airB 0) 2 2) :
    GoodParam x := by
  obtain ⟨α, hα, -, hrep⟩ := hT
  have hM := mem_mandelbrot_of_tendsto h₁
  obtain ⟨⟨L, h⟩, -⟩ := airplane_pull.pow_tail k
  obtain ⟨l, hl⟩ := PairPull.per_add airplane_pull.per₁ h
  have hα' := tendsto_dynRay_add_int L h hα
  have d : Lands x (airA k) x :=
    dynRay_lands_at_paraRay_landing (p := 2) (m := l) (by norm_num) (by rw [pow_add, mul_right_comm, mul_comm, hl]) h₁ hα' hrep
  have e := tendsto_nhds_unique (Lands.iterate hM d (3 * k + 2)) hα'
  have hfix := iterate_fixed_of_landing hM hl hα'
  refine RayAtValue.goodParam (θ := airA k) (k := 3 * k + 2) (p := 2) ⟨hM, by norm_num, ⟨l, by rw [← hl]⟩, d, fun j hj h0 => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply, fc_zero_eq] at h0
  exact iterate_ne_zero_of_repelling (by norm_num) hfix e hrep i h0

/-- The rays `5/12`, `7/12` have repelling tails at every point of `M` in the closures of the wakes. -/
lemma airplane_tailLands {x : ℕ → ℂ} (W : WakeNest 3 airA airB x) (k : ℕ) : TailLands (x k) (airA 0) (airB 0) 2 2 := by
  obtain ⟨x₀, T, HT⟩ := exists_tipWake_two
  have l₁ := T.land₁
  rw [thetaN_two, ← airA_zero] at l₁
  rw [show 1 - thetaN 2 = airB 0 by rw [thetaN_two, airB_zero]; norm_num, thetaN_two, ← airA_zero, tendsto_nhds_unique l₁ (W.land_left 0)] at HT
  have hsub : ∀ k, wake (airA k) (airB k) (x k) ⊆ wake (airA 0) (airB 0) (x 0) := fun k => by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (W.sub k).trans ih
  obtain ⟨z, hz⟩ := HT (x k) (mem_mandelbrot_of_tendsto (W.land_left k))
    (closure_mono (hsub k) (root_mem_closure_wake (W.land_left k) (airplane_pull.lt_k k) (airplane_pull.len_k k)))
  exact hz.tailLands

/-- The neighbourhoods at `-7/4`. -/
theorem airplane_nhd {ε : ℝ} (hε : 0 < ε) : ∃ N ⊆ MandelbrotSet, (-7 / 4 : ℂ) ∈ N ∧ IsPreconnected N ∧ N ⊆ ball (-7 / 4) ε ∧
    (∃ O, IsOpen O ∧ (-7 / 4 : ℂ) ∈ O ∧ O ∩ MandelbrotSet ⊆ N) ∧
    ∀ x ∈ N, x ∈ insert (-7 / 4) {c | GoodParam c} ∨ ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ MandelbrotSet ⊆ N := by
  obtain ⟨h₁, h₂⟩ := airplane_rays
  obtain ⟨x, W, h0, -, -, hshrink⟩ := airplane_outer_fibre
  obtain ⟨k, hk⟩ := hshrink ε hε
  obtain ⟨N', hN'M, h0N', hN'c, hN'ε, ⟨O', hO', h0O', hO'N⟩, hN'o⟩ := airplane_inner_nhd hε
  have hc₀ := mem_mandelbrot_of_tendsto h₁
  have hWo := isOpen_airWake
  have hWk := isOpen_wake (W.land_left k) (W.land_right k)
  set A := (MandelbrotSet ∩ closure (wake (airA k) (airB k) (x k))) \ airWake with hA
  have h0A : (-7 / 4 : ℂ) ∈ A := ⟨⟨hc₀, subset_closure (h0 k)⟩, not_mem_airWake⟩
  have hAc : IsPreconnected A :=
    isPreconnected_diff_of_frontier (isCompact_mandelbrot.inter_right isClosed_closure).isClosed
      (isPreconnected_mandelbrot_inter_closure_wake (W.land_left k) (W.land_right k)) hWo
      (fun y hy => frontier_wake_inter_mandelbrot h₁ h₂ ⟨hy.1, hy.2.1⟩) h0A.1 h0A.2
  -- a point of `W_k` near which the inner part is in `N'`
  have hnear : ∀ y ∈ wake (airA k) (airB k) (x k), ∀ O, IsOpen O → y ∈ O → O ∩ (MandelbrotSet ∩ closure airWake) ⊆ N' →
      ∃ O, IsOpen O ∧ y ∈ O ∧ O ∩ MandelbrotSet ⊆ A ∪ N' := fun y hy O hO hyO hON =>
    ⟨O ∩ wake (airA k) (airB k) (x k), hO.inter hWk, ⟨hyO, hy⟩, fun z ⟨⟨hz1, hz2⟩, hzM⟩ => by
      by_cases hzW : z ∈ airWake
      · exact Or.inr (hON ⟨hz1, hzM, subset_closure hzW⟩)
      · exact Or.inl ⟨⟨hzM, subset_closure hz2⟩, hzW⟩⟩
  refine ⟨A ∪ N', union_subset (fun y hy => hy.1.1) fun y hy => (hN'M hy).1, Or.inl h0A, hAc.union _ h0A h0N' hN'c, union_subset hk hN'ε,
    hnear _ (h0 k) O' hO' h0O' hO'N, fun y hy => ?_⟩
  by_cases hy0 : y = -7 / 4
  · exact Or.inl (Or.inl hy0)
  by_cases hyN : y ∈ N'
  · obtain ⟨O, hO, hyO, h⟩ := hN'o y hyN hy0
    exact Or.inr ⟨O, hO, hyO, h.trans subset_union_right⟩
  have hyA : y ∈ A := hy.resolve_right hyN
  by_cases hyx : y = x k
  · exact Or.inl (Or.inr (hyx ▸ airplane_root_good (W.land_left k) (airplane_tailLands W k)))
  have hyWk : y ∈ wake (airA k) (airB k) (x k) := by
    by_contra h
    exact hyx (frontier_wake_inter_mandelbrot (W.land_left k) (W.land_right k) ⟨⟨hyA.1.2, by rwa [hWk.interior_eq]⟩, hyA.1.1⟩)
  have hycl : y ∉ closure airWake := fun h => hy0 (frontier_wake_inter_mandelbrot h₁ h₂ ⟨⟨h, fun h' => hyA.2 (interior_subset h')⟩, hyA.1.1⟩)
  exact Or.inr (hnear y hyWk _ isClosed_closure.isOpen_compl hycl fun z hz => absurd hz.2.2 hz.1)

/-- **Small connected neighbourhoods at `-7/4`.** -/
theorem exists_open_connected_neg_seven_quarters {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set ℂ, IsOpen U ∧ (-7 / 4 : ℂ) ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball (-7 / 4 : ℂ) ε := by
  refine exists_open_connected_of_class (𝒞 := insert (-7 / 4) {c | GoodParam c}) (fun y hy ε hε => ?_) (mem_insert _ _) ε hε
  rcases hy with rfl | hy
  · exact airplane_nhd hε
  · obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := GoodParam.exists_nhd hy hε
    exact ⟨X, h1, h2, h3, h4, h5, fun x hx => (h6 x hx).imp_left fun h => Or.inr h⟩

/-- **Lemma T at `-7/4`**, the root of the primitive component of period `3`. -/
theorem nonempty_parameterRealization_neg_seven_quarters (b : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (-7 / 4) b) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis (fun _ hε => exists_open_connected_neg_seven_quarters hε) b

end

end MLC.Quadratic
