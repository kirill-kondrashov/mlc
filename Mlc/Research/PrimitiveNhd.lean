import Mlc.Research.PrimitiveInner
import Mlc.Research.PrimitivePair
import Mlc.Research.Airplane

/-!
# Lemma T at a primitive root of any period, from one pair of angles

Let `(a_0, b_0)` be a pair of angles with its data over its wake (`PullBase`), let `(a_k, b_k)` be its pull-backs by `n` doublings (`PairPull`), with the
limits `θ < θ'` (`PullLimit`), and let `c₀` be a primitive root with these rays (`PrimRoot`). **Then `M` has arbitrarily small open connected
neighbourhoods at `c₀`, and Lemma T holds there** (`PrimRoot.nonempty_parameterRealization`). The steps are the ones at `-7/4`
(`Mlc/Research/Airplane.lean`): the outer part shrinks (`WakeNest.outer_fibre`), the inner part has small connected neighbourhoods (`PrimRoot.inner_nhd`),
and the roots `x_k` of the wakes are good Misiurewicz parameters (`PullBase.root_good`).
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c₀ z₀ x₀ : ℂ} {n r q : ℕ} {a b : ℕ → ℝ} {θ θ' : ℝ} {m : ℤ}

/-- **The landing point of a parameter ray is a good parameter**, if the dynamical ray falls on a repelling cycle there. -/
theorem goodParam_of_tail {t : ℝ} {x α : ℂ} {K : ℕ} (hq : 1 ≤ q) {l : ℤ} (hl : (2 : ℝ) ^ q * (2 ^ K * t) = 2 ^ K * t + l)
    (h₁ : Tendsto (paraRay t) (𝓝[>] 1) (𝓝 x)) (hα : Lands x (2 ^ K * t) α) (hrep : 1 < ‖deriv ((fc x)^[q]) α‖) : GoodParam x := by
  have hM := mem_mandelbrot_of_tendsto h₁
  have d : Lands x t x := dynRay_lands_at_paraRay_landing hq (m := l) (by rw [pow_add, mul_right_comm, mul_comm, hl]) h₁ hα hrep
  refine RayAtValue.goodParam (θ := t) (k := K) (p := q) ⟨hM, hq, ⟨l, by rw [← hl]⟩, d, fun j hj h0 => ?_⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply, fc_zero_eq] at h0
  exact iterate_ne_zero_of_repelling hq (iterate_fixed_of_landing hM hl hα) (tendsto_nhds_unique (Lands.iterate hM d K) hα) hrep i h0

/-- **A landing point `x_k` of a pull-back of the pair `0` is a good parameter.** -/
theorem PairPull.root_good (P : PairPull n r q a b m) {k : ℕ} {x : ℂ} (h₁ : Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 x)) (hT : TailLands x (a 0) (b 0) r q) :
    GoodParam x := by
  obtain ⟨α, hα, -, hrep⟩ := hT
  obtain ⟨⟨L, h⟩, -⟩ := P.pow_tail k
  obtain ⟨l, hl⟩ := PairPull.per_add P.per₁ h
  exact goodParam_of_tail P.hq hl h₁ (tendsto_dynRay_add_int L h hα) hrep

/-- The root `c₀` is in all the wakes. -/
lemma WakeNest.mem_wake {x : ℕ → ℂ} (W : WakeNest n a b x) (P : PairPull n r q a b m) (T : PullLimit n a b θ θ' m)
    (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀)) (k : ℕ) : c₀ ∈ wake (a k) (b k) (x k) := by
  refine W.mem_of_mem_closure (mem_mandelbrot_of_tendsto h) (fun k => ?_) k
  by_cases e : c₀ = x k
  · rw [e]; exact root_mem_closure_wake (W.land_left k) (P.lt_k k) (P.len_k k)
  · exact subset_closure (mem_wake_of_tendsto (W.land_left k) (W.land_right k) (P.lt_k k) (P.len_k k) ⟨T.left_k P k, T.lt.trans (T.right_k P k)⟩ h e)

namespace PrimRoot

variable (D : PrimRoot c₀ z₀ n θ θ' m)
include D

/-- **The neighbourhoods at a primitive root, from a nest of wakes**: the wakes `W_k` contain `c₀` and its wake `W`, the outer parts shrink to `c₀`, the
rays `θ`, `θ'` land together over `W`, and the roots of the wakes are good. -/
theorem nhd_of_nest {x : ℕ → ℂ} (hl : ∀ k, Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 (x k))) (hr : ∀ k, Tendsto (paraRay (b k)) (𝓝[>] 1) (𝓝 (x k)))
    (h0 : ∀ k, c₀ ∈ wake (a k) (b k) (x k))
    (hshrink : ∀ ε > 0, ∃ k, (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀ ⊆ ball c₀ ε)
    (H : ∀ c ∈ MandelbrotSet, c ∈ wake θ θ' c₀ → ∀ w w', Lands c θ w → Lands c θ' w' → w = w') (hgood : ∀ k, GoodParam (x k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ N ⊆ MandelbrotSet, c₀ ∈ N ∧ IsPreconnected N ∧ N ⊆ ball c₀ ε ∧ (∃ O, IsOpen O ∧ c₀ ∈ O ∧ O ∩ MandelbrotSet ⊆ N) ∧
    ∀ x ∈ N, x ∈ insert c₀ {c | GoodParam c} ∨ ∃ O, IsOpen O ∧ x ∈ O ∧ O ∩ MandelbrotSet ⊆ N := by
  have h₁ := D.para
  have h₂ := D.para'
  obtain ⟨k, hk⟩ := hshrink ε hε
  obtain ⟨N', hN'M, h0N', hN'c, hN'ε, ⟨O', hO', h0O', hO'N⟩, hN'o⟩ := D.inner_nhd (Eventually.of_forall H) hε
  have hc₀ := mem_mandelbrot_of_tendsto h₁
  have hWo := D.isOpen_wake
  have hWk := MLC.Quadratic.isOpen_wake (hl k) (hr k)
  set A := (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀ with hA
  have h0A : c₀ ∈ A := ⟨⟨hc₀, subset_closure (h0 k)⟩, not_mem_wake⟩
  have hAc : IsPreconnected A :=
    isPreconnected_diff_of_frontier (isCompact_mandelbrot.inter_right isClosed_closure).isClosed
      (isPreconnected_mandelbrot_inter_closure_wake (hl k) (hr k)) hWo
      (fun y hy => frontier_wake_inter_mandelbrot h₁ h₂ ⟨hy.1, hy.2.1⟩) h0A.1 h0A.2
  -- a point of `W_k` near which the inner part is in `N'`
  have hnear : ∀ y ∈ wake (a k) (b k) (x k), ∀ O, IsOpen O → y ∈ O → O ∩ (MandelbrotSet ∩ closure (wake θ θ' c₀)) ⊆ N' →
      ∃ O, IsOpen O ∧ y ∈ O ∧ O ∩ MandelbrotSet ⊆ A ∪ N' := fun y hy O hO hyO hON =>
    ⟨O ∩ wake (a k) (b k) (x k), hO.inter hWk, ⟨hyO, hy⟩, fun z ⟨⟨hz1, hz2⟩, hzM⟩ => by
      by_cases hzW : z ∈ wake θ θ' c₀
      · exact Or.inr (hON ⟨hz1, hzM, subset_closure hzW⟩)
      · exact Or.inl ⟨⟨hzM, subset_closure hz2⟩, hzW⟩⟩
  refine ⟨A ∪ N', union_subset (fun y hy => hy.1.1) fun y hy => (hN'M hy).1, Or.inl h0A, hAc.union _ h0A h0N' hN'c, union_subset hk hN'ε,
    hnear _ (h0 k) O' hO' h0O' hO'N, fun y hy => ?_⟩
  by_cases hy0 : y = c₀
  · exact Or.inl (Or.inl hy0)
  by_cases hyN : y ∈ N'
  · obtain ⟨O, hO, hyO, h⟩ := hN'o y hyN hy0
    exact Or.inr ⟨O, hO, hyO, h.trans subset_union_right⟩
  have hyA : y ∈ A := hy.resolve_right hyN
  by_cases hyx : y = x k
  · exact Or.inl (Or.inr (hyx ▸ hgood k))
  have hyWk : y ∈ wake (a k) (b k) (x k) := by
    by_contra h
    exact hyx (frontier_wake_inter_mandelbrot (hl k) (hr k) ⟨⟨hyA.1.2, by rwa [hWk.interior_eq]⟩, hyA.1.1⟩)
  have hycl : y ∉ closure (wake θ θ' c₀) := fun h => hy0 (frontier_wake_inter_mandelbrot h₁ h₂ ⟨⟨h, fun h' => hyA.2 (interior_subset h')⟩, hyA.1.1⟩)
  exact Or.inr (hnear y hyWk _ isClosed_closure.isOpen_compl hycl fun z hz => absurd hz.2.2 hz.1)

/-- **Small connected neighbourhoods at a primitive root, from a nest of wakes.** -/
theorem exists_open_connected_of_nest {x : ℕ → ℂ} (hl : ∀ k, Tendsto (paraRay (a k)) (𝓝[>] 1) (𝓝 (x k)))
    (hr : ∀ k, Tendsto (paraRay (b k)) (𝓝[>] 1) (𝓝 (x k))) (h0 : ∀ k, c₀ ∈ wake (a k) (b k) (x k))
    (hshrink : ∀ ε > 0, ∃ k, (MandelbrotSet ∩ closure (wake (a k) (b k) (x k))) \ wake θ θ' c₀ ⊆ ball c₀ ε)
    (H : ∀ c ∈ MandelbrotSet, c ∈ wake θ θ' c₀ → ∀ w w', Lands c θ w → Lands c θ' w' → w = w') (hgood : ∀ k, GoodParam (x k)) {ε : ℝ}
    (hε : 0 < ε) : ∃ U : Set ℂ, IsOpen U ∧ c₀ ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c₀ ε := by
  refine exists_open_connected_of_class (𝒞 := insert c₀ {c | GoodParam c}) (fun y hy ε hε => ?_) (mem_insert _ _) ε hε
  rcases hy with rfl | hy
  · exact D.nhd_of_nest hl hr h0 hshrink H hgood hε
  · obtain ⟨X, h1, h2, h3, h4, h5, h6⟩ := GoodParam.exists_nhd hy hε
    exact ⟨X, h1, h2, h3, h4, h5, fun x hx => (h6 x hx).imp_left fun h => Or.inr h⟩

variable (B : PullBase r q a b x₀) (P : PairPull n r q a b m) (T : PullLimit n a b θ θ' m)
include B P T

/-- **Small connected neighbourhoods at a primitive root.** -/
theorem exists_open_connected {ε : ℝ} (hε : 0 < ε) : ∃ U : Set ℂ, IsOpen U ∧ c₀ ∈ U ∧ IsConnected (U ∩ MandelbrotSet) ∧ U ⊆ ball c₀ ε := by
  have h₁ := D.para
  have h₂ := D.para'
  obtain ⟨x, hx0, W⟩ := B.exists_nest P
  have h0 := W.mem_wake P T h₁
  have hsubk : ∀ k, wake θ θ' c₀ ⊆ wake (a k) (b k) (x k) := fun k =>
    wake_subset_wake (W.land_left k) (W.land_right k) h₁ h₂ D.lt (T.left_k P k) (T.right_k P k) (P.len_k k)
  have hI := W.outer_fibre D.hn D.lt D.len D.per T.per' ⟨0, by ring⟩ h₁ h₂ h0 fun c hc hcW => B.land_together P T hx0 W hc hcW
  have hsub0 : ∀ k, wake (a k) (b k) (x k) ⊆ wake (a 0) (b 0) (x 0) := fun k => by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih => exact (W.sub k).trans ih
  refine D.exists_open_connected_of_nest W.land_left W.land_right h0 (fun ε hε => W.outer_shrink h₁ h₂ hI hε)
    (fun c hc hcW => B.land_together P T hx0 W hc fun k => hsubk k hcW) (fun k => P.root_good (W.land_left k) ?_) hε
  exact B.tail _ (mem_mandelbrot_of_tendsto (W.land_left k)) (by
    rw [← hx0]; exact closure_mono (hsub0 k) (root_mem_closure_wake (W.land_left k) (P.lt_k k) (P.len_k k)))

/-- **Lemma T at a primitive root of any period.** -/
theorem nonempty_parameterRealization (β : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ β) :=
  MLC.Research.nonempty_parameterRealization_of_openBasis (fun _ hε => D.exists_open_connected B P T hε) β

end PrimRoot

end

end MLC.Quadratic
