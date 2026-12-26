import Mlc.Research.AlphaPuzzle

/-!
# Lemma T for every finite graph of rays that separates the critical orbit from the critical point

* **`nonempty_parameterRealization_of_separating_preperiodic_rays`**, and `nonempty_parameterRealization_of_separating_rays` for periodic rays: let finitely
  many rays of `f_c`, `c ∈ M`, land at repelling points, at least two at every point (preperiodic rays: the system is saturated). In their puzzle let the
  critical point be in all the domains, and let no `f^j(0)`, `j ≥ 1`, be in all the pieces `P_n(0)`. Then Lemma T holds at `c`. There is no condition on
  the critical rings, on the recurrence of the critical point, or on the number of the landing points.
* `RaySeparable c`: some finite graph of periodic rays, at least two at every landing point, separates every `f^j(0)`, `j ≥ 1`, from `0`.
* **`nonempty_parameterRealization_of_raySeparable`**: Lemma T holds at every ray-separable `c ∈ M`, with no other hypothesis. If a landing point is not
  repelling, or the critical orbit falls on one, this is an earlier result.
* `raySeparable_of_not_alphaRenormalizable`: if the fixed points are repelling, a parameter that is not `AlphaRenormalizable` is ray-separable.
  `raySeparable_neg_two`: so `c = -2` is ray-separable, and the hypothesis is not empty.

The proof. By `InnerFamily.exists_depth_inner` there is a depth `m` such that the closures of infinitely many of the pieces `P_m(f^n(0))` miss the rays. The
sum of the inverse degrees over these `n` is infinite: if the critical point is not recurrent, the degrees are bounded, and if it is recurrent, this is the
counting in the tableau with the rings `P_p(0) ∖ P_{p+m}(0)` (`FDynTableauDepth.lean`).

Classically every `c` that is finitely renormalizable, with all cycles repelling and `0` not falling on a cycle, is ray-separable. This translation is not
proved here. Theorem (K) of `docs/plans/preperiodic_rays.md`, section 8.14. The proof has no independent reader.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {ρ : ℝ} {I : Type*} {σ : I → I} {θ : I → ℝ} {A : I → ℂ} {p l : ℕ}

/-- **Lemma T for every finite saturated graph of rays that separates the critical orbit from the critical point.** Let the rays `θ i` of `f_c`, `c ∈ M`, land
at `A i ≠ 0`, with `σ^l(i)` periodic for every `i`. Let the periodic ones land at repelling points, at least two at every point, and let the system be
saturated. In the puzzle of these rays let the critical point be in all the domains, and let no `f^j(0)`, `j ≥ 1`, be in all the pieces `P_n(0)`. -/
theorem nonempty_parameterRealization_of_separating_preperiodic_rays [Finite I] [Nonempty I] (hc : c ∈ MandelbrotSet)
    (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c)^[p]) (A i)‖) (h0 : ∀ i, A i ≠ 0)
    (htwo : ∀ i, σ^[p] i = i → ∃ j, σ^[p] j = j ∧ A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) (hsat : Saturated σ θ A) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).piece n 0)
    (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  have h₀ := exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0
  obtain ⟨W, Y, F, hcW, -⟩ := h₀.exists_innerFamily hc hθ hp hpre hl hrep htwo hsat hρ hy
  obtain ⟨m, hm, hgood⟩ := F.exists_depth_inner hcW h₀ hc hθ hp hpre hl hρ hy hfin
  obtain ⟨N, hN⟩ := F.exists_divergent_sum hρ hcW hy hfin hgood
  exact nonempty_parameterRealization_of_divergent_preperiodic_rays hc hθ hp hpre hl hrep h0 htwo hsat hρ hy hm hN bud

/-- **Lemma T for every finite graph of periodic rays that separates the critical orbit from the critical point.** Finitely many periodic rays of `f_c`,
`c ∈ M`, land at repelling points, at least two at every point. In their puzzle the critical point is in all the domains, and no `f^j(0)`, `j ≥ 1`, is in all
the pieces `P_n(0)`. So Lemma T holds at `c`. This is `nonempty_parameterRealization_of_rays` without the condition on the critical rings. -/
theorem nonempty_parameterRealization_of_separating_rays [Finite I] [Nonempty I] (hc : c ∈ MandelbrotSet)
    (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖) (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem hc hθ hl hp hrep).base hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ ((exists_raySystem hc hθ hl hp hrep).base hρ).piece n 0)
    (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) :=
  have h₀ := exists_raySystem hc hθ hl hp hrep
  nonempty_parameterRealization_of_separating_preperiodic_rays (l := 0) hc hθ hp hper hl (fun i _ => hrep i) h₀.alpha_ne
    (fun i _ => (htwo i).imp fun j hj => ⟨hper j, hj⟩) (h₀.saturated_of_periodic hp hper) hρ hy hfin bud

/-! ## Ray-separable parameters -/

/-- **`c` is ray-separable**: there are finitely many periodic rays of `f_c`, at least one, that land, at least two at every landing point, such that no
`f^j(0)`, `j ≥ 1`, is in all the pieces `P_N(0)` of their puzzle. (If the critical orbit falls on a landing point, the pieces at `0` of large depth are empty,
and the last condition holds.) -/
def RaySeparable (c : ℂ) : Prop :=
  ∃ (n : ℕ) (σ : Fin n → Fin n) (θ : Fin n → ℝ) (A : Fin n → ℂ) (p : ℕ) (ρ : ℝ), 1 ≤ n ∧ 1 ≤ p ∧ 0 < ρ ∧ (∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) ∧
    (∀ i, σ^[p] i = i) ∧ (∀ i, Lands c (θ i) (A i)) ∧ (∀ i, ∃ j, A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) ∧
    ∀ j, 1 ≤ j → ∃ N, (fc c)^[j] 0 ∉ famPiece (sysGraph σ θ) ρ N c 0

/-- `f` maps the landing points as doubling maps the rays. -/
lemma iterate_land_of_lands (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hl : ∀ i, Lands c (θ i) (A i)) (n : ℕ) (i : I) :
    (fc c)^[n] (A i) = A (σ^[n] i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    obtain ⟨k, hk⟩ := hθ (σ^[n] i)
    have h1 := ((hl (σ^[n] i)).iterate hc 1).add_int k
    rw [pow_one, ← hk] at h1
    exact tendsto_nhds_unique h1 (hl _)

/-- **Lemma T at every ray-separable `c ∈ M`**, with no other hypothesis. -/
theorem nonempty_parameterRealization_of_raySeparable (hc : c ∈ MandelbrotSet) (h : RaySeparable c) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  obtain ⟨n, σ, θ, A, p, ρ, hn, hp, hρ, hθ, hper, hl, htwo, hfin⟩ := h
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hA : ∀ i, (fc c)^[p] (A i) = A i := fun i => by rw [iterate_land_of_lands hc hθ hl, hper]
  -- a landing point that is not repelling
  by_cases hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖
  swap
  · push Not at hrep
    obtain ⟨i, hi⟩ := hrep
    rcases hi.lt_or_eq with h1 | h1
    · exact MLC.Research.nonempty_parameterRealization_of_interior (mem_interior_of_attracting hp (hA i) h1) bud
    · exact nonempty_parameterRealization_of_indifferent_cycle hp (hA i) h1 bud
  have h₀ := exists_raySystem hc hθ hl hp hrep
  -- the critical orbit falls on a landing point, or the critical point is in all the domains
  by_cases hfall : ∃ n i, (fc c)^[n] c = A i
  · obtain ⟨n, i, hn⟩ := hfall
    exact nonempty_parameterRealization_of_falls_repelling (hA i) (hrep i) hn bud
  push Not at hfall
  have hG0 : green_function c 0 = 0 := (green_function_eq_zero_iff_mem_K c 0).2 (zero_mem_K hc)
  refine nonempty_parameterRealization_of_separating_rays hc hθ hp hper hl hrep htwo hρ (fun N => ?_) hfin bud
  refine (h₀.base hρ).mem_domain_of_mem_K (zero_mem_K hc) fun hN => ?_
  have hN : (fc c)^[N] 0 ∈ sysGraph σ θ c := hN
  rw [h₀.graph_eq] at hN
  obtain ⟨i, e | ⟨s, hs, e⟩⟩ := hN
  · refine hfall N (σ i) ?_
    have h1 : (fc c)^[N] (fc c 0) = A (σ i) := by
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', e]
      exact iterate_land_of_lands hc hθ hl 1 i
    rwa [fc_zero_eq] at h1
  · have h1 := PuzzleBase.green_iterate (c := c) N 0
    rw [e, h₀.green i hs, hG0, mul_zero] at h1
    exact (Real.log_pos hs).ne' h1

/-- **A parameter whose puzzle at `α` is not renormalizable is ray-separable**, if the fixed points are repelling: the rays at `α` are enough. -/
theorem raySeparable_of_not_alphaRenormalizable (hc : c ∈ MandelbrotSet) (hrep : ∀ z, fc c z = z → 1 < ‖2 * z‖) (h : ¬ AlphaRenormalizable c) :
    RaySeparable c := by
  have hq : c ≠ 1 / 4 := fun hq => by
    have := hrep (1 / 2) (by rw [fc_eq, hq]; norm_num)
    norm_num at this
  obtain ⟨β, hβ, -⟩ := exists_beta hc hq
  have hβf : fc c β = β := by
    have := hβ.iterate hc 1
    rw [mul_zero] at this
    exact tendsto_nhds_unique this hβ
  set α := 1 - β with hα
  have hαf : fc c α = α := by rw [fc_eq] at hβf ⊢; rw [hα]; linear_combination hβf
  have hαr := hrep α hαf
  obtain ⟨θ, m, hm, ⟨j, hj⟩, hθ⟩ := exists_ray_lands_of_repelling (q := 1) hc hαf (by rw [norm_deriv_iterate_fixed hαf, pow_one]; exact hαr)
  have h0 : ∀ k : ℤ, θ ≠ k := fun k hk => by
    have h1 : Lands c θ β := by have := hβ.add_int k; rwa [zero_add, ← hk] at this
    have h2 : α = β := tendsto_nhds_unique hθ h1
    have h3 : 2 * α = 1 := by rw [hα] at h2 ⊢; linear_combination h2
    rw [h3, norm_one] at hαr
    exact lt_irrefl _ hαr
  refine ⟨m, cycSucc m, cycAngle θ m, fun _ => α, m, 1, hm, hm, one_pos, cycAngle_succ hj, cycSucc_period, cycAngle_lands hc hθ hαf m,
    fun i => (cycAngle_two hj h0 i).imp fun _ hi => ⟨rfl, hi⟩, fun n hn => ?_⟩
  by_contra hcon
  push Not at hcon
  exact h ⟨θ, m, j, α, 1, n, hm, hj, h0, hαf, hαr, hθ, one_pos, hn, hcon⟩

/-- **`c = -2` is ray-separable**, so `nonempty_parameterRealization_of_raySeparable` is not empty. -/
theorem raySeparable_neg_two : RaySeparable (-2) := by
  refine raySeparable_of_not_alphaRenormalizable yoccozParam_neg_two.choose (fun z hz => ?_) not_alphaRenormalizable_neg_two
  have h1 : (z - 2) * (z + 1) = 0 := by rw [fc_eq] at hz; linear_combination hz
  rcases mul_eq_zero.1 h1 with h2 | h2
  · rw [sub_eq_zero.1 h2]; norm_num
  · rw [eq_neg_of_add_eq_zero_left h2]; norm_num

end

end MLC.Quadratic
