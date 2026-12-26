import Mlc.Research.RaySystemInner
import Mlc.Research.YoccozTheorem

/-!
# Lemma T for the puzzle of the rays at finitely many repelling cycles

Let `c ∈ M`, and let finitely many periodic rays of `f_c`, permuted by doubling, land at repelling points, at least two at every point. Consider the puzzle
of these rays.

**`nonempty_parameterRealization_of_rays`**: Lemma T holds at `c` if

1. the critical point is in all the domains (the critical orbit does not fall on a landing point),
2. no `z_j = f^j(0)`, `j ≥ 1`, is in all the pieces `P_n(0)`,
3. the critical orbit is not trapped (`CriticalTrapped`): infinitely many critical rings are genuine annuli.

For the rays at the fixed point `α` this is the theorem of Yoccoz (`YoccozTheorem.lean`). With other cycles the parameter can be renormalizable: no
straightening is used, but the puzzle is changed. That a given parameter has such rays is a separate question; it is not proved here for any parameter that
is renormalizable.

* `RaySystem.repelling`: the landing points of a system are repelling.

Step R6 of `docs/plans/finitely_renormalizable.md`. The theorem at finitely renormalizable parameters is classical (Yoccoz; Hubbard,
*Local connectivity of Julia sets and bifurcation loci: three theorems of J.-C. Yoccoz* (1993), sections 13 and 14.3,
<https://pi.math.cornell.edu/~hubbard/Yoccoz.pdf>, who also enlarges the graph and does not straighten). The proof here has no independent reader.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c : ℂ} {A : I → ℂ} {E : I → ℝ → ℂ} {ρ : ℝ} {p : ℕ}

/-- **The landing points of a system are repelling.** -/
theorem RaySystem.repelling (h : RaySystem c σ θ E A) (hp : 1 ≤ p) (hper : ∀ i, σ^[p] i = i) (i : I) :
    (fc c)^[p] (A i) = A i ∧ 1 < ‖deriv ((fc c)^[p]) (A i)‖ := by
  obtain ⟨w, hw0, hw⟩ := h.rep
  have hit : ∀ n, (fc c)^[n] (A i) = A (σ^[n] i) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, h.fixed, Function.iterate_succ_apply']
  have hd : ∀ n, deriv ((fc c)^[n + 1]) (A i) = 2 * A (σ^[n] i) * deriv ((fc c)^[n]) (A i) := fun n => by
    have h1 : HasDerivAt (fc c) (2 * A (σ^[n] i)) ((fc c)^[n] (A i)) := by
      rw [hit]
      have : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * A (σ^[n] i)) (A (σ^[n] i)) := by simpa using (hasDerivAt_pow 2 (A (σ^[n] i))).add_const c
      exact this
    have h2 : DifferentiableAt ℂ ((fc c)^[n]) (A i) := (differentiable_fc c).iterate n _
    rw [Function.iterate_succ']
    exact (h1.comp (A i) h2.hasDerivAt).deriv
  have key : ∀ n, w (σ^[n + 1] i) < ‖deriv ((fc c)^[n + 1]) (A i)‖ * w i := fun n => by
    induction n with
    | zero => rw [hd 0]; simpa using hw i
    | succ n ih =>
      rw [hd (n + 1), norm_mul, mul_assoc, Function.iterate_succ_apply' σ (n + 1) i]
      exact (hw _).trans_le (mul_le_mul_of_nonneg_left ih.le (norm_nonneg _))
  refine ⟨by rw [hit, hper], ?_⟩
  have h1 := key (p - 1)
  rw [Nat.sub_add_cancel hp, hper] at h1
  exact (lt_mul_iff_one_lt_left (hw0 i)).1 h1

/-- **Lemma T for the puzzle of the rays at finitely many repelling cycles.** Let the rays of the angles `θ i` of `f_c`, `c ∈ M`, be permuted by doubling
and land at repelling points `A i`, at least two at every point. In the puzzle of these rays let the critical point be in all the domains, let no `f^j(0)`,
`j ≥ 1`, be in all the pieces `P_n(0)`, and let the critical orbit be not trapped. -/
theorem nonempty_parameterRealization_of_rays [Finite I] [Nonempty I] (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p)
    (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c (θ i) (A i)) (hrep : ∀ i, 1 < ‖deriv ((fc c)^[p]) (A i)‖)
    (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ l : ℤ, θ j ≠ θ i + l) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem hc hθ hl hp hrep).base hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ ((exists_raySystem hc hθ hl hp hrep).base hρ).piece n 0)
    (hgood : ¬ CriticalTrapped ((exists_raySystem hc hθ hl hp hrep).base hρ)) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  have h₀ := exists_raySystem hc hθ hl hp hrep
  -- the critical value is not a landing point
  have hcA : ∀ i, A i ≠ c := fun i e => by
    have h1 : (fc c)^[1] 0 ∉ sysGraph σ θ c := (hy 1).2
    refine h1 ?_
    rw [h₀.graph_eq]
    exact ⟨i, Or.inl ((fc_zero_eq c).trans e.symm)⟩
  obtain ⟨W, Y, hWo, -, hcW, hY, hcl, hYM, hYn, hWr, hsys⟩ := exists_domain_of_raySystem hc hθ hp hper hl hrep hcA htwo
  have F := raySystemInner hWo hsys (h₀.saturated_of_periodic hp hper)
  obtain ⟨y, hyY⟩ := hYn inferInstance
  refine F.nonempty_parameterRealization hcl hY (fun h => (hYM c h).2 hcW) hWr (l := 0) hp (fun x hx _ z hz hG0 => ?_) ⟨y, hYM y hyY⟩ hρ hc hcW hy hfin hgood bud
  obtain ⟨E, A', h, -⟩ := hsys x hx
  rw [h.graph_eq] at hz
  obtain ⟨i, rfl | ⟨s, hs, rfl⟩⟩ := hz
  · exact h.repelling hp hper i
  · rw [h.green i hs] at hG0
    exact absurd hG0 (Real.log_pos hs).ne'

end

end MLC.Quadratic
