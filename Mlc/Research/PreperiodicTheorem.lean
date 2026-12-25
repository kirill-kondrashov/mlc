import Mlc.Research.CyclesRepelling
import Mlc.Research.RaySystemPreperiodic

/-!
# Lemma T for the puzzle of finitely many periodic and preperiodic rays

Let `c ∈ M`, and let finitely many rays `θ i` of `f_c` be mapped into themselves by doubling (`σ`), so that every ray is periodic after `l` steps. Let the
periodic ones land at repelling points, at least two at every point, and let the system be **saturated** (`Saturated`): with a ray at `f(a)` it has the
preimage of this ray at every landing point `a`. Consider the puzzle of these rays.

* **`nonempty_parameterRealization_of_preperiodic_rays`**: Lemma T holds at `c` if

  1. the critical point is in all the domains (the critical orbit does not fall on a landing point),
  2. no `z_j = f^j(0)`, `j ≥ 1`, is in all the pieces `P_n(0)`,
  3. the critical orbit is not trapped (`CriticalTrapped`): infinitely many critical rings are genuine annuli.

* **`nonempty_parameterRealization_of_divergent_preperiodic_rays`**: in place of 2 and 3 it is enough that for some `m ≥ 1` and `N` the sum of the inverse
  degrees over the `n` such that the closure of `P_m(z_n)` misses the rays is infinite (`critCount`).
* **`nonempty_parameterRealization_of_not_recurrent_preperiodic_rays`**: this holds if the critical point is not recurrent (no `z_n` with a large `n` is in
  `P_N(0)`), and for infinitely many `n` the closure of `P_m(z_n)` misses the rays. For such parameters 3 can fail.
* **`allCyclesRepelling_of_preperiodic_rays`**: 1 and 2 imply that every cycle of `f_c` is repelling.
* `exists_raySystem_of_preperiodic`: the rays are a system, if no landing point is critical. This gives the puzzle in the two theorems.
* `RaySystem.exists_innerFamily`: a saturated system belongs to an `InnerFamily` over a domain of parameters that finitely many points bound in `M`.

For periodic rays (`l = 0`) a system is always saturated (`RaySystem.saturated_of_periodic`), and the first theorem is
`nonempty_parameterRealization_of_rays`. That a given parameter has such preperiodic rays is a separate question; no example is proved here.

Steps P5 to P7 of `docs/plans/preperiodic_rays.md`: Theorem (C) with each of the conditions 3, 3* and 3′. The proof here has no independent reader.
-/

open Complex Filter Topology Set Metric
open scoped Real ENNReal

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c : ℂ} {A : I → ℂ} {E : I → ℝ → ℂ} {ρ : ℝ} {p l : ℕ}

/-- **Preperiodic rays are a system**, if the periodic ones land at repelling points and no landing point is critical. -/
theorem exists_raySystem_of_preperiodic [Finite I] (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k)
    (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c (θ i) (A i)) (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c)^[p]) (A i)‖)
    (h0 : ∀ i, A i ≠ 0) : RaySystem c σ θ (fun i s => dynRay c (θ i) s) A := by
  obtain ⟨P, hP, hP'⟩ := exists_pow_repelling_of_lands hc hθ hpre hl hrep h0
  exact exists_raySystem hc hθ hl hP hP'

/-- A point of the graph of a system of preperiodic rays in `K` is on a repelling cycle after `l` steps. -/
lemma RaySystem.repelling_of_mem_graph (h : RaySystem c σ θ E A) (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) {z : ℂ}
    (hz : z ∈ sysGraph σ θ c) (hG : green_function c z = 0) :
    (fc c)^[p] ((fc c)^[l] z) = (fc c)^[l] z ∧ 1 < ‖deriv ((fc c)^[p]) ((fc c)^[l] z)‖ := by
  rw [h.graph_eq] at hz
  obtain ⟨i, rfl | ⟨s, hs, rfl⟩⟩ := hz
  · exact h.repelling_tail hp hpre i
  · rw [h.green i hs] at hG
    exact absurd hG (Real.log_pos hs).ne'

/-- **A saturated system of preperiodic rays belongs to a family of graphs** over a domain of parameters, if the critical point is in all the domains. -/
theorem RaySystem.exists_innerFamily [Finite I] (h₀ : RaySystem c σ θ E A) (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k)
    (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c)^[p]) (A i)‖) (htwo : ∀ i, σ^[p] i = i → ∃ j, σ^[p] j = j ∧ A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k)
    (hsat : Saturated σ θ A) (hρ : 0 < ρ) (hy : ∀ N, (0 : ℂ) ∈ (h₀.base hρ).domain N) :
    ∃ W Y : Set ℂ, InnerFamily W (sysGraph σ θ) (SysAngle θ) ∧ c ∈ W ∧ Y.Finite ∧ closure W ∩ MandelbrotSet ⊆ W ∪ Y ∧
      (∀ y ∈ Y, y ∈ MandelbrotSet ∧ y ∉ W) ∧ (Nonempty I → Y.Nonempty) ∧ RayClosed W ∧ ∀ x ∈ W, ∃ E A', RaySystem x σ θ E A' := by
  have hcA : ∀ i, σ^[p] i = i → ∀ n ≤ l, (fc c)^[n] c ≠ A i := fun i _ n _ e => by
    have h1 : (fc c)^[n + 1] 0 ∉ sysGraph σ θ c := (hy (n + 1)).2
    refine h1 ?_
    rw [Function.iterate_succ_apply, fc_zero_eq, h₀.graph_eq]
    exact ⟨i, Or.inl e⟩
  obtain ⟨W, Y, hWo, -, hcW, hY, hcl, hYM, hYn, hWr, hsys⟩ := exists_domain_of_preperiodic hc hθ hp hpre hl hrep hcA htwo
  exact ⟨W, Y, raySystemInner hWo hsys hsat, hcW, hY, hcl, hYM, hYn, hWr, fun x hx => by
    obtain ⟨E, A', h, -⟩ := hsys x hx
    exact ⟨E, A', h⟩⟩

/-- **Lemma T for the puzzle of finitely many periodic and preperiodic rays.** Let the rays `θ i` of `f_c`, `c ∈ M`, land at `A i ≠ 0`, with `σ^l(i)`
periodic for every `i`. Let the periodic ones land at repelling points, at least two at every point, and let the system be saturated. In the puzzle of these
rays let the critical point be in all the domains, let no `f^j(0)`, `j ≥ 1`, be in all the pieces `P_n(0)`, and let the critical orbit be not trapped. -/
theorem nonempty_parameterRealization_of_preperiodic_rays [Finite I] [Nonempty I] (hc : c ∈ MandelbrotSet)
    (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c)^[p]) (A i)‖) (h0 : ∀ i, A i ≠ 0)
    (htwo : ∀ i, σ^[p] i = i → ∃ j, σ^[p] j = j ∧ A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) (hsat : Saturated σ θ A) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).piece n 0)
    (hgood : ¬ CriticalTrapped ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ)) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  obtain ⟨W, Y, F, hcW, hY, hcl, hYM, hYn, hWr, hsys⟩ :=
    (exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).exists_innerFamily hc hθ hp hpre hl hrep htwo hsat hρ hy
  obtain ⟨y, hyY⟩ := hYn inferInstance
  refine F.nonempty_parameterRealization hcl hY (fun h => (hYM c h).2 hcW) hWr (l := l) hp (fun x hx _ z hz hG0 => ?_) ⟨y, hYM y hyY⟩ hρ hc hcW hy hfin
    hgood bud
  obtain ⟨E, A', h⟩ := hsys x hx
  exact h.repelling_of_mem_graph hp hpre hz hG0

/-- **The same by a divergent sum.** In place of the last two hypotheses let the sum of the inverse degrees over the `k` such that the closure of the piece of
depth `m` at `f^{N+k+1}(0)` misses the rays be infinite, for some `m ≥ 1` and `N`. -/
theorem nonempty_parameterRealization_of_divergent_preperiodic_rays [Finite I] [Nonempty I] (hc : c ∈ MandelbrotSet)
    (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c)^[p]) (A i)‖) (h0 : ∀ i, A i ≠ 0)
    (htwo : ∀ i, σ^[p] i = i → ∃ j, σ^[p] j = j ∧ A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) (hsat : Saturated σ θ A) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).domain N)
    {m : ℕ} (hm : 1 ≤ m) {N : ℕ}
    (hdiv : ∑' k : ℕ, (open scoped Classical in
      if closure (((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).piece m ((fc c)^[N + k + 1] 0)) ∩ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).Γ = ∅ then
        ((2 : ℝ≥0∞) ^ critCount ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ) N k c)⁻¹ else 0) = ⊤)
    (bud : MLC.Research.ReturnBudget) : Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) := by
  obtain ⟨W, Y, F, hcW, hY, hcl, hYM, hYn, hWr, hsys⟩ :=
    (exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).exists_innerFamily hc hθ hp hpre hl hrep htwo hsat hρ hy
  obtain ⟨y, hyY⟩ := hYn inferInstance
  refine F.nonempty_parameterRealization_of_divergent hcl hY (fun h => (hYM c h).2 hcW) hWr (l := l) hp (fun x hx _ z hz hG0 => ?_)
    ⟨y, hYM y hyY⟩ hρ hc hcW hy hm hdiv bud
  obtain ⟨E, A', h⟩ := hsys x hx
  exact h.repelling_of_mem_graph hp hpre hz hG0

/-- **The same if the critical point is not recurrent.** In place of the last two hypotheses let no `f^j(0)` with a large `j` be in `P_N(0)`, and let the
closures of infinitely many of the pieces of depth `m` at the points `f^j(0)` miss the rays, for some `m ≥ 1` and `N`. -/
theorem nonempty_parameterRealization_of_not_recurrent_preperiodic_rays [Finite I] [Nonempty I] (hc : c ∈ MandelbrotSet)
    (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p) (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c (θ i) (A i))
    (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c)^[p]) (A i)‖) (h0 : ∀ i, A i ≠ 0)
    (htwo : ∀ i, σ^[p] i = i → ∃ j, σ^[p] j = j ∧ A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) (hsat : Saturated σ θ A) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).domain N)
    {N X : ℕ} (hX : ∀ j, X ≤ j → (fc c)^[j] 0 ∉ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).piece N 0) {m : ℕ} (hm : 1 ≤ m)
    (hgood : ∀ X, ∃ j, X ≤ j ∧ closure (((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).piece m ((fc c)^[j] 0)) ∩
      ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).Γ = ∅) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet c bud) :=
  nonempty_parameterRealization_of_divergent_preperiodic_rays hc hθ hp hpre hl hrep h0 htwo hsat hρ hy hm
    (exists_divergent_of_not_recurrent _ hy hX hgood) bud

/-- **The hypotheses 1 and 2 of the theorem for preperiodic rays** imply that every cycle is repelling. -/
theorem allCyclesRepelling_of_preperiodic_rays [Finite I] (hc : c ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) (hp : 1 ≤ p)
    (hpre : ∀ i, σ^[p] (σ^[l] i) = σ^[l] i) (hl : ∀ i, Lands c (θ i) (A i)) (hrep : ∀ i, σ^[p] i = i → 1 < ‖deriv ((fc c)^[p]) (A i)‖)
    (h0 : ∀ i, A i ≠ 0) (htwo : ∀ i, σ^[p] i = i → ∃ j, σ^[p] j = j ∧ A j = A i ∧ ∀ k : ℤ, θ j ≠ θ i + k) (hsat : Saturated σ θ A) (hρ : 0 < ρ)
    (hy : ∀ N, (0 : ℂ) ∈ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).domain N)
    (hfin : ∀ j, 1 ≤ j → ∃ n, (fc c)^[j] 0 ∉ ((exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0).base hρ).piece n 0) :
    AllCyclesRepelling c := by
  have h₀ := exists_raySystem_of_preperiodic hc hθ hpre hl hrep h0
  obtain ⟨W, Y, F, hcW, -⟩ := h₀.exists_innerFamily hc hθ hp hpre hl hrep htwo hsat hρ hy
  exact F.toGraphFamily.allCyclesRepelling hcW hρ (l := l) (fun z hz hG0 => h₀.repelling_of_mem_graph hp hpre hz hG0) hy hfin

end

end MLC.Quadratic
