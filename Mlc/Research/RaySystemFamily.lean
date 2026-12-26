import Mlc.Research.RaySystemWake
import Mlc.Research.YoccozEnergy

/-!
# The rays at finitely many repelling cycles are a family of graphs

* `RaySystem.eventually_not_mem_sub`, `RaySystem.eventually_not_mem_sysGraph`: every part of the graph of a system of rays, and the graph, are closed jointly in
  the parameter and the point.
* **`raySystemFamily`**: over an open set of parameters with a system of rays of one pattern the graphs are a `GraphFamily`. That the relation "in one
  piece of depth `0`" does not depend on the parameter is `RaySystem.mem_piece_congr`.

So the results of `GraphFamily.lean`, `YoccozCount.lean` and `YoccozEnergy.lean` hold for these graphs: the pieces of all depths move locally constantly,
the count outside `K`, and the energy of the critical orbit.

Step R4 of `docs/plans/finitely_renormalizable.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c₀ : ℂ} {A : I → ℂ} {E : I → ℝ → ℂ}

/-- The rays of the indices in `P`, with their landing points. -/
def sysSub (E : I → ℝ → ℂ) (A : I → ℂ) (P : Set I) : Set ℂ := {z | ∃ i ∈ P, z = A i ∨ ∃ s, 1 < s ∧ z = E i s}

/-- **A part of the graph is closed jointly in the parameter and the point.** -/
theorem RaySystem.eventually_not_mem_sub [Finite I] (h : RaySystem c₀ σ θ E A) (P : Set I) {z₀ : ℂ} (hz : z₀ ∉ sysSub E A P) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), ∀ E' A', RaySystem q.1 σ θ E' A' → q.2 ∉ sysSub E' A' P := by
  set S := Real.exp (green_function c₀ z₀ + 1) with hS
  have hz' : z₀ ∉ sysPart E A S P := fun hm => hz <| by
    simp only [sysPart, mem_iUnion] at hm
    obtain ⟨i, hi, t, ht, rfl⟩ := hm
    rcases ht.1.eq_or_lt with rfl | ht1
    · exact ⟨i, hi, Or.inl (by simp [closeAt])⟩
    · exact ⟨i, hi, Or.inr ⟨t, ht1, closeAt_of_ne ht1.ne'⟩⟩
  have hS1 : 1 ≤ S := Real.one_le_exp (by linarith [green_function_nonneg c₀ z₀])
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (h.isCompact_part S P).isClosed.isOpen_compl z₀ hz'
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), green_function q.1 q.2 < green_function c₀ z₀ + 1 :=
    (continuous_green_joint.tendsto (c₀, z₀)).eventually (gt_mem_nhds (lt_add_one _))
  have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), ‖q.2 - z₀‖ < δ / 2 := by
    have : Continuous fun q : ℂ × ℂ => ‖q.2 - z₀‖ := by fun_prop
    exact (this.tendsto (c₀, z₀)).eventually (gt_mem_nhds (by simpa using hδ))
  have h3 := (continuous_fst.tendsto (c₀, z₀)).eventually (h.stable (half_pos hδ) S)
  filter_upwards [h1, h2, h3] with ⟨x, z⟩ q1 q2 ⟨E₁, A₁, h', q3, q4⟩ E' A' h'' hmem
  obtain ⟨e1, e2⟩ := h''.unique h'
  have key : ∀ w ∈ sysPart E A S P, ‖z - w‖ < δ / 2 → False := fun w hw hd => by
    refine hball ?_ hw
    rw [mem_ball, dist_eq_norm, show w - z₀ = -(z - w) + (z - z₀) by ring]
    exact (norm_add_le _ _).trans_lt (by rw [norm_neg]; linarith)
  obtain ⟨i, hi, e | ⟨s, hs, e⟩⟩ := hmem
  · have e : z = A' i := e
    subst e
    exact key (A i) (mem_biUnion hi ⟨1, ⟨le_rfl, hS1⟩, by simp [closeAt]⟩) (by rw [e1]; exact q3 i)
  · have e : z = E' i s := e
    subst e
    have q1 : green_function x (E' i s) < green_function c₀ z₀ + 1 := q1
    rw [h''.green i hs] at q1
    have hsS : s ≤ S := ((Real.log_lt_iff_lt_exp (by linarith)).1 q1).le
    exact key (E i s) (mem_biUnion hi ⟨s, ⟨hs.le, hsS⟩, closeAt_of_ne hs.ne'⟩) (by rw [e2 i s hs]; exact q4 i s hs hsS)

/-- **The graph is closed jointly in the parameter and the point.** -/
theorem RaySystem.eventually_not_mem_sysGraph [Finite I] (h : RaySystem c₀ σ θ E A) {z₀ : ℂ} (hz : z₀ ∉ sysGraph σ θ c₀) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), q.2 ∉ sysGraph σ θ q.1 := by
  rw [h.graph_eq] at hz
  filter_upwards [h.eventually_not_mem_sub univ fun ⟨i, _, hi⟩ => hz ⟨i, hi⟩] with q hq ⟨E', A', h', i, hi⟩
  exact hq E' A' h' ⟨i, mem_univ i, hi⟩

/-- **The systems of rays of one pattern are a family of graphs.** -/
theorem raySystemFamily [Finite I] {W : Set ℂ} (hW : IsOpen W) (h : ∀ c ∈ W, ∃ E A', RaySystem c σ θ E A' ∧ ∀ i j, A' i = A' j ↔ A i = A j) :
    GraphFamily W (sysGraph σ θ) (SysAngle θ) where
  isOpen := hW
  closed := fun c hc => by obtain ⟨_, _, h, -⟩ := h c hc; rw [h.graph_eq]; exact h.isClosed_sysSet
  inv := fun c hc => by obtain ⟨_, _, h, -⟩ := h c hc; rw [h.graph_eq]; exact h.inv_sysSet
  joint := fun c hc _ hz => by obtain ⟨_, _, h, -⟩ := h c hc; exact h.eventually_not_mem_sysGraph hz
  ray := fun c hc _ _ hs => by obtain ⟨_, _, h, -⟩ := h c hc; exact h.dynRay_mem_graph hs
  point := fun c hc _ hρ hG _ hy => by obtain ⟨_, _, h, -⟩ := h c hc; exact h.exists_ray_point hρ hG hy
  same := fun c hc c' hc' ρ hρ φ φ' s s' hφ hφ' hs ht hsρ hs' ht' hsρ' hm => by
    obtain ⟨_, _, h₁, p₁⟩ := h c hc
    obtain ⟨_, _, h₂, p₂⟩ := h c' hc'
    exact (h₁.mem_piece_congr h₂ (fun i j => (p₁ i j).trans (p₂ i j).symm) hρ hρ hφ hφ' hs hsρ hs' hsρ' ht hsρ ht' hsρ').1 hm

end

end MLC.Quadratic
