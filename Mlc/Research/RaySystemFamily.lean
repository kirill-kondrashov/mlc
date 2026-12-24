import Mlc.Research.RaySystemWake
import Mlc.Research.YoccozEnergy

/-!
# The rays at finitely many repelling cycles are a family of graphs

* `RaySystem.eventually_not_mem_sysGraph`: the graph of a system of rays is closed jointly in the parameter and the point.
* **`raySystemFamily`**: over an open set of parameters with a system of rays of one pattern the graphs are a `GraphFamily`. That the relation "in one
  piece of depth `0`" does not depend on the parameter is `RaySystem.mem_piece_congr`.
* **`exists_raySystemFamily`**: a domain `𝒲` with such a family, for `c₀ ∈ M` and finitely many periodic rays at repelling points, at least two at every
  point.

So the results of `GraphFamily.lean`, `YoccozCount.lean` and `YoccozEnergy.lean` hold for these graphs: the pieces of all depths move locally constantly,
the count outside `K`, and the energy of the critical orbit.

Step R4 of `docs/plans/finitely_renormalizable.md`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {I : Type*} {σ : I → I} {θ : I → ℝ} {c₀ : ℂ} {A : I → ℂ} {E : I → ℝ → ℂ}

/-- **The graph is closed jointly in the parameter and the point.** -/
theorem RaySystem.eventually_not_mem_sysGraph [Finite I] (h : RaySystem c₀ σ θ E A) {z₀ : ℂ} (hz : z₀ ∉ sysGraph σ θ c₀) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), q.2 ∉ sysGraph σ θ q.1 := by
  have hcl := h.isClosed_sysSet
  rw [h.graph_eq] at hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z₀ hz
  set S := Real.exp (green_function c₀ z₀ + 1) with hS
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), green_function q.1 q.2 < green_function c₀ z₀ + 1 :=
    (continuous_green_joint.tendsto (c₀, z₀)).eventually (gt_mem_nhds (lt_add_one _))
  have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), ‖q.2 - z₀‖ < δ / 2 := by
    have : Continuous fun q : ℂ × ℂ => ‖q.2 - z₀‖ := by fun_prop
    exact (this.tendsto (c₀, z₀)).eventually (gt_mem_nhds (by simpa using hδ))
  have h3 := (continuous_fst.tendsto (c₀, z₀)).eventually (h.stable (half_pos hδ) S)
  filter_upwards [h1, h2, h3] with ⟨c, z⟩ q1 q2 ⟨E', A', h', q3, q4⟩ hmem
  have key : ∀ w ∈ sysSet E A, ‖z - w‖ < δ / 2 → False := fun w hw hd => by
    refine hball ?_ hw
    rw [mem_ball, dist_eq_norm, show w - z₀ = -(z - w) + (z - z₀) by ring]
    exact (norm_add_le _ _).trans_lt (by rw [norm_neg]; linarith)
  have hmem : z ∈ sysGraph σ θ c := hmem
  rw [h'.graph_eq] at hmem
  obtain ⟨i, rfl | ⟨s, hs, rfl⟩⟩ := hmem
  · exact key (A i) ⟨i, Or.inl rfl⟩ (q3 i)
  · refine key (E i s) ⟨i, Or.inr ⟨s, hs, rfl⟩⟩ (q4 i s hs ?_)
    have q1 : green_function c (E' i s) < green_function c₀ z₀ + 1 := q1
    rw [h'.green i hs] at q1
    exact ((Real.log_lt_iff_lt_exp (by linarith)).1 q1).le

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

/-- **A domain of parameters with a family of graphs.** -/
theorem exists_raySystemFamily [Finite I] (hc : c₀ ∈ MandelbrotSet) (hθ : ∀ i, ∃ k : ℤ, θ (σ i) = 2 * θ i + k) {p : ℕ} (hp : 1 ≤ p)
    (hper : ∀ i, σ^[p] i = i) (hl : ∀ i, Lands c₀ (θ i) (A i)) (hrep : ∀ i, 1 < ‖deriv ((fc c₀)^[p]) (A i)‖) (hcA : ∀ i, A i ≠ c₀)
    (htwo : ∀ i, ∃ j, A j = A i ∧ ∀ l : ℤ, θ j ≠ θ i + l) :
    ∃ (W Y : Set ℂ), IsPreconnected W ∧ c₀ ∈ W ∧ Y.Finite ∧ closure W ∩ MandelbrotSet ⊆ W ∪ Y ∧ RayClosed W ∧
      GraphFamily W (sysGraph σ θ) (SysAngle θ) ∧ ∀ c ∈ W, ∃ E A', RaySystem c σ θ E A' ∧ ∀ i j, A' i = A' j ↔ A i = A j := by
  obtain ⟨W, Y, h1, h2, h3, h4, h5, h6, h7⟩ := exists_domain_of_raySystem hc hθ hp hper hl hrep hcA htwo
  exact ⟨W, Y, h2, h3, h4, h5, h6, raySystemFamily h1 h7, h7⟩

end

end MLC.Quadratic
