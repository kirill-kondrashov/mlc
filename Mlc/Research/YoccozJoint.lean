import Mlc.Research.GraphFamily

/-!
# The stars at `α` are a family of graphs

* `Star.eventually_not_mem_graph`: the star is closed jointly in the parameter and the point.
* **`starFamily`**: over the parameters with a star the graphs `Γ_c` are a `GraphFamily`. So the pieces move locally constantly with the parameter:
* `Star.eventually_mem_jointDom`, `Star.eventually_mem_piece`, `Star.value_mem_piece`, **`Star.eventually_not_mem_piece`**, all from `GraphFamily.lean`.

Part of `docs/plans/yoccoz_theorem.md`, step Y3.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c c₀ α : ℂ} {a ρ : ℝ} {p : ℕ} {E : ℕ → ℝ → ℂ}

/-- **The set `𝒯_n`** of the parameters with a point of the domain of depth `n`. -/
def jointDom (a : ℝ) (p : ℕ) (ρ : ℝ) (n : ℕ) : Set (ℂ × ℂ) :=
  {q | green_function q.1 ((fc q.1)^[n] q.2) < ρ ∧ (fc q.1)^[n] q.2 ∉ alphaGraph a p q.1}

/-- The piece of depth `n` of `f_c` at `z`. -/
def jointPiece (a : ℝ) (p : ℕ) (ρ : ℝ) (n : ℕ) (c z : ℂ) : Set ℂ := connectedComponentIn {w | (c, w) ∈ jointDom a p ρ n} z

namespace Star

/-- **The graph is closed jointly in the parameter and the point.** -/
theorem eventually_not_mem_graph (h : Star c₀ a p E α) (hp : 1 ≤ p) {z₀ : ℂ} (hz : z₀ ∉ alphaGraph a p c₀) :
    ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), q.2 ∉ alphaGraph a p q.1 := by
  have hcl := h.isClosed_starSet hp
  rw [h.graph_eq] at hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl z₀ hz
  set S := Real.exp (green_function c₀ z₀ + 1) with hS
  have h1 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), green_function q.1 q.2 < green_function c₀ z₀ + 1 :=
    (continuous_green_joint.tendsto (c₀, z₀)).eventually (gt_mem_nhds (lt_add_one _))
  have h2 : ∀ᶠ q : ℂ × ℂ in 𝓝 (c₀, z₀), ‖q.2 - z₀‖ < δ / 2 := by
    have : Continuous fun q : ℂ × ℂ => ‖q.2 - z₀‖ := by fun_prop
    exact (this.tendsto (c₀, z₀)).eventually (gt_mem_nhds (by simpa using hδ))
  have h3 := (continuous_fst.tendsto (c₀, z₀)).eventually (h.stable hp (half_pos hδ) S)
  filter_upwards [h1, h2, h3] with ⟨c, z⟩ q1 q2 ⟨E', α', h', q3, q4⟩ hmem
  have key : ∀ w ∈ starSet E α, ‖z - w‖ < δ / 2 → False := fun w hw hd => by
    refine hball ?_ hw
    rw [mem_ball, dist_eq_norm, show w - z₀ = -(z - w) + (z - z₀) by ring]
    exact (norm_add_le _ _).trans_lt (by rw [norm_neg]; linarith)
  have hmem : z ∈ alphaGraph a p c := hmem
  rw [h'.graph_eq] at hmem
  rcases hmem with rfl | ⟨i, s, hs, rfl⟩
  · exact key α (Or.inl rfl) q3
  · refine key (E i s) (Or.inr ⟨i, s, hs, rfl⟩) (q4 i s hs ?_)
    have q1 : green_function c (E' i s) < green_function c₀ z₀ + 1 := q1
    rw [h'.green i hs] at q1
    exact ((Real.log_lt_iff_lt_exp (by linarith)).1 q1).le

lemma eventually_star (h : Star c₀ a p E α) (hp : 1 ≤ p) : ∀ᶠ c in 𝓝 c₀, ∃ E α, Star c a p E α := by
  filter_upwards [h.stable hp one_pos 1] with c hc
  obtain ⟨E', α', h', -⟩ := hc
  exact ⟨E', α', h'⟩

end Star

/-- **The stars are a family of graphs.** -/
theorem starFamily (a : ℝ) (hp : 1 ≤ p) : GraphFamily {c | ∃ E α, Star c a p E α} (alphaGraph a p) (StarAngle a) where
  isOpen := isOpen_iff_mem_nhds.2 fun _ ⟨_, _, h⟩ => h.eventually_star hp
  closed := fun _ ⟨_, _, h⟩ => by rw [h.graph_eq]; exact h.isClosed_starSet hp
  inv := fun _ ⟨_, _, h⟩ => by rw [h.graph_eq]; exact h.inv_starSet
  joint := fun _ ⟨_, _, h⟩ _ hz => h.eventually_not_mem_graph hp hz
  ray := fun _ ⟨_, _, h⟩ _ _ hs => h.dynRay_mem_graph hs
  point := fun _ ⟨_, _, h⟩ _ hρ hG _ hy => h.exists_ray_point hp hρ hG hy
  same := fun c ⟨_, _, h⟩ c' ⟨_, _, h'⟩ ρ hρ φ φ' s s' hφ hφ' hs ht hsρ hs' ht' hsρ' hm => by
    rcases sector_dichotomy hφ hφ' with ⟨k, hk⟩ | H
    · have h1 := h'.sector_piece hp hρ hk ht hsρ ht' hsρ'
      rwa [dynRay_add_int c' φ' k ((eG_pos c').trans ht')] at h1
    · exact (H c _ _ h hp ρ hρ s s' hs hs' hm).elim

namespace Star

/-- **`𝒯_n` is open** at the parameters with a star. -/
theorem eventually_mem_jointDom (h : Star c₀ a p E α) (hp : 1 ≤ p) {n : ℕ} {z₀ : ℂ} (hz : (c₀, z₀) ∈ jointDom a p ρ n) :
    ∀ᶠ q in 𝓝 (c₀, z₀), q ∈ jointDom a p ρ n := (starFamily a hp).mem_famDom_eventually ⟨E, α, h⟩ hz

/-- **Two points of one piece stay in one piece.** -/
theorem eventually_mem_piece (h : Star c₀ a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) {n : ℕ} {y z : ℂ} (hz : z ∈ jointPiece a p ρ n c₀ y) :
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), q.2.2 ∈ jointPiece a p ρ n q.1 q.2.1 := (starFamily a hp).mem_piece_eventually ⟨E, α, h⟩ hρ hz

lemma mem_of_succ (h : Star c a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) {n : ℕ} {z : ℂ} (hz : (c, z) ∈ jointDom a p ρ (n + 1)) :
    (c, z) ∈ jointDom a p ρ n := (h.base hp hρ).domain_succ_subset n hz

/-- **Two points of different pieces stay in different pieces.** -/
theorem eventually_not_mem_piece {E : ℕ → ℝ → ℂ} (h : Star c₀ a p E α) (hp : 1 ≤ p) (hρ : 0 < ρ) {n : ℕ} (hcn : (c₀, c₀) ∈ jointDom a p ρ n) {y z : ℂ}
    (hy : (c₀, y) ∈ jointDom a p ρ n) (hz : (c₀, z) ∈ jointDom a p ρ n) (hn : z ∉ jointPiece a p ρ n c₀ y) :
    ∀ᶠ q : ℂ × ℂ × ℂ in 𝓝 (c₀, y, z), q.2.2 ∉ jointPiece a p ρ n q.1 q.2.1 := (starFamily a hp).not_mem_piece_eventually ⟨E, α, h⟩ hρ hcn hy hz hn

end Star

end

end MLC.Quadratic
