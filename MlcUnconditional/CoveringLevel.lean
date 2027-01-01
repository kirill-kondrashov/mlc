import Mathlib

/-!
# The outer boundary of a superlevel set

For the second step to the Covering Lemma of Kahn and Lyubich (`docs/plans/covering_lemma.md`). This file imports only Mathlib.

Let `u` be continuous and `u ≤ t` off the upper half plane, let `G` be a component of `{t < u}`, and let `O` be the component of the complement of `G` that contains the lower half plane.

* `isClosed_outer`, `lower_subset_outer`, `mem_closure_of_boundary`: `O` is closed, contains the closed lower half plane, and its boundary is in the closure of `G`.
* `eq_of_boundary`: `u = t` at the points of the closure of `G` that are not in `G`.
* **`exists_level_on_sphere`**: let a disc of radius `r < R` about a point of height `> R` contain a point of `O` in the closure of `G`, and let `G` not be in the disc. Then `u = t` at some point of the circle.

This has the role of the regular level curves in the paper of K. Drach (arXiv:2611.17326).
-/

open Set Metric Topology Filter

namespace MLC.Covering

/-- The component of `{t < u}` at `x₀`. -/
noncomputable def inner (u : ℂ → ℝ) (t : ℝ) (x₀ : ℂ) : Set ℂ := connectedComponentIn {z | t < u z} x₀

/-- The component of the complement of `G` at `0`. -/
noncomputable def outer (G : Set ℂ) : Set ℂ := connectedComponentIn Gᶜ 0

section general
variable {X : Type*} [TopologicalSpace X]

/-- A component of a closed set is closed. -/
lemma isClosed_connectedComponentIn_of_isClosed {F : Set X} (hF : IsClosed F) (x : X) : IsClosed (connectedComponentIn F x) := by
  by_cases hx : x ∈ F
  · refine isClosed_of_closure_subset ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hx)) (closure_minimal (connectedComponentIn_subset _ _) hF)
  · rw [connectedComponentIn_eq_empty hx]; exact isClosed_empty

/-- A preconnected set that meets an open set and its complement has a point of the closure of the open set outside of it. -/
lemma exists_mem_closure_sdiff {S G : Set X} (hS : IsPreconnected S) (hG : IsOpen G) (h1 : (S ∩ G).Nonempty) (h2 : (S ∩ Gᶜ).Nonempty) : ∃ z ∈ S, z ∈ closure G ∧ z ∉ G := by
  by_contra! h
  obtain ⟨a, ha, haG⟩ := h1
  obtain ⟨b, hb, hbG⟩ := h2
  obtain ⟨c, -, hc1, hc2⟩ := hS G (closure G)ᶜ hG isClosed_closure.isOpen_compl (fun z hz => by
    by_cases hzc : z ∈ closure G
    · exact .inl (h z hz hzc)
    · exact .inr hzc) ⟨a, ha, haG⟩ ⟨b, hb, fun hbc => hbG (h b hb hbc)⟩
  exact hc2 (subset_closure hc1)
end general

variable {u : ℂ → ℝ} {t : ℝ} {x₀ : ℂ}

lemma isOpen_inner (hu : Continuous u) : IsOpen (inner u t x₀) := (isOpen_lt continuous_const hu).connectedComponentIn

lemma inner_subset : inner u t x₀ ⊆ {z | t < u z} := connectedComponentIn_subset _ _

lemma subset_inner {Λ : Set ℂ} (hΛ : IsPreconnected Λ) (h0 : x₀ ∈ Λ) (h : ∀ z ∈ Λ, t < u z) : Λ ⊆ inner u t x₀ := hΛ.subset_connectedComponentIn h0 h

lemma eq_of_boundary (hu : Continuous u) (h0 : t < u x₀) {p : ℂ} (h1 : p ∈ closure (inner u t x₀)) (h2 : p ∉ inner u t x₀) : u p = t := by
  have h3 : t ≤ u p := closure_minimal (fun z hz => le_of_lt (show t < u z from inner_subset hz)) (isClosed_le continuous_const hu) h1
  refine (h3.eq_or_lt.resolve_right fun h4 => h2 ?_).symm
  have h5 : IsPreconnected (insert p (inner u t x₀)) := isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _) (insert_subset h1 subset_closure)
  exact h5.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn h0)) (insert_subset h4 inner_subset) (mem_insert _ _)

lemma isClosed_outer {G : Set ℂ} (hG : IsOpen G) : IsClosed (outer G) := isClosed_connectedComponentIn_of_isClosed hG.isClosed_compl _

lemma outer_subset {G : Set ℂ} : outer G ⊆ Gᶜ := connectedComponentIn_subset _ _

lemma lower_subset_outer {G : Set ℂ} (hG : G ⊆ {z | 0 < z.im}) : {z : ℂ | z.im ≤ 0} ⊆ outer G := by
  have h1 : Convex ℝ {z : ℂ | z.im ≤ 0} := convex_halfSpace_im_le 0
  exact h1.isPreconnected.subset_connectedComponentIn (by simp) fun z hz hzG => absurd (show 0 < z.im from hG hzG) (not_lt.2 hz)

/-- The boundary of `O` is in the closure of `G`. -/
lemma mem_closure_of_boundary {G : Set ℂ} {p : ℂ} (hp : p ∈ outer G) (h : p ∈ closure (outer G)ᶜ) : p ∈ closure G := by
  by_contra hpG
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl p hpG
  have h1 : ball p ε ⊆ Gᶜ := hb.trans (compl_subset_compl.2 subset_closure)
  have h2 : ball p ε ⊆ outer G := by
    have h3 : connectedComponentIn Gᶜ 0 = connectedComponentIn Gᶜ p := connectedComponentIn_eq hp
    unfold outer; rw [h3]
    exact (convex_ball p ε).isPreconnected.subset_connectedComponentIn (mem_ball_self hε) h1
  obtain ⟨q, hq, hd⟩ := Metric.mem_closure_iff.1 h ε hε
  exact hq (h2 (by rw [mem_ball, dist_comm]; exact hd))

/-- A preconnected set with a point in the open disc and a point not in it meets the circle. -/
lemma exists_mem_sphere {S : Set ℂ} (hS : IsPreconnected S) {x a b : ℂ} {r : ℝ} (ha : a ∈ S) (hb : b ∈ S) (h1 : dist a x ≤ r) (h2 : r ≤ dist b x) : ∃ z ∈ S, dist z x = r := by
  obtain ⟨z, hz, e⟩ := hS.intermediate_value ha hb (f := fun z => dist z x) (by fun_prop) ⟨h1, h2⟩
  exact ⟨z, hz, e⟩

/-- **The level on a circle.** -/
theorem exists_level_on_sphere (hu : Continuous u) (h0 : t < u x₀) (hG : inner u t x₀ ⊆ {z | 0 < z.im}) {x p : ℂ} {r R : ℝ} (hr : r < R) (hR : R < x.im) (hp : p ∈ outer (inner u t x₀))
    (hpc : p ∈ closure (inner u t x₀)) (hpr : dist p x < r) (hGR : ¬ inner u t x₀ ⊆ ball x R) : ∃ z, dist z x = r ∧ u z = t := by
  set G := inner u t x₀ with hGdef
  have hS : IsPreconnected (sphere x r) := isPreconnected_sphere (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) x r
  -- the circle meets `O`
  obtain ⟨a, ha, har⟩ := exists_mem_sphere (S := outer G) (x := x) (r := r) isPreconnected_connectedComponentIn hp (lower_subset_outer hG (show ((x.re : ℂ)).im ≤ 0 by simp)) hpr.le (by
    have h1 := Complex.abs_im_le_norm ((x.re : ℂ) - x)
    rw [← dist_eq_norm] at h1
    have h2 : ((x.re : ℂ) - x).im = -x.im := by simp
    rw [h2, abs_neg] at h1
    have := le_abs_self x.im
    linarith)
  -- the circle meets `G`
  obtain ⟨g, hg, hgr⟩ : ∃ g ∈ G, dist g x < r := by
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 hpc (r - dist p x) (by linarith)
    exact ⟨g, hg, by have := dist_triangle_left g x p; linarith⟩
  obtain ⟨g', hg', hgR⟩ := not_subset.1 hGR
  rw [mem_ball, not_lt] at hgR
  obtain ⟨b, hb, hbr⟩ := exists_mem_sphere (S := G) (x := x) (r := r) isPreconnected_connectedComponentIn hg hg' hgr.le (hr.le.trans hgR)
  obtain ⟨z, hz, hz1, hz2⟩ := exists_mem_closure_sdiff hS (isOpen_inner (t := t) (x₀ := x₀) hu) ⟨b, hbr, hb⟩ ⟨a, har, outer_subset ha⟩
  exact ⟨z, hz, eq_of_boundary hu h0 hz1 hz2⟩

end MLC.Covering
