import MlcUnconditional.BalancedPoints

/-!
# Cuts along shortest segments

For stage 4 of `docs/plans/bounded_satellites.md`, the third way of `docs/plans/literature_gaps.md`. No code of Kurik, no result of Jaswal, no hyperbolic geometry.

Let `A`, `B` be two closed sets (two groups of holes of a plane domain), and let `[a, b]`, `a ∈ A`, `b ∈ B`, be a segment that realizes their distance `δ`.

* `infDist_segment`: a point of the segment has its distance to `A` at `a`, and to `B` at `b`; so discs around it are free of both sets.
* **`width_through_cut_le`**: the arcs that come to `A` and to `B` and meet the segment have width at most `8 π`.
* **`width_twice_le`**: the arcs that meet the segment, and that also come to a set at the distance at least `κ δ` from it, have width at most `π ((1 / 2 + κ) / κ) ^ 2`.
* `exists_shortest`: such a segment exists, if one of the sets is compact.
-/

open Set Filter Topology Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

noncomputable section

variable {A B : Set ℂ} {a b : ℂ}

/-- A shortest segment between two closed sets. -/
theorem exists_shortest (hA : IsCompact A) (hAne : A.Nonempty) (hB : IsClosed B) (hBne : B.Nonempty) : ∃ a ∈ A, ∃ b ∈ B, ∀ x ∈ A, ∀ y ∈ B, dist a b ≤ dist x y := by
  obtain ⟨a, ha, hmin⟩ := hA.exists_isMinOn hAne (continuous_infDist_pt B).continuousOn
  obtain ⟨b, hb, hab⟩ := hB.exists_infDist_eq_dist hBne a
  refine ⟨a, ha, b, hb, fun x hx y hy => ?_⟩
  rw [← hab]
  exact (show infDist a B ≤ infDist x B from hmin hx).trans (infDist_le_dist_of_mem hy)

/-- On a shortest segment the distance to each set is the distance to the end in it. -/
lemma dist_le_of_mem_segment (hb : b ∈ B) (h : ∀ x ∈ A, ∀ y ∈ B, dist a b ≤ dist x y) {w : ℂ} (hw : w ∈ segment ℝ a b) : ∀ x ∈ A, dist w a ≤ dist w x := fun x hx => by
  have h1 := dist_add_dist_of_mem_segment hw
  have h2 := h x hx b hb
  linarith [dist_triangle x w b, dist_comm x w, dist_comm a w]

theorem infDist_segment (ha : a ∈ A) (hb : b ∈ B) (h : ∀ x ∈ A, ∀ y ∈ B, dist a b ≤ dist x y) {w : ℂ} (hw : w ∈ segment ℝ a b) : infDist w A = dist w a ∧ infDist w B = dist w b := by
  refine ⟨le_antisymm (infDist_le_dist_of_mem ha) ((le_infDist ⟨a, ha⟩).2 fun x hx => dist_le_of_mem_segment hb h hw x hx), le_antisymm (infDist_le_dist_of_mem hb) ((le_infDist ⟨b, hb⟩).2 fun y hy => ?_)⟩
  exact dist_le_of_mem_segment (A := B) (B := A) ha (fun x hx y hy => by rw [dist_comm b a, dist_comm x y]; exact h y hy x hx) (segment_symm ℝ a b ▸ hw) y hy

lemma segment_subset_ball : segment ℝ a b ⊆ closedBall (midpoint ℝ a b) (dist a b / 2) := fun w hw => by
  have h1 : dist a (midpoint ℝ a b) = dist a b / 2 := by rw [dist_left_midpoint]; norm_num; ring
  have h2 : dist b (midpoint ℝ a b) = dist a b / 2 := by rw [dist_right_midpoint]; norm_num; ring
  exact (convex_closedBall (midpoint ℝ a b) (dist a b / 2)).segment_subset (mem_closedBall.2 h1.le) (mem_closedBall.2 h2.le) hw

/-- **Arcs through a cut.** The arcs that come to both sets and meet the shortest segment between them have width at most `8 π`. -/
theorem width_through_cut_le {G : Set ℂ} (ha : a ∈ A) (hb : b ∈ B) (h : ∀ x ∈ A, ∀ y ∈ B, dist a b ≤ dist x y) (hab : a ≠ b) :
    width {T | T ∈ joining G A B ∧ (closure T ∩ segment ℝ a b).Nonempty} ≤ ENNReal.ofReal (8 * π) := by
  set δ := dist a b with hδ
  have hδ0 : 0 < δ := dist_pos.2 hab
  have key : ∀ (C : Set ℂ) (c : ℂ), c ∈ C → (∀ w ∈ segment ℝ a b, ∀ x ∈ C, dist w c ≤ dist w x) → width (joining G C {w | w ∈ segment ℝ a b ∧ δ / 2 ≤ dist w c}) ≤ ENNReal.ofReal (4 * π) := by
    intro C c _ hC
    refine (width_joining_le (J := {w | w ∈ segment ℝ a b ∧ δ / 2 ≤ dist w c}) (m := midpoint ℝ a b) (r := δ / 2) (g := δ / 2) (half_pos hδ0) (fun w (hw : w ∈ segment ℝ a b ∧ δ / 2 ≤ dist w c) => segment_subset_ball hw.1) fun x hx w hw => ?_).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    · rw [dist_comm]; exact hw.2.trans (hC w hw.1 x hx)
    · have : δ / 2 ≠ 0 := (half_pos hδ0).ne'
      field_simp; ring
  have h1 := key A a ha fun w hw x hx => dist_le_of_mem_segment hb h hw x hx
  have h2 := key B b hb fun w hw x hx => dist_le_of_mem_segment (A := B) (B := A) ha (fun x hx y hy => by rw [dist_comm b a, dist_comm x y]; exact h y hy x hx) (segment_symm ℝ a b ▸ hw) x hx
  refine (width_mono (fun T hT => ?_)).trans ((width_union_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
  · obtain ⟨⟨t1, t2, t3⟩, w, hw, hws⟩ := hT
    have h3 := dist_add_dist_of_mem_segment hws
    rcases le_total (δ / 2) (dist w a) with h4 | h4
    · exact .inl ⟨t1, t2, w, hw, hws, h4⟩
    · exact .inr ⟨t1, t3, w, hw, hws, by rw [dist_comm a w] at h3; linarith⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Arcs that meet a segment and come to a set at a definite distance from it. -/
theorem width_twice_le {G C : Set ℂ} {κ : ℝ} (hκ : 0 < κ) (hab : a ≠ b) (hC : ∀ x ∈ C, ∀ w ∈ segment ℝ a b, κ * dist a b ≤ dist x w) : width (joining G C (segment ℝ a b)) ≤ ENNReal.ofReal (π * ((1 / 2 + κ) / κ) ^ 2) := by
  have hδ0 : 0 < dist a b := dist_pos.2 hab
  refine (width_joining_le (m := midpoint ℝ a b) (r := dist a b / 2) (g := κ * dist a b) (by positivity) segment_subset_ball hC).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  congr 2
  field_simp

/-- A point of a segment other than its first end gives the second end on its ray. -/
lemma exists_ray {u x w : ℂ} (h : w ∈ segment ℝ u x) (hne : w ≠ u) : ∃ l : ℝ, 1 ≤ l ∧ x = u + l * (w - u) := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  have ht : 0 < t := lt_of_le_of_ne h0 fun e => hne (by rw [← e]; simp)
  refine ⟨t⁻¹, (one_le_inv₀ ht).2 h1, ?_⟩
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Complex.real_smul, add_sub_cancel_left, Complex.ofReal_inv]
  field_simp; ring

/-- Distances on a ray. -/
lemma dist_ray (u v : ℂ) (l l' : ℝ) : dist (u + l * v) (u + l' * v) = |l - l'| * ‖v‖ := by
  rw [dist_eq_norm, show u + l * v - (u + l' * v) = ((l - l' : ℝ) : ℂ) * v by push_cast; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]

/-- Two points on rays through `w` from `u`, at the same distance from `w`, the second not nearer to `u`, are equal. -/
lemma eq_of_dist_eq {u x y w : ℂ} (h : w ∈ segment ℝ u x) (hne : w ≠ u) (e : dist w x = dist w y) (hle : dist u x ≤ dist u y) : x = y := by
  have r1 := dist_add_dist_of_mem_segment h
  have r2 : dist u w + dist w y = dist u y := le_antisymm (by rw [← e, r1]; exact hle) (dist_triangle u w y)
  have h' : w ∈ segment ℝ u y := by rw [mem_segment_iff_wbtw]; exact dist_add_dist_eq_iff.1 r2
  obtain ⟨l, hl, rfl⟩ := exists_ray h hne
  obtain ⟨l', hl', rfl⟩ := exists_ray h' hne
  have hv : 0 < ‖w - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hw : w = u + (1 : ℝ) * (w - u) := by push_cast; ring
  have e1 : dist w (u + l * (w - u)) = (l - 1) * ‖w - u‖ := by
    conv_lhs => rw [show dist w (u + l * (w - u)) = dist (u + (1 : ℝ) * (w - u)) (u + l * (w - u)) by rw [← hw]]
    rw [dist_ray, abs_sub_comm, abs_of_nonneg (by linarith)]
  have e2 : dist w (u + l' * (w - u)) = (l' - 1) * ‖w - u‖ := by
    conv_lhs => rw [show dist w (u + l' * (w - u)) = dist (u + (1 : ℝ) * (w - u)) (u + l' * (w - u)) by rw [← hw]]
    rw [dist_ray, abs_sub_comm, abs_of_nonneg (by linarith)]
  rw [e1, e2] at e
  have := mul_right_cancel₀ hv.ne' e
  rw [show l = l' by linarith]

/-- Two points on one ray from `u` are at a distance less than the larger of their distances from `u`. -/
lemma dist_lt_max {u x y w : ℂ} (hx : w ∈ segment ℝ u x) (hy : w ∈ segment ℝ u y) (hne : w ≠ u) : dist x y < dist u x ∨ dist x y < dist u y := by
  obtain ⟨l, hl, rfl⟩ := exists_ray hx hne
  obtain ⟨l', hl', rfl⟩ := exists_ray hy hne
  have hv : 0 < ‖w - u‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have e : ∀ l : ℝ, 1 ≤ l → dist u (u + l * (w - u)) = l * ‖w - u‖ := fun l hl => by
    have := dist_ray u (w - u) 0 l
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_sub, abs_neg] at this
    rw [this, abs_of_nonneg (by linarith)]
  rw [dist_ray, e l hl, e l' hl']
  rcases le_total l l' with h | h
  · right; rw [abs_of_nonpos (by linarith)]; exact mul_lt_mul_of_pos_right (by linarith) hv
  · left; rw [abs_of_nonneg (by linarith)]; exact mul_lt_mul_of_pos_right (by linarith) hv

/-- **Two cuts of a tree meet only at a common end.** `[a, b]` is shortest between `X` and `Y`, `[c, d]` between `X'` and `Y'`, as when the holes are joined one after another: `X ⊆ X'`, `Y' ⊆ Y`, `X' ⊆ X ∪ Y`, and `b ∈ X'`. -/
theorem cuts_meet_at_end {X X' Y Y' : Set ℂ} {c d : ℂ} (hX : X ⊆ X') (hY : Y' ⊆ Y) (hsplit : X' ⊆ X ∪ Y) (ha : a ∈ X) (hbY : b ∈ Y) (hbX : b ∈ X') (hc : c ∈ X') (hd : d ∈ Y') (hab : a ≠ b) (hcd : c ≠ d)
    (h1 : ∀ x ∈ X, ∀ y ∈ Y, dist a b ≤ dist x y) (h2 : ∀ x ∈ X', ∀ y ∈ Y', dist c d ≤ dist x y) {w : ℂ} (hw1 : w ∈ segment ℝ a b) (hw2 : w ∈ segment ℝ c d) : w = c ∧ (w = a ∨ w = b) := by
  have p1 : 0 < dist a b := dist_pos.2 hab
  have p2 : 0 < dist c d := dist_pos.2 hcd
  have q1 : dist w c ≤ dist w a := dist_le_of_mem_segment hd h2 hw2 a (hX ha)
  have q2 : dist w c ≤ dist w b := dist_le_of_mem_segment hd h2 hw2 b hbX
  have q3 : dist a b ≤ dist a d := h1 a ha d (hY hd)
  have q4 : dist c d ≤ dist a d := h2 a (hX ha) d hd
  have q5 : dist c d ≤ dist b d := h2 b hbX d hd
  rcases hsplit hc with hcX | hcY
  · have q6 : dist w a ≤ dist w c := dist_le_of_mem_segment hbY h1 hw1 c hcX
    have hwd : w ≠ d := fun e => by
      have r1 := dist_add_dist_of_mem_segment hw1
      rw [e] at r1
      have r2 : dist d b = 0 := by linarith [dist_nonneg (x := d) (y := b)]
      rw [dist_comm b d, r2] at q5; linarith
    have hca : c = a := eq_of_dist_eq (segment_symm ℝ c d ▸ hw2) hwd (le_antisymm q1 q6) (by rw [dist_comm d c, dist_comm d a]; exact q4)
    rw [hca] at hw2 q5 ⊢
    by_cases hwa : w = a
    · exact ⟨hwa, .inl hwa⟩
    · exfalso
      rcases dist_lt_max hw1 hw2 hwa with h | h
      · have q7 := h1 a ha d (hY hd)
        rcases dist_lt_max hw2 hw1 hwa with h' | h'
        · rw [dist_comm d b] at h'; linarith
        · -- both on the ray: the farther one is at least twice as far
          obtain ⟨l, hl, e1⟩ := exists_ray hw1 hwa
          obtain ⟨l', hl', e2⟩ := exists_ray hw2 hwa
          have hv : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hwa)
          have d1 : dist a b = l * ‖w - a‖ := by
            have := dist_ray a (w - a) 0 l
            simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_sub, abs_neg] at this
            rw [e1, this, abs_of_nonneg (by linarith)]
          have d2 : dist a d = l' * ‖w - a‖ := by
            have := dist_ray a (w - a) 0 l'
            simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_sub, abs_neg] at this
            rw [e2, this, abs_of_nonneg (by linarith)]
          have d3 : dist b d = |l - l'| * ‖w - a‖ := by
            conv_lhs => rw [e1, e2]
            exact dist_ray _ _ _ _
          rw [d1, d2] at q7
          rw [d2, d3] at q5
          have t1 := le_of_mul_le_mul_right q7 hv
          have t2 := le_of_mul_le_mul_right q5 hv
          rw [abs_of_nonpos (by linarith)] at t2
          linarith
      · linarith
  · have q6 : dist w b ≤ dist w c := dist_le_of_mem_segment (A := Y) (B := X) ha (fun x hx y hy => by rw [dist_comm b a, dist_comm x y]; exact h1 y hy x hx) (segment_symm ℝ a b ▸ hw1) c hcY
    have q7 : dist a b ≤ dist a c := h1 a ha c hcY
    have hwa : w ≠ a := fun e => by
      rw [e, dist_self] at q1
      have : dist a c = 0 := le_antisymm q1 dist_nonneg
      linarith
    have hbc : b = c := eq_of_dist_eq hw1 hwa (le_antisymm q6 q2) q7
    rw [← hbc] at hw2 q4 ⊢
    by_cases hwb : w = b
    · exact ⟨hwb, .inr hwb⟩
    · exfalso
      rcases dist_lt_max (segment_symm ℝ a b ▸ hw1) hw2 hwb with h | h
      · rw [dist_comm b a] at h; linarith
      · linarith

end

end MLC.Waves
