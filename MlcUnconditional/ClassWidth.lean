import MlcUnconditional.SurfaceCores
import MlcUnconditional.PairWidth

/-!
# The width of a class of arcs in the surface and in its cover

For stages 4 and 7 of `docs/plans/bounded_satellites.md`. No code of Kurik, no result of Jaswal.

Let `P` be a covering of a surface by the upper half plane with marked intervals (`MarkedCover`), and `L`, `L'` two of them.

* `pairArcs L L'`: the arcs in the half plane between `L` and `L'`; `width_pairArcs_le`.
* **`MarkedCover.width_pairArcs_le_image`**: the width of `pairArcs L L'` is at most the width of the images of the half circles in the core, plus the absolute constant `classError = log 768 / π + 8 π`.

So the width of a class does not grow by more than this constant when the class is lifted to a covering of the surface: the pair of intervals stays the same.

Not proved here: the other inequality, that a family of arcs of the class in the surface is not wider than `pairArcs L L'`. For simple arcs one pushes metrics forward. In our definition of the width an arc is a set, so an arc that runs twice through one piece of its trace is counted once there, and this case has to be excluded.
-/

open Set Metric MeasureTheory
open scoped ENNReal Real

namespace MLC.Waves

noncomputable section

/-- The arcs in the half plane between two intervals. -/
def pairArcs (L L' : Seg) : Set (Set ℂ) := {T | T ⊆ upper ∧ ∃ x ∈ Icc L.a L.b, ∃ y ∈ Icc L'.a L'.b, (x : ℂ) ∈ closure T ∧ (y : ℂ) ∈ closure T}

/-- The absolute constant. -/
def classError : ℝ := Real.log 768 / π + 8 * π

theorem width_pairArcs_le {L L' : Seg} (h : L.Left L') : width (pairArcs L L') ≤ ENNReal.ofReal (Real.log (4 + 8 * min (L.b - L.a) (L'.b - L'.a) / (L'.a - L.b)) / π + 8 * π) := by
  have hg : 0 < L'.a - L.b := sub_pos.2 h
  set g := L'.a - L.b with hg'
  set m := min (L.b - L.a) (L'.b - L'.a) with hm
  have hm0 : 0 < m := lt_min (sub_pos.2 L.lt) (sub_pos.2 L'.lt)
  set u := (L.b + L'.a) / 2 with hu
  have e1 : L.b = u - g / 2 := by rw [hu, hg']; ring
  have e2 : L'.a = u + g / 2 := by rw [hu, hg']; ring
  have h1 := width_pair_le_zero (half_pos hg) (show g / 2 ≤ g / 2 + m by linarith)
  have e3 : 4 * (g / 2 + m) / (g / 2) = 4 + 8 * m / g := by field_simp; ring
  rw [e3] at h1
  refine le_trans ?_ h1
  rw [← width_eq_of_conformal (𝒯 := pairArcs L L') isOpen_univ (f := fun z => z - u) (by fun_prop) (sub_left_injective (b := (u : ℂ))).injOn fun T _ => subset_univ T]
  refine width_mono ?_
  rintro _ ⟨T, ⟨hT, x, hx, y, hy, hxT, hyT⟩, rfl⟩
  have hc : Continuous fun z : ℂ => z - u := by fun_prop
  refine ⟨?_, x - u, y - u, ?_, ?_, by linarith [hx.2], by linarith [hy.1], ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    have h2 : 0 < z.im := hT hz
    change 0 < (z - u : ℂ).im
    simpa using h2
  · push_cast; exact image_closure_subset_closure_image hc (mem_image_of_mem _ hxT)
  · push_cast; exact image_closure_subset_closure_image hc (mem_image_of_mem _ hyT)
  · rcases min_choice (L.b - L.a) (L'.b - L'.a) with h3 | h3
    · left; rw [← hm] at h3; linarith [hx.1]
    · right; rw [← hm] at h3; linarith [hy.2]

/-- **The width of a class in the cover is at most its width in the surface, plus an absolute constant.** -/
theorem MarkedCover.width_pairArcs_le_image {P : ℂ → ℂ} {𝓛 : Set Seg} {L L' : Seg} (hP : MarkedCover P 𝓛) (hL : L ∈ 𝓛) (hL' : L' ∈ 𝓛) (hLL : L.Left L') :
    width (pairArcs L L') ≤ width ((fun T => P '' T) '' (halfCircle ((L.b + L'.a) / 2) '' radii 1 L L')) + ENNReal.ofReal classError := by
  have hg : 0 < L'.a - L.b := sub_pos.2 hLL
  refine (width_pairArcs_le hLL).trans ?_
  have hpi := Real.pi_pos
  have h768 : 0 ≤ Real.log 768 := Real.log_nonneg (by norm_num)
  set g := L'.a - L.b with hg'
  set m := min (L.b - L.a) (L'.b - L'.a) with hm
  have hm0 : 0 < m := lt_min (sub_pos.2 L.lt) (sub_pos.2 L'.lt)
  rcases le_or_gt m (64 * g) with h1 | h1
  · -- the class is narrow
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
    have h2 : 8 * m / g ≤ 512 := by rw [div_le_iff₀ hg]; linarith
    have h3 : Real.log (4 + 8 * m / g) ≤ Real.log 768 := Real.log_le_log (by positivity) (by linarith)
    rw [classError]
    gcongr
  · have h2 := hP.le_width le_rfl hL hL' hLL (by simpa only [one_pow, mul_one] using h1)
    simp only [one_pow, mul_one] at h2
    refine le_trans ?_ (add_le_add_left h2 _)
    have h3 : 0 ≤ Real.log (m / (64 * g)) := Real.log_nonneg ((one_le_div (by positivity)).2 h1.le)
    rw [← ENNReal.ofReal_add (by positivity) (by rw [classError]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : 4 + 8 * m / g ≤ m / (64 * g) * 768 := by
      have h5 : 1 ≤ m / g := by rw [one_le_div hg]; linarith
      have h6 : m / (64 * g) * 768 = 12 * (m / g) := by field_simp; ring
      have h7 : 8 * m / g = 8 * (m / g) := by ring
      rw [h6, h7]; linarith
    have h5 : Real.log (4 + 8 * m / g) ≤ Real.log (m / (64 * g)) + Real.log 768 := by
      rw [← Real.log_mul (by positivity) (by norm_num)]
      exact Real.log_le_log (by positivity) h4
    rw [classError]
    have h6 : Real.log (4 + 8 * m / g) / π ≤ (Real.log (m / (64 * g)) + Real.log 768) / π := by gcongr
    rw [add_div] at h6
    linarith

end

end MLC.Waves
