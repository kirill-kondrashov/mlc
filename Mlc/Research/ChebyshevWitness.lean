import Mlc.Research.VirtualShrinking
import Mathlib.Topology.Instances.CantorSet

/-!
# The refutation of the virtual Julia nest form holds at `c = -2`

`not_forall_virtualJuliaNest_separation` (`VirtualShrinking.lean`) has the hypotheses that the filled
Julia set of `c` has empty interior and contains a Cantor set. Both are classical for the Julia sets
of a polynomial without attracting or parabolic cycles and Siegel disks, and neither is formalized in
general. This module checks them at the parameter `c = -2`, the Chebyshev map, where the filled Julia
set is the interval `[-2, 2]`, and so makes the refutation unconditional there
(`not_forall_virtualJuliaNest_separation_neg_two`).

* The orbit of `u + u⁻¹` under `f_{-2}` is `u^(2^n) + u^(-2^n)` (`neg_two_orbit_joukowski`), so for
  `‖u‖ > 1` it is unbounded (`neg_two_not_boundedOrbit_of_one_lt`). Every point of the plane is
  `u + u⁻¹` for some `u` with `‖u‖ ≥ 1`; the points of `K(-2)` have `‖u‖ = 1`
  (`neg_two_exists_unit_of_mem_K`), so `z = u + ū` is real and lies in `[-2, 2]`
  (`neg_two_im_eq_zero_of_mem_K`, `neg_two_abs_re_le_two_of_mem_K`), and the filled Julia set has no
  interior (`neg_two_interior_K`).
* A real point of `[-2, 2]` has a bounded orbit, because `x ↦ x² - 2` preserves the interval
  (`neg_two_ofReal_mem_K`); in particular `-2 ∈ M` (`neg_two_mem_mandelbrot`), and the filled Julia
  set is the interval `[-2, 2]` (`neg_two_K_eq`).
* The Cantor set of Mathlib, scaled to `[-2, 2]`, is the image of the Cantor space `ℕ → Bool` by a
  closed embedding into the plane (`cantorEmbedding`): it is compact, totally disconnected and has no
  isolated point.

The parameter `-2` is a Misiurewicz parameter (the critical orbit `0 ↦ -2 ↦ 2 ↦ 2` lands on the
repelling fixed point `2`), so a faithful dictionary classes it as `finite` and not as virtual: the
theorem shows that the refutation has parameters to apply to, and nothing about the virtual classes.
For a dictionary that assigned `-2` a virtual class and a degeneration bound, the earlier hull form of
the virtual transfer would fail there.
-/

namespace MLC.Research

open MLC.Quadratic Complex Topology Filter Set Metric

noncomputable section

/-- The Joukowski form of the orbit of `c = -2`: `f_{-2}(u + u⁻¹) = u² + u⁻²`. -/
theorem neg_two_orbit_joukowski {u : ℂ} (hu : u ≠ 0) (n : ℕ) :
    orbit (-2) (u + u⁻¹) n = u ^ (2 ^ n) + (u ^ (2 ^ n))⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [orbit_succ, ih]
    simp only [fc]
    have hv : u ^ (2 ^ n) ≠ 0 := pow_ne_zero _ hu
    rw [pow_succ 2 n, pow_mul]
    field_simp
    ring

/-- A point `u + u⁻¹` with `‖u‖ > 1` has an unbounded orbit under `f_{-2}`. -/
theorem neg_two_not_boundedOrbit_of_one_lt {u : ℂ} (hu : 1 < ‖u‖) :
    ¬ boundedOrbit (-2) (u + u⁻¹) := by
  have hu0 : u ≠ 0 := by
    intro h; rw [h, norm_zero] at hu; linarith
  rintro ⟨M, hM⟩
  obtain ⟨n, hn⟩ := exists_nat_gt ((M + 1) / (‖u‖ - 1))
  have h1 := hM n
  rw [neg_two_orbit_joukowski hu0] at h1
  set v := u ^ (2 ^ n) with hv
  have hvn : ‖v‖ = ‖u‖ ^ (2 ^ n) := by rw [hv, norm_pow]
  have hbern : 1 + (2 ^ n : ℕ) * (‖u‖ - 1) ≤ ‖u‖ ^ (2 ^ n) := by
    have := one_add_mul_le_pow (a := ‖u‖ - 1) (by linarith) (2 ^ n)
    simpa using this
  have hn2 : (n : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hpos : 0 < ‖u‖ - 1 := by linarith
  have hv1 : 1 ≤ ‖v‖ := by
    rw [hvn]; exact one_le_pow₀ hu.le
  have hinv : ‖v⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ hv1
  have hlow : ‖v‖ - 1 ≤ ‖v + v⁻¹‖ := by
    have := norm_sub_norm_le v (-v⁻¹)
    rw [norm_neg, sub_neg_eq_add] at this
    linarith
  have h3 : (M + 1) < n * (‖u‖ - 1) := by
    have := (div_lt_iff₀ hpos).1 hn
    linarith
  have h4 : (n : ℝ) * (‖u‖ - 1) ≤ ((2 ^ n : ℕ) : ℝ) * (‖u‖ - 1) :=
    mul_le_mul_of_nonneg_right hn2 hpos.le
  linarith

/-- Every point of the filled Julia set of `-2` is `u + ū` for a point `u` of the unit circle. -/
theorem neg_two_exists_unit_of_mem_K {z : ℂ} (hz : z ∈ K (-2)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ z = u + (starRingEnd ℂ) u := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4) (by norm_num : 0 < 2)
  set w : ℂ := (z + s) / 2 with hw
  have hww : w * ((z - s) / 2) = 1 := by
    rw [hw]; field_simp; linear_combination (-1 : ℂ) * hs
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hww
  have hw' : (z - s) / 2 = w⁻¹ := eq_inv_of_mul_eq_one_right hww
  have hzw : z = w + w⁻¹ := by
    rw [← hw', hw]; ring
  obtain ⟨u, hu1, hzu⟩ : ∃ u : ℂ, 1 ≤ ‖u‖ ∧ z = u + u⁻¹ := by
    by_cases h : 1 ≤ ‖w‖
    · exact ⟨w, h, hzw⟩
    · refine ⟨w⁻¹, ?_, by rw [hzw, inv_inv, add_comm]⟩
      rw [norm_inv]
      have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
      exact (one_le_inv₀ hnw).2 (not_le.1 h).le
  have hnorm : ‖u‖ = 1 := by
    refine le_antisymm (not_lt.1 fun h => ?_) hu1
    rw [hzu] at hz
    exact neg_two_not_boundedOrbit_of_one_lt h hz
  have hinv : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]; simp
  exact ⟨u, hnorm, by rw [hzu, hinv]⟩

/-- Every point of the filled Julia set of `-2` is real. -/
theorem neg_two_im_eq_zero_of_mem_K {z : ℂ} (hz : z ∈ K (-2)) : z.im = 0 := by
  obtain ⟨u, -, hzu⟩ := neg_two_exists_unit_of_mem_K hz
  rw [hzu]
  simp

/-- Every point of the filled Julia set of `-2` lies in `[-2, 2]`. -/
theorem neg_two_abs_re_le_two_of_mem_K {z : ℂ} (hz : z ∈ K (-2)) : |z.re| ≤ 2 := by
  obtain ⟨u, hu, hzu⟩ := neg_two_exists_unit_of_mem_K hz
  have h1 : |u.re| ≤ 1 := hu ▸ Complex.abs_re_le_norm u
  have h2 : z.re = 2 * u.re := by rw [hzu]; simp; ring
  rw [h2, abs_mul, abs_two]
  linarith

/-- The filled Julia set of `-2` has no interior. -/
theorem neg_two_interior_K : interior (K (-2)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have h0 : z.im = 0 := neg_two_im_eq_zero_of_mem_K (interior_subset hz)
  have hmem : z + ((ε / 2 : ℝ) : ℂ) * I ∈ ball z ε := by
    rw [mem_ball, dist_eq_norm]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_of_pos (by positivity)]
    linarith
  have h1 := neg_two_im_eq_zero_of_mem_K (interior_subset (hball hmem))
  simp [h0] at h1
  linarith

/-- A real point of `[-2, 2]` has a bounded orbit under `f_{-2}`. -/
theorem neg_two_ofReal_mem_K {r : ℝ} (hr : |r| ≤ 2) : (r : ℂ) ∈ K (-2) := by
  have key : ∀ n : ℕ, ∃ s : ℝ, |s| ≤ 2 ∧ orbit (-2) (r : ℂ) n = (s : ℂ) := by
    intro n
    induction n with
    | zero => exact ⟨r, hr, rfl⟩
    | succ n ih =>
      obtain ⟨s, hs, hsn⟩ := ih
      refine ⟨s ^ 2 - 2, ?_, ?_⟩
      · rw [abs_le] at hs ⊢
        constructor <;> nlinarith [sq_nonneg s]
      · rw [orbit_succ, hsn]
        simp [fc]
        ring
  refine ⟨2, fun n => ?_⟩
  obtain ⟨s, hs, h⟩ := key n
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  exact hs

/-- The critical value `-2` is a parameter of the Mandelbrot set. -/
theorem neg_two_mem_mandelbrot : (-2 : ℂ) ∈ MandelbrotSet := by
  have := neg_two_ofReal_mem_K (r := 0) (by simp)
  simpa [K, MandelbrotSet] using this

/-- **The filled Julia set of `-2` is the interval `[-2, 2]`.** -/
theorem neg_two_K_eq : K (-2) = ((↑) : ℝ → ℂ) '' Icc (-2 : ℝ) 2 := by
  ext z
  constructor
  · intro hz
    refine ⟨z.re, abs_le.1 (neg_two_abs_re_le_two_of_mem_K hz) |> fun h => ⟨h.1, h.2⟩, ?_⟩
    exact Complex.ext (by simp) (by simp [neg_two_im_eq_zero_of_mem_K hz])
  · rintro ⟨r, hr, rfl⟩
    exact neg_two_ofReal_mem_K (abs_le.2 ⟨hr.1, hr.2⟩)

/-- The Cantor set of the interval `[-2, 2]`, parametrized by the Cantor space. -/
def cantorEmbedding : (ℕ → Bool) → ℂ := fun b =>
  (((4 * ((cantorSetHomeomorphNatToBool.symm b : cantorSet) : ℝ) - 2 : ℝ)) : ℂ)

theorem continuous_cantorEmbedding : Continuous cantorEmbedding := by
  unfold cantorEmbedding
  exact Complex.continuous_ofReal.comp
    ((continuous_const.mul
      (continuous_subtype_val.comp cantorSetHomeomorphNatToBool.symm.continuous)).sub
      continuous_const)

theorem injective_cantorEmbedding : Function.Injective cantorEmbedding := by
  intro b b' h
  unfold cantorEmbedding at h
  have h1 := Complex.ofReal_injective h
  have h2 : ((cantorSetHomeomorphNatToBool.symm b : cantorSet) : ℝ) =
      ((cantorSetHomeomorphNatToBool.symm b' : cantorSet) : ℝ) := by linarith
  exact cantorSetHomeomorphNatToBool.symm.injective (Subtype.ext h2)

theorem abs_cantorEmbedding_le (b : ℕ → Bool) :
    |((4 * ((cantorSetHomeomorphNatToBool.symm b : cantorSet) : ℝ) - 2 : ℝ))| ≤ 2 := by
  have h := cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm b).2
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

theorem totallyDisconnected_range_cantorEmbedding :
    TotallyDisconnectedSpace (range cantorEmbedding) := by
  have hemb : IsEmbedding cantorEmbedding :=
    (continuous_cantorEmbedding.isClosedEmbedding injective_cantorEmbedding).isEmbedding
  exact totallyDisconnectedSpace_subtype_iff.2
    ((hemb.isTotallyDisconnected_range).2 inferInstance)

theorem perfect_range_cantorEmbedding :
    ∀ x ∈ range cantorEmbedding, x ∈ closure (range cantorEmbedding \ {x}) := by
  rintro _ ⟨b, rfl⟩
  let bn : ℕ → ℕ → Bool := fun n => Function.update b n (!b n)
  have hlim : Tendsto bn atTop (𝓝 b) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    refine tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn => ?_
    simp only [bn]
    exact Function.update_of_ne (by omega) _ _
  have hne : ∀ n, cantorEmbedding (bn n) ≠ cantorEmbedding b := by
    intro n h
    have h2 := congrFun (injective_cantorEmbedding h) n
    simp [bn] at h2
  exact mem_closure_of_tendsto ((continuous_cantorEmbedding.tendsto b).comp hlim)
    (Eventually.of_forall fun n => ⟨⟨bn n, rfl⟩, hne n⟩)

/-- **The refutation of the virtual Julia nest form is unconditional at `c = -2`.** For every
`B > 0`, the statement that every virtual Julia nest at `-2` with its hulls inside `J_{-2}` and
partial invariance has a connected nest, a phase–parameter chart into its hulls and the separation
estimate of the canonical budget of `B` is false. The hypotheses of
`not_forall_virtualJuliaNest_separation` hold at `-2`: the filled Julia set `[-2, 2]` has no
interior and contains the scaled Cantor set. -/
theorem not_forall_virtualJuliaNest_separation_neg_two {B : ℝ} (hB : 0 < B) :
    ¬ ∀ V : VirtualJuliaNest (-2), V.HullWithinJulia → V.PartialInvariance →
        ∃ (D : ConnectedNest MandelbrotSet (-2)) (_ : VirtualPhaseParameter (-2) V D),
          V.SeparationEstimate (ReturnBudget.ofBound B hB).cost := by
  have hSK : range cantorEmbedding ⊆ K (-2) := by
    rintro _ ⟨b, rfl⟩
    exact neg_two_ofReal_mem_K (abs_cantorEmbedding_le b)
  refine not_forall_virtualJuliaNest_separation neg_two_mem_mandelbrot neg_two_interior_K hSK
    (isCompact_range continuous_cantorEmbedding) totallyDisconnected_range_cantorEmbedding
    perfect_range_cantorEmbedding (x := cantorEmbedding fun _ => true)
    (y := cantorEmbedding fun _ => false) ⟨_, rfl⟩ ⟨_, rfl⟩ (fun h => ?_) hB
  have := congrFun (injective_cantorEmbedding h) 0
  simp at this

end

end MLC.Research
