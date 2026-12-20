import Mlc.Research.VirtualShrinking
import Mlc.Research.ChebyshevJulia
import Mathlib.Topology.Instances.CantorSet

/-!
# The refutation of the virtual Julia nest form holds at `c = -2`

`not_forall_virtualJuliaNest_separation` (`VirtualShrinking.lean`) has the hypotheses that the filled
Julia set of `c` has empty interior and contains a Cantor set. Both are classical for the Julia sets
of a polynomial without attracting or parabolic cycles and Siegel disks, and neither is formalized in
general. This module checks them at the parameter `c = -2`, the Chebyshev map, where the filled Julia
set is the interval `[-2, 2]`, and so makes the refutation unconditional there
(`not_forall_virtualJuliaNest_separation_neg_two`).

* The filled Julia set of `-2` is the interval `[-2, 2]` (`neg_two_K_eq`) and has no interior
  (`neg_two_interior_K`), by the Joukowski form of the orbit (`ChebyshevJulia.lean`).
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
