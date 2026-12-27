import Mlc.Research.MissingPart
import MlcUnconditional.General
import Mlc.Research.Consistency
import Mlc.Research.CopyChains

/-!
# What is left, without the external project

`CoreLink` (`Links.lean`) speaks about the little copies, and these are constructed in the external project. Here is a statement of the same form in the words of our own library: **this file imports nothing of the external project**.

* `Roomy D κ`: for the nest of pieces `P_0 ⊇ P_1 ⊇ ⋯` around `c`: `κ n · diam(P_{n+1})² ≤ area(P_n ∖ P_{n+2})`, for the closures.
* `DetachedLink`: every `c ∈ M` with an infinite tower of renormalizations has a nest of open pieces, connected in `M`, that is roomy with constants `κ n ≥ 0` of divergent sum.
* **`locallyConnectedSpace_iff_detachedLink`**: this is equivalent to the local connectivity of `M`.

The equivalence shows that nothing is lost, and also that the statement as such is not easier than MLC: the direction from MLC takes pieces that shrink as fast as we like. The use of the form is that a proof can choose the pieces, for example unions of puzzle pieces of the parameter plane.
The area argument is the one of `Criterion.lean`. With a uniform constant it is in Dudko's survey (arXiv:2512.24171, after Conjecture 1.2).
-/

open Set Filter Topology Metric MeasureTheory

namespace MLC.Detached

open MLC.Research MLC.Quadratic

noncomputable section

/-- **Room between the pieces of a nest.** -/
def Roomy {S : Set ℂ} {c : ℂ} (D : ConnectedNest S c) (κ : ℕ → ℝ) : Prop :=
  ∀ n, ENNReal.ofReal (κ n * diam (closure (D.piece (n + 1))) ^ 2) ≤ volume (closure (D.piece n) \ closure (D.piece (n + 2)))

variable {S : Set ℂ} {c : ℂ}

/-- **A roomy nest with constants of divergent sum shrinks to its center.** -/
theorem kernel_eq_of_roomy (D : ConnectedNest S c) {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (hdiv : ¬ Summable κ) (h : Roomy D κ) : D.kernel = {c} := by
  have hanti : Antitone fun n => closure (D.piece n) := antitone_nat_of_succ_le D.closure_nested
  exact (D.tendsto_diam_closure_piece_iff).1 (tendsto_zero_of_room hanti D.compact_closure (fun m n hmn => diam_mono (hanti hmn) (D.compact_closure m).isBounded) (fun n => diam_nonneg) hκ hdiv h)

/-- A nest that shrinks has a subnest that is roomy with all constants `1`. -/
theorem exists_roomy (D : ConnectedNest S c) (hD : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → closure (D.piece n) ⊆ ball c ε) : ∃ D' : ConnectedNest S c, Roomy D' fun _ => 1 := by
  -- a disc in each piece, and a later piece that is small with respect to it
  have h1 : ∀ n, ∃ m, n ≤ m ∧ ∃ r > 0, ball c r ⊆ D.piece n ∧ closure (D.piece m) ⊆ ball c (r / 8) := fun n => by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (D.open_piece n) c (D.contains n)
    obtain ⟨N, hN⟩ := hD (r / 8) (by positivity)
    exact ⟨max n N, le_max_left _ _, r, hr, h, hN _ (le_max_right _ _)⟩
  choose g hg r hr hin hout using h1
  let s : ℕ → ℕ := fun n => Nat.rec 0 (fun _ m => g m) n
  have hs : ∀ n, s (n + 1) = g (s n) := fun _ => rfl
  have hanti : Antitone D.piece := antitone_nat_of_succ_le D.nested
  refine ⟨⟨fun n => D.piece (s n), fun n => D.open_piece _, fun n => D.contains _, fun n => D.connected _, fun n => D.compact_closure _, fun n => hanti (hg _)⟩, fun n => ?_⟩
  set ρ := r (s n)
  have hρ : 0 < ρ := hr _
  have e1 : closure (D.piece (s (n + 1))) ⊆ ball c (ρ / 8) := hout _
  have e2 : closure (D.piece (s (n + 2))) ⊆ ball c (ρ / 8) := (closure_mono (hanti (hg (s (n + 1))))).trans e1
  have e3 : diam (closure (D.piece (s (n + 1)))) ≤ ρ / 4 := (diam_mono e1 isBounded_ball).trans ((diam_ball (by positivity)).trans (by linarith))
  exact room_of_ball hρ ((hin _).trans subset_closure) e2 diam_nonneg e3

/-- **What is left, without the external project.** -/
def DetachedLink : Prop :=
  ∀ c ∈ MandelbrotSet, Nonempty (RenormalizationTower c) → ∃ (D : ConnectedNest MandelbrotSet c) (κ : ℕ → ℝ), (∀ n, 0 ≤ κ n) ∧ ¬ Summable κ ∧ Roomy D κ

/-- **The one statement is equivalent to the local connectivity of `M`.** The proof uses nothing of the external project. -/
theorem locallyConnectedSpace_iff_detachedLink : LocallyConnectedSpace MandelbrotSet ↔ DetachedLink := by
  constructor
  · intro _ c hc _
    obtain ⟨D, hD⟩ := exists_shrinkingNest_of_locallyConnectedSpace hc
    obtain ⟨D', h⟩ := exists_roomy D hD
    exact ⟨D', _, fun _ => zero_le_one, fun hs => one_ne_zero ((summable_const_iff _).1 hs), h⟩
  · intro h
    refine locallyConnectedSpace_iff_missingPart.2 fun c hc hT => ?_
    obtain ⟨D, κ, h1, h2, h3⟩ := h c hc hT
    exact D.locallyConnectedAt_of_singleton hc (kernel_eq_of_roomy D h1 h2 h3)

end

end MLC.Detached
