import Mlc.Research.MissingPart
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

/-- The numerical part: `d` decreases, the `v n` have a finite sum, `κ n · d (n + 1) ^ 2 ≤ v n + v (n + 1)`, and `∑ κ n = ∞`; then `d` tends to `0`. -/
lemma tendsto_zero_of_divergent {d κ : ℕ → ℝ} {v : ℕ → ENNReal} (hd : Antitone d) (hd0 : ∀ n, 0 ≤ d n) (hv : ∑' n, v n ≠ ⊤) (hκ : ∀ n, 0 ≤ κ n) (hdiv : ¬ Summable κ)
    (h : ∀ n, ENNReal.ofReal (κ n * d (n + 1) ^ 2) ≤ v n + v (n + 1)) : Tendsto d atTop (𝓝 0) := by
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd0 n⟩
  have hlim := tendsto_atTop_ciInf hd hbdd
  obtain ⟨e, he⟩ : ∃ e, e = ⨅ n, d n := ⟨_, rfl⟩
  rw [← he] at hlim
  have hle : ∀ n, e ≤ d n := fun n => he ▸ ciInf_le hbdd n
  have he0 : 0 ≤ e := he ▸ le_ciInf hd0
  rcases he0.eq_or_lt with h0 | h0
  · rwa [← h0] at hlim
  exfalso
  have h2 : ∑' n, v (n + 1) ≠ ⊤ := ne_top_of_le_ne_top hv (tsum_comp_le_tsum_of_injective (add_left_injective 1) v)
  have h3 : ∑' n, ENNReal.ofReal (κ n * e ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hv, h2⟩) ?_
    rw [← tsum_add]
    exact tsum_le_tsum fun n => (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he0 (hle _) 2) (hκ n))).trans (h n)
  have h4 : Summable fun n => κ n * e ^ 2 := (ENNReal.summable_toReal h3).congr fun n => ENNReal.toReal_ofReal (mul_nonneg (hκ n) (by positivity))
  exact hdiv ((summable_mul_right_iff (by positivity)).1 h4)

/-- **A roomy nest with constants of divergent sum shrinks to its center.** -/
theorem kernel_eq_of_roomy (D : ConnectedNest S c) {κ : ℕ → ℝ} (hκ : ∀ n, 0 ≤ κ n) (hdiv : ¬ Summable κ) (h : Roomy D κ) : D.kernel = {c} := by
  have hanti : Antitone fun n => closure (D.piece n) := antitone_nat_of_succ_le D.closure_nested
  have hmeas : ∀ n, MeasurableSet (closure (D.piece n)) := fun n => isClosed_closure.measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun n => closure (D.piece n) \ closure (D.piece (n + 1))) := by
    have key : ∀ m n, m < n → Disjoint (closure (D.piece m) \ closure (D.piece (m + 1))) (closure (D.piece n) \ closure (D.piece (n + 1))) :=
      fun m n hmn => disjoint_left.2 fun z hz hz' => hz.2 (hanti hmn hz'.1)
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with h | h
    · exact key m n h
    · exact (key n m h).symm
  have hv : ∑' n, volume (closure (D.piece n) \ closure (D.piece (n + 1))) ≠ ⊤ := by
    rw [← measure_iUnion hdisj fun n => MeasurableSet.diff (hmeas n) (hmeas _)]
    exact ((measure_mono (iUnion_subset fun n => sdiff_subset.trans (hanti (Nat.zero_le n)))).trans_lt (D.compact_closure 0).measure_lt_top).ne
  refine (D.tendsto_diam_closure_piece_iff).1 (tendsto_zero_of_divergent (fun m n hmn => diam_mono (hanti hmn) (D.compact_closure m).isBounded) (fun n => diam_nonneg) hv hκ hdiv fun n => (h n).trans ?_)
  refine (measure_mono fun z hz => ?_).trans (measure_union_le _ _)
  by_cases h1 : z ∈ closure (D.piece (n + 1))
  · exact .inr ⟨h1, hz.2⟩
  · exact .inl ⟨hz.1, h1⟩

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
  -- a disc of radius `ρ / 4` beside the small one
  have e4 : ball (c + (ρ / 2 : ℝ)) (ρ / 4) ⊆ closure (D.piece (s n)) \ closure (D.piece (s (n + 2))) := fun z hz => by
    have h1 : dist (c + (ρ / 2 : ℝ)) c = ρ / 2 := by rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h2 := mem_ball.1 hz
    refine ⟨subset_closure (hin _ (mem_ball.2 ?_)), fun h => ?_⟩
    · linarith [dist_triangle z (c + (ρ / 2 : ℝ)) c]
    · have h3 := mem_ball.1 (e2 h)
      linarith [dist_triangle_left (c + (ρ / 2 : ℝ)) c z]
  refine le_trans ?_ (measure_mono e4)
  have e5 : 1 * diam (closure (D.piece (s (n + 1)))) ^ 2 ≤ (ρ / 4) ^ 2 * Real.pi := by
    have := pow_le_pow_left₀ diam_nonneg e3 2
    nlinarith [Real.pi_gt_three, sq_nonneg (ρ / 4)]
  refine (ENNReal.ofReal_le_ofReal e5).trans (le_of_eq ?_)
  rw [Complex.volume_ball, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
  congr 1
  exact ENNReal.ofReal_coe_nnreal (p := NNReal.pi)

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
