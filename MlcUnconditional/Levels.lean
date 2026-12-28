import Mlc.Research.PuzzleThickening
import Mlc.Foundations.FDynPuzzle
import Mlc.Research.Wave.WDYQuadratic
import TauCeti.Topology.Covering.Proper

/-!
# The cycle of the small Julia sets of a level

For `docs/plans/bounded_satellites.md`: the sets whose complements have the widths of the levels. Nothing of the external project is imported.

* **`isCoveringMapOn_iterate`**: `f_c^N` is a covering over every open set without the points `f_c^j(0)`, `1 ≤ j ≤ N`. `encard_iterate_le`: with at most `2^N` points over a point.
* `cycle g q`: the union of the sets `f_c^j(K)`, `j < q`, for the filled Julia set `K` of a quadratic-like restriction `g` of `f_c^q`. It is compact (`isCompact_cycle`), `f_c` maps it onto itself (`image_cycle`), and it contains the critical orbit (`iterate_zero_mem_cycle`). It is in `K_c` (`cycle_subset`).
* **`isCoveringMapOn_compl_cycle`**: so every iterate is a covering over the complement of the cycle. This is what the lifts to the covers use (`CoverLift.lean`, `WaveCovering.lean`).
* `exists_quadraticLike_of_puzzlePeriod`: every puzzle period has such a restriction `g`.
-/

open Set Filter Topology Metric Complex

namespace MLC.Quadratic

variable {c : ℂ}

/-- **The iterates are coverings off the critical orbit.** -/
theorem isCoveringMapOn_iterate (c : ℂ) (N : ℕ) {S : Set ℂ} (hS : IsOpen S) (h : ∀ j, 1 ≤ j → j ≤ N → (fc c)^[j] 0 ∉ S) : IsCoveringMapOn ((fc c)^[N]) S := by
  have hd : Differentiable ℂ ((fc c)^[N]) := by
    have : Differentiable ℂ (fc c) := by unfold fc; fun_prop
    exact this.iterate N
  refine IsCoveringMapOn.of_isLocalHomeomorph_of_isCompact_preimage hS ?_ fun K _ hK => ?_
  · refine IsLocalHomeomorphOn.mk _ _ fun z hz => ?_
    have hne : deriv ((fc c)^[N]) z ≠ 0 := fun h0 => by
      obtain ⟨j, hj, h1⟩ := (Research.WDY.deriv_iterate_fc_eq_zero_iff c N z).1 h0
      refine h (N - j) (by omega) (by omega) ?_
      have h2 : (fc c)^[N] z = (fc c)^[N - j] 0 := by rw [← h1, ← Function.iterate_add_apply]; congr 2; omega
      rw [← h2]
      exact hz
    have hs := (hd.analyticAt z).hasStrictDerivAt.hasStrictFDerivAt_equiv hne
    exact ⟨hs.toOpenPartialHomeomorph _, hs.mem_toOpenPartialHomeomorph_source, fun x _ => rfl⟩
  · exact Metric.isCompact_of_isClosed_isBounded (hK.isClosed.preimage hd.continuous) (isBounded_preimage_iterate_fc c N hK.isBounded)

/-- The fibres of the `N`-th iterate have at most `2 ^ N` points. -/
theorem encard_iterate_le (c : ℂ) (N : ℕ) (w : ℂ) : {z | (fc c)^[N] z = w}.encard ≤ (2 ^ N : ℕ) := by
  induction N generalizing w with
  | zero => simp
  | succ N ih =>
    choose r hr using fun t : ℂ => IsAlgClosed.exists_pow_nat_eq (t - c) (n := 2) (by norm_num)
    have h1 : {z | (fc c)^[N + 1] z = w} ⊆ r '' {t | (fc c)^[N] t = w} ∪ (fun t => -r t) '' {t | (fc c)^[N] t = w} := fun z hz => by
      have h2 : (fc c)^[N] (fc c z) = w := hz
      have h3 : r (fc c z) ^ 2 = z ^ 2 := by rw [hr]; simp [fc]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
      · exact .inl ⟨_, h2, h4⟩
      · exact .inr ⟨_, h2, by simp only; rw [h4, neg_neg]⟩
    calc _ ≤ _ := encard_le_encard h1
      _ ≤ _ := encard_union_le _ _
      _ ≤ (2 ^ N : ℕ) + (2 ^ N : ℕ) := add_le_add ((encard_image_le _ _).trans (ih w)) ((encard_image_le _ _).trans (ih w))
      _ = _ := by norm_cast; ring

/-! ### The cycle -/

/-- **The cycle of a level**: the images of the filled Julia set of a quadratic-like restriction of `f_c^q`. -/
def cycle (c : ℂ) (g : Research.WDY.QuadraticLike) (q : ℕ) : Set ℂ := ⋃ j ∈ Finset.range q, (fc c)^[j] '' g.filled

variable {g : Research.WDY.QuadraticLike} {q : ℕ} (hq : 1 ≤ q) (hg : ∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z)

/-- The cycle is compact. -/
theorem isCompact_cycle (c : ℂ) (g : Research.WDY.QuadraticLike) (q : ℕ) : IsCompact (cycle c g q) :=
  (Finset.range q).isCompact_biUnion fun j _ => g.isCompact_filled.image (continuous_iterate_fc c j)

include hg in
/-- `f_c^q` maps the small Julia set onto itself. -/
lemma image_filled : (fc c)^[q] '' g.filled = g.filled := by
  rw [← image_congr fun z hz => hg z (g.filled_subset_dom hz)]
  exact g.image_filled

include hq hg in
/-- **`f_c` maps the cycle onto itself.** -/
theorem image_cycle : fc c '' cycle c g q = cycle c g q := by
  have hstep : ∀ j, fc c '' ((fc c)^[j] '' g.filled) = (fc c)^[j + 1] '' g.filled := fun j => by rw [← image_comp, ← Function.iterate_succ']
  ext z
  simp only [cycle, image_iUnion, hstep, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨j, hj, hz⟩
    rcases Nat.lt_or_ge (j + 1) q with h | h
    · exact ⟨j + 1, h, hz⟩
    · have : j + 1 = q := by omega
      rw [this, image_filled hg] at hz
      exact ⟨0, by omega, by simpa using hz⟩
  · rintro ⟨j, hj, hz⟩
    rcases Nat.eq_zero_or_pos j with rfl | h
    · refine ⟨q - 1, by omega, ?_⟩
      rw [Nat.sub_add_cancel hq, image_filled hg]
      simpa using hz
    · exact ⟨j - 1, by omega, by rwa [Nat.sub_add_cancel h]⟩

include hq hg in
/-- The critical orbit is in the cycle. -/
theorem iterate_zero_mem_cycle (h0 : (0 : ℂ) ∈ g.filled) (n : ℕ) : (fc c)^[n] 0 ∈ cycle c g q := by
  induction n with
  | zero => exact mem_iUnion₂.2 ⟨0, Finset.mem_range.2 hq, 0, h0, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← image_cycle hq hg]
    exact mem_image_of_mem _ ih

include hq hg in
/-- **Every iterate is a covering over the complement of the cycle.** -/
theorem isCoveringMapOn_compl_cycle (h0 : (0 : ℂ) ∈ g.filled) (N : ℕ) : IsCoveringMapOn ((fc c)^[N]) (cycle c g q)ᶜ :=
  isCoveringMapOn_iterate c N (isCompact_cycle c g q).isClosed.isOpen_compl fun j _ _ h => h (iterate_zero_mem_cycle hq hg h0 j)

include hg in
/-- The cycle is in the filled Julia set of `f_c`. -/
theorem cycle_subset (hq : 1 ≤ q) : cycle c g q ⊆ K c := by
  -- the orbit of the cycle stays in it, and the cycle is bounded
  intro z hz
  have horb : ∀ n, (fc c)^[n] z ∈ cycle c g q := fun n => by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply', ← image_cycle hq hg]
      exact mem_image_of_mem _ ih
  obtain ⟨M, hM⟩ := (isCompact_cycle c g q).isBounded.exists_norm_le
  exact ⟨M, fun n => hM _ (horb n)⟩

/-- **Every puzzle period has a level.** -/
theorem exists_quadraticLike_of_puzzlePeriod (hc : c ∈ MandelbrotSet) (hq : PuzzlePeriod c q) : ∃ g : Research.WDY.QuadraticLike, (∀ z ∈ g.dom, g.toFun z = (fc c)^[q] z) ∧ (0 : ℂ) ∈ g.filled :=
  (hq.renormPeriod hc).2

end MLC.Quadratic
