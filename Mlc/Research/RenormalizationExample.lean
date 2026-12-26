import Mlc.Research.PuzzleThickening

/-!
# Parameters with bounded renormalization periods

* **`renormPeriod_le_of_falls`**: if the critical orbit of `f_c` is finite, `f_c^{m+n}(0) = f_c^n(0)` with `m ≥ 1`, all renormalization periods of `c` are at most
  `m + n`. So the hypothesis of `nonempty_parameterRealization_of_renormPeriods_le` holds at all these parameters.
* **`renormPeriod_neg_two_iff`**: at `c = -2` the only renormalization period is `1`.

The proof counts preimages. Let `f_c^q : U → V` be quadratic-like, with `0` in its filled Julia set, `q ≥ n`, and let `0` not be periodic. Then `w = f_c^q(0)` is
on a cycle of `f_c`, so `w` has in `U` the preimage `0`, which is critical and counts at least twice, and a preimage on the cycle, which is not `0`. This is
more than two. If `0` is periodic with the period `m < q`, then `0` counts at least four times.

By hand; elementary.
-/

open Complex Filter Topology Set Metric
open MLC.Research.WDY

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {q m n : ℕ}

/-- The multiplicities at two points of a fibre are at most the degree. -/
lemma add_order_le_of_fiber {f : ℂ → ℂ} {S : Set ℂ} {w : ℂ} (hf : ∀ z ∈ S, AnalyticAt ℂ f z) (h2 : fiberMult f S w = 2) {T : Finset ℂ}
    (hT : ∀ z ∈ T, z ∈ S ∧ f z = w) : ∑ z ∈ T, analyticOrderAt (fun x => f x - w) z ≤ 2 := by
  classical
  unfold fiberMult at h2
  set X := {z | z ∈ S ∧ f z = w} with hX
  set o : ℂ → ℕ∞ := fun z => analyticOrderAt (fun x => f x - w) z with ho
  have hsupp : X ∩ Function.support o = X := by
    refine inter_eq_left.2 fun z hz => ?_
    show o z ≠ 0
    exact ((hf z hz.1).sub analyticAt_const).analyticOrderAt_ne_zero.2 (by simp [hz.2])
  have hfin : X.Finite := by
    by_contra hinf
    rw [finsum_mem_eq_zero_of_infinite (by rw [hsupp]; exact hinf)] at h2
    exact absurd h2 (by norm_num)
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin] at h2
  rw [← h2]
  exact Finset.sum_le_sum_of_subset fun z hz => hfin.mem_toFinset.2 (hT z hz)

/-- The critical point counts at least twice. -/
lemma two_le_order_iterate (hq : 1 ≤ q) : 2 ≤ analyticOrderAt (fun x => (fc c)^[q] x - (fc c)^[q] 0) 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have ha : AnalyticAt ℂ (fun x => (fc c)^[r] x - (fc c)^[r] (fc c 0)) (fc c 0) := ((differentiable_iterate_fc c r).analyticAt _).sub analyticAt_const
  have h1 := ha.analyticOrderAt_comp ((MLC.Research.WDY.differentiable_fc c).analyticAt 0)
  have h2 : analyticOrderAt (fun x => fc c x - fc c 0) 0 = 2 := by
    have e : (fun x => fc c x - fc c 0) = (· - (0 : ℂ)) ^ 2 := by funext x; simp [fc]
    rw [e, analyticOrderAt_centeredMonomial]; rfl
  have h3 : 1 ≤ analyticOrderAt (fun x => (fc c)^[r] x - (fc c)^[r] (fc c 0)) (fc c 0) := by
    rw [Order.one_le_iff_ne_zero]; exact ha.analyticOrderAt_ne_zero.2 (by simp)
  rw [h2] at h1
  have h4 : (fun x => (fc c)^[r] x - (fc c)^[r] (fc c 0)) ∘ fc c = fun x => (fc c)^[r + 1] x - (fc c)^[r + 1] 0 := by
    funext x; simp only [Function.comp_apply, Function.iterate_succ_apply]
  rw [h4] at h1
  rw [h1]
  calc (2 : ℕ∞) = 1 * 2 := by norm_num
    _ ≤ _ := mul_le_mul' h3 le_rfl

/-- **If the critical orbit falls on a cycle that does not contain `0`, the renormalization periods are smaller than the time of the fall.** -/
theorem RenormPeriod.lt_of_preperiodic (h : RenormPeriod c q) (hm : 1 ≤ m) (e : (fc c)^[m + n] 0 = (fc c)^[n] 0) (h0 : ∀ i, 1 ≤ i → (fc c)^[i] 0 ≠ 0) :
    q < n := by
  classical
  obtain ⟨hq, g, hg, hfill⟩ := h
  by_contra hnq
  obtain ⟨r, rfl⟩ : ∃ r, q = n + r := ⟨q - n, by omega⟩
  -- the image of `0` is on a cycle
  have hper : (fc c)^[m] ((fc c)^[n + r] 0) = (fc c)^[n + r] 0 := by
    rw [← Function.iterate_add_apply, show m + (n + r) = r + (m + n) by ring, Function.iterate_add_apply, e, ← Function.iterate_add_apply, add_comm]
  have hperk : ∀ k, (fc c)^[m * k] ((fc c)^[n + r] 0) = (fc c)^[n + r] 0 := fun k => by
    rw [Function.iterate_mul]; exact Function.iterate_fixed hper k
  have horb : ∀ k, g.toFun^[k] 0 = (fc c)^[(n + r) * k] 0 := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', hg _ ((g.mem_filled_iff).1 hfill k), ih, ← Function.iterate_add_apply]
      congr 1; ring
  have hdom : ∀ k, (fc c)^[(n + r) * k] 0 ∈ g.dom := fun k => horb k ▸ (g.mem_filled_iff).1 hfill k
  -- the preimage on the cycle
  set y := (fc c)^[(n + r) * m] 0 with hy
  have hy0 : y ≠ 0 := h0 _ (Nat.mul_pos hq hm)
  have hyw : (fc c)^[n + r] y = (fc c)^[n + r] 0 := by
    rw [hy, ← Function.iterate_add_apply, show n + r + (n + r) * m = m * (n + r) + (n + r) by ring, Function.iterate_add_apply, hperk]
  have h0d : (0 : ℂ) ∈ g.dom := by simpa using hdom 0
  have hcongr : ∀ z ∈ g.dom, analyticOrderAt (fun x => g.toFun x - (fc c)^[n + r] 0) z = analyticOrderAt (fun x => (fc c)^[n + r] x - (fc c)^[n + r] 0) z :=
    fun z hz => analyticOrderAt_congr (by filter_upwards [g.isOpen_dom.mem_nhds hz] with x hx; rw [hg x hx])
  have h1 := add_order_le_of_fiber (f := g.toFun) (S := g.dom) (w := (fc c)^[n + r] 0) (fun z hz => g.analyticAt hz)
    (g.degree _ (by rw [← hg 0 h0d]; exact g.mapsTo h0d)) (T := {0, y}) (by
      intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact ⟨h0d, hg 0 h0d⟩
      · rw [Finset.mem_singleton.1 hz]; exact ⟨hdom m, by rw [hg _ (hdom m)]; exact hyw⟩)
  rw [Finset.sum_pair hy0.symm, hcongr 0 h0d, hcongr y (hdom m)] at h1
  have h2 := two_le_order_iterate (c := c) hq
  have h3 : 1 ≤ analyticOrderAt (fun x => (fc c)^[n + r] x - (fc c)^[n + r] 0) y := by
    rw [Order.one_le_iff_ne_zero]
    exact (((differentiable_iterate_fc c _).analyticAt y).sub analyticAt_const).analyticOrderAt_ne_zero.2 (by simp [hyw])
  have h4 := (add_le_add h2 h3).trans h1
  exact absurd h4 (by norm_num)

/-- **If `0` is periodic, the renormalization periods are at most its period.** -/
theorem RenormPeriod.le_of_periodic (h : RenormPeriod c q) (hm : 1 ≤ m) (e : (fc c)^[m] 0 = 0) : q ≤ m := by
  classical
  obtain ⟨hq, g, hg, hfill⟩ := h
  by_contra hmq
  obtain ⟨r, rfl⟩ : ∃ r, q = r + m := ⟨q - m, by omega⟩
  have hr : 1 ≤ r := by omega
  have h0d : (0 : ℂ) ∈ g.dom := hfill.1
  have h1 := add_order_le_of_fiber (f := g.toFun) (S := g.dom) (w := (fc c)^[r + m] 0) (fun z hz => g.analyticAt hz)
    (g.degree _ (by rw [← hg 0 h0d]; exact g.mapsTo h0d)) (T := {0}) (by
      intro z hz
      rw [Finset.mem_singleton.1 hz]; exact ⟨h0d, hg 0 h0d⟩)
  rw [Finset.sum_singleton, analyticOrderAt_congr (g := fun x => (fc c)^[r + m] x - (fc c)^[r + m] 0)
    (by filter_upwards [g.isOpen_dom.mem_nhds h0d] with x hx; rw [hg x hx])] at h1
  -- the order of a composition
  have ha : AnalyticAt ℂ (fun x => (fc c)^[r] x - (fc c)^[r] 0) ((fc c)^[m] 0) := ((differentiable_iterate_fc c r).analyticAt _).sub analyticAt_const
  have h2 := ha.analyticOrderAt_comp ((differentiable_iterate_fc c m).analyticAt 0)
  have h3 : (fun x => (fc c)^[r] x - (fc c)^[r] 0) ∘ (fc c)^[m] = fun x => (fc c)^[r + m] x - (fc c)^[r + m] 0 := by
    funext x
    simp only [Function.comp_apply, Function.iterate_add_apply, e]
  rw [h3] at h2
  have h4 := two_le_order_iterate (c := c) hr
  have h5 := two_le_order_iterate (c := c) hm
  rw [h2, show (fun x => (fc c)^[r] x - (fc c)^[r] 0) = fun x => (fc c)^[r] x - (fc c)^[r] 0 from rfl] at h1
  have h6 : (2 : ℕ∞) * 2 ≤ 2 := by
    refine (mul_le_mul' ?_ h5).trans h1
    rw [e]; exact h4
  exact absurd h6 (by norm_num)

/-- **The renormalization periods are bounded if the critical orbit is finite.** -/
theorem renormPeriod_le_of_falls (hm : 1 ≤ m) (e : (fc c)^[m + n] 0 = (fc c)^[n] 0) (h : RenormPeriod c q) : q ≤ m + n := by
  by_cases h0 : ∀ i, 1 ≤ i → (fc c)^[i] 0 ≠ 0
  · exact (h.lt_of_preperiodic hm e h0).le.trans (Nat.le_add_left n m)
  · push Not at h0
    obtain ⟨i, hi, h0⟩ := h0
    -- `0` is periodic, so also with the period `m`
    refine (h.le_of_periodic hm ?_).trans (Nat.le_add_right m n)
    have hk : ∀ k, (fc c)^[i * k] 0 = 0 := fun k => by rw [Function.iterate_mul]; exact Function.iterate_fixed h0 k
    have hle : n ≤ i * n := Nat.le_mul_of_pos_left n hi
    have h1 := congrArg (fc c)^[i * n - n] e
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, Nat.sub_add_cancel hle, hk, show i * n - n + (m + n) = m + i * n by omega,
      Function.iterate_add_apply, hk] at h1
    exact h1

/-- For `c ∈ M` the period `1` is always a renormalization period. -/
theorem renormPeriod_one (hc : c ∈ MandelbrotSet) : RenormPeriod c 1 := (thickening_one hc).renormPeriod

/-- **At `c = -2` the only renormalization period is `1`.** -/
theorem renormPeriod_neg_two_iff : RenormPeriod (-2) q ↔ q = 1 := by
  have hf0 : fc (-2) 0 = -2 := fc_zero_eq _
  have hf1 : fc (-2) (-2) = 2 := by rw [fc_eq]; norm_num
  have hf2 : fc (-2) 2 = 2 := by rw [fc_eq]; norm_num
  have h2 : ∀ i, (fc (-2))^[i + 2] 0 = 2 := fun i => by
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_one, hf0, hf1, Function.iterate_fixed hf2]
  constructor
  · intro h
    have h3 := h.lt_of_preperiodic (m := 1) (n := 2) le_rfl (by rw [h2 1, h2 0]) fun i hi => by
      rcases Nat.lt_or_ge i 2 with h4 | h4
      · obtain rfl : i = 1 := by omega
        rw [Function.iterate_one, hf0]; norm_num
      · obtain ⟨k, rfl⟩ : ∃ k, i = k + 2 := ⟨i - 2, by omega⟩
        rw [h2]; norm_num
    have := h.1
    omega
  · rintro rfl
    exact renormPeriod_one yoccozParam_neg_two.choose

end

end MLC.Quadratic
