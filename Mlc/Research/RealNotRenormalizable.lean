import Mlc.Research.RealFinitelyRenormalizable

/-!
# Lemma T at every real parameter that is not renormalizable

The case `p = 1` of `RealFinitelyRenormalizable.lean`: `x ∈ M` is real and has no restrictive interval of a period `i ≥ 2` (`RealRenormalizable`, a statement on
intervals of the line).

* `realFinitelyRenormalizable_of_not_realRenormalizable`: such an `x` is finitely renormalizable.
* **`nonempty_parameterRealization_of_not_realRenormalizable`**: Lemma T, with no hypothesis on the cycles.
* `not_realRenormalizable_neg_two`: `-2` is not renormalizable.
* `realFinitelyRenormalizable_of_falls`: if the critical orbit falls on a cycle, `x` is finitely renormalizable.

Steps E2 to E5 of section 9 of `docs/plans/preperiodic_rays.md`.
-/

open Set

namespace MLC.Quadratic

noncomputable section

variable {x : ℝ}

/-- **`x` is renormalizable on the real line**: it has a restrictive interval of a period `i ≥ 2`. -/
def RealRenormalizable (x : ℝ) : Prop := ∃ i b, 2 ≤ i ∧ RestrictiveInterval x i b

lemma realFinitelyRenormalizable_of_not_realRenormalizable (hren : ¬ RealRenormalizable x) : RealFinitelyRenormalizable x :=
  ⟨1, fun i b h => by by_contra hcon; exact hren ⟨i, b, by omega, h⟩⟩

/-- **Lemma T at every real `x ∈ M` that is not renormalizable**, with no hypothesis on the cycles. -/
theorem nonempty_parameterRealization_of_not_realRenormalizable (hM : (x : ℂ) ∈ MandelbrotSet) (hren : ¬ RealRenormalizable x) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud) :=
  nonempty_parameterRealization_of_realFinitelyRenormalizable hM (realFinitelyRenormalizable_of_not_realRenormalizable hren) bud

/-- If the critical orbit falls on a cycle, or `0` is periodic, the periods of the restrictive intervals are bounded: the points `f^k(0)`, `k < i`, are different. -/
theorem realFinitelyRenormalizable_of_falls {n m : ℕ} (hm : 1 ≤ m) (e : (rq x)^[m + n] 0 = (rq x)^[n] 0) : RealFinitelyRenormalizable x :=
  ⟨m + n, fun i b h => by
    by_contra hcon
    have h0 : (0 : ℝ) ∈ Ioo (-b) b := ⟨by linarith [h.1], h.1⟩
    exact Set.disjoint_left.1 (h.2.2.2 n (m + n) (by omega) (by omega)) ⟨0, h0, rfl⟩ ⟨0, h0, e⟩⟩

/-- The definition is not empty: `-2` is not renormalizable. -/
theorem not_realRenormalizable_neg_two : ¬ RealRenormalizable (-2) := by
  rintro ⟨i, b, hi, hb, -, hmaps, hdis⟩
  have h0 : ∀ k, (rq (-2))^[k + 2] 0 = 2 := fun k => by
    induction k with
    | zero => norm_num [rq]
    | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by ring, Function.iterate_succ_apply', ih]; norm_num [rq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  have h1 := (hmaps (show (0 : ℝ) ∈ Icc (-b) b from ⟨by linarith, hb.le⟩)).2
  rw [h0] at h1
  refine Set.disjoint_left.1 (hdis 0 1 one_pos (by omega)) ⟨-1, ⟨by linarith, by linarith⟩, rfl⟩ ⟨1, ⟨by linarith, by linarith⟩, ?_⟩
  norm_num [rq]

end

end MLC.Quadratic
