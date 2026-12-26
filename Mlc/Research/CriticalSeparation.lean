import Mlc.Research.CycleSeparation

/-!
# Rational rays separate the critical point from its orbit

Let `c ∈ M` be a limit of parameters off `M`, let all cycles of `f_c` be repelling, and let the critical orbit not fall on a cycle (`Reg c 0`). **Then for every
`d ≥ 1` a pair of rational rays that lands on a preimage of a repelling cycle separates `0` from `f^d(0)`** (`exists_pair_of_critical`).

The proof is that of `exists_classes_eq` for a parabolic cycle, with the critical value `c` in place of the point `ζ` of the cycle. If the statement is false, let
`d` be least such that no pair separates `0` from `f^d(0)`. Then no pair separates `f^i(0)` from `f^j(0)` if and only if `i ≡ j` modulo `d`
(`modEq_of_insep`), so `CycleClasses c c d` holds if `d ≥ 2`. This contradicts `CycleClasses.false_of_repelling`; the case `d = 1` is `false_of_one_class`.
The classes modulo `d` are the only new step: for a cycle its period is used there, and here that `d` is least.

Theorem (S) of `docs/plans/finite_renormalization.md`. The proof has no independent reader.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c : ℂ} {d : ℕ}

lemma Insep.add (hc : c ∈ MandelbrotSet) {ζ : ℂ} (P : RegPt c ζ) {i j : ℕ} (h : Insep c ζ i j) (k : ℕ) : Insep c ζ (i + k) (j + k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.succ hc P

/-- If no pair separates `0` from `f^d(0)`, no pair separates two points of the critical orbit with equal times modulo `d`. -/
lemma insep_of_modEq (hc : c ∈ MandelbrotSet) (P : RegPt c 0) (h0 : Insep c 0 0 d) {i j : ℕ} (hij : i ≡ j [MOD d]) : Insep c 0 i j := by
  have hstep : ∀ i k, Insep c 0 i (i + d * k) := fun i k => by
    induction k with
    | zero => exact fun _ _ _ _ => Iff.rfl
    | succ k ih =>
      have := h0.add hc P (i + d * k)
      rw [zero_add, show d + (i + d * k) = i + d * (k + 1) by ring] at this
      exact ih.trans this
  have h1 := hstep (i % d) (i / d)
  have h2 := hstep (j % d) (j / d)
  rw [Nat.mod_add_div] at h1 h2
  rw [show i % d = j % d from hij] at h1
  exact h1.symm.trans h2

/-- **The classes of the critical orbit.** If `d` is least such that no pair separates `0` from `f^d(0)`, points in one class have equal times modulo `d`. -/
theorem modEq_of_insep (hc : c ∈ MandelbrotSet) (P : RegPt c 0) (h0 : Insep c 0 0 d) (hmin : ∀ k, 1 ≤ k → k < d → ¬ Insep c 0 0 k) (hd : 1 ≤ d)
    {i j : ℕ} (h : Insep c 0 i j) : i ≡ j [MOD d] := by
  have hred : ∀ i, Insep c 0 (i % d) i := fun i => insep_of_modEq hc P h0 (Nat.mod_modEq i d)
  have key : ∀ i j, i % d < j % d → ¬ Insep c 0 i j := fun i j hij h => by
    have hj := Nat.mod_lt j hd
    have h1 := (((hred i).trans h).trans (hred j).symm).add hc P (d - i % d)
    have h2 := h0.add hc P (j % d - i % d)
    rw [show i % d + (d - i % d) = d by omega, show j % d + (d - i % d) = d + (j % d - i % d) by omega] at h1
    rw [zero_add] at h2
    exact hmin (j % d - i % d) (by omega) (by omega) ((h0.trans h1).trans h2.symm)
  rcases lt_trichotomy (i % d) (j % d) with h1 | h1 | h1
  · exact (key i j h1 h).elim
  · exact h1
  · exact (key j i h1 h.symm).elim

/-- **Rational rays separate `0` from `f^d(0)`**, for every `d ≥ 1`. -/
theorem exists_pair_of_critical (hc : c ∈ MandelbrotSet) (hcl : c ∈ closure (MandelbrotSet : Set ℂ)ᶜ) (h0 : Reg c 0)
    (hrep : ∀ q, 1 ≤ q → ∀ p, (fc c)^[q] p = p → 1 < ‖deriv ((fc c)^[q]) p‖) (hd : 1 ≤ d) :
    ∃ a b v, RepPair c a b v ∧ PtSide (psiU c) a b v 0 ∧ ¬ PtSide (psiU c) a b v ((fc c)^[d] 0) := by
  classical
  have P : RegPt c 0 := ⟨h0, h0⟩
  have Pc : RegPt c c := ⟨h0, P.value⟩
  refine exists_pair_of_not_insep hc P (i := 0) (j := d) fun hins => ?_
  have hex : ∃ d, 1 ≤ d ∧ Insep c 0 0 d := ⟨d, hd, hins⟩
  obtain ⟨e, ⟨he, h0e⟩, hmin⟩ : ∃ e, (1 ≤ e ∧ Insep c 0 0 e) ∧ ∀ k, k < e → ¬ (1 ≤ k ∧ Insep c 0 0 k) :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hmod : ∀ {i j}, Insep c 0 i j → i ≡ j [MOD e] := modEq_of_insep hc P h0e (fun k h1 h2 h => hmin k h2 ⟨h1, h⟩) he
  -- from the orbit of `0` to the orbit of `c`
  have hs : ∀ i, (fc c)^[i] c = (fc c)^[i + 1] 0 := fun i => by rw [Function.iterate_succ_apply, fc_zero_eq]
  have hsh : ∀ i j, Insep c c i j ↔ Insep c 0 (i + 1) (j + 1) := fun i j => by simp only [Insep, hs]
  rcases he.eq_or_lt with rfl | he2
  · exact false_of_one_class hc Pc (hrep 1 le_rfl) (fun _ _ _ _ => Iff.rfl) ((hsh 0 1).2 (h0e.succ hc P))
  have C : CycleClasses c c e := ⟨Pc, fun _ _ _ _ => Iff.rfl, he2, fun i j hij => exists_pair_of_not_insep hc Pc fun h =>
      hij (Nat.ModEq.add_right_cancel' 1 (hmod ((hsh i j).1 h))),
    fun i j hij a b v R => ((hsh i j).2 (insep_of_modEq hc P h0e (hij.add_right 1)) a b v R).1⟩
  exact C.false_of_repelling hc hcl (hrep e he)

end

end MLC.Quadratic
