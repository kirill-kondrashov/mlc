import Mlc.Foundations.FDynRayLanding

/-!
# Preperiodic parameter rays: the accumulation set is a point (modulo the indifferent case)

The Misiurewicz condition `f_c^{k+p}(c) = f_c^k(c)` cuts out a finite set of parameters:
`c ↦ f_c^n(c)` is the monic polynomial `critPoly n` of degree `2^n` (`critPoly_monic`,
`eval_critPoly`), so `critPoly (k+p) − critPoly k ≠ 0` (`finite_misiurewicz`). A connected finite
subset of `ℂ` is at most a point (`subsingleton_of_finite_preconnected`).

With `iterate_eq_or_indifferent` of `FDynRayLanding` this gives
`rayAccum_subsingleton_of_no_indifferent`: for `2^{k+p}θ ≡ 2^kθ`, if no accumulation point of the
parameter ray `R_θ` has an indifferent landing point of its periodic ray (`IndifferentLanding`),
then `R_θ` accumulates at a single point. The remaining case is the exclusion of the indifferent
landing point (Fatou's theory of parabolic points).
-/

open Complex Filter Topology Set Metric Polynomial
open scoped Real

namespace MLC.Quadratic

noncomputable section

section Misiurewicz

/-- The polynomial in `c` whose value is `f_c^n(c)`. -/
def critPoly : ℕ → ℂ[X]
  | 0 => X
  | n + 1 => critPoly n ^ 2 + X

lemma eval_critPoly (n : ℕ) (c : ℂ) : (critPoly n).eval c = (fc c)^[n] c := by
  induction n with
  | zero => simp [critPoly]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    simp [critPoly, fc]

lemma critPoly_monic (n : ℕ) : (critPoly n).Monic ∧ (critPoly n).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [critPoly]
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih
    have hpow : ((critPoly n) ^ 2).natDegree = 2 ^ (n + 1) := by
      rw [natDegree_pow, hd]; ring
    have hlt : (X : ℂ[X]).degree < ((critPoly n) ^ 2).degree := by
      rw [degree_X, degree_eq_natDegree (hm.pow 2).ne_zero, hpow]
      exact_mod_cast Nat.one_lt_two_pow (by omega)
    refine ⟨?_, ?_⟩
    · exact (hm.pow 2).add_of_left hlt
    · rw [critPoly, natDegree_add_eq_left_of_degree_lt hlt, hpow]

/-- `f_c^{k+p}(c) = f_c^k(c)` has only finitely many solutions `c` (`p ≥ 1`): the polynomial
`f^{k+p}(c) − f^k(c)` is monic of degree `2^{k+p}` plus lower terms. -/
theorem finite_misiurewicz (k : ℕ) {p : ℕ} (hp : 1 ≤ p) :
    {c : ℂ | (fc c)^[k + p] c = (fc c)^[k] c}.Finite := by
  have hP : critPoly (k + p) - critPoly k ≠ 0 := by
    intro h
    have h1 := critPoly_monic (k + p)
    have h2 := critPoly_monic k
    have : critPoly (k + p) = critPoly k := sub_eq_zero.1 h
    have hdeg := h1.2
    rw [this, h2.2] at hdeg
    have : 2 ^ k < 2 ^ (k + p) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  refine (finite_setOfPred_isRoot hP).subset ?_
  intro c hc
  simp only [mem_ofPred_eq, IsRoot, eval_sub, eval_critPoly] at hc ⊢
  exact sub_eq_zero.2 hc

theorem subsingleton_of_finite_preconnected {s : Set ℂ} (hs : IsPreconnected s) (hf : s.Finite) :
    s.Subsingleton := by
  have : Finite s := hf.to_subtype
  have : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.1 hs
  have : DiscreteTopology s := inferInstance
  exact (Set.subsingleton_coe s).1 (PreconnectedSpace.trivial_of_discrete)

/-- **Preperiodic parameter rays land, up to the indifferent case.** If every accumulation point of
the parameter ray `R_θ` (`2^{k+p}θ ≡ 2^kθ`) is a Misiurewicz parameter, the accumulation set is a
single point: it is connected and contained in a finite set. -/
theorem rayAccum_subsingleton {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p)
    (h : ∀ c0 ∈ rayAccum θ, (fc c0)^[k + p] c0 = (fc c0)^[k] c0) : (rayAccum θ).Subsingleton :=
  subsingleton_of_finite_preconnected (isConnected_rayAccum θ).isPreconnected
    ((finite_misiurewicz k hp).subset h)

end Misiurewicz

section Landing

/-- The periodic ray of angle `ϑ` of `f_c` lands at a fixed point of `f_c^p` with multiplier of
modulus exactly `1` (the parabolic or irrationally indifferent case). -/
def IndifferentLanding (c : ℂ) (ϑ : ℝ) (p : ℕ) : Prop :=
  ∃ z, Tendsto (fun s : ℝ => dynRay c ϑ s) (𝓝[>] 1) (𝓝 z) ∧ (fc c)^[p] z = z ∧
    ‖deriv ((fc c)^[p]) z‖ = 1

/-- **The accumulation set of a preperiodic parameter ray is a point, unless the periodic ray lands
at an indifferent point.** Let `2^{k+p}θ ≡ 2^kθ`. If no accumulation point `c₀` of `R_θ` has the ray of
angle `2^kθ` of `f_{c₀}` landing at a point with multiplier of modulus `1`, then `rayAccum θ` is one
point: its elements are roots of the polynomial `f^{k+p}(c) − f^k(c)`, a finite set, and it is
connected. -/
theorem rayAccum_subsingleton_of_no_indifferent {θ : ℝ} {k p : ℕ} (hp : 1 ≤ p) {m : ℤ}
    (hm : (2 : ℝ) ^ (k + p) * θ = 2 ^ k * θ + m)
    (hno : ∀ c0 ∈ rayAccum θ, ¬ IndifferentLanding c0 (2 ^ k * θ) p) :
    (rayAccum θ).Subsingleton := by
  refine rayAccum_subsingleton (k := k) hp fun c0 hc0 => ?_
  rcases iterate_eq_or_indifferent hp hm hc0 with h | h
  · exact h
  · exact absurd h (hno c0 hc0)

end Landing

end

end MLC.Quadratic
