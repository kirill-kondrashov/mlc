import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Monotone.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Arithmetic cores of four ill-posed register entries

* **R211** (continued-fraction length along satellite towers). `euclidSteps p q`: the number of
  division steps of the Euclidean algorithm on `(p, q)`, which is the number of partial quotients of
  the continued fraction of `p / q` (Khinchin, *Continued fractions*, §1). Theorem
  **`euclidSteps_fib`**: `p/q = F_{n+2}/F_{n+3}` has `n + 2` partial quotients, and
  **`exists_cf_length_gt`**: rotation numbers `p/q ∈ (0,1)` in lowest terms have unbounded
  continued-fraction length. Since every `p/q` occurs as the rotation number of a satellite level
  (Douady–Hubbard: every `p/q` has a satellite component on every hyperbolic component, and tuning
  iterates this), "bounded length" is a regime hypothesis.
* **R216** (no comparison of pseudo-Siegel and quadratic-like widths). Theorem
  **`not_exists_monotone_comparison`**: if the pseudo-Siegel widths are bounded and the
  quadratic-like widths are unbounded, no nondecreasing `F` gives `W_ql ≤ F(W_ps)`.
* **R218** (satellite levels). (a) **`permutation_preserves_total`**: a cyclic (more generally any)
  permutation of the petals preserves the total weight, so the transition of the bush model is a
  permutation matrix with growth rate `λ_F = 1`; **`recursion_theta_one_no_loss`**: the recursion
  `v_{n+1} ≤ θ v_n + b` with `θ = 1` is satisfied by the constant sequence, while
  **`recursion_theta_lt_one`** gives the loss `v_n ≤ θⁿ v_0 + b/(1−θ)` for `θ < 1`.
  (b) **`unit_fails_proportion_holds`**: weights with `W_ver = W_hor` (a wide invariant rectangle
  carrying half the weight) satisfy `W_ver ≥ ½ (W_ver + W_hor)` and violate
  `W_ver ≥ W_tot − E` as soon as `W_hor > E`.
* **R221** (short escape). **`card_le_pow_of_branching`**: pieces of depth `k` with branching at
  most `p̄` number at most `p̄^k`; **`geom_sum_lt_pow`**: depths `< N` give fewer than `p̄^N` pieces.
  **`tautological_reading`**: the reading with "that level = s" is `W_s ≤ K W_s + C`, true for
  `K ≥ 1`, `C ≥ 0`; **`next_level_reading_fails`**: the reading `W_s ≤ K W_{s+1} + C` fails for a
  positive sequence of widths for all `K`, `C`, so it is a statement about the dynamics.
-/

namespace MLC.Foundations.Ill

open Finset

/-! ### R211: continued-fraction length -/

/-- The number of division steps of the Euclidean algorithm on `(a, b)`: the number of partial
quotients of the continued fraction of `a / b`. -/
def euclidSteps : ℕ → ℕ → ℕ
  | _, 0 => 0
  | a, b + 1 => euclidSteps (b + 1) (a % (b + 1)) + 1
termination_by _ b => b
decreasing_by exact Nat.mod_lt _ (Nat.succ_pos b)

lemma euclidSteps_succ (a b : ℕ) : euclidSteps a (b + 1) = euclidSteps (b + 1) (a % (b + 1)) + 1 := by
  rw [euclidSteps]

lemma euclidSteps_of_pos (a : ℕ) {b : ℕ} (hb : 0 < b) :
    euclidSteps a b = euclidSteps b (a % b) + 1 := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
  exact euclidSteps_succ a b

/-- `F_{n+3} / F_{n+2}` has `n + 1` division steps. -/
theorem euclidSteps_fib_succ (n : ℕ) : euclidSteps (Nat.fib (n + 3)) (Nat.fib (n + 2)) = n + 1 := by
  induction n with
  | zero =>
    have h3 : Nat.fib 3 = 2 := by decide
    have h2 : Nat.fib 2 = 1 := by decide
    simp only [zero_add, h3, h2]
    rw [euclidSteps_succ, euclidSteps]
  | succ n ih =>
    have hpos : 0 < Nat.fib (n + 3) := Nat.fib_pos.2 (by omega)
    rw [euclidSteps_of_pos _ hpos]
    have hmod : Nat.fib (n + 1 + 3) % Nat.fib (n + 3) = Nat.fib (n + 2) := by
      have h1 : Nat.fib (n + 1 + 3) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
        rw [show n + 1 + 3 = (n + 2) + 2 by ring, Nat.fib_add_two]
      have h2 : Nat.fib (n + 2) < Nat.fib (n + 3) := Nat.fib_lt_fib_succ (by omega)
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    rw [hmod, show n + 1 + 2 = n + 3 by ring, ih]

/-- **The rotation number `F_{n+2}/F_{n+3}` has `n + 2` partial quotients.** -/
theorem euclidSteps_fib (n : ℕ) : euclidSteps (Nat.fib (n + 2)) (Nat.fib (n + 3)) = n + 2 := by
  have hpos : 0 < Nat.fib (n + 3) := Nat.fib_pos.2 (by omega)
  have hlt : Nat.fib (n + 2) < Nat.fib (n + 3) := Nat.fib_lt_fib_succ (by omega)
  rw [euclidSteps_of_pos _ hpos, Nat.mod_eq_of_lt hlt, euclidSteps_fib_succ]

/-- **Rotation numbers in `(0, 1)` have unbounded continued-fraction length.** -/
theorem exists_cf_length_gt (L : ℕ) :
    ∃ p q : ℕ, 0 < p ∧ p < q ∧ Nat.Coprime p q ∧ L < euclidSteps p q := by
  refine ⟨Nat.fib (L + 2), Nat.fib (L + 3), Nat.fib_pos.2 (by omega),
    Nat.fib_lt_fib_succ (by omega), ?_, by rw [euclidSteps_fib]; omega⟩
  exact Nat.fib_coprime_fib_succ (L + 2)

/-! ### R216: no monotone comparison -/

/-- **No comparison `W_ql ≤ F(W_ps)` with `F` nondecreasing** when the pseudo-Siegel widths are
bounded and the quadratic-like widths are unbounded. -/
theorem not_exists_monotone_comparison (Wps Wql : ℕ → ℝ) {B : ℝ} (hB : ∀ k, Wps k ≤ B)
    (hunb : ∀ M : ℝ, ∃ k, M < Wql k) :
    ¬ ∃ F : ℝ → ℝ, Monotone F ∧ ∀ k, Wql k ≤ F (Wps k) := by
  rintro ⟨F, hF, h⟩
  obtain ⟨k, hk⟩ := hunb (F B)
  exact absurd ((h k).trans (hF (hB k))) (not_le.2 hk)

/-! ### R218: satellite levels -/

/-- **A permutation of the petals preserves the total weight**: the transition of the bush model
of a satellite flower is a permutation matrix, of growth rate `1`. -/
theorem permutation_preserves_total {q : ℕ} (σ : Equiv.Perm (Fin q)) (w : Fin q → ℝ) :
    ∑ i, w (σ i) = ∑ i, w i :=
  Equiv.sum_comp σ w

/-- **With `θ = 1` the recursion loses nothing**: the constant sequence satisfies it. -/
theorem recursion_theta_one_no_loss (v₀ b : ℝ) (hb : 0 ≤ b) :
    ∃ v : ℕ → ℝ, v 0 = v₀ ∧ (∀ n, v (n + 1) ≤ 1 * v n + b) ∧ ∀ n, v n = v₀ :=
  ⟨fun _ => v₀, rfl, fun _ => by linarith, fun _ => rfl⟩

/-- **With `θ < 1` the recursion loses weight**: `v_n ≤ θⁿ v_0 + b/(1−θ)`. -/
theorem recursion_theta_lt_one {θ b : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hb : 0 ≤ b) (v : ℕ → ℝ)
    (h : ∀ n, v (n + 1) ≤ θ * v n + b) (n : ℕ) : v n ≤ θ ^ n * v 0 + b / (1 - θ) := by
  have hd : 0 < 1 - θ := by linarith
  have hfix : θ * (b / (1 - θ)) + b = b / (1 - θ) := by
    have : b / (1 - θ) * (1 - θ) = b := div_mul_cancel₀ _ hd.ne'
    linarith
  induction n with
  | zero => simp; exact div_nonneg hb hd.le
  | succ n ih =>
    calc v (n + 1) ≤ θ * v n + b := h n
      _ ≤ θ * (θ ^ n * v 0 + b / (1 - θ)) + b := by gcongr
      _ = θ ^ (n + 1) * v 0 + (θ * (b / (1 - θ)) + b) := by ring
      _ = θ ^ (n + 1) * v 0 + b / (1 - θ) := by rw [hfix]

/-- **A wide invariant rectangle: the proportion form holds and the unit-constant comparison
fails.** -/
theorem unit_fails_proportion_holds (E : ℝ) :
    ∃ v h : ℝ, 0 ≤ v ∧ 0 ≤ h ∧ (1 / 2) * (v + h) ≤ v ∧ ¬ (v + h - E ≤ v) := by
  refine ⟨|E| + 1, |E| + 1, by positivity, by positivity, by linarith, fun h => ?_⟩
  have := le_abs_self E
  linarith

/-! ### R221: short escape -/

/-- **Pieces with branching at most `p̄`**: if every piece of depth `k + 1` has a parent of depth `k`
and every piece has at most `p̄` children, there are at most `p̄ᵏ` pieces of depth `k`. -/
theorem card_le_pow_of_branching {α : Type*} [DecidableEq α] (L : ℕ → Finset α)
    (parent : α → α) (p : ℕ) (h0 : (L 0).card ≤ 1)
    (hpar : ∀ k, ∀ x ∈ L (k + 1), parent x ∈ L k)
    (hbr : ∀ k, ∀ y ∈ L k, ((L (k + 1)).filter fun x => parent x = y).card ≤ p) (k : ℕ) :
    (L k).card ≤ p ^ k := by
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    have h := Finset.card_le_mul_card_image_of_maps_to (hpar k) p (hbr k)
    calc (L (k + 1)).card ≤ p * (L k).card := h
      _ ≤ p * p ^ k := Nat.mul_le_mul_left p ih
      _ = p ^ (k + 1) := by ring

/-- **The depths below `N` carry fewer than `p̄^N` pieces** for `p̄ ≥ 2`. -/
theorem geom_sum_lt_pow {p : ℕ} (hp : 2 ≤ p) (N : ℕ) : ∑ k ∈ range N, p ^ k < p ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, pow_succ]
    nlinarith [pow_pos (show 0 < p by omega) N]

/-- **The reading "that level = s" is a tautology.** -/
theorem tautological_reading (W : ℕ → ℝ) (hW : ∀ s, 0 ≤ W s) {K C : ℝ} (hK : 1 ≤ K)
    (hC : 0 ≤ C) (s : ℕ) : W s ≤ K * W s + C := by
  nlinarith [hW s]

/-- **The reading `W_s ≤ K W_{s+1} + C` does not follow from the structure of a tower**: the
positive widths `W_{2j} = j + 1`, `W_{2j+1} = 1` violate it for all `K`, `C`. -/
theorem next_level_reading_fails :
    ∃ W : ℕ → ℝ, (∀ s, 0 < W s) ∧ ∀ K C : ℝ, ∃ s, K * W (s + 1) + C < W s := by
  refine ⟨fun s => if s % 2 = 0 then (s / 2 : ℕ) + 1 else 1, fun s => by dsimp only; split_ifs <;> positivity,
    fun K C => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (|K| + |C|)
  refine ⟨2 * j, ?_⟩
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j) % 2 = 0 := by omega
  have h3 : 2 * j / 2 = j := by omega
  simp only [h1, h2, h3, ite_true, ite_false, mul_one]
  have := le_abs_self K
  have := le_abs_self C
  linarith

end MLC.Foundations.Ill
