import Mathlib.Topology.Order.Compact
import Yoccoz.Quadratic.Complex.Green

/-!
# Escape rate and exit time of the critical orbit

Let `G_c` be the Green function of the filled Julia set `K_c` of `f_c(z) = z² + c`
(`MLC.Quadratic.green_function`, with `G_c ∘ f_c = 2 G_c`; Carleson–Gamelin, *Complex dynamics*,
§VIII.3; Milnor, *Dynamics in one complex variable*, §9 and Thm 9.5 for the parameter version
`G_M(c) = G_c(c)` of Douady–Hubbard).

* `green_two_sided_of_exit`: if the orbit of `z` lies, at time `n`, in a region where
  `a ≤ G_c ≤ b`, then `a 2^{-n} ≤ G_c(z) ≤ b 2^{-n}` (exact consequence of the functional equation).
* `exists_green_bounds_of_isCompact`: on a nonempty compact set `A` disjoint from `K_c`
  (for example the closed exit annulus `V̄ ∖ U'` of a quadratic-like restriction whose
  domain `U'` contains `K_c`) there are constants `0 < a ≤ b` with `a ≤ G_c ≤ b` on `A`.
* `green_comparable_two_pow_exit`: hence, if `k` is the exit time of `z` (the first time the orbit
  lands in `A`), `G_c(z) ≍ 2^{-k}` with the constants `a, b` of `A`.

This is part (i) of register entry R153 for a single parameter. The register asks for constants
depending only on the modulus bound `μ₀`; that uniformity is the compactness of quadratic-like
maps of modulus `≥ μ₀` (McMullen, *Complex dynamics and renormalization*, Ch. 5), which is not
proved here.
-/

namespace MLC.Foundations.New

open MLC.Quadratic

/-- **Escape rate from the exit time.** If `a ≤ G_c(f_c^n z) ≤ b` then
`a / 2^n ≤ G_c z ≤ b / 2^n`. -/
theorem green_two_sided_of_exit (c z : ℂ) (n : ℕ) {a b : ℝ}
    (ha : a ≤ green_function c (orbit c z n)) (hb : green_function c (orbit c z n) ≤ b) :
    a / 2 ^ n ≤ green_function c z ∧ green_function c z ≤ b / 2 ^ n := by
  rw [green_function_iterate] at ha hb
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  constructor
  · rw [div_le_iff₀ h2]; linarith
  · rw [le_div_iff₀ h2]; linarith

/-- **Two-sided bounds of the Green function on a compact set off the filled Julia set.** -/
theorem exists_green_bounds_of_isCompact (c : ℂ) {A : Set ℂ} (hA : IsCompact A)
    (hne : A.Nonempty) (hK : Disjoint A (K c)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ z ∈ A, a ≤ green_function c z ∧ green_function c z ≤ b := by
  have hcont := (continuous_green_function c).continuousOn (s := A)
  obtain ⟨z₁, hz₁, hmin⟩ := hA.exists_isMinOn hne hcont
  obtain ⟨z₂, hz₂, hmax⟩ := hA.exists_isMaxOn hne hcont
  refine ⟨green_function c z₁, green_function c z₂,
    (green_function_pos_iff_not_mem_K c z₁).2 (Set.disjoint_left.1 hK hz₁),
    hmax hz₁, fun z hz => ⟨hmin hz, hmax hz⟩⟩

/-- **The escape rate is comparable to `2^{-k}`, `k` the exit time.** For a nonempty compact
`A` disjoint from `K_c` there are `0 < a ≤ b` such that every `z` whose orbit is in `A` at time `k`
satisfies `a 2^{-k} ≤ G_c(z) ≤ b 2^{-k}`. -/
theorem green_comparable_two_pow_exit (c : ℂ) {A : Set ℂ} (hA : IsCompact A)
    (hne : A.Nonempty) (hK : Disjoint A (K c)) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ (z : ℂ) (k : ℕ), orbit c z k ∈ A →
      a / 2 ^ k ≤ green_function c z ∧ green_function c z ≤ b / 2 ^ k := by
  obtain ⟨a, b, ha, hab, hbd⟩ := exists_green_bounds_of_isCompact c hA hne hK
  exact ⟨a, b, ha, hab, fun z k hz =>
    green_two_sided_of_exit c z k (hbd _ hz).1 (hbd _ hz).2⟩

/-- **Comparison of two exit times.** Under the bounds of `A`, two points with exit times `k ≤ k'`
have escape rates in ratio at least `(a / b) 2^{k' - k}`. -/
theorem green_ratio_of_exit (c : ℂ) {a b : ℝ} (ha : 0 < a)
    {A : Set ℂ} (hbd : ∀ z ∈ A, a ≤ green_function c z ∧ green_function c z ≤ b)
    {z z' : ℂ} {k k' : ℕ} (hz : orbit c z k ∈ A) (hz' : orbit c z' k' ∈ A) :
    a * green_function c z' * 2 ^ k' ≤ b * green_function c z * 2 ^ k := by
  have h1 := green_two_sided_of_exit c z k (hbd _ hz).1 (hbd _ hz).2
  have h2 := green_two_sided_of_exit c z' k' (hbd _ hz').1 (hbd _ hz').2
  have p1 : (0 : ℝ) < 2 ^ k := by positivity
  have p2 : (0 : ℝ) < 2 ^ k' := by positivity
  have e1 : a ≤ green_function c z * 2 ^ k := by
    have := h1.1; rwa [div_le_iff₀ p1] at this
  have e2 : green_function c z' * 2 ^ k' ≤ b := by
    have := h2.2; rwa [le_div_iff₀ p2] at this
  have hb : 0 ≤ b := le_trans ha.le ((hbd _ hz).1.trans (hbd _ hz).2)
  have g0 : 0 ≤ green_function c z' * 2 ^ k' :=
    mul_nonneg (green_function_nonneg c z') p2.le
  calc a * green_function c z' * 2 ^ k' = a * (green_function c z' * 2 ^ k') := by ring
    _ ≤ (green_function c z * 2 ^ k) * b := mul_le_mul e1 e2 g0 (mul_nonneg (green_function_nonneg c z) p1.le)
    _ = b * green_function c z * 2 ^ k := by ring

/-- Non-vacuity: for `c = 0`, the point `3` is a compact set disjoint from `K_0` (it escapes). -/
theorem exists_green_bounds_example :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ z ∈ ({3} : Set ℂ),
      a ≤ green_function 0 z ∧ green_function 0 z ≤ b := by
  refine exists_green_bounds_of_isCompact 0 isCompact_singleton (Set.singleton_nonempty _) ?_
  rw [Set.disjoint_singleton_left, ← green_function_pos_iff_not_mem_K]
  refine green_function_pos_of_large_norm 0 3 ?_
  simp [escape_bound, R]
  norm_num

/-- **A conjugacy preserves the exit count** (part (ii) of R153). If `h` conjugates `f` to `g`
along the orbit of `x` (`h ∘ f = g ∘ h`) and carries the domain `U` exactly onto `U'` along it
(`h y ∈ U' ↔ y ∈ U`), then the orbits of `x` and `h x` are in `U`, resp. `U'`, at the same times;
in particular their exit times coincide. -/
theorem exit_times_eq {X Y : Type*} {f : X → X} {g : Y → Y} {h : X → Y}
    (hconj : ∀ y, h (f y) = g (h y)) {U : Set X} {U' : Set Y} (hU : ∀ y, h y ∈ U' ↔ y ∈ U)
    (x : X) (n : ℕ) : g^[n] (h x) ∈ U' ↔ f^[n] x ∈ U := by
  have hit : ∀ n, g^[n] (h x) = h (f^[n] x) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', hconj]
  rw [hit, hU]

open Classical in
/-- The exit time `k = min {n : f^n x ∉ U}` is the same for conjugate orbits. -/
theorem exit_time_eq {X Y : Type*} {f : X → X} {g : Y → Y} {h : X → Y}
    (hconj : ∀ y, h (f y) = g (h y)) {U : Set X} {U' : Set Y} (hU : ∀ y, h y ∈ U' ↔ y ∈ U)
    (x : X) (hex : ∃ n, f^[n] x ∉ U) (hex' : ∃ n, g^[n] (h x) ∉ U') :
    Nat.find hex' = Nat.find hex := by
  have e : ∀ n, g^[n] (h x) ∉ U' ↔ f^[n] x ∉ U := fun n => not_congr (exit_times_eq hconj hU x n)
  apply le_antisymm
  · exact Nat.find_min' hex' ((e _).2 (Nat.find_spec hex))
  · exact Nat.find_min' hex ((e _).1 (Nat.find_spec hex'))

end MLC.Foundations.New
