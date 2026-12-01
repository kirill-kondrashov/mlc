import Mathlib

/-!
# Distortion of a positive eigenvector along paths

The valuation of Kahn–Kapiamba–Lyubich (arXiv:2606.27272, §2) weighs an arc `α` by
`l(α)² = v(α)² w(α)`, built from positive eigenvectors `v`, `w` of the Hubbard matrix `T` of the
critically periodic model and of its transpose. The constants that convert between the value
`val(X) = ∑ X(α) l(α)²` of a diagram and its norm `‖X‖₁` are the extreme values `u_min`, `u_max` of
`l`, so the *distortion* `u_max / u_min` of the eigenvectors enters the threshold of the loss of
horizontal weight quadratically. This module proves the elementary bound on the distortion in terms
of the diameter of the Markov graph.

* `eigen_step`: if `T ≥ 0` has the eigenvector `v ≥ 0` with eigenvalue `λ` (`∑_k T_{jk} v_k = λ v_j`)
  and `T_{jk} ≥ 1`, then `v_k ≤ λ v_j`;
* `eigen_ratio_le`: along a path of `d` steps of the graph of `T`, `v_end ≤ λ^d v_start`;
* `eigen_distortion_le`: if every vertex reaches every other in at most `D` steps and `λ ≥ 1`, then
  `v_j ≤ λ^D v_i` for all `i`, `j`;
* `lam_pow_diam_le`: the case split that turns a diameter bound into a polynomial bound on `λ^D`:
  if the diameter is at most `C p` when `λ ≤ 1 + r log p / (C p)` and `D log λ ≤ r log p` otherwise,
  then `λ^D ≤ p^r`;
* `no_near_self_dominating_arith` and `no_near_self_dominating_kkl`: the arithmetic of the proof of
  Proposition `no-near-self-dominating`. The value of a diagram satisfies `val(g^*Z) ≤ ρ val(Z)` with
  `ρ = λ^{-p} ≤ 1/2`, the value is monotone for domination, and the value of the error `Z - Y` is at
  most `4 b² L² u_max² ‖Z - Y‖` while `val(Z) ≥ u_min² ‖Z‖`; these are contradictory as soon as
  `4 δ b² L² (u_max/u_min)² < 1/2`;
* `valuation_length_identities`: the eigenvector identities of the valuation, `∑ l(α) = l(β)` along
  `ι_n` and `∑ l(α)² = λ^{-n} l(β)²` along `f^n`.

So the distortion is at most `λ^{diam}`: for the Hubbard matrix of a tree map of period `p` with
core eigenvalue `λ ≤ 2` and a Markov graph of diameter `O(p)` this is `2^{O(p)}`, an exponential in
`p` unless more is known. What is not proved: any bound on the diameter or on `λ^{diam}` for
Hubbard matrices; those are the open leaves of the tree (`D.2.3.A2.3.2.2`).
-/

namespace MLC.Research.WD1

open Finset

/-- `Reach adj d i j`: the vertex `j` is reached from `i` by a walk of `d` steps of the relation
`adj`. -/
inductive Reach {ι : Type*} (adj : ι → ι → Prop) : ℕ → ι → ι → Prop
  | refl (i : ι) : Reach adj 0 i i
  | step {d : ℕ} {i j k : ι} : Reach adj d i j → adj j k → Reach adj (d + 1) i k

/-- **One step of the eigenvector.** If `T ≥ 0`, `T v = λ v` with `v ≥ 0` and `T_{jk} ≥ 1`, then
`v_k ≤ λ v_j`. -/
theorem eigen_step {ι : Type*} [Fintype ι] (T : ι → ι → ℝ) (v : ι → ℝ) (lam : ℝ)
    (hT : ∀ j k, 0 ≤ T j k) (hv : ∀ k, 0 ≤ v k) (heig : ∀ j, ∑ k, T j k * v k = lam * v j)
    {j k : ι} (hjk : 1 ≤ T j k) : v k ≤ lam * v j := by
  rw [← heig j]
  calc v k = 1 * v k := (one_mul _).symm
    _ ≤ T j k * v k := mul_le_mul_of_nonneg_right hjk (hv k)
    _ ≤ ∑ k', T j k' * v k' :=
        Finset.single_le_sum (f := fun k' => T j k' * v k') (fun k' _ => mul_nonneg (hT j k') (hv k'))
          (Finset.mem_univ k)

/-- **The eigenvector grows by at most `λ` per step.** -/
theorem eigen_ratio_le {ι : Type*} {adj : ι → ι → Prop} {v : ι → ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    (hstep : ∀ j k, adj j k → v k ≤ lam * v j) {d : ℕ} {i j : ι} (h : Reach adj d i j) :
    v j ≤ lam ^ d * v i := by
  induction h with
  | refl i => simp
  | step hr hadj ih =>
    rename_i d i j k
    calc v k ≤ lam * v j := hstep j k hadj
      _ ≤ lam * (lam ^ d * v i) := mul_le_mul_of_nonneg_left ih hlam
      _ = lam ^ (d + 1) * v i := by ring

/-- **The distortion is at most `λ^{diam}`.** If every vertex reaches every other in at most `D` steps
and `λ ≥ 1`, then `v_j ≤ λ^D v_i` for all `i`, `j`. -/
theorem eigen_distortion_le {ι : Type*} {adj : ι → ι → Prop} {v : ι → ℝ} {lam : ℝ} (hlam : 1 ≤ lam)
    (hv : ∀ i, 0 ≤ v i) (hstep : ∀ j k, adj j k → v k ≤ lam * v j) {D : ℕ}
    (hdiam : ∀ i j, ∃ d ≤ D, Reach adj d i j) (i j : ι) : v j ≤ lam ^ D * v i := by
  obtain ⟨d, hd, hr⟩ := hdiam i j
  calc v j ≤ lam ^ d * v i := eigen_ratio_le (by linarith) hstep hr
    _ ≤ lam ^ D * v i := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam hd) (hv i)

/-- **Two regimes for `λ^{diam} ≤ p^r`.** If `λ ≤ 1 + r log p / (C p)` forces `D ≤ C p` (low entropy,
diameter of order `p`) and `λ > 1 + r log p / (C p)` forces `D log λ ≤ r log p` (high entropy,
diameter of order `log p / log λ`), then `λ^D ≤ p^r`. -/
theorem lam_pow_diam_le {lam : ℝ} {D p C r : ℕ} (hlam : 1 ≤ lam) (hp : 1 ≤ p) (hC : 1 ≤ C)
    (hlow : lam ≤ 1 + r * Real.log p / (C * p) → D ≤ C * p)
    (hhigh : 1 + r * Real.log p / (C * p) < lam → (D : ℝ) * Real.log lam ≤ r * Real.log p) :
    lam ^ D ≤ (p : ℝ) ^ r := by
  have hlam0 : 0 < lam := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hC0 : (0 : ℝ) < C := by exact_mod_cast hC
  have hCp : (0 : ℝ) < C * p := mul_pos hC0 hp0
  have hpow : ∀ (x : ℝ) (n : ℕ), 0 < x → x ^ n = Real.exp (n * Real.log x) := fun x n hx => by
    rw [Real.exp_nat_mul, Real.exp_log hx]
  rw [hpow lam D hlam0, hpow (p : ℝ) r hp0]
  refine Real.exp_le_exp.2 ?_
  by_cases hcase : lam ≤ 1 + r * Real.log p / (C * p)
  · have hD : (D : ℝ) ≤ C * p := by exact_mod_cast hlow hcase
    have h1 : Real.log lam ≤ lam - 1 := Real.log_le_sub_one_of_pos hlam0
    have h2 : (lam - 1) * (C * p) ≤ r * Real.log p := by
      have : lam - 1 ≤ r * Real.log p / (C * p) := by linarith
      rwa [le_div_iff₀ hCp] at this
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hl0 : 0 ≤ lam - 1 := by linarith
    calc (D : ℝ) * Real.log lam ≤ D * (lam - 1) := mul_le_mul_of_nonneg_left h1 hD0
      _ ≤ (C * p) * (lam - 1) := mul_le_mul_of_nonneg_right hD hl0
      _ = (lam - 1) * (C * p) := mul_comm _ _
      _ ≤ r * Real.log p := h2
  · exact hhigh (not_le.1 hcase)

/-- **No near self-domination: the contradiction.** Let `VZ = val(Z)`, `VY = val(Y)`, `VD = val(Z - Y)`,
`VG = val(g^*Z)`. If the value splits additively (`VZ = VY + VD`), is monotone for domination
(`VY ≤ VG`), contracts under the pull-back (`VG ≤ ρ VZ` with `ρ < 1`), controls the norm from below
(`a ‖Z‖ ≤ VZ`) and the error from above (`VD ≤ A ‖Z - Y‖`), and `‖Z - Y‖ ≤ δ ‖Z‖` with
`A δ < (1 - ρ) a`, then `False`. -/
theorem no_near_self_dominating_arith {VZ VY VD VG nZ nD a A ρ δ : ℝ} (hρ : ρ < 1)
    (hA : 0 ≤ A) (hnZ : 0 < nZ) (hVZ : a * nZ ≤ VZ) (hsplit : VZ = VY + VD)
    (hVD : VD ≤ A * nD) (hnD : nD ≤ δ * nZ) (hdom : VY ≤ VG) (hcontr : VG ≤ ρ * VZ)
    (hδ : A * δ < (1 - ρ) * a) : False := by
  have h1 : (1 - ρ) * VZ ≤ A * δ * nZ := by
    have : A * nD ≤ A * (δ * nZ) := mul_le_mul_of_nonneg_left hnD hA
    nlinarith
  have h2 : (1 - ρ) * (a * nZ) ≤ (1 - ρ) * VZ :=
    mul_le_mul_of_nonneg_left hVZ (by linarith)
  have h3 : A * δ * nZ < (1 - ρ) * a * nZ := mul_lt_mul_of_pos_right hδ hnZ
  nlinarith

/-- **The constants of Kahn–Kapiamba–Lyubich.** With `ρ = 1/2` (the core eigenvalue satisfies
`λ_F^p ≥ 2`), `a = u_min²` and `A = 4 b² L² u_max²` (arcs of combinatorial length at most `L` meet
the dual Hubbard arcs at most `2 b L` times), the contradiction holds as soon as
`4 δ b² L² (u_max / u_min)² < 1/2`: the threshold `δ` depends on `b`, `L` and the distortion
`u_max / u_min` only, and not on the period `p`. -/
theorem no_near_self_dominating_kkl {VZ VY VD VG nZ nD umin umax b L δ : ℝ} (hmin : 0 < umin)
    (hnZ : 0 < nZ) (hVZ : umin ^ 2 * nZ ≤ VZ) (hsplit : VZ = VY + VD)
    (hVD : VD ≤ 4 * b ^ 2 * L ^ 2 * umax ^ 2 * nD) (hnD : nD ≤ δ * nZ) (hdom : VY ≤ VG)
    (hcontr : VG ≤ VZ / 2) (hδ : 4 * δ * b ^ 2 * L ^ 2 * (umax ^ 2 / umin ^ 2) < 1 / 2) :
    False := by
  have hA : 0 ≤ 4 * b ^ 2 * L ^ 2 * umax ^ 2 := by positivity
  refine no_near_self_dominating_arith (ρ := 1 / 2) (by norm_num) hA hnZ hVZ
    hsplit hVD hnD hdom (by linarith) ?_
  have hu : 0 < umin ^ 2 := pow_pos hmin 2
  have h := mul_lt_mul_of_pos_right hδ hu
  have e : 4 * δ * b ^ 2 * L ^ 2 * (umax ^ 2 / umin ^ 2) * umin ^ 2 =
      4 * b ^ 2 * L ^ 2 * umax ^ 2 * δ := by
    field_simp
  rw [e] at h
  linarith

/-- **The identities of the valuation** (Kahn–Kapiamba–Lyubich, proof of Theorem `value`). Let
`x i = v(f^n_* α_i)` over the pull-backs `α_i` (`i ∈ A`) of an arc `β` along `ι_n` with
`∑ x = λ^n v(β)` (the eigenvector identity for `T^n`), and `y i = w(ι_{n*} α_i)` over the
pull-backs (`i ∈ B`) along `f^n` with `∑ y = λ^n w(β)` (the same for the transpose). With
`l(α) = λ^{-n} v(f^n_* α) √(w(ι_{n*} α))`, the lengths along `ι_n` add up, `∑ l(α) = v(β) √(w(β))
= l(β)`, and the squares along `f^n` contract, `∑ l(α)² = λ^{-n} l(β)²`. -/
theorem valuation_length_identities {ι : Type*} (A B : Finset ι) (x y : ι → ℝ) {lam V W : ℝ}
    (n : ℕ) (hlam : 0 < lam) (hx : ∑ i ∈ A, x i = lam ^ n * V)
    (hy : ∑ i ∈ B, y i = lam ^ n * W) (hy0 : ∀ i ∈ B, 0 ≤ y i) (hW : 0 ≤ W) :
    ∑ i ∈ A, (lam ^ n)⁻¹ * x i * Real.sqrt W = V * Real.sqrt W ∧
      ∑ i ∈ B, ((lam ^ n)⁻¹ * V * Real.sqrt (y i)) ^ 2 = (lam ^ n)⁻¹ * (V * Real.sqrt W) ^ 2 := by
  have hl : lam ^ n ≠ 0 := (pow_pos hlam n).ne'
  have e : (V * Real.sqrt W) ^ 2 = V ^ 2 * W := by rw [mul_pow, Real.sq_sqrt hW]
  constructor
  · calc ∑ i ∈ A, (lam ^ n)⁻¹ * x i * Real.sqrt W
        = ((lam ^ n)⁻¹ * Real.sqrt W) * ∑ i ∈ A, x i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = V * Real.sqrt W := by rw [hx]; field_simp
  · calc ∑ i ∈ B, ((lam ^ n)⁻¹ * V * Real.sqrt (y i)) ^ 2
        = ((lam ^ n)⁻¹ * V) ^ 2 * ∑ i ∈ B, y i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [mul_pow, Real.sq_sqrt (hy0 i hi)]
      _ = (lam ^ n)⁻¹ * (V * Real.sqrt W) ^ 2 := by
          rw [hy, e]
          field_simp

end MLC.Research.WD1
