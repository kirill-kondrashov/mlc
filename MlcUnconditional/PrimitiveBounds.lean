import MlcUnconditional.BushInside

/-!
# A priori bounds for primitive levels of bounded type

For stage 7 of `docs/plans/bounded_satellites.md`; `docs/independent`, Section 12, the theorem on a priori bounds for primitive levels of bounded type. The result is known by J. Kahn (2006); the proof is the one of the preprint. No code of Kurik, no result of Jaswal.

* `PrimTower`: infinitely many primitive levels in each other, with quotients of the periods between `2` and `b`.
* `eventually_le_of_contract`: a sequence with `x (n + N) ≤ x n / 2 + C` is at last at most `2 C + 1`.
* **`PrimTower.bounded`**: the annular widths of the levels are at last at most a constant that depends on `b` only.
* **`PrimTower.a_priori_bounds`**: so the return maps have quadratic-like restrictions in whose ranges the capacities of the small Julia sets are at most a constant that depends on `b` only.
-/

open Set Filter Topology Metric Complex
open scoped ENNReal

namespace MLC.Waves

open MLC.Tiles MLC.Quadratic MLC.Covering MLC.Research.WDY

noncomputable section

/-- **Infinitely many primitive levels of bounded type** `b` of `z² + c`: the cycles `J n` of `q n` bushes, `J n (z n)` the bush of `0`. -/
structure PrimTower (c : ℂ) (b : ℕ) (q : ℕ → ℕ) (J : ∀ n, Fin (q n) → Set ℂ) (next : ∀ n, Fin (q n) → Fin (q n)) (z : ∀ n, Fin (q n)) : Prop where
  three : ∀ n, 3 ≤ q n
  ratio : ∀ n, ∃ r, 2 ≤ r ∧ r ≤ b ∧ q (n + 1) = q n * r
  cyc : ∀ n, PrimCycle (Homeomorph.refl ℂ) c (J n) (next n)
  orb : ∀ n i j, ∃ m, (next n)^[m] i = j
  sub : ∀ n i, J n i ⊆ MLC.Quadratic.K c
  inside : ∀ n i, ∃ j, J (n + 1) i ⊆ J n j
  zero : ∀ n, (0 : ℂ) ∈ J n (z n)

/-- A sequence that is contracted every `N` steps. -/
lemma eventually_le_of_contract {x : ℕ → ℝ} {N : ℕ} (hN : 0 < N) {C : ℝ} (h : ∀ n, x (n + N) ≤ x n / 2 + C) : ∃ n₀, ∀ n ≥ n₀, x n ≤ 2 * C + 1 := by
  have h1 : ∀ r k, x (r + k * N) - 2 * C ≤ (1 / 2) ^ k * (x r - 2 * C) := fun r k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := h (r + k * N)
      rw [show r + (k + 1) * N = r + k * N + N by ring, pow_succ]
      linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ r < N, x r - 2 * C ≤ B := by
    obtain ⟨B, hB⟩ := ((Finset.range N).image fun r => x r - 2 * C).bddAbove
    exact ⟨B, fun r hr => hB (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 hr)))⟩
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (|B| + 1) by positivity) (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨k₀ * N, fun n hn => ?_⟩
  have h2 := h1 (n % N) (n / N)
  rw [mul_comm (n / N), Nat.mod_add_div] at h2
  have h3 : k₀ ≤ n / N := (Nat.le_div_iff_mul_le hN).2 hn
  have h4 : (1 / 2 : ℝ) ^ (n / N) ≤ 1 / (|B| + 1) := (pow_le_pow_of_le_one (by norm_num) (by norm_num) h3).trans hk₀.le
  have h5 : x (n % N) - 2 * C ≤ |B| + 1 := (hB _ (Nat.mod_lt _ hN)).trans ((le_abs_self B).trans (by linarith))
  have h6 : (1 / 2 : ℝ) ^ (n / N) * (x (n % N) - 2 * C) ≤ 1 := by
    calc (1 / 2 : ℝ) ^ (n / N) * (x (n % N) - 2 * C) ≤ (1 / 2) ^ (n / N) * (|B| + 1) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ 1 / (|B| + 1) * (|B| + 1) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 1 := by field_simp
  linarith

namespace PrimTower

variable {c : ℂ} {b : ℕ} {q : ℕ → ℕ} {J : ∀ n, Fin (q n) → Set ℂ} {next : ∀ n, Fin (q n) → Fin (q n)} {z : ∀ n, Fin (q n)}

lemma ratio_iterate (T : PrimTower c b q J next z) (n N : ℕ) : ∃ p, 2 ^ N ≤ p ∧ p ≤ b ^ N ∧ q (n + N) = q n * p := by
  induction N with
  | zero => exact ⟨1, by simp, by simp, by simp⟩
  | succ N ih =>
    obtain ⟨p, h1, h2, h3⟩ := ih
    obtain ⟨r, h4, h5, h6⟩ := T.ratio (n + N)
    exact ⟨p * r, by rw [pow_succ]; exact Nat.mul_le_mul h1 h4, by rw [pow_succ]; exact Nat.mul_le_mul h2 h5, by rw [← add_assoc, h6, h3, mul_assoc]⟩

lemma inside_iterate (T : PrimTower c b q J next z) (n N : ℕ) : ∀ i, ∃ j, J (n + N) i ⊆ J n j := by
  induction N with
  | zero => exact fun i => ⟨i, subset_rfl⟩
  | succ N ih =>
    intro i
    obtain ⟨j, hj⟩ := T.inside (n + N) i
    obtain ⟨l, hl⟩ := ih j
    exact ⟨l, hj.trans hl⟩

/-- **The annular widths of the levels are bounded**, by a constant that depends on the type only. -/
theorem bounded (b : ℕ) : ∃ B : ℝ, ∀ {c : ℂ} {q : ℕ → ℕ} {J : ∀ n, Fin (q n) → Set ℂ} {next : ∀ n, Fin (q n) → Fin (q n)} {z : ∀ n, Fin (q n)}, c ∈ MandelbrotSet → PrimTower c b q J next z →
    ∃ n₀, ∀ n ≥ n₀, ∀ g, AnnGen (surface c (J n) 1) (J n (z n)) g → Real.log g ≤ B := by
  obtain ⟨A, hA, hin⟩ := PrimCycle.width_inside
  choose! C hC hin using hin
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (2 * A + 3) (one_lt_two : (1 : ℝ) < 2)
  have hN3 : 3 ≤ 2 ^ N := by
    have : (3 : ℝ) < 2 ^ N := by linarith
    exact_mod_cast this.le
  have hN0 : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; norm_num at hN3
    · exact h
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, ∀ p ≤ b ^ N, C p ≤ C' := by
    obtain ⟨B, hB⟩ := ((Finset.range (b ^ N + 1)).image C).bddAbove
    exact ⟨B, fun p hp => hB (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))⟩
  refine ⟨2 * C' + 1, fun {c q J next z} hc T => ?_⟩
  have hex : ∀ n, ∃ g, AnnGen (surface c (J n) 1) (J n (z n)) g := fun n => by
    have h1 := (nest_green (T.cyc n) hc (T.three n) (T.sub n) (T.orb n)).exists_annGen (z n)
    rwa [tsurf_green_zero] at h1
  choose g hg using hex
  obtain ⟨n₀, hn₀⟩ := eventually_le_of_contract (x := fun n => Real.log (g n)) hN0 (C := C') fun n => by
    obtain ⟨p, h1, h2, h3⟩ := T.ratio_iterate n N
    have h3p : 3 ≤ p := hN3.trans h1
    have h4 := hin p h3p (q n) (q (n + N)) (T.three n) h3 c _ _ _ _ hc (T.cyc n) (T.cyc _) (T.orb n) (T.orb _) (T.sub n) (T.inside_iterate n N) (z n) (z (n + N)) (T.zero n) (T.zero _) _ _ (hg n) (hg _)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
    have h5 : A / p ≤ 1 / 2 := by
      rw [div_le_iff₀ hp0]
      have : (2 : ℝ) ^ N ≤ p := by exact_mod_cast h1
      linarith
    have h6 := mul_le_mul_of_nonneg_right h5 (Real.log_pos (hg n).one_lt).le
    have h7 := hC' p h2
    show Real.log (g (n + N)) ≤ Real.log (g n) / 2 + C'
    linarith
  refine ⟨n₀, fun n hn g' hg' => ?_⟩
  have hs : ∀ i, J n i ⊆ {z | green_function c z < 1} := fun i z hz => by show green_function c z < 1; rw [(green_function_eq_zero_iff_mem_K c z).2 (T.sub n i hz)]; exact one_pos
  obtain ⟨_, _, HD⟩ := holedDomain_green hc (T.three n) (T.cyc n).compact (T.cyc n).conn (T.cyc n).full (T.cyc n).nontrivial (T.cyc n).disj one_pos hs
  rw [AnnGen.unique hg' (hg n) HD.isOpen HD.connY]
  exact hn₀ n hn

/-- **A priori bounds for primitive levels of bounded type.** -/
theorem a_priori_bounds (b : ℕ) : ∃ B : ℝ, ∀ {c : ℂ} {q : ℕ → ℕ} {J : ∀ n, Fin (q n) → Set ℂ} {next : ∀ n, Fin (q n) → Fin (q n)} {z : ∀ n, Fin (q n)}, c ∈ MandelbrotSet → PrimTower c b q J next z →
    ∃ n₀, ∀ n ≥ n₀, ∃ F : QuadraticLike, F.toFun = (fc c)^[q n] ∧ J n (z n) ⊆ F.dom ∧ closure F.dom ⊆ F.cod ∧ (∀ j ≠ z n, Disjoint (J n j) F.cod) ∧ cap (J n (z n)) F.cod ≤ ENNReal.ofReal B := by
  obtain ⟨A, hA, hret⟩ := PrimCycle.exists_return
  obtain ⟨B, hB⟩ := bounded b
  refine ⟨A * B, fun {c q J next z} hc T => ?_⟩
  obtain ⟨n₀, hn₀⟩ := hB hc T
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨P₁, g, r1, r2, r3, F, F1, F2, F3, -, F5, F6⟩ := hret (q n) (T.three n) c (J n) (next n) (T.cyc n) hc (T.sub n) (T.orb n) (z n) (T.zero n)
  exact ⟨F, F1, F2, F3, F5, F6.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hn₀ n hn g ⟨P₁, r3, r1, r2⟩) hA.le))⟩

end PrimTower

end

end MLC.Waves
