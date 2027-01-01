module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# The primitive test domains

For the quadratic family `f_c(z) = z ^ 2 + c` let `M` be the set of parameters with bounded
critical orbit and `B_p(c) = 2 ^ (p - 1) * ∏_{i=1}^p f_c^i(0)` (Section 3.2 of the preprint).
We prove:

* `‖f_c^n(0)‖ ≤ 2` on `M`, hence `‖B_p‖ ≤ 4 ^ p / 2` on `M` for `p ≥ 1`;
* `‖B_p(b)‖ / 4 ^ p → ∞` for every `b ∉ M`;
* `‖B_p(c)‖ ≥ 4 ^ p` for `‖c‖ ≥ 8`.

Hence every component of `{‖B_p‖ < 4 ^ p}` lies in `B(0,8)`, the set contains `M`, and each fixed
parameter outside `M` is omitted for all sufficiently large `p`.
-/

@[expose] public section

open Set Filter Topology Finset

namespace MlcTwoPoint

/-- The critical orbit `f_c^n(0)` of `f_c(z) = z ^ 2 + c`. -/
def orb (c : ℂ) (n : ℕ) : ℂ := (fun z : ℂ => z ^ 2 + c)^[n] 0

/-- Parameters with bounded critical orbit. -/
def Mset : Set ℂ := {c | Bornology.IsBounded (range (orb c))}

/-- The normalized product `B_p(c) = 2 ^ (p - 1) * ∏_{i=1}^p f_c^i(0)`. -/
def Bp (p : ℕ) (c : ℂ) : ℂ := 2 ^ (p - 1) * ∏ i ∈ Icc 1 p, orb c i

variable {c : ℂ}

theorem orb_zero : orb c 0 = 0 := rfl

theorem orb_succ (n : ℕ) : orb c (n + 1) = orb c n ^ 2 + c :=
  Function.iterate_succ_apply' _ _ _

theorem orb_one : orb c 1 = c := by simp [orb_succ, orb_zero]

theorem orb_add (m n : ℕ) : orb c (m + n) = (fun z : ℂ => z ^ 2 + c)^[m] (orb c n) := by
  simp only [orb, Function.iterate_add_apply]

theorem norm_orb_succ_ge (n : ℕ) : ‖orb c n‖ ^ 2 - ‖c‖ ≤ ‖orb c (n + 1)‖ := by
  rw [orb_succ]
  have h := norm_sub_le (orb c n ^ 2 + c) c
  rw [add_sub_cancel_right, norm_pow] at h
  linarith

/-- Geometric escape once the orbit leaves the disc of radius `max 2 ‖c‖`. -/
theorem escape {n : ℕ} (h2 : 2 < ‖orb c n‖) (hc : ‖c‖ ≤ ‖orb c n‖) (k : ℕ) :
    (‖orb c n‖ - 1) ^ k * ‖orb c n‖ ≤ ‖orb c (n + k)‖ := by
  set s := ‖orb c n‖
  induction k with
  | zero => simp [s]
  | succ k ih =>
    have hq : 1 ≤ s - 1 := by linarith
    have hpow : 1 ≤ (s - 1) ^ k := one_le_pow₀ hq
    set a := ‖orb c (n + k)‖
    have has : s ≤ a := by nlinarith
    have hstep := norm_orb_succ_ge (c := c) (n + k)
    rw [show n + (k + 1) = n + k + 1 by ring]
    have h1 : a * (s - 1) ≤ a ^ 2 - ‖c‖ := by nlinarith
    calc (s - 1) ^ (k + 1) * s = (s - 1) * ((s - 1) ^ k * s) := by ring
      _ ≤ (s - 1) * a := mul_le_mul_of_nonneg_left ih (by linarith)
      _ = a * (s - 1) := by ring
      _ ≤ ‖orb c (n + k + 1)‖ := h1.trans hstep

theorem tendsto_norm_orb {n : ℕ} (h2 : 2 < ‖orb c n‖) (hc : ‖c‖ ≤ ‖orb c n‖) :
    Tendsto (fun m => ‖orb c m‖) atTop atTop := by
  have hs : 0 < ‖orb c n‖ := by linarith
  have hgeom : Tendsto (fun m : ℕ => (‖orb c n‖ - 1) ^ (m - n) * ‖orb c n‖) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by linarith)).comp (tendsto_sub_atTop_nat n)).atTop_mul_const
      hs
  refine tendsto_atTop_mono' atTop ?_ hgeom
  filter_upwards [eventually_ge_atTop n] with m hm
  have := escape h2 hc (m - n)
  rwa [Nat.add_sub_cancel' hm] at this

theorem not_mem_Mset_of_tendsto (h : Tendsto (fun m => ‖orb c m‖) atTop atTop) : c ∉ Mset := by
  intro hc
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (show Bornology.IsBounded (range (orb c)) from hc)
  obtain ⟨m, hm⟩ := (h.eventually_gt_atTop C).exists
  exact absurd (hC _ (mem_range_self m)) (not_le.2 hm)

theorem norm_le_two_of_mem (hc : c ∈ Mset) : ‖c‖ ≤ 2 := by
  by_contra h
  rw [not_le] at h
  have h1 : 2 < ‖orb c 1‖ := by rwa [orb_one]
  exact not_mem_Mset_of_tendsto (tendsto_norm_orb h1 (by rw [orb_one])) hc

/-- On `M` the critical orbit stays in the closed disc of radius two. -/
theorem norm_orb_le_two (hc : c ∈ Mset) (n : ℕ) : ‖orb c n‖ ≤ 2 := by
  by_contra h
  rw [not_le] at h
  exact not_mem_Mset_of_tendsto
    (tendsto_norm_orb h ((norm_le_two_of_mem hc).trans h.le)) hc

theorem norm_Bp (p : ℕ) : ‖Bp p c‖ = 2 ^ (p - 1) * ∏ i ∈ Icc 1 p, ‖orb c i‖ := by
  simp [Bp, norm_prod]

/-- On `M`, `‖B_p‖ ≤ 4 ^ p / 2` for `p ≥ 1`. -/
theorem norm_Bp_le (hc : c ∈ Mset) {p : ℕ} (hp : 1 ≤ p) : ‖Bp p c‖ ≤ 4 ^ p / 2 := by
  rw [norm_Bp]
  have hprod : ∏ i ∈ Icc 1 p, ‖orb c i‖ ≤ ∏ _i ∈ Icc 1 p, (2 : ℝ) :=
    prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_orb_le_two hc i
  rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel] at hprod
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  rw [Nat.add_sub_cancel]
  calc (2 : ℝ) ^ q * ∏ i ∈ Icc 1 (q + 1), ‖orb c i‖ ≤ 2 ^ q * 2 ^ (q + 1) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 4 ^ (q + 1) / 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        ring

/-- For `‖c‖ ≥ 8`, `‖B_p(c)‖ ≥ 4 ^ p`. -/
theorem le_norm_Bp (hc : 8 ≤ ‖c‖) (p : ℕ) : 4 ^ p ≤ ‖Bp p c‖ := by
  have hge : ∀ i, 1 ≤ i → ‖c‖ ≤ ‖orb c i‖ := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => rw [orb_one]
    | succ i _ ih =>
      have := norm_orb_succ_ge (c := c) i
      nlinarith
  rw [norm_Bp]
  have hprod : ∏ _i ∈ Icc 1 p, (4 : ℝ) ≤ ∏ i ∈ Icc 1 p, ‖orb c i‖ :=
    prod_le_prod₀ (fun _ _ => by norm_num) fun i hi =>
      (by linarith : (4 : ℝ) ≤ ‖c‖).trans (hge i (mem_Icc.1 hi).1)
  rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel] at hprod
  calc (4 : ℝ) ^ p = 1 * 4 ^ p := (one_mul _).symm
    _ ≤ 2 ^ (p - 1) * ∏ i ∈ Icc 1 p, ‖orb c i‖ :=
        mul_le_mul (one_le_pow₀ (by norm_num)) hprod (by positivity) (by positivity)

/-- Outside `M` the critical orbit never returns to `0`. -/
theorem orb_ne_zero (hc : c ∉ Mset) {i : ℕ} (hi : 1 ≤ i) : orb c i ≠ 0 := by
  intro h0
  apply hc
  have hper : ∀ k a, orb c (a + i * k) = orb c a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro a
      rw [show a + i * (k + 1) = (a + i * k) + i by ring, orb_add, h0, ← orb_zero (c := c),
        ← orb_add, add_zero, ih]
  have hsub : range (orb c) ⊆ (Finset.range i).image (orb c) := by
    rintro _ ⟨m, rfl⟩
    have := hper (m / i) (m % i)
    rw [Nat.mod_add_div] at this
    rw [this, Finset.coe_image]
    exact mem_image_of_mem _ (by simpa using Nat.mod_lt m (by omega))
  exact show Bornology.IsBounded (range (orb c)) from
    (Finset.finite_toSet _).isBounded.subset hsub

/-- For every parameter outside `M`, `‖B_p(b)‖ / 4 ^ p → ∞`. -/
theorem tendsto_norm_Bp_div (hc : c ∉ Mset) :
    Tendsto (fun p => ‖Bp p c‖ / 4 ^ p) atTop atTop := by
  -- the orbit escapes
  have hunb : ∃ n, max 2 ‖c‖ < ‖orb c n‖ := by
    by_contra h
    push Not at h
    exact hc (show Bornology.IsBounded (range (orb c)) from
      isBounded_iff_forall_norm_le.2 ⟨max 2 ‖c‖, by rintro _ ⟨n, rfl⟩; exact h n⟩)
  obtain ⟨n, hn⟩ := hunb
  have hT := tendsto_norm_orb (lt_of_le_of_lt (le_max_left _ _) hn)
    (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn))
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 (hT.eventually_ge_atTop 4)
  set P : ℕ → ℝ := fun p => ∏ i ∈ Icc 1 p, (‖orb c i‖ / 2) with hP
  have hPpos : ∀ p, 0 < P p := fun p =>
    prod_pos fun i hi => div_pos (norm_pos_iff.2 (orb_ne_zero hc (mem_Icc.1 hi).1)) two_pos
  have hPsucc : ∀ p, P (p + 1) = P p * (‖orb c (p + 1)‖ / 2) := fun p =>
    prod_Icc_succ_top (by omega) _
  set m := max n1 1
  have hgrow : ∀ k, 2 ^ k * P m ≤ P (m + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, hPsucc, pow_succ]
      have h4 : 4 ≤ ‖orb c (m + k + 1)‖ := hn1 _ (by omega)
      have hPk := hPpos (m + k)
      nlinarith
  have hPt : Tendsto P atTop atTop := by
    have hgeom : Tendsto (fun p : ℕ => 2 ^ (p - m) * P m) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_sub_atTop_nat m)).atTop_mul_const
        (hPpos m)
    refine tendsto_atTop_mono' atTop ?_ hgeom
    filter_upwards [eventually_ge_atTop m] with p hp
    have := hgrow (p - m)
    rwa [Nat.add_sub_cancel' hp] at this
  refine (hPt.atTop_div_const two_pos).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with p hp
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hp
  simp only [hP, norm_Bp, Nat.add_sub_cancel, prod_div_distrib, prod_const, Nat.card_Icc]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
  field_simp
  ring

end MlcTwoPoint
