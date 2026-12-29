import Mathlib

/-!
# Comparing sums of reciprocal derivatives (Section 14)

The numerical estimate applies to any family of nonnegative sequences.
The finite majorant and square energy are separate inputs. In particular
this argument does not infer a uniform bound from pointwise summability.
-/

open Finset Set

namespace MLC.Necklace

noncomputable section

private lemma inv_sq_range {u : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q)
    {B : ℝ} (hb : 0 ≤ B) (h : ∀ i : ℕ, ((i : ℝ) + q) ^ 2 * u i ≤ B) (N : ℕ) :
    ∑ i ∈ range N, u i ≤ B / (q - 1 : ℝ) := by
  let v : ℕ → ℝ := fun i => B / ((i : ℝ) + q - 1)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hstep : ∀ i, u i ≤ v i - v (i + 1) := by
    intro i
    have hi : 0 < (i : ℝ) + q - 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have hj : 0 < (i : ℝ) + q := by linarith
    unfold v
    rw [Nat.cast_add, Nat.cast_one, show (i : ℝ) + 1 + q - 1 = i + q by ring]
    calc
      u i ≤ B / ((i : ℝ) + q) ^ 2 := (le_div_iff₀ (by positivity)).2 (by rw [mul_comm]; exact h i)
      _ ≤ _ := by field_simp; nlinarith [mul_nonneg hb hj.le]
  have hlast : 0 ≤ v N := div_nonneg hb (by linarith [Nat.cast_nonneg (α := ℝ) N])
  refine (sum_le_sum (fun i _ => hstep i)).trans ?_
  rw [sum_range_sub']
  exact (sub_le_self _ hlast).trans_eq (by simp [v])

/-- Summability is included so the comparison cannot hold just because
a divergent series has Lean's default sum zero. -/
theorem side_tail_bound {u : ℕ → ℝ} {q : ℕ} (hq : 2 ≤ q)
    {B E : ℝ} (hb : 0 ≤ B) (he : 0 ≤ E)
    (hu : ∀ i, 0 ≤ u i) (h : ∀ i : ℕ, ((i : ℝ) + q) ^ 2 * u i ≤ B)
    (hE : ∀ L, ∑ i ∈ range L, u i ^ 2 ≤ E) :
    Summable u ∧ ∑' i, u i ≤ min (B / (q - 1 : ℝ)) ((1 + Real.sqrt 2) * (B * E) ^ (1 / 3 : ℝ)) := by
  have hs := summable_of_sum_range_le hu (inv_sq_range hq hb h)
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨hs, le_min (hs.tsum_le_of_sum_range_le (inv_sq_range hq hb h)) ?_⟩
  let t := (B * E) ^ (1 / 3 : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht3 : t ^ 3 = B * E := by
    simpa [t, one_div] using Real.rpow_inv_natCast_pow (mul_nonneg hb he) (by decide : (3 : ℕ) ≠ 0)
  have h2 : (2 : ℝ) ≤ 1 + Real.sqrt 2 := by
    linarith [Real.le_sqrt_of_sq_le (x := 1) (by norm_num : (1 : ℝ)^2 ≤ 2)]
  refine le_trans (b := 2 * t) ?_ (mul_le_mul_of_nonneg_right h2 ht)
  by_cases e : E = 0
  · have hz : ∀ n, u n = 0 := by
      intro n
      have hh := hE (n+1)
      rw [sum_range_succ, e] at hh
      nlinarith [show 0 ≤ ∑ i ∈ range n, u i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _]
    simpa [hz] using (show 0 ≤ 2*t from by positivity)
  have ep : 0 < E := lt_of_le_of_ne he (Ne.symm e)
  let L := ⌊t^2 / E⌋₊
  have hl : (L : ℝ) * E ≤ t^2 := (le_div_iff₀ ep).1 (Nat.floor_le (by positivity))
  have hr : t^2 < ((L : ℝ) + 1) * E := (div_lt_iff₀ ep).1 (Nat.lt_floor_add_one _)
  have head : ∑ i ∈ range L, u i ≤ t := by
    have hc := sq_sum_le_card_mul_sum_sq (s := range L) (f := u)
    rw [card_range] at hc
    exact le_of_sq_le_sq (hc.trans ((mul_le_mul_of_nonneg_left (hE L) (Nat.cast_nonneg L)).trans hl)) ht
  have tail : ∑' i, u (i+L) ≤ t := by
    have h' : ∀ i : ℕ, ((i : ℝ) + ↑(q + L)) ^ 2 * u (i + L) ≤ B := by
      intro i
      simpa only [Nat.cast_add, add_assoc, add_comm (L : ℝ) (q : ℝ)] using h (i+L)
    refine (((summable_nat_add_iff L).2 hs).tsum_le_of_sum_range_le
      (inv_sq_range (by omega : 2 ≤ q + L) hb h')).trans ?_
    rw [Nat.cast_add, div_le_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) L])]
    apply le_of_mul_le_mul_right _ ep
    calc B * E = t^2 * t := by rw [← ht3]; ring
         _ ≤ ((L : ℝ) + 1) * E * t := mul_le_mul_of_nonneg_right hr.le ht
         _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hq' (mul_nonneg he ht)]
  rw [← hs.sum_add_tsum_nat_add L, two_mul]
  exact add_le_add head tail

/-- Squared supremum at scale k, over all angles. -/
def sideSquare (a : ℕ → ℝ → ℝ) (k : ℕ) := ⨆ y, (a k y)^2

/-- B, E, T in the preprint. The supremum over an empty family is zero. -/
def sideB (a : ℕ → ℝ → ℝ) (q : ℕ) (Y : Set ℝ) :=
  sSup {v : ℝ | ∃ y ∈ Y, ∃ k ≥ q, v = (k : ℝ)^2 * a k y}

def sideE (a : ℕ → ℝ → ℝ) (q : ℕ) := ∑' i, sideSquare a (i + q)

def sideT (a : ℕ → ℝ → ℝ) (q : ℕ) (Y : Set ℝ) :=
  sSup {v : ℝ | ∃ y ∈ Y, v = ∑' i : ℕ, a (i+q) y}

/-- Proposition 14.11, with the same order of the supremum and sum.
The comparison is valid for any array with finite B and summable square
suprema. We include the summability of every individual tail. -/
theorem side_tail_comparison {a : ℕ → ℝ → ℝ} {q : ℕ} (hq : 2 ≤ q) {Y : Set ℝ}
    (ha : ∀ k ≥ q, ∀ y, 0 ≤ a k y)
    (hb : BddAbove {v : ℝ | ∃ y ∈ Y, ∃ k ≥ q, v = (k : ℝ)^2 * a k y})
    (hf : ∀ k ≥ q, BddAbove (Set.range fun y => a k y ^ 2))
    (hs : Summable fun i => sideSquare a (i+q)) :
    (∀ y ∈ Y, Summable fun i => a (i+q) y) ∧
    sideT a q Y ≤ min (sideB a q Y / (q - 1 : ℝ))
      ((1 + Real.sqrt 2) * (sideB a q Y * sideE a q) ^ (1 / 3 : ℝ)) := by
  have B : 0 ≤ sideB a q Y := Real.sSup_nonneg (by
    rintro _ ⟨y,hy,k,hk,rfl⟩
    exact mul_nonneg (sq_nonneg _) (ha k hk y))
  have pos : ∀ i : ℕ, 0 ≤ sideSquare a (i+q) :=
    fun i => (sq_nonneg (a (i+q) 0)).trans (le_ciSup (hf _ (by omega)) 0)
  have E : 0 ≤ sideE a q := tsum_nonneg pos
  have one (y : ℝ) (hy : y ∈ Y) :=
    side_tail_bound (u := fun i => a (i+q) y) hq B E (fun i => ha _ (by omega) y)
      (fun i => by
        rw [← Nat.cast_add]
        exact le_csSup hb ⟨y,hy,i+q,by omega,rfl⟩)
      (fun L => (sum_le_sum (s := Finset.range L) fun i _ =>
        le_ciSup (hf (i+q) (by omega)) y).trans
          (hs.sum_le_tsum _ (fun i _ => pos i)))
  refine ⟨fun y hy => (one y hy).1, Real.sSup_le ?_ ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact (one y hy).2
  · have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
    exact le_min (div_nonneg B (by linarith)) (by positivity)

end
end MLC.Necklace
