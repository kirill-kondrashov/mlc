import Mlc.Research.ContractionModel

/-!
# The pseudo-hyperbolic distance of the unit disc

This module collects the facts about the pseudo-hyperbolic distance `ph a b = ‖(b - a)/(1 - conj a b)‖`
of the unit disc that the Carathéodory pseudo-metric (`WTCCaratheodory.lean`) needs. It is the
distance `d` of Avila–Lyubich (arXiv:1005.4828, §3): `d = (e^h - 1)/(e^h + 1)` for the hyperbolic
distance `h` normalized to be twice the Euclidean metric at `0`, the unique metric invariant under the
conformal automorphisms of the disc with `d(0, z) = |z|`. `mob` and the Schwarz–Pick lemma
`ContractionModel.schwarz_pick` are those of `Mlc/Research/ContractionModel.lean`.

* `ph_comm`, `ph_self`, `ph_zero_left`, `ph_zero_right`, `ph_lt_one`: elementary properties.
* `ph_mob`: invariance under a disc automorphism `mob c`, from the Schwarz–Pick lemma applied to
  `mob c` and to its inverse `mob (-c)`.
* `ph_le_add_norm`: `ph a c ≤ ‖a‖ + ‖c‖` (from the identity
  `|1 - conj a c|² - |c - a|² = (1 - |a|²)(1 - |c|²)` and `|1 - conj a c| ≤ 1 + |a||c|`).
* `ph_triangle`: the triangle inequality, by moving the middle point to `0` with `ph_mob`
  ("a metric", Avila–Lyubich).
* `ph_le_of_mapsTo`: the Schwarz–Pick lemma as a statement about `ph`.

Not proved: the relation to the hyperbolic distance `h` (the formula `h = 2 artanh d`); the module
works with `ph` throughout.
-/

namespace MLC.Research.WTC

open Metric Set Complex MLC.Research.ContractionModel

noncomputable section

/-- The open unit disc. -/
abbrev unitDisc : Set ℂ := ball (0 : ℂ) 1

/-- The pseudo-hyperbolic distance of the unit disc, `‖mob a b‖ = |b - a| / |1 - conj a b|`. -/
def ph (a b : ℂ) : ℝ := ‖mob a b‖

theorem ph_nonneg (a b : ℂ) : 0 ≤ ph a b := norm_nonneg _

theorem ph_lt_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ph a b < 1 := norm_mob_lt_one ha hb

theorem ph_self (a : ℂ) : ph a a = 0 := by simp [ph, mob]

theorem ph_zero_left (u : ℂ) : ph 0 u = ‖u‖ := by simp [ph, mob]

theorem ph_zero_right (a : ℂ) : ph a 0 = ‖a‖ := by simp [ph, mob]

theorem ph_comm (a b : ℂ) : ph a b = ph b a := by
  unfold ph mob
  rw [norm_div, norm_div, norm_sub_rev b a]
  congr 1
  have : (starRingEnd ℂ) (1 - (starRingEnd ℂ) a * b) = 1 - (starRingEnd ℂ) b * a := by
    simp only [map_sub, map_one, map_mul, Complex.conj_conj]
    ring
  rw [← this, Complex.norm_conj]

/-- A disc automorphism `mob c` maps the disc into itself. -/
theorem mapsTo_mob {c : ℂ} (hc : ‖c‖ < 1) : MapsTo (mob c) (ball 0 1) (ball 0 1) := fun _ hu =>
  mem_ball_zero_iff.mpr (norm_mob_lt_one hc (mem_ball_zero_iff.mp hu))

/-- **Invariance of `ph` under the disc automorphisms** `mob c`: the Schwarz–Pick lemma applied to
`mob c` and to its inverse `mob (-c)`. -/
theorem ph_mob {c a b : ℂ} (hc : ‖c‖ < 1) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ph (mob c a) (mob c b) = ph a b := by
  have hnc : ‖-c‖ < 1 := by simpa using hc
  have h1 : ‖mob (mob c a) (mob c b)‖ ≤ ‖mob a b‖ :=
    schwarz_pick (differentiableOn_mob hc) (mapsTo_mob hc) hb ha
  have hma : ‖mob c a‖ < 1 := norm_mob_lt_one hc ha
  have hmb : ‖mob c b‖ < 1 := norm_mob_lt_one hc hb
  have h2 : ‖mob (mob (-c) (mob c a)) (mob (-c) (mob c b))‖ ≤ ‖mob (mob c a) (mob c b)‖ :=
    schwarz_pick (differentiableOn_mob hnc) (mapsTo_mob hnc) hmb hma
  rw [mob_neg_mob hc ha, mob_neg_mob hc hb] at h2
  exact le_antisymm h1 h2

/-- The identity `|1 - conj a c|² - |c - a|² = (1 - |a|²)(1 - |c|²)`. -/
theorem normSq_one_sub_conj_sub_normSq (a c : ℂ) :
    Complex.normSq (1 - (starRingEnd ℂ) a * c) - Complex.normSq (c - a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq c) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

/-- **`ph a c ≤ ‖a‖ + ‖c‖`.** -/
theorem ph_le_add_norm {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ < 1) : ph a c ≤ ‖a‖ + ‖c‖ := by
  have hne := one_sub_conj_mul_ne_zero ha hc
  have hN : 0 < ‖1 - (starRingEnd ℂ) a * c‖ := norm_pos_iff.mpr hne
  unfold ph mob
  rw [norm_div, div_le_iff₀ hN]
  have key := normSq_one_sub_conj_sub_normSq a c
  rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm] at key
  set p := ‖a‖ with hp
  set q := ‖c‖ with hq
  set n := ‖1 - (starRingEnd ℂ) a * c‖ with hn
  set d := ‖c - a‖ with hd
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hnle : n ≤ 1 + p * q := by
    calc n ≤ ‖(1 : ℂ)‖ + ‖(starRingEnd ℂ) a * c‖ := norm_sub_le _ _
      _ = 1 + p * q := by simp [hp, hq]
  have hs : 0 ≤ (1 - p ^ 2) * (1 - q ^ 2) :=
    mul_nonneg (by nlinarith) (by nlinarith)
  -- `n² - d² = s` and `n ≤ 1 + pq` give `d² (1 + pq)² ≤ (p + q)² n²`.
  have h1 : d ^ 2 * (1 + p * q) ^ 2 ≤ (p + q) ^ 2 * n ^ 2 := by
    have hn2 : n ^ 2 ≤ (1 + p * q) ^ 2 := by
      apply pow_le_pow_left₀ hN.le hnle
    have hu : (1 + p * q) ^ 2 - (1 - p ^ 2) * (1 - q ^ 2) = (p + q) ^ 2 := by ring
    have : d ^ 2 = n ^ 2 - (1 - p ^ 2) * (1 - q ^ 2) := by linarith
    rw [this, ← hu]
    nlinarith [mul_nonneg hs (sub_nonneg.2 hn2)]
  have hu1 : 1 ≤ (1 + p * q) ^ 2 := by nlinarith [mul_nonneg hp0 hq0]
  have h2 : d ^ 2 ≤ ((p + q) * n) ^ 2 := by
    have : d ^ 2 ≤ d ^ 2 * (1 + p * q) ^ 2 := by nlinarith [sq_nonneg d]
    calc d ^ 2 ≤ d ^ 2 * (1 + p * q) ^ 2 := this
      _ ≤ (p + q) ^ 2 * n ^ 2 := h1
      _ = ((p + q) * n) ^ 2 := by ring
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- **The triangle inequality for `ph`.** The middle point is moved to `0` by the automorphism
`mob b`, which preserves `ph`. -/
theorem ph_triangle {a b c : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) (hc : ‖c‖ < 1) :
    ph a c ≤ ph a b + ph b c := by
  have hma : ‖mob b a‖ < 1 := norm_mob_lt_one hb ha
  have hmc : ‖mob b c‖ < 1 := norm_mob_lt_one hb hc
  have e1 : ph a c = ph (mob b a) (mob b c) := (ph_mob hb ha hc).symm
  have e2 : ph a b = ‖mob b a‖ := by
    have h := ph_mob hb ha hb
    have hb0 : mob b b = 0 := by simp [mob]
    rw [hb0, ph_zero_right] at h
    exact h.symm
  have e3 : ph b c = ‖mob b c‖ := by
    have h := ph_mob hb hb hc
    have hb0 : mob b b = 0 := by simp [mob]
    rw [hb0, ph_zero_left] at h
    exact h.symm
  rw [e1, e2, e3]
  exact ph_le_add_norm hma hmc

/-- **Schwarz–Pick as a statement about `ph`**: a holomorphic self-map of the disc does not increase
`ph`. -/
theorem ph_le_of_mapsTo {f : ℂ → ℂ} (hd : DifferentiableOn ℂ f (ball 0 1))
    (hf : MapsTo f (ball 0 1) (ball 0 1)) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ph (f w) (f z) ≤ ph w z :=
  schwarz_pick hd hf hz hw

end

end MLC.Research.WTC
