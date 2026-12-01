import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The pseudo-hyperbolic and the hyperbolic distance of the unit disc

For points `z w` of the open unit disc `𝔻 = ball (0 : ℂ) 1` we define

* `mobius a z = (z - a) / (1 - conj a * z)`, the disc automorphism that sends `a` to `0`;
* `pseudoDist z w = |z - w| / |1 - conj w * z|`, the **pseudo-hyperbolic distance**;
* `hypDist z w = 2 artanh (pseudoDist z w)`, the **hyperbolic distance** of curvature `-1`
  (the Riemannian distance of the density `2 / (1 - |z|²)`; see `FHypSchwarzPick.lean` for the
  density and `FHypMetric.lean` for the identification with the metric of the upper half plane).

These are the definitions of Ahlfors, *Conformal invariants*, §1-2 and §1-3, and of
Beardon–Minda, *The hyperbolic metric and geometric function theory*, §2 (`d = 2 artanh ρ`).

Main results:

* `normSq_one_sub_conj_mul_sub`: the fundamental identity
  `|1 - conj w z|² - |z - w|² = (1 - |z|²) (1 - |w|²)`;
* `pseudoDist_lt_one`, `pseudoDist_comm`, `pseudoDist_eq_zero_iff`, `mobius_mem_ball`,
  `mobius_neg_mobius` (the inverse of `mobius a` is `mobius (-a)`);
* `pseudoDist_mobius`: invariance of `pseudoDist` under every `mobius c`, by a direct computation;
* `pseudoDist_le_strong`: the **strong triangle inequality**
  `δ(z, w) ≤ (δ(z, u) + δ(u, w)) / (1 + δ(z, u) δ(u, w))`;
* `artanh_add_artanh`: `artanh s + artanh t = artanh ((s + t) / (1 + s t))`;
* `hypDist_triangle`, `hypDist_comm`, `hypDist_eq_zero_iff`, `hypDist_mobius`:
  `hypDist` is a metric on `𝔻` invariant under the Möbius automorphisms;
* `hypDist_zero_left`: `d(0, z) = log ((1 + |z|) / (1 - |z|))`.

Everything is stated for complex numbers `z` with `‖z‖ < 1`; the metric-space structure on a type
is in `FHypMetric.lean`.
-/

namespace MLC.Foundations.Hyp

open Complex Metric Set Real

noncomputable section

/-- The disc automorphism `z ↦ (z - a) / (1 - conj a * z)`, sending `a` to `0`
(Ahlfors, *Conformal invariants*, (1-1); Rudin, *Real and complex analysis*, 12.3 `φ_a`). -/
def mobius (a z : ℂ) : ℂ := (z - a) / (1 - (starRingEnd ℂ) a * z)

/-- The **pseudo-hyperbolic distance** `|z - w| / |1 - conj w * z|` of the unit disc. -/
def pseudoDist (z w : ℂ) : ℝ := ‖z - w‖ / ‖1 - (starRingEnd ℂ) w * z‖

/-- The **hyperbolic distance** of the unit disc, `2 artanh (pseudoDist z w)`, normalized to have
curvature `-1` (density `2 / (1 - |z|²)`). -/
def hypDist (z w : ℂ) : ℝ := 2 * artanh (pseudoDist z w)

/-! ### Elementary identities -/

theorem one_sub_conj_mul_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    1 - (starRingEnd ℂ) a * z ≠ 0 := by
  intro h
  have h1 : (starRingEnd ℂ) a * z = 1 := by linear_combination -h
  have h2 : ‖(starRingEnd ℂ) a * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := by gcongr
      _ < 1 := by simpa using ha
  rw [h1] at h2
  simp at h2

theorem norm_one_sub_conj_mul_pos {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    0 < ‖1 - (starRingEnd ℂ) a * z‖ :=
  norm_pos_iff.2 (one_sub_conj_mul_ne_zero ha hz)

/-- **The fundamental identity** `|1 - conj w z|² - |z - w|² = (1 - |z|²)(1 - |w|²)`. -/
theorem normSq_one_sub_conj_mul_sub (z w : ℂ) :
    ‖1 - (starRingEnd ℂ) w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

theorem norm_conj_mul_symm (z w : ℂ) :
    ‖1 - (starRingEnd ℂ) w * z‖ = ‖1 - (starRingEnd ℂ) z * w‖ := by
  rw [← Complex.norm_conj (1 - (starRingEnd ℂ) w * z)]
  congr 1
  simp only [map_sub, map_one, map_mul, Complex.conj_conj]
  ring

theorem norm_sub_lt_norm_one_sub {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    ‖z - w‖ < ‖1 - (starRingEnd ℂ) w * z‖ := by
  have key := normSq_one_sub_conj_mul_sub z w
  have h1 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  have h2 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h3 : ‖z - w‖ ^ 2 < ‖1 - (starRingEnd ℂ) w * z‖ ^ 2 := by nlinarith [mul_pos h1 h2]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3

/-! ### The pseudo-hyperbolic distance -/

theorem pseudoDist_nonneg (z w : ℂ) : 0 ≤ pseudoDist z w := by
  unfold pseudoDist; positivity

theorem pseudoDist_eq_norm_mobius (z w : ℂ) : pseudoDist z w = ‖mobius w z‖ := by
  rw [pseudoDist, mobius, norm_div]

theorem pseudoDist_comm (z w : ℂ) : pseudoDist z w = pseudoDist w z := by
  rw [pseudoDist, pseudoDist, norm_sub_rev, norm_conj_mul_symm]

@[simp] theorem pseudoDist_self (z : ℂ) : pseudoDist z z = 0 := by simp [pseudoDist]

@[simp] theorem pseudoDist_zero_right (z : ℂ) : pseudoDist z 0 = ‖z‖ := by simp [pseudoDist]

@[simp] theorem pseudoDist_zero_left (z : ℂ) : pseudoDist 0 z = ‖z‖ := by
  rw [pseudoDist_comm, pseudoDist_zero_right]

theorem pseudoDist_lt_one {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : pseudoDist z w < 1 := by
  rw [pseudoDist, div_lt_one (norm_one_sub_conj_mul_pos hw hz)]
  exact norm_sub_lt_norm_one_sub hz hw

theorem pseudoDist_eq_zero_iff {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pseudoDist z w = 0 ↔ z = w := by
  rw [pseudoDist, div_eq_zero_iff, norm_eq_zero, norm_eq_zero, sub_eq_zero]
  exact ⟨fun h => h.resolve_right (one_sub_conj_mul_ne_zero hw hz), Or.inl⟩

/-- `1 - δ(z, w)² = (1 - |z|²)(1 - |w|²) / |1 - conj w z|²`. -/
theorem one_sub_pseudoDist_sq {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 - pseudoDist z w ^ 2 =
      (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) / ‖1 - (starRingEnd ℂ) w * z‖ ^ 2 := by
  have hN := norm_one_sub_conj_mul_pos hw hz
  have hN2 : ‖1 - (starRingEnd ℂ) w * z‖ ^ 2 ≠ 0 := by positivity
  rw [pseudoDist, div_pow, ← normSq_one_sub_conj_mul_sub z w, sub_div, div_self hN2]

/-! ### Möbius automorphisms -/

@[simp] theorem mobius_self (a : ℂ) : mobius a a = 0 := by simp [mobius]

@[simp] theorem mobius_zero_right (a : ℂ) : mobius a 0 = -a := by simp [mobius]

@[simp] theorem mobius_zero_left (z : ℂ) : mobius 0 z = z := by simp [mobius]

theorem norm_mobius_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) : ‖mobius a z‖ < 1 := by
  rw [← pseudoDist_eq_norm_mobius]; exact pseudoDist_lt_one hz ha

theorem mobius_mem_ball {a z : ℂ} (ha : ‖a‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    mobius a z ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (norm_mobius_lt_one ha (mem_ball_zero_iff.1 hz))

theorem mapsTo_mobius {a : ℂ} (ha : ‖a‖ < 1) : MapsTo (mobius a) (ball 0 1) (ball 0 1) :=
  fun _ hz => mobius_mem_ball ha hz

/-- The inverse of `mobius a` is `mobius (-a)`. -/
theorem mobius_neg_mobius {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    mobius (-a) (mobius a z) = z := by
  have h1 := one_sub_conj_mul_ne_zero ha hz
  have h2 : 1 - (starRingEnd ℂ) (-a) * mobius a z ≠ 0 :=
    one_sub_conj_mul_ne_zero (by simpa using ha) (norm_mobius_lt_one ha hz)
  unfold mobius at h2 ⊢
  rw [div_eq_iff h2]
  simp only [map_neg] at h2 ⊢
  generalize (starRingEnd ℂ) a = b at h1 h2 ⊢
  have h1' : 1 - z * b ≠ 0 := by rw [mul_comm]; exact h1
  field_simp
  ring

theorem mobius_mobius_neg {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    mobius a (mobius (-a) z) = z := by
  simpa using mobius_neg_mobius (a := -a) (by simpa using ha) hz

/-- `mobius a` is a bijection of the unit disc onto itself. -/
theorem bijOn_mobius {a : ℂ} (ha : ‖a‖ < 1) : BijOn (mobius a) (ball 0 1) (ball 0 1) := by
  have ha' : ‖-a‖ < 1 := by simpa using ha
  refine ⟨mapsTo_mobius ha, fun z hz w hw hzw => ?_, fun z hz => ?_⟩
  · rw [← mobius_neg_mobius ha (mem_ball_zero_iff.1 hz),
      ← mobius_neg_mobius ha (mem_ball_zero_iff.1 hw), hzw]
  · exact ⟨mobius (-a) z, mobius_mem_ball ha' hz, mobius_mobius_neg ha (mem_ball_zero_iff.1 hz)⟩

/-- The two identities behind the Möbius invariance of `pseudoDist`. -/
theorem mobius_sub_mobius {c z w : ℂ} (hz : 1 - (starRingEnd ℂ) c * z ≠ 0)
    (hw : 1 - (starRingEnd ℂ) c * w ≠ 0) :
    mobius c z - mobius c w = (1 - (starRingEnd ℂ) c * c) * (z - w) /
      ((1 - (starRingEnd ℂ) c * z) * (1 - (starRingEnd ℂ) c * w)) := by
  unfold mobius
  rw [div_sub_div _ _ hz hw]
  congr 1
  ring

theorem one_sub_conj_mobius_mul_mobius {c z w : ℂ} (hz : 1 - (starRingEnd ℂ) c * z ≠ 0)
    (hw : 1 - (starRingEnd ℂ) c * w ≠ 0) :
    1 - (starRingEnd ℂ) (mobius c w) * mobius c z = (1 - (starRingEnd ℂ) c * c) *
      (1 - (starRingEnd ℂ) w * z) /
      ((starRingEnd ℂ) (1 - (starRingEnd ℂ) c * w) * (1 - (starRingEnd ℂ) c * z)) := by
  have hw' : (starRingEnd ℂ) (1 - (starRingEnd ℂ) c * w) ≠ 0 := by
    rwa [map_ne_zero]
  unfold mobius
  rw [map_div₀, div_mul_div_comm, one_sub_div (mul_ne_zero hw' hz)]
  congr 1
  simp only [map_sub, map_one, map_mul, Complex.conj_conj]
  ring

/-- **Möbius invariance of the pseudo-hyperbolic distance.** -/
theorem pseudoDist_mobius {c z w : ℂ} (hc : ‖c‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pseudoDist (mobius c z) (mobius c w) = pseudoDist z w := by
  have h1 := one_sub_conj_mul_ne_zero hc hz
  have h2 := one_sub_conj_mul_ne_zero hc hw
  have h3 : (1 - (starRingEnd ℂ) c * c) ≠ 0 := one_sub_conj_mul_ne_zero hc hc
  have h4 := one_sub_conj_mul_ne_zero hw hz
  rw [pseudoDist, mobius_sub_mobius h1 h2, one_sub_conj_mobius_mul_mobius h1 h2, pseudoDist]
  simp only [norm_div, norm_mul, Complex.norm_conj]
  have n1 : 0 < ‖1 - (starRingEnd ℂ) c * z‖ := norm_pos_iff.2 h1
  have n2 : 0 < ‖1 - (starRingEnd ℂ) c * w‖ := norm_pos_iff.2 h2
  have n3 : 0 < ‖1 - (starRingEnd ℂ) c * c‖ := norm_pos_iff.2 h3
  have n4 : 0 < ‖1 - (starRingEnd ℂ) w * z‖ := norm_pos_iff.2 h4
  field_simp

/-- `δ(z, u) = |mobius u z|`, the form used to move a point to the origin. -/
theorem pseudoDist_eq_norm_mobius_left {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ < 1) :
    pseudoDist z u = ‖mobius u z‖ := by
  have := pseudoDist_mobius hu hz hu
  rw [mobius_self, pseudoDist_zero_right] at this
  exact this.symm

/-- `δ(a, b) ≤ (|a| + |b|) / (1 + |a| |b|)`: the strong triangle inequality through `0`. -/
theorem pseudoDist_le_of_zero {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    pseudoDist a b ≤ (‖a‖ + ‖b‖) / (1 + ‖a‖ * ‖b‖) := by
  set p := ‖a‖ with hp
  set q := ‖b‖ with hq
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  have hN := norm_one_sub_conj_mul_pos hb ha
  set n := ‖1 - (starRingEnd ℂ) b * a‖ with hn
  set d := ‖a - b‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have key := normSq_one_sub_conj_mul_sub a b
  rw [← hp, ← hq, ← hn, ← hd] at key
  have hnle : n ≤ 1 + p * q := by
    calc n ≤ ‖(1 : ℂ)‖ + ‖(starRingEnd ℂ) b * a‖ := norm_sub_le _ _
      _ = 1 + p * q := by rw [norm_mul, Complex.norm_conj]; simp [hp, hq, mul_comm]
  have hs : 0 ≤ (1 - p ^ 2) * (1 - q ^ 2) := mul_nonneg (by nlinarith) (by nlinarith)
  have hn2 : n ^ 2 ≤ (1 + p * q) ^ 2 := pow_le_pow_left₀ hN.le hnle 2
  have hpq : 0 < 1 + p * q := by positivity
  have h1 : d ^ 2 * (1 + p * q) ^ 2 ≤ (p + q) ^ 2 * n ^ 2 := by
    have hu : (1 + p * q) ^ 2 - (1 - p ^ 2) * (1 - q ^ 2) = (p + q) ^ 2 := by ring
    have : d ^ 2 = n ^ 2 - (1 - p ^ 2) * (1 - q ^ 2) := by linarith
    rw [this, ← hu]
    nlinarith [mul_nonneg hs (sub_nonneg.2 hn2)]
  rw [pseudoDist, ← hn, ← hd, div_le_div_iff₀ hN hpq]
  have h2 : (d * (1 + p * q)) ^ 2 ≤ ((p + q) * n) ^ 2 := by nlinarith
  exact abs_le_of_sq_le_sq' h2 (by positivity) |>.2

/-- **The strong triangle inequality** for the pseudo-hyperbolic distance:
`δ(z, w) ≤ (δ(z, u) + δ(u, w)) / (1 + δ(z, u) δ(u, w))` (Beardon–Minda, Theorem 2.1). -/
theorem pseudoDist_le_strong {z u w : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) :
    pseudoDist z w ≤ (pseudoDist z u + pseudoDist u w) /
      (1 + pseudoDist z u * pseudoDist u w) := by
  rw [← pseudoDist_mobius hu hz hw, pseudoDist_eq_norm_mobius_left hu hz, pseudoDist_comm u w,
    pseudoDist_eq_norm_mobius_left hu hw]
  exact pseudoDist_le_of_zero (norm_mobius_lt_one hu hz) (norm_mobius_lt_one hu hw)

/-- The triangle inequality for the pseudo-hyperbolic distance. -/
theorem pseudoDist_triangle {z u w : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) :
    pseudoDist z w ≤ pseudoDist z u + pseudoDist u w := by
  refine (pseudoDist_le_strong hz hu hw).trans ?_
  have h0 := pseudoDist_nonneg z u
  have h1 := pseudoDist_nonneg u w
  exact div_le_self (by positivity) (by nlinarith [mul_nonneg h0 h1])

/-! ### The addition formula for `artanh` -/

theorem artanh_eq_half_log_of_mem {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    artanh x = 1 / 2 * Real.log ((1 + x) / (1 - x)) :=
  artanh_eq_half_log (Ioo_subset_Icc_self hx)

theorem add_div_one_add_mul_mem {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (s + t) / (1 + s * t) ∈ Ioo (-1 : ℝ) 1 := by
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  have hpos : 0 < 1 + s * t := by nlinarith
  constructor
  · rw [lt_div_iff₀ hpos]; nlinarith
  · rw [div_lt_iff₀ hpos]; nlinarith

/-- **The addition formula** `artanh s + artanh t = artanh ((s + t) / (1 + s t))` on `(-1, 1)`. -/
theorem artanh_add_artanh {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    artanh s + artanh t = artanh ((s + t) / (1 + s * t)) := by
  have hst := add_div_one_add_mul_mem hs ht
  obtain ⟨hs1, hs2⟩ := hs
  obtain ⟨ht1, ht2⟩ := ht
  rw [artanh_eq_half_log_of_mem ⟨hs1, hs2⟩, artanh_eq_half_log_of_mem ⟨ht1, ht2⟩,
    artanh_eq_half_log_of_mem hst, ← mul_add, ← Real.log_mul]
  · congr 2
    have hpos : 0 < 1 + s * t := by nlinarith
    have h1 : (1 : ℝ) - s ≠ 0 := by linarith
    have h2 : (1 : ℝ) - t ≠ 0 := by linarith
    have e1 : 1 + (s + t) / (1 + s * t) = (1 + s) * (1 + t) / (1 + s * t) := by
      field_simp; ring
    have e2 : 1 - (s + t) / (1 + s * t) = (1 - s) * (1 - t) / (1 + s * t) := by
      field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ hpos.ne', div_mul_div_comm]
  · exact (div_pos (by linarith) (by linarith)).ne'
  · exact (div_pos (by linarith) (by linarith)).ne'

/-! ### The hyperbolic distance -/

theorem pseudoDist_mem_Ioo {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pseudoDist z w ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [pseudoDist_nonneg z w], pseudoDist_lt_one hz hw⟩

theorem hypDist_nonneg (z w : ℂ) : 0 ≤ hypDist z w :=
  mul_nonneg zero_le_two (artanh_nonneg (pseudoDist_nonneg z w))

theorem hypDist_comm (z w : ℂ) : hypDist z w = hypDist w z := by
  rw [hypDist, hypDist, pseudoDist_comm]

@[simp] theorem hypDist_self (z : ℂ) : hypDist z z = 0 := by simp [hypDist, artanh_zero]

theorem hypDist_eq_zero_iff {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hypDist z w = 0 ↔ z = w := by
  refine ⟨fun h => ?_, fun h => h ▸ hypDist_self z⟩
  have h1 : artanh (pseudoDist z w) = 0 := by
    have := h; unfold hypDist at this; linarith
  have h2 := pseudoDist_mem_Ioo hz hw
  rcases (artanh_eq_zero_iff.1 h1) with h3 | h3 | h3
  · linarith [h2.1]
  · exact (pseudoDist_eq_zero_iff hz hw).1 h3
  · linarith [h2.2]

/-- `tanh (d(z, w) / 2) = δ(z, w)`. -/
theorem tanh_half_hypDist {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    Real.tanh (hypDist z w / 2) = pseudoDist z w := by
  rw [hypDist, mul_div_cancel_left₀ _ two_ne_zero, tanh_artanh (pseudoDist_mem_Ioo hz hw)]

theorem hypDist_eq_log {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hypDist z w = Real.log ((1 + pseudoDist z w) / (1 - pseudoDist z w)) := by
  rw [hypDist, artanh_eq_half_log_of_mem (pseudoDist_mem_Ioo hz hw)]
  ring

/-- `d(0, z) = log ((1 + |z|) / (1 - |z|))`. -/
theorem hypDist_zero_left {z : ℂ} (hz : ‖z‖ < 1) :
    hypDist 0 z = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rw [hypDist_eq_log (by simp) hz, pseudoDist_zero_left]

theorem hypDist_zero_right {z : ℂ} (hz : ‖z‖ < 1) :
    hypDist z 0 = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rw [hypDist_comm, hypDist_zero_left hz]

/-- The hyperbolic distance is a strictly increasing function of the pseudo-hyperbolic one. -/
theorem hypDist_le_hypDist_iff {z w z' w' : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (hz' : ‖z'‖ < 1)
    (hw' : ‖w'‖ < 1) : hypDist z w ≤ hypDist z' w' ↔ pseudoDist z w ≤ pseudoDist z' w' := by
  rw [hypDist, hypDist, mul_le_mul_iff_of_pos_left zero_lt_two,
    artanh_le_artanh_iff (pseudoDist_mem_Ioo hz hw) (pseudoDist_mem_Ioo hz' hw')]

/-- **The triangle inequality for the hyperbolic distance**, from the strong triangle inequality
and the addition formula of `artanh`. -/
theorem hypDist_triangle {z u w : ℂ} (hz : ‖z‖ < 1) (hu : ‖u‖ < 1) (hw : ‖w‖ < 1) :
    hypDist z w ≤ hypDist z u + hypDist u w := by
  have h1 := pseudoDist_mem_Ioo hz hu
  have h2 := pseudoDist_mem_Ioo hu hw
  unfold hypDist
  rw [← mul_add, artanh_add_artanh h1 h2, mul_le_mul_iff_of_pos_left zero_lt_two]
  exact artanh_le_artanh (by linarith [pseudoDist_nonneg z w]) (add_div_one_add_mul_mem h1 h2).2
    (pseudoDist_le_strong hz hu hw)

/-- **Möbius invariance of the hyperbolic distance.** -/
theorem hypDist_mobius {c z w : ℂ} (hc : ‖c‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hypDist (mobius c z) (mobius c w) = hypDist z w := by
  rw [hypDist, hypDist, pseudoDist_mobius hc hz hw]

/-- Rotations preserve the pseudo-hyperbolic distance. -/
theorem pseudoDist_rotation {u z w : ℂ} (hu : ‖u‖ = 1) :
    pseudoDist (u * z) (u * w) = pseudoDist z w := by
  have hconj : (starRingEnd ℂ) u * u = 1 := by
    rw [Complex.conj_mul', hu]; simp
  rw [pseudoDist, pseudoDist, ← mul_sub, norm_mul, hu, one_mul, map_mul]
  congr 1
  have : (starRingEnd ℂ) u * (starRingEnd ℂ) w * (u * z) = (starRingEnd ℂ) w * z := by
    linear_combination ((starRingEnd ℂ) w * z) * hconj
  rw [this]

/-- Rotations preserve the hyperbolic distance. -/
theorem hypDist_rotation {u z w : ℂ} (hu : ‖u‖ = 1) :
    hypDist (u * z) (u * w) = hypDist z w := by
  rw [hypDist, hypDist, pseudoDist_rotation hu]

/-- The hyperbolic distance to the origin is a strictly increasing function of `|z|`. -/
theorem hypDist_zero_le_iff {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    hypDist 0 z ≤ hypDist 0 w ↔ ‖z‖ ≤ ‖w‖ := by
  rw [hypDist_le_hypDist_iff (by simp) hz (by simp) hw, pseudoDist_zero_left,
    pseudoDist_zero_left]

end

end MLC.Foundations.Hyp
