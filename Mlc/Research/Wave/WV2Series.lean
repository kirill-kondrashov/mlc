import Mathlib

/-!
# The arithmetic of the overflow of a rectangle (V.3.3)

At a satellite level, the survey (§4.3, Figure 13, estimate (4.6)) and Dudko–Lyubich
(arXiv:2309.02107, Theorem 6.1, estimate (6.3)) use a single piece of conformal geometry: if a
`(1 - δ)`-part of a rectangle `R` overflows an iterated lift `R^(q)` of itself, then the part
`𝒢_a` of `R` that precedes `R^(q)` is wide, `W(𝒢_a) ≥ C_δ W(R)` with `C_δ → ∞` as `δ → 0`.
The Grötzsch inequality (series law) says that the widths of pieces in series combine by the
harmonic sum `x ⊕ y = (x⁻¹ + y⁻¹)⁻¹`, and the estimate follows from the arithmetic of `⊕`. This
module proves that arithmetic for real widths, with the following consequences that the virtual
levels need.

* `overflow_iff_wide`: `(1 - δ) K ≤ K ⊕ Y` holds if and only if `((1 - δ)/δ) K ≤ Y`
  (the estimate (6.3), with its converse).
* `series_piece_wide`: if a family of width at least `(1 - δ) K` crosses pieces `P_i` in series and
  one of them is a lift of width `K`, then every other piece has width at least `C_δ K`. This is
  stronger than (6.3): not only the harmonic sum of the pieces that precede the lift, but each of
  them, is wide.
* `no_two_full_lifts`: a family of width at least `(1 - δ) K`, `δ < 1/2`, cannot cross two lifts
  of width `K` in series (the impossibility argument of Figure 3 and of the primitive case).
* `exists_wide_part`: if a family splits into two parts, one of them has half of the width of the
  family (the subadditivity of the width, used for "a substantial part of `𝒢_a` travels through
  both bushes, or omits one"), and its iterated form `exists_wide_part_finset`.
* `cdelta_tendsto`: `C_δ = (1 - δ)/δ → ∞` as `δ → 0+`.

The module treats widths as positive real numbers. That the families of the virtual levels (the
rectangle `G` between virtual small Julia sets, its lift `G'` defined only up to the escape time)
have the series structure assumed here is the dynamical content and is not proved: for a return map
defined only up to the escape time the lift `R^(q)` exists for `q` at most the number of first
returns, and nothing in this module produces it.
-/

namespace MLC.Research.WV2

open Filter Topology Finset

noncomputable section

/-! ### The harmonic sum -/

/-- The harmonic sum `x ⊕ y = (x⁻¹ + y⁻¹)⁻¹`: the extremal width of two families that cross two
disjoint regions in series is at most the harmonic sum of their widths. -/
def hsum (x y : ℝ) : ℝ := (x⁻¹ + y⁻¹)⁻¹

lemma hsum_comm (x y : ℝ) : hsum x y = hsum y x := by
  unfold hsum
  rw [add_comm]

lemma hsum_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < hsum x y := by
  unfold hsum
  positivity

lemma inv_hsum (x y : ℝ) : (hsum x y)⁻¹ = x⁻¹ + y⁻¹ := by
  unfold hsum
  rw [inv_inv]

lemma hsum_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : hsum x y = x * y / (x + y) := by
  unfold hsum
  field_simp
  ring

lemma hsum_le_left {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : hsum x y ≤ x := by
  rw [hsum_eq hx hy, div_le_iff₀ (by positivity)]
  nlinarith

lemma hsum_le_right {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : hsum x y ≤ y := by
  rw [hsum_comm]
  exact hsum_le_left hy hx

lemma hsum_mono {x x' y y' : ℝ} (hx : 0 < x) (hy : 0 < y) (hxx : x ≤ x') (hyy : y ≤ y') :
    hsum x y ≤ hsum x' y' := by
  have hx' : 0 < x' := hx.trans_le hxx
  have hy' : 0 < y' := hy.trans_le hyy
  unfold hsum
  rw [inv_le_inv₀ (by positivity) (by positivity)]
  gcongr

/-- **The harmonic sum is at most half of the larger term.** -/
lemma hsum_le_half_max {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : hsum x y ≤ max x y / 2 := by
  rw [hsum_eq hx hy, div_le_div_iff₀ (by positivity) (by norm_num)]
  rcases le_total x y with h | h
  · rw [max_eq_right h]
    nlinarith [mul_pos hx hy]
  · rw [max_eq_left h]
    nlinarith [mul_pos hx hy]

/-- **If the harmonic sum of two widths is at least `a`, one of them is at least `2a`.** This is the
step "either `W(𝒮_a)` or `W(𝒮_b)` is at least `4/3 K - O(1)`" of the Wave Lemma: a family that
overflows two disjoint families has width at most their harmonic sum. -/
theorem max_ge_of_hsum {x y a : ℝ} (hx : 0 < x) (hy : 0 < y) (h : a ≤ hsum x y) :
    2 * a ≤ max x y := by
  have := hsum_le_half_max hx hy
  linarith

/-- **The Quasi-Additivity Law with separation, from the Quasi-Additivity Law.** If `Y² ≤ 2 X Z`
and the archipelagos are `ξ`-separated, `Z ≤ ξ Y`, then `Y ≤ 2 ξ X`. -/
theorem qa_with_separation {X Y Z ξ : ℝ} (hY : 0 < Y) (hqa : Y ^ 2 ≤ 2 * X * Z)
    (hsep : Z ≤ ξ * Y) (hX : 0 ≤ X) : Y ≤ 2 * ξ * X := by
  have h1 : Y ^ 2 ≤ 2 * X * (ξ * Y) := hqa.trans (by gcongr)
  have h2 : Y * Y ≤ (2 * ξ * X) * Y := by nlinarith
  exact le_of_mul_le_mul_right h2 hY

/-! ### The estimate (6.3) of Dudko–Lyubich -/

/-- The constant `C_δ = (1 - δ)/δ` of the overflow estimate. -/
def cdelta (δ : ℝ) : ℝ := (1 - δ) / δ

lemma cdelta_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < cdelta δ :=
  div_pos (by linarith) h0

/-- **The overflow estimate (6.3), with its converse.** If `R` has width `K`, its lift `R^(q)` has
width `K` too, and the family `𝒢_q` of the curves of `R` that cross `R^(q)` after a part `𝒢_a`
has width `W(𝒢_q) ≤ W(R^(q)) ⊕ W(𝒢_a)` (Grötzsch), then `(1 - δ) K ≤ K ⊕ Y` with `Y = W(𝒢_a)` is
equivalent to `Y ≥ ((1 - δ)/δ) K`. -/
theorem overflow_iff_wide {δ K Y : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hK : 0 < K) (hY : 0 < Y) :
    (1 - δ) * K ≤ hsum K Y ↔ cdelta δ * K ≤ Y := by
  rw [hsum_eq hK hY, le_div_iff₀ (by positivity)]
  unfold cdelta
  rw [div_mul_eq_mul_div, div_le_iff₀ h0]
  constructor <;> intro h <;> nlinarith [mul_pos hK hY]

theorem wide_complement_of_overflow {δ K Y : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hK : 0 < K)
    (hY : 0 < Y) (h : (1 - δ) * K ≤ hsum K Y) : cdelta δ * K ≤ Y :=
  (overflow_iff_wide h0 h1 hK hY).1 h

/-- **The constant of the overflow estimate tends to infinity** as `δ → 0`. -/
theorem cdelta_tendsto : Tendsto cdelta (𝓝[>] (0 : ℝ)) atTop := by
  have h : Tendsto (fun δ : ℝ => δ⁻¹ + (-1)) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ (-1) tendsto_inv_nhdsGT_zero
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : δ ≠ 0 := ne_of_gt hδ
  unfold cdelta
  field_simp
  ring

/-! ### Pieces in series -/

section Series

variable {ι : Type*} [DecidableEq ι]

/-- **Every piece of a long overflow is wide.** A family of width `W ≥ (1 - δ) K` crosses the
pieces `P_i`, `i ∈ s`, in series, so that `∑ 1/a_i ≤ 1/W` for the widths `a_i` of the pieces
(Grötzsch). If the piece `i₀` is a lift of width `K`, every other piece `j` has width at least
`C_δ K`. -/
theorem series_piece_wide (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) {W K δ : ℝ}
    (hW : 0 < W) (hK : 0 < K) (h0 : 0 < δ) (h1 : δ < 1) (hser : ∑ i ∈ s, (a i)⁻¹ ≤ W⁻¹)
    (hover : (1 - δ) * K ≤ W) {i₀ : ι} (hi₀ : i₀ ∈ s) (hlift : a i₀ = K) {j : ι} (hj : j ∈ s)
    (hne : j ≠ i₀) : cdelta δ * K ≤ a j := by
  have hsub : ({i₀, j} : Finset ι) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hi₀
    · exact (Finset.mem_singleton.1 hx) ▸ hj
  have hpair : (a i₀)⁻¹ + (a j)⁻¹ ≤ ∑ i ∈ s, (a i)⁻¹ := by
    rw [← Finset.sum_pair (f := fun i => (a i)⁻¹) (Ne.symm hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => (inv_pos.2 (ha i hi)).le
  have h2 : K⁻¹ + (a j)⁻¹ ≤ W⁻¹ := by rw [← hlift]; exact hpair.trans hser
  have h3 : W⁻¹ ≤ ((1 - δ) * K)⁻¹ := by
    rw [inv_le_inv₀ hW (by have := sub_pos.2 h1; positivity)]
    exact hover
  have hj0 := ha j hj
  have h4 : (a j)⁻¹ ≤ δ / ((1 - δ) * K) := by
    have h5 : K⁻¹ + (a j)⁻¹ ≤ ((1 - δ) * K)⁻¹ := h2.trans h3
    have h6 : ((1 - δ) * K)⁻¹ = K⁻¹ + δ / ((1 - δ) * K) := by
      have : 1 - δ ≠ 0 := (sub_pos.2 h1).ne'
      field_simp
      ring
    linarith
  unfold cdelta
  have hδ1 : 0 < 1 - δ := sub_pos.2 h1
  rw [div_mul_eq_mul_div, div_le_iff₀ h0]
  rw [inv_eq_one_div, div_le_div_iff₀ hj0 (by positivity)] at h4
  nlinarith

/-- **A family cannot cross two lifts of full width in series** (Figure 3 of the survey, the
impossibility by the Grötzsch inequality): if `W ≥ (1 - δ) K` with `δ < 1/2`, two distinct pieces
of width `K` cannot both be crossed. -/
theorem no_two_full_lifts (s : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 < a i) {W K δ : ℝ}
    (hW : 0 < W) (hK : 0 < K) (hδ : δ < 1 / 2) (hser : ∑ i ∈ s, (a i)⁻¹ ≤ W⁻¹)
    (hover : (1 - δ) * K ≤ W) {i₀ i₁ : ι} (hi₀ : i₀ ∈ s) (hi₁ : i₁ ∈ s) (hne : i₁ ≠ i₀)
    (h₀ : a i₀ = K) (h₁ : a i₁ = K) : False := by
  have hsub : ({i₀, i₁} : Finset ι) ⊆ s := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact hi₀
    · exact (Finset.mem_singleton.1 hx) ▸ hi₁
  have hpair : (a i₀)⁻¹ + (a i₁)⁻¹ ≤ ∑ i ∈ s, (a i)⁻¹ := by
    rw [← Finset.sum_pair (f := fun i => (a i)⁻¹) (Ne.symm hne)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => (inv_pos.2 (ha i hi)).le
  rw [h₀, h₁] at hpair
  have h2 : 2 * K⁻¹ ≤ W⁻¹ := by linarith [hpair.trans hser]
  have h3 : W⁻¹ ≤ ((1 - δ) * K)⁻¹ := by
    rw [inv_le_inv₀ hW (by have : 0 < 1 - δ := by linarith
                           positivity)]
    exact hover
  have h4 : 2 * K⁻¹ ≤ ((1 - δ) * K)⁻¹ := h2.trans h3
  have hδ1 : 0 < 1 - δ := by linarith
  have hpos : 0 < (1 - δ) * K := by positivity
  have h5 := mul_le_mul_of_nonneg_right h4 hpos.le
  rw [inv_mul_cancel₀ hpos.ne'] at h5
  have h6 : 2 * K⁻¹ * ((1 - δ) * K) = 2 * (1 - δ) := by field_simp
  linarith

end Series

/-! ### The arithmetic of the maximal arc (Dudko–Lyubich, §4.3) -/

/-- **The widest arc of a diagram carries a definite share.** A diagram of at most `3 p` arcs of
total width at least `p K (1/4 - δ₁)` has an arc of width at least `K (1/4 - δ₁) / 3`; for
`δ₁ ≤ 1/28` this is at least `K / 14`. -/
theorem max_arc_width {p K δ₁ : ℝ} (hp : 0 < p) (hK : 0 < K) (hδ : δ₁ ≤ 1 / 28) {W : ℝ}
    (hW : p * K / 4 - δ₁ * p * K ≤ W) {w : ℝ} (hw : W / (3 * p) ≤ w) : K / 14 ≤ w := by
  have h1 : K / 14 ≤ (p * K / 4 - δ₁ * p * K) / (3 * p) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hp hK]
  have h2 : (p * K / 4 - δ₁ * p * K) / (3 * p) ≤ W / (3 * p) :=
    div_le_div_of_nonneg_right hW (by positivity)
  linarith

/-- **The Series Law step of the maximal arc.** If `W(e) ≥ K/14` and the two lifts satisfy
`max (W e₁) (W e₂) ≥ 2 W(e) - 2.1 δ₁ K` with `δ₁ ≤ 1/30`, then the larger lift is strictly wider than
`e`, and its image `e_new` contradicts the maximality of `W(e)`. -/
theorem lift_wider_than_max {K δ₁ We Wl : ℝ} (hK : 0 < K) (hδ : δ₁ ≤ 1 / 30) (hWe : K / 14 ≤ We)
    (hl : 2 * We - 21 / 10 * δ₁ * K ≤ Wl) : We < Wl := by
  nlinarith [mul_pos hK hK]

/-! ### Splitting a family -/

/-- **One of two parts has half of the width.** If the extremal width of a family is at most the
sum of the widths of two parts that cover it (the subadditivity of the width on unions), one part
has at least half of the width. -/
theorem exists_wide_part {W W₁ W₂ : ℝ} (h : W ≤ W₁ + W₂) :
    W / 2 ≤ W₁ ∨ W / 2 ≤ W₂ := by
  by_contra hc
  push_neg at hc
  linarith [hc.1, hc.2]

/-- **One of `n` parts has a share `1/n` of the width.** -/
theorem exists_wide_part_finset {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) {W : ℝ}
    (h : W ≤ ∑ i ∈ s, w i) : ∃ i ∈ s, W / s.card ≤ w i := by
  by_contra hc
  push_neg at hc
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have : ∑ i ∈ s, w i < ∑ i ∈ s, W / s.card := Finset.sum_lt_sum_of_nonempty hs hc
  rw [Finset.sum_const, nsmul_eq_mul] at this
  field_simp at this
  linarith

end

end MLC.Research.WV2
