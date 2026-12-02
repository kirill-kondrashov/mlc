import Mathlib

/-!
# Harmonic sums and the arithmetic of the satellite alternative

Dudko's §4.3 and the proofs behind it (Dudko–Lyubich, *MLC at Feigenbaum points*, arXiv:2309.02107,
§5 and §6) use widths of families of curves through four elementary pieces of arithmetic. This
module proves them for real numbers, with explicit constants, so that the constants of the
alternatives (i), (ii), (iii) of §4.3 are inequalities that a reader can check:

* **The Grötzsch step** (`width_ge_of_hsum_ge`, `cDelta`). A family `Γ` of width `≥ (1 − δ) K`
  that overflows, in series, a family of width `K` (a lift of the rectangle) and a family `𝒢`
  satisfies `(1 − δ) K ≤ K ⊕ W(𝒢)` with `⊕` the harmonic sum, hence `W(𝒢) ≥ ((1 − δ)/δ) K`.
  The constant `C_δ = (1 − δ)/δ` is the best possible (`hsum_cDelta`) and tends to infinity as
  `δ → 0` (`exists_delta_cDelta_eq`).
* **The wave step** (`third_or_two_thirds`, `wave_step`). A lamination of width `K` splits into a
  part that lifts to a vertical family and a part that lifts univalently; either the first part
  has width `≥ K/3` or the second has width `≥ 2K/3`. A lamination that overflows two families in
  series has a family of width at least twice its harmonic sum.
* **The wave iteration** (`wave_growth`, `wave_lemma_of_process`). If every wave of width
  above `3C` either gives the vertical estimate `V ≥ 2^{-n}/3 · K` or produces a wave of width
  `≥ 4K/3 − C`, and waves have bounded width, then the vertical estimate holds. This is the logic
  of the proof of the Wave Lemma with its loss `2^{-n}/3` (`waveLoss`), and `waveLoss_cube`
  records that the loss is monotone for the iterates `n ≤ M³` of the proof.
* **The spiraling dichotomy** (`spiral_dichotomy`, `spiral_halving`): spiraling numbers that
  differ by at most `1` are all `≤ 4` or all `≥ 4`, and lifting under a covering of degree `2^s`
  divides a spiraling number by `2^s`.
* **The jump chain** (`jump_chain`): the bookkeeping of the exponent `C_δ^n` in the proof of the
  a priori bounds of Dudko–Lyubich, Theorem 7.1.

What is proved is arithmetic about real numbers. The geometric inputs (that the families of the
dynamical plane satisfy the hypotheses) are the open or published statements of the programme; no
width of a family of curves is defined in this module.
-/

namespace MLC.Research.WD2

noncomputable section

/-! ### The harmonic sum -/

/-- The harmonic sum `a ⊕ b = (a⁻¹ + b⁻¹)⁻¹ = a b / (a + b)` of two widths: the width of two
families in series (the Grötzsch inequality `W(Γ) ≤ W(Γ₁) ⊕ W(Γ₂)`). -/
def hsum (a b : ℝ) : ℝ := a * b / (a + b)

lemma hsum_comm (a b : ℝ) : hsum a b = hsum b a := by
  unfold hsum
  rw [mul_comm, add_comm]

lemma hsum_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < hsum a b := by
  unfold hsum
  positivity

lemma inv_hsum {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (hsum a b)⁻¹ = a⁻¹ + b⁻¹ := by
  unfold hsum
  field_simp
  ring

lemma hsum_le_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : hsum a b ≤ a := by
  unfold hsum
  rw [div_le_iff₀ (by positivity)]
  nlinarith [mul_pos ha ha]

lemma hsum_le_right {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : hsum a b ≤ b := by
  rw [hsum_comm]
  exact hsum_le_left hb ha

/-- The harmonic sum is monotone in both entries. -/
lemma hsum_mono {a a' b b' : ℝ} (ha : 0 < a) (hb : 0 < b) (haa : a ≤ a') (hbb : b ≤ b') :
    hsum a b ≤ hsum a' b' := by
  have ha' : 0 < a' := lt_of_lt_of_le ha haa
  have hb' : 0 < b' := lt_of_lt_of_le hb hbb
  have h1 : (hsum a' b')⁻¹ ≤ (hsum a b)⁻¹ := by
    rw [inv_hsum ha hb, inv_hsum ha' hb']
    have := inv_anti₀ ha haa
    have := inv_anti₀ hb hbb
    linarith
  exact (inv_le_inv₀ (hsum_pos ha' hb') (hsum_pos ha hb)).1 h1

/-- Twice the harmonic sum is at most the larger entry: if both families were narrower than `x`,
their series would be narrower than `x / 2`. -/
lemma two_mul_hsum_le_max {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 2 * hsum a b ≤ max a b := by
  unfold hsum
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [max_eq_left hab, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith

/-! ### The Grötzsch step: `W(G ∖ G') ≥ C_δ W(G)` -/

/-- The constant `C_δ = (1 − δ)/δ` of estimate (4.6). -/
def cDelta (δ : ℝ) : ℝ := (1 - δ) / δ

lemma cDelta_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < cDelta δ := by
  unfold cDelta
  have : 0 < 1 - δ := by linarith
  positivity

/-- `C_δ` is decreasing in `δ` on `(0, 1)`: the smaller the proportion `δ` that is lost, the
wider the family that is left over. -/
lemma cDelta_anti {δ δ' : ℝ} (h0 : 0 < δ) (hle : δ ≤ δ') : cDelta δ' ≤ cDelta δ := by
  unfold cDelta
  have h0' : 0 < δ' := lt_of_lt_of_le h0 hle
  rw [div_le_div_iff₀ h0' h0]
  nlinarith

/-- **The Grötzsch step of (4.6)** (Dudko–Lyubich, arXiv:2309.02107, equation (6.1) in the proof
of the theorem on the pull-off for periodic rectangles). If a family of width at least
`(1 − δ) K` overflows, in series, a family of width `K` and a family of width `W`, then
`(1 − δ) K ≤ K ⊕ W`, and so `W ≥ ((1 − δ)/δ) K`. -/
theorem width_ge_of_hsum_ge {K W δ : ℝ} (hK : 0 < K) (hW : 0 < W) (hδ0 : 0 < δ)
    (h : (1 - δ) * K ≤ hsum K W) : cDelta δ * K ≤ W := by
  unfold hsum at h
  rw [le_div_iff₀ (by positivity)] at h
  have h2 : (1 - δ) * (K + W) ≤ W := by
    have : K * ((1 - δ) * (K + W)) ≤ K * W := by nlinarith
    exact le_of_mul_le_mul_left this hK
  unfold cDelta
  rw [div_mul_eq_mul_div, div_le_iff₀ hδ0]
  nlinarith

/-- **The constant is sharp.** For `W = C_δ K` the harmonic sum `K ⊕ W` is exactly `(1 − δ) K`. -/
theorem hsum_cDelta {K δ : ℝ} (hK : 0 < K) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    hsum K (cDelta δ * K) = (1 - δ) * K := by
  unfold hsum cDelta
  have h1 : (1 - δ) ≠ 0 := by linarith
  have h2 : K + (1 - δ) / δ * K = K / δ := by
    field_simp
    ring
  rw [h2]
  field_simp

/-- **`C_δ → ∞` as `δ → 0`.** Every `C > 0` is the constant `C_δ` of some `δ ∈ (0, 1)`. -/
theorem exists_delta_cDelta_eq {C : ℝ} (hC : 0 < C) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ cDelta δ = C := by
  refine ⟨1 / (C + 1), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · unfold cDelta
    field_simp
    ring

/-- A `δ` for which `C_δ` exceeds a given threshold such as the base `Δ` of the Teichmüller
contraction (§4.3: "by selecting `δ > 0` sufficiently small so that `C_δ ≫ Δ`"). -/
theorem exists_delta_cDelta_gt {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Δ < cDelta δ := by
  obtain ⟨δ, h0, h1, h⟩ := exists_delta_cDelta_eq (C := Δ + 1) (by linarith)
  exact ⟨δ, h0, h1, by linarith⟩

/-! ### The wave step -/

/-- A lamination of width `K` that splits into parts of widths `v` and `u` with `K ≤ v + u`:
either the first part has width at least `K / 3` or the second at least `2 K / 3`. -/
theorem third_or_two_thirds {K v u : ℝ} (h : K ≤ v + u) : K / 3 ≤ v ∨ 2 * K / 3 ≤ u := by
  by_contra hcon
  push_neg at hcon
  linarith [hcon.1, hcon.2]

/-- **The univalent case of the Wave Lemma.** A wave `S'` of width `u ≥ 2K/3 − C` overflows two
waves `S_a`, `S_b` in series, so one of them has width at least `4K/3 − 2C`. -/
theorem wave_step {K C a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 2 * K / 3 - C ≤ u)
    (hab : u ≤ hsum a b) : 4 * K / 3 - 2 * C ≤ max a b := by
  have := two_mul_hsum_le_max ha hb
  linarith

/-- **Growth of the waves.** If every wave is followed by a wave of width at least `4/3` of its
width minus `C`, the widths exceed `3C` by a geometric progression: `K_j − 3C ≥ (4/3)^j (K_0 − 3C)`. -/
theorem wave_growth {K : ℕ → ℝ} {C : ℝ} (h : ∀ j, 4 * K j / 3 - C ≤ K (j + 1)) (j : ℕ) :
    (4 / 3 : ℝ) ^ j * (K 0 - 3 * C) ≤ K j - 3 * C := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := h j
    calc (4 / 3 : ℝ) ^ (j + 1) * (K 0 - 3 * C) = 4 / 3 * ((4 / 3) ^ j * (K 0 - 3 * C)) := by
          ring
      _ ≤ 4 / 3 * (K j - 3 * C) := by gcongr
      _ ≤ K (j + 1) - 3 * C := by linarith

/-- If `K_0 > 3C` and every wave is followed by a larger wave as above, the widths are
unbounded. -/
theorem wave_unbounded {K : ℕ → ℝ} {C : ℝ} (h : ∀ j, 4 * K j / 3 - C ≤ K (j + 1))
    (h0 : 3 * C < K 0) (B : ℝ) : ∃ j, B < K j := by
  have hpos : 0 < K 0 - 3 * C := by linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((B - 3 * C) / (K 0 - 3 * C))
    (by norm_num : (1 : ℝ) < 4 / 3)
  refine ⟨j, ?_⟩
  have h1 := wave_growth h j
  rw [div_lt_iff₀ hpos] at hj
  linarith

/-- The loss `2^{-n}/3` of the Wave Lemma: the vertical case gives
`W(V ∖ T) ≥ 2^{-n} W(U^n ∖ T) ≥ (2^{-n}/3) W(S)` for the iterate `f^n` of degree `2^n`. -/
def waveLoss (n : ℕ) : ℝ := 1 / (2 ^ n * 3)

lemma waveLoss_pos (n : ℕ) : 0 < waveLoss n := by
  unfold waveLoss
  positivity

lemma waveLoss_anti : Antitone waveLoss := by
  intro n m hnm
  unfold waveLoss
  have h1 : (2 : ℝ) ^ n ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hnm
  exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- **The iterates of the Wave Lemma lose at most `2^{-M³}/3`.** The proof of the Wave Lemma uses
an iterate `f^n` with `n ≤ M³`, where `M` is the total number of sides; the loss is at least
`2^{-M³}/3`. -/
theorem waveLoss_cube {n M : ℕ} (h : n ≤ M ^ 3) : waveLoss (M ^ 3) ≤ waveLoss n :=
  waveLoss_anti h

/-- The loss constant of the proof is not uniform in the number of sides: it tends to `0` as `M`
grows, faster than any power of `1/M`. (The Wave Lemma with `M` of the order of the relative
period `p` therefore has a constant that is not uniform in `p`, as far as the proof goes.) -/
theorem exists_waveLoss_lt {c : ℝ} (hc : 0 < c) : ∃ M : ℕ, waveLoss (M ^ 3) < c := by
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (1 / (3 * c)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨N + 1, ?_⟩
  have hN1 : N ≤ (N + 1) ^ 3 :=
    (Nat.le_succ N).trans (Nat.le_self_pow (by norm_num : 3 ≠ 0) (N + 1))
  have h2 : (2 : ℝ) ^ N ≤ 2 ^ ((N + 1) ^ 3) := pow_le_pow_right₀ (by norm_num) hN1
  unfold waveLoss
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

/-- **The logic of the proof of the Wave Lemma.** Let `width` assign a width to every wave, and let
`V` be the width of `V ∖ T`. Suppose that every wave of width above `3C` either gives the vertical
estimate `V ≥ (2^{-n}/3) · width` or is followed by a wave of width at least `4/3` of its width
minus `C`, and that waves have bounded width. Then every wave of width above `3C` satisfies the
vertical estimate. -/
theorem wave_lemma_of_process {ι : Type*} (width : ι → ℝ) (V : ℝ) (n : ℕ) {C B : ℝ}
    (step : ∀ s, 3 * C < width s →
      waveLoss n * width s ≤ V ∨ ∃ s', 4 * width s / 3 - C ≤ width s')
    (bdd : ∀ s, width s ≤ B) {s₀ : ι} (h0 : 3 * C < width s₀) :
    waveLoss n * width s₀ ≤ V := by
  by_contra hcon
  push_neg at hcon
  have hpos : 0 < width s₀ - 3 * C := by linarith
  have key : ∀ j : ℕ, ∃ s, (4 / 3 : ℝ) ^ j * (width s₀ - 3 * C) ≤ width s - 3 * C := by
    intro j
    induction j with
    | zero => exact ⟨s₀, by simp⟩
    | succ j ih =>
      obtain ⟨s, hs⟩ := ih
      have h1 : (1 : ℝ) ≤ (4 / 3) ^ j := one_le_pow₀ (by norm_num)
      have h2 : width s₀ ≤ width s := by nlinarith
      have h3 : 3 * C < width s := by linarith
      rcases step s h3 with hv | ⟨s', hs'⟩
      · exfalso
        have := mul_le_mul_of_nonneg_left h2 (waveLoss_pos n).le
        linarith
      · refine ⟨s', ?_⟩
        calc (4 / 3 : ℝ) ^ (j + 1) * (width s₀ - 3 * C)
            = 4 / 3 * ((4 / 3) ^ j * (width s₀ - 3 * C)) := by ring
          _ ≤ 4 / 3 * (width s - 3 * C) := by gcongr
          _ ≤ width s' - 3 * C := by linarith
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((B - 3 * C) / (width s₀ - 3 * C))
    (by norm_num : (1 : ℝ) < 4 / 3)
  obtain ⟨s, hs⟩ := key j
  rw [div_lt_iff₀ hpos] at hj
  have := bdd s
  linarith

/-! ### Spiraling numbers -/

/-- **The spiraling dichotomy.** Spiraling numbers of the curves of a rectangle differ by at most
`1` (property (A)), so they are all at most `4` (the non-spiraling case) or all at least `4` (the
spiraling case). -/
theorem spiral_dichotomy {ι : Type*} (t : ι → ℕ) (hA : ∀ i j, t i ≤ t j + 1) :
    (∀ i, t i ≤ 4) ∨ ∀ i, 4 ≤ t i := by
  by_cases h : ∃ i, t i ≤ 3
  · obtain ⟨i, hi⟩ := h
    left
    intro j
    have := hA j i
    omega
  · right
    intro i
    by_contra hlt
    exact h ⟨i, by omega⟩

/-- **Lifting divides the spiraling number** (property (B)): under the lift of degree `2^s` the
spiraling number `t'` of the lift satisfies `t' ≤ t / 2^s`; for `t ≥ 4` and `s ≥ 1` the lift
spirals strictly less. -/
theorem spiral_halving {t t' s : ℕ} (hs : 1 ≤ s) (ht : 4 ≤ t) (h : t' ≤ t / 2 ^ s) : t' < t := by
  have h1 : 2 ≤ 2 ^ s := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs
  have h2 : t / 2 ^ s < t := Nat.div_lt_self (by omega) (by omega)
  omega

/-! ### The jump chain of the a priori bounds -/

/-- **The jump chain.** Let `Y j` be the degeneration of the level `j` of a tower, `n` a distance,
and suppose that at each of the levels `n + j`, `j < n`, either the amplification `2 Y_{n+j} ≤ Y_0`
holds or the next level jumps by `C ≥ 1`. Then either `2 Y_n ≤ Y_0` or `C^n Y_n ≤ Y_{2n}`:
the alternative `(II)` repeated `n` times gives the alternative `(II'')` of the proof of the
theorem on the a priori `ψ•`-bounds of Dudko–Lyubich. -/
theorem jump_chain {Y : ℕ → ℝ} {C : ℝ} (hC : 1 ≤ C) (hpos : ∀ j, 0 < Y j) (n : ℕ)
    (h : ∀ j < n, 2 * Y (n + j) ≤ Y 0 ∨ C * Y (n + j) ≤ Y (n + j + 1)) :
    2 * Y n ≤ Y 0 ∨ C ^ n * Y n ≤ Y (2 * n) := by
  have key : ∀ j ≤ n, 2 * Y n ≤ Y 0 ∨ C ^ j * Y n ≤ Y (n + j) := by
    intro j
    induction j with
    | zero => intro _; right; simp
    | succ j ih =>
      intro hj
      rcases ih (by omega) with h1 | h1
      · exact Or.inl h1
      · have hCj : (1 : ℝ) ≤ C ^ j := one_le_pow₀ hC
        have hYn := hpos n
        have h3 : Y n ≤ Y (n + j) := by nlinarith
        rcases h j (by omega) with h2 | h2
        · left
          linarith
        · right
          calc C ^ (j + 1) * Y n = C * (C ^ j * Y n) := by ring
            _ ≤ C * Y (n + j) := by gcongr
            _ ≤ Y (n + j + 1) := h2
  have := key n le_rfl
  rcases this with h1 | h1
  · exact Or.inl h1
  · right
    have e : n + n = 2 * n := by ring
    rw [e] at h1
    exact h1

end

end MLC.Research.WD2
