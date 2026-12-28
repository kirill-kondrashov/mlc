import MlcUnconditional.CoveringLemma

/-!
# The Quasi-Additivity Law in the half plane

For stage 7 of `docs/plans/bounded_satellites.md`. The law is of J. Kahn and M. Lyubich (*The Quasi-Additivity Law in conformal geometry*, [math/0505191](https://arxiv.org/abs/math/0505191)). The proof here is another one, by hyperbolic area, on the lines of K. Drach's proof of the Covering Lemma ([arXiv:2611.17326](https://arxiv.org/abs/2611.17326)), who expects such a proof to exist (Remark 5 there). No code of Kurik, no result of Jaswal.

Let `A_j` be `N` disjoint connected sets ("islands") in the upper half plane. Let `v` be a test function that is `1` on all of them, and `b_j` a test function that is `1` on `A_j` and `0` on the others.

* **`quasi_additivity`**: there are test functions `h_j`, `1` on `A_j`, with `∑ E(h_j) ≤ C (N + √(E(v) (E(v) + ∑ E(b_j))))`, with an absolute constant `C`.
* **`quasi_additivity_width`**: let `Y` be a number that is at most `∑ E(h_j)` for all such `h_j` (the sum of the widths), `X = E(v)` and `∑ E(b_j) ≤ ξ Y`. Then `Y ≤ C N` or `Y ≤ C (1 + ξ) X`: the form that is used in the renormalization theory.

The error is `C N`; in the original it depends on the topology of all islands together in a way that is not explicit.

The proof. Put `ψ_j = 2 b_j² / (1 + ∑ b_k²)`. Then `ψ_j = 1` on `A_j`, the sets `{ψ_j > 3/4}` are disjoint, since `ψ_j + ψ_k ≤ 4/3`, and `∑ |∇ψ_j|² ≤ 64 ∑ |∇b_k|²`. The sets between the levels `3/4` and `1` of `ψ_j v` are disjoint and lie in `{v ≥ 1/2}`, whose hyperbolic area is at most `16 E(v)` by Hardy's inequality. By Cauchy and Schwarz the levels of all `ψ_j v` together are short in the mean, and `exists_ring` applies to each of them.
-/

open Set Filter Topology MeasureTheory Complex
open scoped ENNReal

namespace MLC.Covering

section Split

variable {ι : Type*} [Fintype ι] {b : ι → ℂ → ℝ}

/-- The sum of the squares. -/
noncomputable def sq (b : ι → ℂ → ℝ) (z : ℂ) : ℝ := ∑ k, b k z ^ 2

/-- The functions that divide the islands. -/
noncomputable def split (b : ι → ℂ → ℝ) (j : ι) (z : ℂ) : ℝ := 2 * b j z ^ 2 / (1 + sq b z)

lemma sq_nonneg' (z : ℂ) : 0 ≤ sq b z := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma le_sq (j : ι) (z : ℂ) : b j z ^ 2 ≤ sq b z := Finset.single_le_sum (f := fun k => b k z ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

lemma split_nonneg (j : ι) (z : ℂ) : 0 ≤ split b j z := div_nonneg (by positivity) (by linarith [sq_nonneg' (b := b) z])

lemma sum_split_le (z : ℂ) : ∑ j, split b j z ≤ 2 := by
  have h := sq_nonneg' (b := b) z
  have e : ∑ j, split b j z = 2 * sq b z / (1 + sq b z) := by simp only [split, ← Finset.sum_div, ← Finset.mul_sum]; rfl
  rw [e, div_le_iff₀ (by linarith)]; linarith

lemma split_le_one (h1 : ∀ j z, b j z ^ 2 ≤ 1) (j : ι) (z : ℂ) : split b j z ≤ 1 := by
  have h := sq_nonneg' (b := b) z
  rw [split, div_le_one (by linarith)]
  linarith [le_sq (b := b) j z, h1 j z]

/-- **Two of them are not large at one point.** -/
lemma split_add_le (h1 : ∀ j z, b j z ^ 2 ≤ 1) {j k : ι} (hjk : j ≠ k) (z : ℂ) : split b j z + split b k z ≤ 4 / 3 := by
  classical
  have h2 : b j z ^ 2 + b k z ^ 2 ≤ sq b z := by
    have : ∑ i ∈ ({j, k} : Finset ι), b i z ^ 2 ≤ sq b z := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    rwa [Finset.sum_pair hjk] at this
  have h := sq_nonneg' (b := b) z
  rw [split, split, ← add_div, div_le_iff₀ (by linarith)]
  linarith [h1 j z, h1 k z]

lemma contDiff_sq (hb : ∀ j, ContDiff ℝ 1 (b j)) : ContDiff ℝ 1 (sq b) := ContDiff.sum fun k _ => (hb k).pow 2

lemma contDiff_split (hb : ∀ j, ContDiff ℝ 1 (b j)) (j : ι) : ContDiff ℝ 1 (split b j) :=
  (contDiff_const.mul ((hb j).pow 2)).div (contDiff_const.add (contDiff_sq hb)) fun z => by linarith [sq_nonneg' (b := b) z]

/-- **The gradients.** -/
lemma sum_fderiv_split_le (hb : ∀ j, ContDiff ℝ 1 (b j)) (h1 : ∀ j z, b j z ^ 2 ≤ 1) (z : ℂ) : ∑ j, ‖fderiv ℝ (split b j) z‖ ^ 2 ≤ 64 * ∑ k, ‖fderiv ℝ (b k) z‖ ^ 2 := by
  set G := ∑ k, ‖fderiv ℝ (b k) z‖ ^ 2 with hG
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun _ _ => by positivity
  set D := 1 + sq b z with hD
  have hs := sq_nonneg' (b := b) z
  have hD1 : 1 ≤ D := by rw [hD]; linarith
  have hD0 : D ≠ 0 := by linarith
  have db : ∀ k, HasFDerivAt (b k) (fderiv ℝ (b k) z) z := fun k => ((hb k).differentiable one_ne_zero z).hasFDerivAt
  -- the derivative of the sum of the squares
  set S : ℂ →L[ℝ] ℝ := ∑ k, (2 * b k z) • fderiv ℝ (b k) z with hS
  have dS : HasFDerivAt (sq b) S z := by
    have h2 : HasFDerivAt (fun y => ∑ k, b k y ^ 2) (∑ k, (2 * b k z) • fderiv ℝ (b k) z) z := HasFDerivAt.fun_sum fun k _ => by
      refine ((db k).pow 2).congr_fderiv ?_
      simp
    exact h2
  have hSn : ‖S‖ ≤ 2 * D * √G := by
    have h2 : ‖S‖ ≤ ∑ k, (2 * |b k z|) * ‖fderiv ℝ (b k) z‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => by rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_two])
    have h3 : (∑ k, |b k z| * ‖fderiv ℝ (b k) z‖) ^ 2 ≤ sq b z * G := by
      have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k => |b k z|) fun k => ‖fderiv ℝ (b k) z‖
      simp only [sq_abs] at this
      exact this
    have h4 : ∑ k, |b k z| * ‖fderiv ℝ (b k) z‖ ≤ D * √G := by
      refine le_of_sq_le_sq (h3.trans ?_) (by positivity)
      rw [mul_pow, Real.sq_sqrt hG0]
      refine mul_le_mul_of_nonneg_right ?_ hG0
      rw [hD]; nlinarith
    calc ‖S‖ ≤ _ := h2
      _ = 2 * ∑ k, |b k z| * ‖fderiv ℝ (b k) z‖ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ _ := by linarith
  -- one function
  have hj : ∀ j, ‖fderiv ℝ (split b j) z‖ ≤ 4 * ‖fderiv ℝ (b j) z‖ + 4 * (b j z ^ 2 / D) * √G := by
    intro j
    have d1 : HasFDerivAt (fun y => 2 * b j y ^ 2) ((4 * b j z) • fderiv ℝ (b j) z) z := by
      refine (((db j).pow 2).const_mul 2).congr_fderiv ?_
      ext y; simp; ring
    have d2 : HasFDerivAt (fun y => 1 + sq b y) S z := dS.const_add 1
    have d3 : HasFDerivAt (split b j) ((1 / D) • ((4 * b j z) • fderiv ℝ (b j) z) - (2 * b j z ^ 2 / D ^ 2) • S) z := by
      have d4 : HasFDerivAt (fun y => (1 + sq b y)⁻¹) ((-(D ^ 2)⁻¹) • S) z := (hasDerivAt_inv hD0).comp_hasFDerivAt z d2
      have d5 : split b j = fun y => 2 * b j y ^ 2 * (1 + sq b y)⁻¹ := funext fun y => div_eq_mul_inv _ _
      rw [d5]
      refine (d1.mul d4).congr_fderiv ?_
      ext y
      simp only [smul_apply, sub_apply, add_apply, smul_eq_mul]
      rw [← hD]; ring
    rw [d3.fderiv]
    have hbj : |b j z| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; exact h1 j z
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have h2 : 1 / D ≤ 1 := by rw [div_le_one (by linarith)]; exact hD1
      have h3 : 0 ≤ 4 * |b j z| * ‖fderiv ℝ (b j) z‖ := by positivity
      calc 1 / D * (4 * |b j z| * ‖fderiv ℝ (b j) z‖) ≤ 1 * (4 * |b j z| * ‖fderiv ℝ (b j) z‖) := mul_le_mul_of_nonneg_right h2 h3
        _ ≤ 4 * ‖fderiv ℝ (b j) z‖ := by nlinarith [norm_nonneg (fderiv ℝ (b j) z)]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      calc 2 * b j z ^ 2 / D ^ 2 * ‖S‖ ≤ 2 * b j z ^ 2 / D ^ 2 * (2 * D * √G) := mul_le_mul_of_nonneg_left hSn (by positivity)
        _ = _ := by field_simp; ring
  -- the sum
  have hq : ∑ j, (b j z ^ 2 / D) ^ 2 ≤ 1 := by
    have h2 : ∀ j ∈ Finset.univ, (b j z ^ 2 / D) ^ 2 ≤ b j z ^ 2 / D := fun j _ => by
      have h3 : 0 ≤ b j z ^ 2 / D := by positivity
      have h4 : b j z ^ 2 / D ≤ 1 := by rw [div_le_one (by linarith)]; rw [hD]; linarith [h1 j z]
      nlinarith
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_div, div_le_one (by linarith)]
    have : ∑ i, b i z ^ 2 = sq b z := rfl
    rw [this, hD]; linarith
  calc ∑ j, ‖fderiv ℝ (split b j) z‖ ^ 2 ≤ ∑ j, (32 * ‖fderiv ℝ (b j) z‖ ^ 2 + 32 * G * (b j z ^ 2 / D) ^ 2) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h2 := pow_le_pow_left₀ (norm_nonneg _) (hj j) 2
        have h3 : √G ^ 2 = G := Real.sq_sqrt hG0
        have h4 : (4 * ‖fderiv ℝ (b j) z‖ + 4 * (b j z ^ 2 / D) * √G) ^ 2 ≤ 2 * (4 * ‖fderiv ℝ (b j) z‖) ^ 2 + 2 * (4 * (b j z ^ 2 / D) * √G) ^ 2 := by
          nlinarith [sq_nonneg (4 * ‖fderiv ℝ (b j) z‖ - 4 * (b j z ^ 2 / D) * √G)]
        refine h2.trans (h4.trans (le_of_eq ?_))
        rw [mul_pow, mul_pow, mul_pow, h3]; ring
    _ = 32 * G + 32 * G * ∑ j, (b j z ^ 2 / D) ^ 2 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith

end Split

/-- **The Quasi-Additivity Law** for test functions. -/
theorem quasi_additivity : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ι : Type) [Fintype ι] (A : ι → Set ℂ) (v : ℂ → ℝ) (b : ι → ℂ → ℝ), (∀ j, IsPreconnected (A j)) → (∀ j, (A j).Nonempty) → Test v → (∀ j, Test (b j)) →
    (∀ j, ∀ z ∈ A j, v z = 1) → (∀ j, ∀ z ∈ A j, b j z = 1) → (∀ j k, j ≠ k → ∀ z ∈ A j, b k z = 0) →
    ∃ h : ι → ℂ → ℝ, (∀ j, Test (h j) ∧ ∀ z ∈ A j, h j z = 1) ∧ ∑ j, energy (h j) ≤ C * (Fintype.card ι + (energy v * (energy v + ∑ j, energy (b j))) ^ (1 / 2 : ℝ)) := by
  classical
  obtain ⟨C, hC, H⟩ := exists_ring
  refine ⟨C * 192, ENNReal.mul_ne_top hC (by norm_num), fun ι _ A v b hA hAn hv hb hvA hbA hb0 => ?_⟩
  have hb1 : ∀ j z, b j z ^ 2 ≤ 1 := fun j z => by have h1 := (hb j).nonneg z; have h2 := (hb j).le_one z; nlinarith
  have hψd := contDiff_split fun j => (hb j).smooth
  -- the functions
  set u : ι → ℂ → ℝ := fun j z => split b j z * v z with hu
  have hud : ∀ j, ContDiff ℝ 1 (u j) := fun j => (hψd j).mul hv.smooth
  have huv : ∀ j, tsupport (u j) ⊆ tsupport v := fun j => closure_mono fun z hz h => hz (by show split b j z * v z = 0; rw [h, mul_zero])
  have hu1 : ∀ j, ∀ z ∈ A j, 1 ≤ u j z := fun j z hz => by
    have h1 : sq b z = 1 := by
      rw [sq, Finset.sum_eq_single j (fun k _ hk => by rw [hb0 j k hk.symm z hz]; ring) (fun h => absurd (Finset.mem_univ j) h), hbA j z hz]; norm_num
    show 1 ≤ split b j z * v z
    rw [split, h1, hbA j z hz, hvA j z hz]; norm_num
  choose h h1 h2 h3 using fun j => H (u j) (hud j) (hv.compact.of_isClosed_subset (isClosed_tsupport _) (huv j)) ((huv j).trans hv.upper) (3 / 4) 1 (by norm_num) (by norm_num) (A j) (hA j) (hAn j) (hu1 j)
  refine ⟨h, fun j => ⟨h1 j, h2 j⟩, ?_⟩
  -- the sets between the levels
  set S : ι → Set ℂ := fun j => {z | u j z ∈ Ioo (3 / 4 : ℝ) 1} with hS
  have hSm : ∀ j, MeasurableSet (S j) := fun j => (hud j).continuous.measurable measurableSet_Ioo
  have hlarge : ∀ j, ∀ z ∈ S j, 3 / 4 < split b j z ∧ 3 / 4 < v z := fun j z hz => by
    have h4 : 3 / 4 < split b j z * v z := hz.1
    have h5 := split_nonneg (b := b) j z
    have h6 := split_le_one hb1 j z
    have h7 := hv.nonneg z
    have h8 := hv.le_one z
    constructor <;> nlinarith
  have hSd : Pairwise (Function.onFun Disjoint S) := fun j k hjk => disjoint_left.2 fun z hz hz' => by
    linarith [split_add_le hb1 hjk z, (hlarge j z hz).1, (hlarge k z hz').1]
  have hSu : ∀ j, S j ⊆ {z | 0 < z.im} := fun j z hz => hv.upper (subset_tsupport _ (show v z ≠ 0 from fun h0 => by linarith [(hlarge j z hz).2]))
  -- the area
  set a : ι → ℝ≥0∞ := fun j => ∫⁻ z in S j, ENNReal.ofReal (1 / z.im ^ 2) with ha
  have harea : ∑ j, a j ≤ 16 * energy v := by
    have h7 := area_le_energy hv.smooth hv.compact hv.upper (t := 1 / 2) (by norm_num)
    have hev : ENNReal.ofReal (4 / (1 / 2 : ℝ) ^ 2 * ∫ z, ‖fderiv ℝ v z‖ ^ 2) = 16 * energy v := by
      rw [ENNReal.ofReal_mul (by norm_num), ofReal_integral_eq_lintegral_ofReal (integrable_energy hv.smooth hv.compact) (Eventually.of_forall fun z => by positivity)]
      norm_num [energy]
    rw [hev] at h7
    refine le_trans ?_ h7
    calc ∑ j, a j = ∫⁻ z in ⋃ j, S j, ENNReal.ofReal (1 / z.im ^ 2) := by
          rw [lintegral_iUnion hSm hSd, tsum_fintype]
      _ ≤ _ := lintegral_mono_set (iUnion_subset fun j z hz => by
          show 1 / 2 ≤ v z; linarith [(hlarge j z hz).2])
  -- the energies
  have hen : ∑ j, energy (u j) ≤ 128 * (energy v + ∑ j, energy (b j)) := by
    have hm : ∀ {g : ℂ → ℝ}, ContDiff ℝ 1 g → Measurable fun y => ENNReal.ofReal (‖fderiv ℝ g y‖ ^ 2) := fun hg => ((hg.continuous_fderiv one_ne_zero).norm.pow 2).measurable.ennreal_ofReal
    have e1 : energy v + ∑ j, energy (b j) = ∫⁻ z, (ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) + ∑ j, ENNReal.ofReal (‖fderiv ℝ (b j) z‖ ^ 2)) := by
      rw [lintegral_add_left (hm hv.smooth), lintegral_finsetSum _ fun j _ => hm (hb j).smooth]; rfl
    have e2 : ∑ j, energy (u j) = ∫⁻ z, ∑ j, ENNReal.ofReal (‖fderiv ℝ (u j) z‖ ^ 2) := by
      rw [lintegral_finsetSum _ fun j _ => hm (hud j)]; rfl
    have hm2 : Measurable fun z => ENNReal.ofReal (‖fderiv ℝ v z‖ ^ 2) + ∑ j, ENNReal.ofReal (‖fderiv ℝ (b j) z‖ ^ 2) := (hm hv.smooth).add (Finset.measurable_fun_sum _ fun j _ => hm (hb j).smooth)
    rw [e1, e2, ← lintegral_const_mul 128 hm2]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity),
      show (128 : ℝ≥0∞) = ENNReal.ofReal 128 by simp, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hj : ∀ j ∈ Finset.univ, ‖fderiv ℝ (u j) z‖ ^ 2 ≤ 2 * ‖fderiv ℝ v z‖ ^ 2 * split b j z + 2 * ‖fderiv ℝ (split b j) z‖ ^ 2 := fun j _ => by
      have h4 : ‖fderiv ℝ (u j) z‖ ≤ split b j z * ‖fderiv ℝ v z‖ + ‖fderiv ℝ (split b j) z‖ := by
        rw [hu]
        rw [fderiv_fun_mul ((hψd j).differentiable one_ne_zero z) (hv.smooth.differentiable one_ne_zero z)]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (split_nonneg j z)]
        · rw [norm_smul, Real.norm_of_nonneg (hv.nonneg z)]; exact mul_le_of_le_one_left (norm_nonneg _) (hv.le_one z)
      have h5 := split_nonneg (b := b) j z
      have h6 := split_le_one hb1 j z
      have h7 := pow_le_pow_left₀ (norm_nonneg _) h4 2
      have h8 : split b j z ^ 2 ≤ split b j z := by nlinarith
      have h9 : split b j z ^ 2 * ‖fderiv ℝ v z‖ ^ 2 ≤ split b j z * ‖fderiv ℝ v z‖ ^ 2 := mul_le_mul_of_nonneg_right h8 (by positivity)
      nlinarith [sq_nonneg (split b j z * ‖fderiv ℝ v z‖ - ‖fderiv ℝ (split b j) z‖)]
    refine (Finset.sum_le_sum hj).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h4 := sum_split_le (b := b) z
    have h5 := sum_fderiv_split_le (fun j => (hb j).smooth) hb1 z
    have h6 : 0 ≤ ‖fderiv ℝ v z‖ ^ 2 := by positivity
    nlinarith
  -- Cauchy and Schwarz over the islands
  set R : ℝ≥0∞ := energy v * (energy v + ∑ j, energy (b j)) with hR
  have hsum : ∑ j, lengthInt (u j) (3 / 4) 1 ≤ 48 * R ^ (1 / 2 : ℝ) := by
    have h4 : ∀ j ∈ Finset.univ, lengthInt (u j) (3 / 4) 1 ≤ energy (u j) ^ (1 / 2 : ℝ) * a j ^ (1 / 2 : ℝ) := fun j _ => by
      have h5 := lengthInt_sq_le (hud j) (3 / 4) 1 (hSu j)
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h5.trans (le_of_eq ?_))
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      rw [show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one]
    refine (Finset.sum_le_sum h4).trans ?_
    have h5 := ENNReal.inner_le_Lp_mul_Lq Finset.univ (fun j => energy (u j) ^ (1 / 2 : ℝ)) (fun j => a j ^ (1 / 2 : ℝ)) Real.HolderConjugate.two_two
    simp only [← ENNReal.rpow_mul] at h5
    rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num] at h5
    simp only [ENNReal.rpow_one] at h5
    refine h5.trans ?_
    calc (∑ j, energy (u j)) ^ (1 / 2 : ℝ) * (∑ j, a j) ^ (1 / 2 : ℝ) ≤ (128 * (energy v + ∑ j, energy (b j))) ^ (1 / 2 : ℝ) * (16 * energy v) ^ (1 / 2 : ℝ) := by gcongr
      _ = (2048 * R) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; congr 1; rw [hR]; ring
      _ ≤ (2304 * R) ^ (1 / 2 : ℝ) := by gcongr; norm_num
      _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (2304 : ℝ≥0∞) = 48 ^ (2 : ℝ) by rw [ENNReal.rpow_two]; norm_num, ← ENNReal.rpow_mul]; norm_num
  have e5 : ENNReal.ofReal (1 - 3 / 4) = 4⁻¹ := by
    rw [show (1 - 3 / 4 : ℝ) = 4⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  calc ∑ j, energy (h j) ≤ ∑ j, C * (1 + lengthInt (u j) (3 / 4) 1 / ENNReal.ofReal (1 - 3 / 4)) := Finset.sum_le_sum fun j _ => h3 j
    _ = C * (Fintype.card ι + (∑ j, lengthInt (u j) (3 / 4) 1) * 4) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, e5]
      simp only [div_eq_mul_inv, inv_inv]
      rw [← Finset.sum_mul]
    _ ≤ C * (Fintype.card ι + 48 * R ^ (1 / 2 : ℝ) * 4) := by gcongr
    _ ≤ C * (192 * Fintype.card ι + 192 * R ^ (1 / 2 : ℝ)) := by
      refine mul_le_mul_right (add_le_add (le_mul_of_one_le_left zero_le (by norm_num)) (le_of_eq ?_)) C
      ring
    _ = _ := by ring

/-- **The Quasi-Additivity Law with separation.** If the local widths together are at most `ξ` times the sum `Y` of the widths, then `Y` is at most `C N`, or the width of all islands together is at least `Y / (C (1 + ξ))`. -/
theorem quasi_additivity_width : ∃ C : ℝ, 0 < C ∧ ∀ (ι : Type) [Fintype ι] (A : ι → Set ℂ) (v : ℂ → ℝ) (b : ι → ℂ → ℝ), (∀ j, IsPreconnected (A j)) → (∀ j, (A j).Nonempty) → Test v → (∀ j, Test (b j)) →
    (∀ j, ∀ z ∈ A j, v z = 1) → (∀ j, ∀ z ∈ A j, b j z = 1) → (∀ j k, j ≠ k → ∀ z ∈ A j, b k z = 0) →
    ∀ X Y ξ : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ ξ → energy v ≤ ENNReal.ofReal X → ∑ j, energy (b j) ≤ ENNReal.ofReal (ξ * Y) →
    (∀ h : ι → ℂ → ℝ, (∀ j, Test (h j) ∧ ∀ z ∈ A j, h j z = 1) → ENNReal.ofReal Y ≤ ∑ j, energy (h j)) → Y ≤ C * Fintype.card ι ∨ Y ≤ C * (1 + ξ) * X := by
  obtain ⟨C, hC, H⟩ := quasi_additivity
  set c := C.toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  refine ⟨2 * c + 4 * c ^ 2 + 1, by positivity, fun ι _ A v b hA hAn hv hb hvA hbA hb0 X Y ξ hX hY hξ hvX hbZ hYh => ?_⟩
  obtain ⟨h, h1, h2⟩ := H ι A v b hA hAn hv hb hvA hbA hb0
  have h3 : ENNReal.ofReal Y ≤ ENNReal.ofReal (c * (Fintype.card ι + √(X * (X + ξ * Y)))) := by
    refine (hYh h h1).trans (h2.trans ?_)
    rw [ENNReal.ofReal_mul hc0, hc, ENNReal.ofReal_toReal hC, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_natCast, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_mul hX, ENNReal.ofReal_add hX (by positivity)]
    gcongr
  have h4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h3
  set s := √(X * (X + ξ * Y)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = X * (X + ξ * Y) := Real.sq_sqrt (by positivity)
  have hN : (0 : ℝ) ≤ Fintype.card ι := by positivity
  rcases le_total Y (2 * c * Fintype.card ι) with h5 | h5
  · left; nlinarith [mul_nonneg (sq_nonneg c) hN]
  right
  have h6 : Y ≤ 2 * c * s := by linarith
  rcases le_total Y X with h7 | h7
  · have h8 : 0 ≤ (2 * c + 4 * c ^ 2) * X := by positivity
    have h9 : 0 ≤ (2 * c + 4 * c ^ 2 + 1) * ξ * X := by positivity
    nlinarith
  rcases hY.eq_or_lt with h8 | h8
  · rw [← h8]; positivity
  have h9 : Y * Y ≤ 4 * c ^ 2 * (1 + ξ) * X * Y := by
    calc Y * Y ≤ (2 * c * s) * (2 * c * s) := mul_le_mul h6 h6 hY (by positivity)
      _ = 4 * c ^ 2 * (X * (X + ξ * Y)) := by rw [← hs2]; ring
      _ ≤ 4 * c ^ 2 * (X * (Y + ξ * Y)) := by gcongr
      _ = _ := by ring
  have h10 := le_of_mul_le_mul_right h9 h8
  have h11 : 0 ≤ (2 * c + 1) * (1 + ξ) * X := by positivity
  linarith

end MLC.Covering
