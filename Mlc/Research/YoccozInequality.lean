import Mlc.Research.RepellingRays
import Mlc.Foundations.FDynLinearize
import Mlc.Foundations.FKoebeTorusArea
import Mlc.Foundations.FWindTurn

/-!
# The Pommerenke–Levin–Yoccoz inequality

Let `c ∈ M`, let `z` be a fixed point of `f_c^q` with the multiplier `e^L`, `Re L > 0`, and let a dynamical ray `θ` of exact period `qm` land at `z`.
**There is an integer `p` with `|mL - 2πip|² ≤ 2 m q log 2 · Re L`** (`yoccoz_inequality`).

Proof. Let `F(s) = ψ(e^{2πiθ + e^s})`; the ray is the real axis. On a half strip `|Im s| < h < π/2`, `Re s < X`, the values are in a small disc about `z`
(`exists_halfstrip`, by Montel's theorem and the identity theorem). There `F` is composed with the linearization `φ` of the inverse branch at `z`
(`exists_linearization`), and `ζ = log φ(F)` satisfies `ζ(s) - ζ(s - T) = mL - 2πip`, `T = qm log 2`. On a rectangle of width `T` the function `ζ` is
injective modulo the lattice `2πi ℤ + L ℤ`, since the period is exact (`eq_of_sheet`). So the area of the image is at most `2π Re L`, and the length–area
inequality gives the result for `h`; then `h → π/2`. No extremal length and no quotient torus are used.

The number `w = mL - 2πip` is a property of the ray: it is the limit of the change of `log (F(s) - z)` over one period (`RayTurn`, `exists_rayTurn`).
-/

open Complex Filter Topology Set Metric MeasureTheory
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c z : ℂ}

/-! ## Vitali's theorem for a constant limit -/

/-- A bounded sequence of holomorphic functions that tends to the constant `z` on a set with an accumulation point tends to `z` locally uniformly. -/
lemma tendstoLocallyUniformlyOn_const {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) {f : ℕ → ℂ → ℂ} (hd : ∀ n, DifferentiableOn ℂ (f n) U)
    {M : ℝ} (hM : ∀ n, ∀ x ∈ U, ‖f n x‖ ≤ M) {x₀ : ℂ} (hx₀ : x₀ ∈ U) (hS : ∃ᶠ x in 𝓝[≠] x₀, Tendsto (fun n => f n x) atTop (𝓝 z)) :
    TendstoLocallyUniformlyOn f (fun _ => z) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU]
  intro K hKU hK
  rw [Metric.tendstoUniformlyOn_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨ε, hε, hfr⟩ := hcon
  obtain ⟨ns, hns, hbad⟩ := extraction_of_frequently_atTop hfr
  obtain ⟨G, φ, hφ, hG, hGd⟩ := MLC.Foundations.Riem.montel_of_bounded hU (fun n => hd (ns n)) fun n => hM (ns n)
  have hEq : EqOn G (fun _ => z) U := by
    refine (hGd.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hUc hx₀ ?_
    refine (hS.and_eventually (eventually_nhdsWithin_of_eventually_nhds (hU.mem_nhds hx₀))).mono fun x hx => ?_
    exact tendsto_nhds_unique (hG.tendsto_at hx.2) (hx.1.comp (hns.comp hφ).tendsto_atTop)
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hG K hKU hK
  rw [Metric.tendstoUniformlyOn_iff] at h1
  obtain ⟨n, hn⟩ := (h1 ε hε).exists
  obtain ⟨x, hx, hxb⟩ := hbad (φ n)
  have := hn x hx
  rw [hEq (hKU hx)] at this
  exact absurd this (not_lt.2 hxb)

/-! ## The ray in the logarithmic coordinate -/

/-- `F(s) = ψ(e^{2πiθ + e^s})`: a neighbourhood of the ray `θ`, which is the image of the real axis. -/
def rayF (c : ℂ) (θ : ℝ) (s : ℂ) : ℂ := psiU c (exp (((2 * π * θ : ℝ) : ℂ) * I + exp s))

lemma exp_re_pos {s : ℂ} {h : ℝ} (hh : h < π / 2) (hs : |s.im| < h) : 0 < (exp s).re := by
  rw [Complex.exp_re]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩)

lemma ray_arg_re (θ : ℝ) (w : ℂ) : (((2 * π * θ : ℝ) : ℂ) * I + w).re = w.re := by simp

lemma iterate_rayF (hc : c ∈ MandelbrotSet) {θ : ℝ} {s : ℂ} (hs : 0 < (exp s).re) (n : ℕ) :
    (fc c)^[n] (rayF c θ s) = psiU c (exp (2 ^ n * (((2 * π * θ : ℝ) : ℂ) * I + exp s))) :=
  (isInvBottcher_psiU hc).iterate_exp (by rwa [ray_arg_re]) n

/-- **The end of a half strip about the ray is near the landing point.** -/
theorem exists_halfstrip (hc : c ∈ MandelbrotSet) {θ : ℝ} (hl : Lands c θ z) {Q : ℕ} (hQ : 1 ≤ Q)
    {h : ℝ} (hh : h < π / 2) {V : Set ℂ} (hV : V ∈ 𝓝 z) :
    ∃ X : ℝ, ∀ s : ℂ, s.re < X → |s.im| < h → rayF c θ s ∈ V := by
  have hψ := isInvBottcher_psiU hc
  set τ : ℂ := ((2 * π * θ : ℝ) : ℂ) * I with hτ
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set T := Q * Real.log 2 with hT
  have hTpos : 0 < T := by have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
                           positivity
  set M := Real.exp T + 1 with hM
  set U : Set ℂ := {u : ℂ | 0 < u.re} ∩ {u : ℂ | u.re < M} with hU
  have hUo : IsOpen U := isOpen_rightHalf.inter (isOpen_lt Complex.continuous_re continuous_const)
  have hUc : IsPreconnected U := ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt _)).isPreconnected
  set f : ℕ → ℂ → ℂ := fun n u => psiU c (exp (contrA θ Q n (τ + u))) with hf
  have hre : ∀ n {u : ℂ}, 0 < u.re → 0 < (contrA θ Q n (τ + u)).re := fun n u hu => contrA_re_pos (by rwa [hτ, ray_arg_re])
  have hd : ∀ n, DifferentiableOn ℂ (f n) U := fun n =>
    hψ.differentiableOn_exp.comp ((differentiable_contrA θ Q n).comp (differentiable_id.const_add τ)).differentiableOn fun u hu => hre n hu.1
  have hb : ∀ n, ∀ u ∈ U, ‖f n u‖ ≤ max (48 * (1 + ‖c‖)) (Real.exp M + 1) := fun n u hu => by
    refine norm_le_of_green_le c ?_
    rw [hψ.green _ (by rw [Complex.norm_exp]; exact Real.one_lt_exp_iff.2 (hre n hu.1)), Complex.norm_exp, Real.log_exp, contrA_re, hτ, ray_arg_re]
    exact (div_le_self (le_of_lt hu.1) (one_le_pow₀ (by norm_num))).trans (le_of_lt hu.2)
  have h2Q : (1 : ℝ) < 2 ^ Q := one_lt_pow₀ (by norm_num) (by omega)
  have hray : ∀ t : ℝ, 0 < t → Tendsto (fun n => f n t) atTop (𝓝 z) := fun t ht => by
    have hseq : Tendsto (fun n : ℕ => t * (1 / 2 ^ Q : ℝ) ^ n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 ^ Q : ℝ)) (by positivity)
          (by rw [div_lt_one (by positivity)]; exact h2Q)).const_mul t
      · show (0 : ℝ) < t * (1 / 2 ^ Q) ^ n; positivity
    refine ((tendsto_extRay_of_dynRay hl).comp hseq).congr fun n => ?_
    show psiU c _ = psiU c _
    congr 2
    rw [contrA, hτ, add_sub_cancel_left, pow_mul]; push_cast; rw [div_pow, one_pow, mul_one_div]
  have h1U : (1 : ℂ) ∈ U := ⟨by simp, by show (1 : ℂ).re < M; rw [one_re, hM]; linarith [Real.exp_pos T]⟩
  have hconv : TendstoLocallyUniformlyOn f (fun _ => z) atTop U := by
    refine tendstoLocallyUniformlyOn_const hUo hUc hd hb h1U ?_
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 1) (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 1 1 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht; simpa using ht
    exact h1.frequently (Eventually.frequently
      ((eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)).mono fun t ht => hray t ht))
  -- the compact fundamental set
  have hK : IsCompact (exp '' (Icc 0 T ×ℂ Icc (-h) h)) := (isCompact_Icc.reProdIm isCompact_Icc).image Complex.continuous_exp
  have hKU : exp '' (Icc 0 T ×ℂ Icc (-h) h) ⊆ U := by
    rintro _ ⟨s, ⟨h1, h2⟩, rfl⟩
    have h3 : 0 < Real.cos s.im := Real.cos_pos_of_mem_Ioo ⟨by linarith [h2.1], by linarith [h2.2]⟩
    refine ⟨by show 0 < (exp s).re; rw [Complex.exp_re]; positivity, ?_⟩
    show (exp s).re < M
    have h4 := (Complex.re_le_norm (exp s)).trans_eq (Complex.norm_exp s)
    have h5 : Real.exp s.re ≤ Real.exp T := Real.exp_le_exp.2 h1.2
    linarith
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhds_iff.1 hV
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_forall_isCompact hUo).1 hconv _ hKU hK) ε hε)
  refine ⟨-(N * T), fun s hs1 hs2 => hεV ?_⟩
  -- `n` periods to the right the point is in the fundamental set
  set n := ⌊-s.re / T⌋₊ with hn
  have h0 : 0 ≤ -s.re / T := div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) N]) hTpos.le
  have hn1 : n * T ≤ -s.re := (le_div_iff₀ hTpos).1 (Nat.floor_le h0)
  have hn2 : -s.re < (n + 1) * T := (div_lt_iff₀ hTpos).1 (Nat.lt_floor_add_one _)
  have hNn : N ≤ n + 1 := by
    have : (N : ℝ) < n + 1 := lt_of_mul_lt_mul_right (by linarith) hTpos.le
    exact_mod_cast this.le
  have hmem : exp (s + ((n + 1 : ℕ) : ℂ) * T) ∈ exp '' (Icc 0 T ×ℂ Icc (-h) h) := by
    have hr : (s + ((n + 1 : ℕ) : ℂ) * T).re = s.re + (n + 1) * T := by simp
    have hi : (s + ((n + 1 : ℕ) : ℂ) * T).im = s.im := by simp
    refine mem_image_of_mem _ ⟨?_, ?_⟩
    · show (s + ((n + 1 : ℕ) : ℂ) * T).re ∈ Icc 0 T; rw [hr]; exact ⟨by linarith, by linarith⟩
    · show (s + ((n + 1 : ℕ) : ℂ) * T).im ∈ Icc (-h) h; rw [hi]; exact ⟨(abs_lt.1 hs2).1.le, (abs_lt.1 hs2).2.le⟩
  have h1 := hN (n + 1) hNn _ hmem
  rw [dist_comm] at h1
  have e : exp (((n + 1 : ℕ) : ℂ) * T) = 2 ^ (Q * (n + 1)) := by
    have : ((n + 1 : ℕ) : ℂ) * T = ((Q * (n + 1) : ℕ) : ℂ) * (Real.log 2 : ℝ) := by rw [hT]; push_cast; ring
    rw [this, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log two_pos]; norm_num
  have e3 : rayF c θ s = f (n + 1) (exp (s + ((n + 1 : ℕ) : ℂ) * T)) := by
    simp only [hf, rayF, contrA]
    rw [hτ, add_sub_cancel_left, Complex.exp_add s, e, mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]
  rw [mem_ball, e3]; exact h1

/-! ## The sheets -/

/-- The multiples of a period of an angle are periods. -/
lemma exists_period_mul {θ : ℝ} {Q : ℕ} (h : ∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j) (k : ℕ) : ∃ l : ℤ, (2 : ℝ) ^ (Q * k) * θ = θ + l := by
  obtain ⟨j, hj⟩ := h
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨j + 2 ^ Q * l, by rw [mul_add, mul_one, pow_add]; push_cast; linear_combination 2 ^ Q * hl + hj⟩

/-- **The exact period separates the sheets.** If the doubling map to the power `n` takes the point `s'` of the half strip to the point `s`, modulo `2πi`,
and `s, s'` are less than one period apart, then `s = s'`. -/
lemma eq_of_sheet {θ : ℝ} {Q n : ℕ} (hQ : 1 ≤ Q) {j k : ℤ} (hθ : (2 : ℝ) ^ Q * θ = θ + j)
    (hmin : ∀ i : ℕ, (∃ l : ℤ, (2 : ℝ) ^ i * θ = θ + l) → Q ∣ i) {h : ℝ} (h0 : 0 < h) (hh : h < π / 2) {s s' : ℂ} (hs : |s.im| < h) (hs' : |s'.im| < h)
    (hX : 2 ^ Q * Real.exp s.re ≤ Real.cos h) (hw : |s.re - s'.re| < Q * Real.log 2)
    (e : 2 ^ n * (((2 * π * θ : ℝ) : ℂ) * I + exp s') = ((2 * π * θ : ℝ) : ℂ) * I + exp s + k * (2 * π * I)) : s = s' := by
  have hpi := Real.pi_pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have e2 : (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) := by push_cast; rfl
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  rw [e2, Complex.re_ofReal_mul] at hr
  rw [e2, Complex.im_ofReal_mul] at hi
  simp only [add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, intCast_re, intCast_im, re_ofNat, im_ofNat] at hr hi
  have hr' : 2 ^ n * (exp s').re = (exp s).re := by linarith
  have hi' : 2 * π * ((2 ^ n - 1) * θ - k) = (exp s).im - 2 ^ n * (exp s').im := by linarith
  have hch : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hh⟩
  have hcos : Real.cos h ≤ Real.cos s'.im := by
    rw [← Real.cos_abs s'.im]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hs'.le
  have hE := Real.exp_pos s.re
  have hE' := Real.exp_pos s'.re
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have a1 : |(exp s).im| ≤ Real.exp s.re := (Complex.abs_im_le_norm _).trans_eq (Complex.norm_exp s)
  have a2 : |(exp s').im| ≤ Real.exp s'.re := (Complex.abs_im_le_norm _).trans_eq (Complex.norm_exp s')
  have a3 : (exp s).re ≤ Real.exp s.re := (Complex.re_le_norm _).trans_eq (Complex.norm_exp s)
  have a4 : 2 ^ n * Real.exp s'.re * Real.cos h ≤ Real.exp s.re := by
    rw [← hr', Complex.exp_re] at a3
    calc _ ≤ 2 ^ n * Real.exp s'.re * Real.cos s'.im := by gcongr
      _ ≤ _ := by linarith
  -- the integer `(2^Q - 1)((2^n - 1)θ - k)` is `0`
  have hN : (2 ^ n - 1) * θ - k = 0 := by
    set N := (2 ^ n - 1) * θ - k with hNd
    have h2Q : (1 : ℝ) < 2 ^ Q := one_lt_pow₀ (by norm_num) (by omega)
    have b1 : 2 * π * |N| * Real.cos h ≤ 2 * Real.exp s.re := by
      have c1 : 2 * π * |N| ≤ Real.exp s.re + 2 ^ n * Real.exp s'.re := by
        have : 2 * π * |N| = |2 * π * N| := by rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
        rw [this, hi']
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_of_pos h2n]
        gcongr
      nlinarith [Real.cos_le_one h]
    have b2 : π * |N| * 2 ^ Q ≤ 1 := by
      have c1 : π * |N| * 2 ^ Q * Real.cos h ≤ 1 * Real.cos h := by nlinarith
      exact le_of_mul_le_mul_right c1 hch
    have b3 : |(2 ^ Q - 1) * N| < 1 := by
      rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 2 ^ Q - 1)]
      rcases (abs_nonneg N).eq_or_lt with h3 | h3
      · rw [← h3]; simp
      · nlinarith [Real.pi_gt_three, mul_pos h3 (by positivity : (0 : ℝ) < 2 ^ Q)]
    have b4 : (2 ^ Q - 1) * N = (((2 ^ n - 1) * j - (2 ^ Q - 1) * k : ℤ) : ℝ) := by
      push_cast; rw [hNd]; linear_combination (2 ^ n - 1) * hθ
    rw [b4, ← Int.cast_abs] at b3
    have b5 : (2 ^ n - 1) * j - (2 ^ Q - 1) * k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast b3)
    rw [b5, Int.cast_zero] at b4
    exact (mul_eq_zero.1 b4).resolve_left (by linarith)
  obtain ⟨i, hi2⟩ := hmin n ⟨k, by linear_combination hN⟩
  have hexp : exp s = 2 ^ n * exp s' := by
    rw [e2]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, hr']
    · rw [Complex.im_ofReal_mul]; rw [hN, mul_zero] at hi'; linarith
  have hnorm : s.re = s'.re + n * Real.log 2 := by
    have := congrArg norm hexp
    rw [norm_mul, norm_pow, Complex.norm_exp, Complex.norm_exp, Complex.norm_ofNat] at this
    have := congrArg Real.log this
    rw [Real.log_mul h2n.ne' hE'.ne', Real.log_exp, Real.log_exp, Real.log_pow] at this
    linarith
  have hi0 : i = 0 := by
    rw [hnorm, add_sub_cancel_left, abs_of_nonneg (by positivity)] at hw
    have h3 : (n : ℝ) < Q := lt_of_mul_lt_mul_right hw hlog2.le
    have h4 : n < Q := by exact_mod_cast h3
    rw [hi2] at h4
    by_contra h5
    exact absurd h4 (not_lt.2 (Nat.le_mul_of_pos_right Q (Nat.pos_of_ne_zero h5)))
  rw [hi2, hi0, mul_zero, pow_zero, one_mul] at hexp
  exact Complex.exp_inj_of_neg_pi_lt_of_le_pi (by linarith [(abs_lt.1 hs).1]) (by linarith [(abs_lt.1 hs).2])
    (by linarith [(abs_lt.1 hs').1]) (by linarith [(abs_lt.1 hs').2]) hexp

/-! ## The turn of a ray about its landing point -/

/-- The change of a continuous logarithm of `F(s) - z` along the ray `F` over one step `T` tends to `w` at the landing point. For a ray of period
`qm`, `T = qm log 2` and a fixed point `z` of `f^q` with the multiplier `e^L` this is `w = mL + 2πip` with an integer `p`. -/
def RayTurn (c z : ℂ) (θ T : ℝ) (w : ℂ) : Prop := ∃ Λ : ℝ → ℂ, Continuous Λ ∧ (∀ s : ℝ, exp (Λ s) = rayF c θ s - z) ∧
  Tendsto (fun s => Λ s - Λ (s - T)) atBot (𝓝 w)

lemma rayF_ofReal (c : ℂ) (θ s : ℝ) : rayF c θ s = dynRay c θ (Real.exp (Real.exp s)) := by
  rw [rayF, dynRay, paraRayPt, Complex.exp_add]
  congr 1
  push_cast; ring

lemma exp_ofReal_re_pos (s : ℝ) : 0 < (exp (s : ℂ)).re := by rw [← Complex.ofReal_exp, ofReal_re]; exact Real.exp_pos s

lemma tendsto_rayF {θ : ℝ} (hl : Lands c θ z) : Tendsto (fun s : ℝ => rayF c θ s) atBot (𝓝 z) := by
  simp only [rayF_ofReal]
  refine hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s => Real.one_lt_exp_iff.2 (Real.exp_pos s)⟩)
  simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp Real.tendsto_exp_atBot

lemma differentiableOn_rayF (hc : c ∈ MandelbrotSet) (θ : ℝ) : DifferentiableOn ℂ (rayF c θ) {s | 0 < (exp s).re} :=
  (isInvBottcher_psiU hc).differentiableOn_exp.comp (g := fun u => psiU c (exp u)) (f := fun s => ((2 * π * θ : ℝ) : ℂ) * I + exp s)
    (by fun_prop) fun s hs => by show 0 < (((2 * π * θ : ℝ) : ℂ) * I + exp s).re; rwa [ray_arg_re]

lemma rayF_ne (hc : c ∈ MandelbrotSet) {θ : ℝ} (hl : Lands c θ z) {s : ℂ} (hs : 0 < (exp s).re) : rayF c θ s ≠ z := fun e =>
  (isInvBottcher_psiU hc).not_mem (exp (((2 * π * θ : ℝ) : ℂ) * I + exp s))
    (by rw [Complex.norm_exp, ray_arg_re]; exact Real.one_lt_exp_iff.2 hs) (e ▸ landing_mem_K hc hl : rayF c θ s ∈ K c)

lemma continuous_rayF (hc : c ∈ MandelbrotSet) (θ : ℝ) : Continuous fun s : ℝ => rayF c θ s :=
  (differentiableOn_rayF hc θ).continuousOn.comp_continuous Complex.continuous_ofReal exp_ofReal_re_pos

/-- One period of the ray is `f^Q`. -/
lemma iterate_rayF_sub (hc : c ∈ MandelbrotSet) {θ : ℝ} {Q : ℕ} (hper : ∃ j : ℤ, (2 : ℝ) ^ Q * θ = θ + j) {s : ℂ} (hs : 0 < (exp s).re) :
    (fc c)^[Q] (rayF c θ (s - ((Q * Real.log 2 : ℝ) : ℂ))) = rayF c θ s := by
  obtain ⟨j, hθ⟩ := hper
  have hexpT : exp ((Q * Real.log 2 : ℝ) : ℂ) = 2 ^ Q := by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log two_pos]; norm_num
  have h1 : 0 < (exp (s - ((Q * Real.log 2 : ℝ) : ℂ))).re := by
    have e : exp (s - ((Q * Real.log 2 : ℝ) : ℂ)) = exp s / ((2 ^ Q : ℝ) : ℂ) := by rw [Complex.exp_sub, hexpT]; push_cast; rfl
    rw [e, Complex.div_ofReal_re]; positivity
  rw [iterate_rayF hc h1, rayF, Complex.exp_sub, hexpT, mul_add, mul_div_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
  have e : (2 : ℂ) ^ Q * (((2 * π * θ : ℝ) : ℂ) * I) = ((2 * π * θ : ℝ) : ℂ) * I + j * (2 * π * I) := by
    have : (2 : ℂ) ^ Q * θ = θ + j := by exact_mod_cast hθ
    push_cast; linear_combination (2 * π * I) * this
  rw [e, show ((2 * π * θ : ℝ) : ℂ) * I + j * (2 * π * I) + exp s = ((2 * π * θ : ℝ) : ℂ) * I + exp s + j * (2 * π * I) by ring,
    Complex.exp_add _ (j * (2 * π * I)), Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma exists_rayLog (hc : c ∈ MandelbrotSet) {θ : ℝ} (hl : Lands c θ z) :
    ∃ Λ : ℝ → ℂ, Continuous Λ ∧ ∀ s : ℝ, exp (Λ s) = rayF c θ s - z := by
  set S : Set ℂ := {s : ℂ | -(π / 2) < s.im} ∩ {s : ℂ | s.im < π / 2} with hS
  have hSre : ∀ s ∈ S, 0 < (exp s).re := fun s hs => by
    rw [Complex.exp_re]; exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hs)
  have hreal : ∀ s : ℝ, (s : ℂ) ∈ S := fun s => ⟨by show -(π / 2) < (s : ℂ).im; rw [ofReal_im]; linarith [Real.pi_pos],
    by show (s : ℂ).im < π / 2; rw [ofReal_im]; linarith [Real.pi_pos]⟩
  obtain ⟨Λ, hΛd, hΛ⟩ := MLC.Foundations.Riem.exists_log_of_isSimplyConnected
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
    (MLC.Foundations.Riem.isSimplyConnected_of_convex ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)) ⟨_, hreal 0⟩)
    (((differentiableOn_rayF hc θ).mono hSre).sub_const z) fun s hs => sub_ne_zero.2 (rayF_ne hc hl (hSre s hs))
  exact ⟨fun s => Λ s, hΛd.continuousOn.comp_continuous Complex.continuous_ofReal hreal, fun s => hΛ s (hreal s)⟩

/-- The turn is unique. -/
lemma RayTurn.unique {θ T : ℝ} {w w' : ℂ} (h : RayTurn c z θ T w) (h' : RayTurn c z θ T w') : w = w' := by
  obtain ⟨Λ, hc, he, hw⟩ := h
  obtain ⟨Λ', hc', he', hw'⟩ := h'
  have key : ∀ s t : ℝ, Λ s - Λ' s = Λ t - Λ' t := fun s t =>
    MLC.Foundations.Wind.eq_of_exp_eq_const (w := 1) (f := fun s => Λ s - Λ' s) isPreconnected_univ (hc.sub hc').continuousOn
      (fun s _ => by rw [Complex.exp_sub, he, he', div_self (he s ▸ Complex.exp_ne_zero _)]) (mem_univ s) (mem_univ t)
  exact tendsto_nhds_unique hw (hw'.congr fun s => by linear_combination -key s (s - T))

/-- An injective holomorphic function with a zero at `z` is `(x - z) e^{κ(x)}` near `z`. -/
lemma exists_log_factor {φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hφd : DifferentiableOn ℂ φ (ball z r)) (hφi : InjOn φ (ball z r)) (hφz : φ z = 0) :
    ∃ (κ : ℂ → ℂ) (r' : ℝ), 0 < r' ∧ r' ≤ r ∧ ContinuousOn κ (ball z r') ∧ ∀ x ∈ ball z r', φ x = (x - z) * exp (κ x) := by
  have hz := mem_ball_self (x := z) hr
  have h0 : deriv φ z ≠ 0 := MLC.Foundations.Riem.deriv_ne_zero_of_injOn isOpen_ball hφd hφi hz
  have hd : ContinuousOn (dslope φ z) (ball z r) :=
    (continuousOn_dslope (isOpen_ball.mem_nhds hz)).2 ⟨hφd.continuousOn, hφd.differentiableAt (isOpen_ball.mem_nhds hz)⟩
  have hsl : ∀ᶠ x in 𝓝 z, dslope φ z x / deriv φ z ∈ slitPlane := by
    have h1 : ContinuousAt (fun x => dslope φ z x / deriv φ z) z := (hd.continuousAt (isOpen_ball.mem_nhds hz)).div_const _
    exact h1.eventually_mem (isOpen_slitPlane.mem_nhds (by rw [dslope_same, div_self h0]; exact one_mem_slitPlane))
  obtain ⟨r₁, hr₁, H⟩ := Metric.eventually_nhds_iff_ball.1 hsl
  refine ⟨fun x => log (dslope φ z x / deriv φ z) + log (deriv φ z), min r r₁, lt_min hr hr₁, min_le_left _ _, ?_, fun x hx => ?_⟩
  · exact (((hd.mono (ball_subset_ball (min_le_left _ _))).div_const _).clog fun x hx => H x (ball_subset_ball (min_le_right _ _) hx)).add
      continuousOn_const
  · rw [Complex.exp_add, Complex.exp_log (slitPlane_ne_zero (H x (ball_subset_ball (min_le_right _ _) hx))), Complex.exp_log h0, div_mul_cancel₀ _ h0]
    have := sub_smul_dslope φ z x
    rwa [smul_eq_mul, hφz, sub_zero, eq_comm] at this

/-- The turn in a coordinate `φ` at `z`. -/
lemma RayTurn.of_log (hc : c ∈ MandelbrotSet) {θ : ℝ} (hl : Lands c θ z) {φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (hφd : DifferentiableOn ℂ φ (ball z r))
    (hφi : InjOn φ (ball z r)) (hφz : φ z = 0) {ζ : ℝ → ℂ} {X T : ℝ} {w : ℂ} (hT : 0 ≤ T) (hζ : ContinuousOn ζ (Iio X))
    (he : ∀ s < X, exp (ζ s) = φ (rayF c θ s)) (hw : ∀ s < X, ζ s - ζ (s - T) = w) : RayTurn c z θ T w := by
  obtain ⟨κ, r', hr', -, hκ, hφκ⟩ := exists_log_factor hr hφd hφi hφz
  obtain ⟨Λ, hΛ, hΛe⟩ := exists_rayLog hc hl
  have hF := tendsto_rayF hl
  obtain ⟨X₁, hX₁⟩ := eventually_atBot.1 (hF.eventually (ball_mem_nhds z hr'))
  set Y := min X₁ (X - 1) with hY
  have hYX : ∀ s ≤ Y, s < X ∧ rayF c θ s ∈ ball z r' := fun s hs =>
    ⟨by linarith [hs.trans (min_le_right _ _)], hX₁ s (hs.trans (min_le_left _ _))⟩
  have hκF : ContinuousOn (fun s : ℝ => κ (rayF c θ s)) (Iic Y) :=
    hκ.comp (continuous_rayF hc θ).continuousOn fun s hs => (hYX s hs).2
  have key : ∀ s ≤ Y, ∀ t ≤ Y, Λ s + κ (rayF c θ s) - ζ s = Λ t + κ (rayF c θ t) - ζ t := fun s hs t ht =>
    MLC.Foundations.Wind.eq_of_exp_eq_const (w := 1) (f := fun s => Λ s + κ (rayF c θ s) - ζ s) isPreconnected_Iic
      ((hΛ.continuousOn.add hκF).sub (hζ.mono fun s hs => (hYX s hs).1))
      (fun s hs => by
        have h1 := hφκ _ (hYX s hs).2
        rw [Complex.exp_sub, Complex.exp_add, hΛe, he s (hYX s hs).1, ← h1, div_self]
        rw [← he s (hYX s hs).1]; exact Complex.exp_ne_zero _) hs ht
  refine ⟨Λ, hΛ, hΛe, ?_⟩
  have hκz : Tendsto (fun s : ℝ => κ (rayF c θ s)) atBot (𝓝 (κ z)) :=
    ((hκ.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr'))).tendsto).comp hF
  have h2 := (hκz.comp (tendsto_atBot_add_const_right _ (-T) tendsto_id)).sub hκz |>.const_add w
  rw [sub_self, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_le_atBot Y] with s hs
  have h3 := key s hs (s - T) (by linarith)
  have h4 := hw s (hYX s hs).1
  simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg]
  linear_combination -h3 - h4

/-! ## The inequality -/

lemma RepBranch.hasDerivAt {h g : ℂ → ℂ} {R κ : ℝ} (B : RepBranch h g z R κ) (hh : Differentiable ℂ h) {x : ℂ} (hx : x ∈ ball z R) :
    HasDerivAt g (deriv h (g x))⁻¹ x :=
  HasDerivAt.of_local_left_inverse (B.continuousOn.continuousAt (isOpen_ball.mem_nhds hx)) (hh _).hasDerivAt
    (MLC.Foundations.Riem.deriv_ne_zero_of_injOn isOpen_ball hh.differentiableOn B.inj (B.maps x hx))
    (by filter_upwards [isOpen_ball.mem_nhds hx] with y hy using B.right y hy)

/-- The inequality on the half strip of height `2h`. -/
theorem yoccoz_inequality_strip (hc : c ∈ MandelbrotSet) {q m : ℕ} (hm : 1 ≤ m) (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖)
    {θ : ℝ} (hper : ∃ j : ℤ, (2 : ℝ) ^ (q * m) * θ = θ + j) (hmin : ∀ i : ℕ, (∃ l : ℤ, (2 : ℝ) ^ i * θ = θ + l) → q * m ∣ i)
    (hl : Lands c θ z) {L : ℂ} (hL : exp L = deriv ((fc c)^[q]) z) {h : ℝ} (h0 : 0 < h) (hh : h < π / 2) :
    ∃ w : ℂ, RayTurn c z θ (((q * m : ℕ) : ℝ) * Real.log 2) w ∧ exp w = exp (m * L) ∧ h * ‖w‖ ^ 2 ≤ π * (m * q * Real.log 2 * L.re) := by
  obtain ⟨j, hθ⟩ := id hper
  have hψ := isInvBottcher_psiU hc
  have hq := one_le_of_repelling hrep
  have hQ : 1 ≤ q * m := Nat.mul_pos hq hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hLre : 0 < L.re := by rw [← hL, Complex.norm_exp] at hrep; exact Real.one_lt_exp_iff.1 hrep
  obtain ⟨g, R, κ, B⟩ := exists_repelling_branch hz hrep
  have hfd : Differentiable ℂ ((fc c)^[q]) := differentiable_iterate_fc c q
  have hzR := mem_ball_self (x := z) B.hR
  have hgz := B.hasDerivAt hfd hzR
  rw [B.fix, ← hL, ← Complex.exp_neg] at hgz
  obtain ⟨φ, r, hr, hrR, hφd, hφi, hφz, hφ⟩ := exists_linearization (ρ := R)
    (by filter_upwards [isOpen_ball.mem_nhds hzR] with x hx using (B.hasDerivAt hfd hx).differentiableAt) B.fix hgz.deriv (Complex.exp_ne_zero _)
    (by rw [Complex.norm_exp, neg_re, Real.exp_lt_one_iff]; linarith) B.hR
  have hrR' : ball z r ⊆ ball z R := ball_subset_ball hrR
  have hφn : ∀ n : ℕ, ∀ x ∈ ball z r, g^[n] x ∈ ball z r ∧ φ (g^[n] x) = exp (-(n * L)) * φ x := by
    intro n x hx
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨(hφ _ ih.1).1, ?_⟩
      rw [(hφ _ ih.1).2, ih.2, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  -- the half strip
  have hV : (⋂ i ∈ Finset.range (m + 1), ((fc c)^[q])^[i] ⁻¹' ball z r) ∈ 𝓝 z := by
    refine (Filter.biInter_finset_mem _).2 fun i _ => ((hfd.continuous.iterate i).continuousAt).preimage_mem_nhds ?_
    rw [Function.iterate_fixed hz]; exact ball_mem_nhds z hr
  obtain ⟨X₁, hX₁⟩ := exists_halfstrip hc hl hQ hh hV
  have hch : 0 < Real.cos h := Real.cos_pos_of_mem_Ioo ⟨by linarith, hh⟩
  set T := ((q * m : ℕ) : ℝ) * Real.log 2 with hT
  have hTpos : 0 < T := by have : (1 : ℝ) ≤ ((q * m : ℕ) : ℝ) := by exact_mod_cast hQ
                           positivity
  set X := min X₁ (Real.log (Real.cos h / 2 ^ (q * m))) with hX
  have hXs : ∀ s : ℂ, s.re < X → 2 ^ (q * m) * Real.exp s.re ≤ Real.cos h := fun s hs => by
    have h1 : Real.exp s.re ≤ Real.cos h / 2 ^ (q * m) := by
      rw [← Real.exp_log (by positivity : 0 < Real.cos h / 2 ^ (q * m))]
      exact Real.exp_le_exp.2 (hs.le.trans (min_le_right _ _))
    rwa [le_div_iff₀' (by positivity)] at h1
  set O : Set ℂ := {s : ℂ | s.re < X} ∩ ({s : ℂ | -h < s.im} ∩ {s : ℂ | s.im < h}) with hO
  have hOo : IsOpen O := (isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const))
  have hOc : Convex ℝ O := (convex_halfSpace_re_lt X).inter ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _))
  have hOim : ∀ s ∈ O, |s.im| < h := fun s hs => abs_lt.2 ⟨hs.2.1, hs.2.2⟩
  have hOF : ∀ s ∈ O, ∀ i ≤ m, ((fc c)^[q])^[i] (rayF c θ s) ∈ ball z r := fun s hs i hi => by
    have := hX₁ s (lt_of_lt_of_le hs.1 (min_le_left _ _)) (hOim s hs)
    simp only [mem_iInter] at this
    exact this i (Finset.mem_range.2 (by omega))
  have hOF0 : ∀ s ∈ O, rayF c θ s ∈ ball z r := fun s hs => hOF s hs 0 (Nat.zero_le _)
  have hOre : ∀ s ∈ O, 0 < (exp s).re := fun s hs => exp_re_pos hh (hOim s hs)
  have hOshift : ∀ s ∈ O, s - T ∈ O := fun s hs =>
    ⟨by show (s - T).re < X; rw [sub_re, ofReal_re]; linarith [hs.1.out], by simpa using hs.2⟩
  have hshift : ∀ s ∈ O, g^[m] (rayF c θ s) = rayF c θ (s - T) := fun s hs => by
    have h1 := hOshift s hs
    have h2 := B.left_iter m fun i hi => hrR' (hOF _ h1 i hi)
    rw [← h2]
    congr 1
    rw [← Function.iterate_mul]; exact (iterate_rayF_sub hc hper (hOre s hs)).symm
  -- the logarithm
  have hηd : DifferentiableOn ℂ (fun s => φ (rayF c θ s)) O := hφd.comp ((differentiableOn_rayF hc θ).mono hOre) hOF0
  have hη0 : ∀ s ∈ O, φ (rayF c θ s) ≠ 0 := fun s hs e =>
    rayF_ne hc hl (hOre s hs) (hφi (hOF0 s hs) (mem_ball_self hr) (e.trans hφz.symm))
  have hOne : O.Nonempty := ⟨((X - 1 : ℝ) : ℂ), by show ((X - 1 : ℝ) : ℂ).re < X; rw [ofReal_re]; linarith, by simpa using h0⟩
  obtain ⟨ζ, hζd, hζ⟩ := MLC.Foundations.Riem.exists_log_of_isSimplyConnected hOo
    (MLC.Foundations.Riem.isSimplyConnected_of_convex hOc hOne) hηd hη0
  -- the change over one period
  obtain ⟨p, hp⟩ : ∃ p : ℤ, ∀ s ∈ O, ζ s - ζ (s - T) = m * L + p * (2 * π * I) := by
    set D : ℂ → ℂ := fun s => ζ s - ζ (s - T) - m * L with hD
    have hDd : DifferentiableOn ℂ D O :=
      (hζd.sub (hζd.comp (differentiableOn_id.sub_const _) hOshift)).sub_const _
    have hD1 : ∀ s ∈ O, exp (D s) = 1 := fun s hs => by
      have h1 := hζ s hs
      have h2 := hζ _ (hOshift s hs)
      rw [← hshift s hs, (hφn m _ (hOF0 s hs)).2] at h2
      show exp (ζ s - ζ (s - T) - m * L) = 1
      rw [sub_sub, Complex.exp_sub, Complex.exp_add, h2, h1, Complex.exp_neg]
      field_simp [hη0 s hs, Complex.exp_ne_zero]
    have hD' : EqOn (deriv D) 0 O := fun s hs => by
      have h1 := (hDd.differentiableAt (hOo.mem_nhds hs)).hasDerivAt.cexp
      have h2 : (fun s => exp (D s)) =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [hOo.mem_nhds hs] with x hx using hD1 x hx
      have h3 := h1.unique ((hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq h2)
      rwa [hD1 s hs, one_mul] at h3
    obtain ⟨s₀, hs₀⟩ := hOne
    obtain ⟨p, hp⟩ := Complex.exp_eq_one_iff.1 (hD1 s₀ hs₀)
    refine ⟨p, fun s hs => ?_⟩
    have := hOo.is_const_of_deriv_eq_zero hOc.isPreconnected hDd hD' hs hs₀
    rw [hp] at this
    simp only [hD] at this
    linear_combination this
  -- injectivity modulo the lattice
  set a := X - 2 * T with ha
  set S : Set ℂ := Ioo a (a + T) ×ℂ Ioo (-h) h with hS
  have hSO : S ⊆ O := fun s hs => ⟨by show s.re < X; linarith [hs.1.2], hs.2.1, hs.2.2⟩
  have hsheet : ∀ s ∈ S, ∀ s' ∈ S, ∀ (k : ℤ) (b : ℕ), ζ s - ζ s' = k * (2 * π * I) + b * L → s = s' := by
    intro s hs s' hs' k b e
    have hsO := hSO hs
    have hsO' := hSO hs'
    have h1 : φ (rayF c θ s') = φ (g^[b] (rayF c θ s)) := by
      rw [(hφn b _ (hOF0 s hsO)).2, ← hζ s hsO, ← hζ s' hsO', ← Complex.exp_add]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
      push_cast; linear_combination -e
    have h2 := hφi (hOF0 s' hsO') (hφn b _ (hOF0 s hsO)).1 h1
    have h3 := B.right_iter (hrR' (hOF0 s hsO)) b
    rw [← h2, ← Function.iterate_mul, iterate_rayF hc (hOre s' hsO')] at h3
    have e2 : (2 : ℂ) ^ (q * b) = ((2 ^ (q * b) : ℝ) : ℂ) := by push_cast; rfl
    have h4 := hψ.inj (by
        rw [Set.mem_ofPred_eq]
        rw [Complex.norm_exp, Real.one_lt_exp_iff, e2, Complex.re_ofReal_mul, ray_arg_re]
        exact mul_pos (by positivity) (hOre s' hsO')) (by
        rw [Set.mem_ofPred_eq]
        rw [Complex.norm_exp, Real.one_lt_exp_iff, ray_arg_re]; exact hOre s hsO) h3
    obtain ⟨k', hk'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    refine eq_of_sheet hQ hθ hmin h0 hh (hOim s hsO) (hOim s' hsO') (hXs s hsO.1) ?_ hk'
    rw [abs_lt]; constructor <;> linarith [hs.1.1, hs.1.2, hs'.1.1, hs'.1.2]
  have hlat : ∀ s ∈ S, ∀ s' ∈ S, ∀ k b : ℤ, ζ s - ζ s' = k * (2 * π * I) + b * L → s = s' := by
    intro s hs s' hs' k b e
    obtain ⟨n, rfl | rfl⟩ := b.eq_nat_or_neg
    · exact hsheet s hs s' hs' k n (by exact_mod_cast e)
    · exact (hsheet s' hs' s hs (-k) n (by push_cast at e ⊢; linear_combination -e)).symm
  have hinj : InjOn ζ S := fun s hs s' hs' e => hlat s hs s' hs' 0 0 (by rw [e]; simp)
  have hSo : IsOpen S := isOpen_Ioo.reProdIm isOpen_Ioo
  have hU := MLC.Foundations.Koebe.volume_le_of_lattice hLre
    (MLC.Foundations.Riem.isOpen_image_of_injOn hSo (hζd.mono hSO) hinj hSo le_rfl).measurableSet (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩ k b e
      rw [hlat s hs s' hs' k b e])
  have hLA := MLC.Foundations.Koebe.length_area hOo hζd hTpos h0 (a := a) (w := m * L + p * (2 * π * I)) (fun x hx t ht =>
      ⟨by show (x + t * I : ℂ).re < X; simp; linarith [hx.2], by simpa using ht⟩) hinj fun t ht => by
    have := hp ((a + T : ℝ) + t * I) ⟨by show (((a + T : ℝ) : ℂ) + t * I).re < X; simp; linarith, by simpa using ht⟩
    rw [← this]; congr 2; push_cast; ring
  have hfin := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hLA.trans hU)
  have hOr : ∀ s : ℝ, s < X → (s : ℂ) ∈ O := fun s hs => ⟨by show (s : ℂ).re < X; rwa [ofReal_re], by simpa using h0⟩
  refine ⟨m * L + p * (2 * π * I), ?_, by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one], ?_⟩
  · exact RayTurn.of_log hc hl hr hφd hφi hφz (ζ := fun s : ℝ => ζ s) hTpos.le
      (hζd.continuousOn.comp Complex.continuous_ofReal.continuousOn hOr) (fun s hs => hζ s (hOr s hs))
      fun s hs => by have := hp s (hOr s hs); push_cast; exact this
  have h3 : 2 * h * ‖m * L + p * (2 * π * I)‖ ^ 2 ≤ 2 * π * L.re * T := by
    rwa [← mul_div_assoc, div_le_iff₀ hTpos] at hfin
  rw [hT] at h3; push_cast at h3
  linarith

/-- **The Pommerenke–Levin–Yoccoz inequality for the turn of a ray.** Let `c ∈ M`, let `z` be a fixed point of `f_c^q` with the multiplier `λ`,
`|λ| > 1`, and let a ray of exact period `qm` land at `z`. Then the ray has a turn `w` over one period, `e^w = λ^m` and
`|w|² ≤ 2 m q log 2 · log |λ|`. -/
theorem exists_rayTurn (hc : c ∈ MandelbrotSet) {q m : ℕ} (hm : 1 ≤ m) (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖)
    {θ : ℝ} (hper : ∃ j : ℤ, (2 : ℝ) ^ (q * m) * θ = θ + j) (hmin : ∀ i : ℕ, (∃ l : ℤ, (2 : ℝ) ^ i * θ = θ + l) → q * m ∣ i)
    (hl : Lands c θ z) : ∃ w : ℂ, RayTurn c z θ (((q * m : ℕ) : ℝ) * Real.log 2) w ∧ exp w = deriv ((fc c)^[q]) z ^ m ∧
      ‖w‖ ^ 2 ≤ 2 * (m * q * Real.log 2 * Real.log ‖deriv ((fc c)^[q]) z‖) := by
  have hpi := Real.pi_pos
  set l := deriv ((fc c)^[q]) z with hlam
  have hL : exp (log l) = l := Complex.exp_log (norm_pos_iff.1 (by linarith))
  obtain ⟨w, hw, he, -⟩ := yoccoz_inequality_strip hc hm hz hrep hper hmin hl hL (h := 1) one_pos (by linarith [Real.pi_gt_three])
  refine ⟨w, hw, by rw [he, Complex.exp_nat_mul, hL], ?_⟩
  set A := m * q * Real.log 2 * Real.log ‖l‖ with hA
  have hall : ∀ h, 0 < h → h < π / 2 → h * ‖w‖ ^ 2 ≤ π * A := fun h h0 hh => by
    obtain ⟨w', hw', -, h1⟩ := yoccoz_inequality_strip hc hm hz hrep hper hmin hl hL h0 hh
    rwa [hw'.unique hw, Complex.log_re] at h1
  have hlim : Tendsto (fun h => h * ‖w‖ ^ 2) (𝓝[<] (π / 2)) (𝓝 (π / 2 * ‖w‖ ^ 2)) :=
    ((continuous_id.mul continuous_const).tendsto (π / 2)).mono_left nhdsWithin_le_nhds
  have := le_of_tendsto hlim (by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by positivity : 0 < π / 2))] with h h1 h2 using hall h h2 h1)
  nlinarith

/-- **The Pommerenke–Levin–Yoccoz inequality.** Let `c ∈ M`, let `z` be a fixed point of `f_c^q` with the multiplier `e^L`, `|e^L| > 1`, and let a ray
of exact period `qm` land at `z`. Then `|mL - 2πip|² ≤ 2 m q log 2 · Re L` for an integer `p`. -/
theorem yoccoz_inequality (hc : c ∈ MandelbrotSet) {q m : ℕ} (hm : 1 ≤ m) (hz : (fc c)^[q] z = z) (hrep : 1 < ‖deriv ((fc c)^[q]) z‖)
    {θ : ℝ} (hper : ∃ j : ℤ, (2 : ℝ) ^ (q * m) * θ = θ + j) (hmin : ∀ i : ℕ, (∃ l : ℤ, (2 : ℝ) ^ i * θ = θ + l) → q * m ∣ i)
    (hl : Lands c θ z) {L : ℂ} (hL : exp L = deriv ((fc c)^[q]) z) :
    ∃ p : ℤ, ‖m * L - 2 * π * I * p‖ ^ 2 ≤ 2 * (m * q * Real.log 2 * L.re) := by
  obtain ⟨w, -, he, h⟩ := exists_rayTurn hc hm hz hrep hper hmin hl
  rw [← hL, ← Complex.exp_nat_mul] at he
  obtain ⟨p, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨-p, ?_⟩
  rw [← hL, Complex.norm_exp, Real.log_exp] at h
  convert h using 4
  push_cast; ring

end

end MLC.Quadratic
