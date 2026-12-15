import Mlc.Research.Wave.WDYKind
import Mlc.Research.Wave.WDYModulus
/-!
# The basilica `c = -1`: the first renormalization has period `2` and is satellite

At `c = -1` the critical orbit is the superattracting cycle `0 ↦ -1 ↦ 0`. The second iterate is
`f²(z) = z⁴ - 2 z² = z² (z² - 2)`. This module builds, by hand and with proofs of every field, the
quadratic-like restriction

  `g = f² : U → V`,  `U = {‖z‖ < 1, ‖z⁴ - 2 z²‖ < 3/4}`,  `V = B(0, 3/4)`,

(the central lobe of the lemniscate `‖f²‖ < 3/4`, which lies in `‖z‖² < 1/2`), checks that it is
a restriction of the second iterate of the level-`0` map `quadraticLike (-1) 3`, assembles the
renormalization chain `basilicaChain` of length `1` with `rel 0 = 2`, and shows that the step is
**satellite**: the golden fixed point `α = (1 - √5)/2` of `f_{-1}` lies in `U`, is fixed by `g`, so lies
in the filled Julia set `K_1` and in `f(K_1)`, so the two little Julia sets `K_1` and `f(K_1)` meet
(`basilica_isSatelliteStep`). This is the basilica: two Fatou discs touching at the repelling fixed
point `α`.

* **`basilicaLevel : QuadraticLike`**: the level `1`. The proof that it has degree `2` is the explicit
  fibre `{u, -u}` over `w`, with `u² = 1 - t`, `t² = 1 + w`, `‖1 - t‖ ≤ ‖1 + t‖`: two simple roots, or the
  double root `0` over `w = 0`.
* **`basilicaChain : RenormalizationChain (-1)`**: length `1`, `rel k = 2`.
* **Theorems `basilica_isSatelliteStep`, `basilica_kindOf`, `basilica_absPeriod`.**

Not claimed: that `basilicaChain` is the full chain of `c = -1` (no further renormalization exists,
because `g` is hybrid equivalent to `z ↦ z²`: a theorem of the literature, not formalized here), and
that the little Julia sets `K_1`, `f(K_1)` meet in the single point `α`.
-/

namespace MLC.Research.WDY

open Set Metric Filter Topology MLC.Quadratic

noncomputable section

/-- The second iterate of `f_{-1}`: `z ↦ z⁴ - 2 z²`. -/
def bMap (z : ℂ) : ℂ := z ^ 4 - 2 * z ^ 2

theorem bMap_eq_iterate : bMap = (fc (-1))^[2] := by
  funext z
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, fc, bMap]
  ring

theorem continuous_bMap : Continuous bMap := by
  unfold bMap
  fun_prop

theorem hasDerivAt_bMap (u : ℂ) : HasDerivAt bMap (4 * u ^ 3 - 4 * u) u := by
  have h := ((hasDerivAt_pow 4 u).sub ((hasDerivAt_pow 2 u).const_mul 2))
  refine h.congr_deriv ?_
  simp <;> ring

theorem differentiable_bMap : Differentiable ℂ bMap := fun u => (hasDerivAt_bMap u).differentiableAt

/-- The domain of the level `1`: the central lobe `‖z‖ < 1`, `‖f²(z)‖ < 3/4`. -/
def bDom : Set ℂ := {z | ‖z‖ < 1 ∧ ‖bMap z‖ < 3 / 4}

theorem norm_bMap (z : ℂ) : ‖bMap z‖ = ‖z‖ ^ 2 * ‖z ^ 2 - 2‖ := by
  rw [bMap, show z ^ 4 - 2 * z ^ 2 = z ^ 2 * (z ^ 2 - 2) by ring, norm_mul, norm_pow]

theorem two_sub_le_norm (z : ℂ) : 2 - ‖z‖ ^ 2 ≤ ‖z ^ 2 - 2‖ := by
  have h := norm_sub_norm_le (2 : ℂ) (z ^ 2)
  rw [norm_sub_rev] at h
  simpa [norm_pow] using h

theorem le_norm_bMap (z : ℂ) : ‖z‖ ^ 2 * (2 - ‖z‖ ^ 2) ≤ ‖bMap z‖ := by
  rw [norm_bMap]
  exact mul_le_mul_of_nonneg_left (two_sub_le_norm z) (by positivity)

/-- On the closed unit disc, `‖f²(z)‖ < 3/4` forces `‖z‖² < 1/2`. -/
theorem sq_norm_lt_half {z : ℂ} (h1 : ‖z‖ ≤ 1) (h2 : ‖bMap z‖ < 3 / 4) : ‖z‖ ^ 2 < 1 / 2 := by
  have h4 := le_norm_bMap z
  have ha : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  by_contra h
  push_neg at h
  nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 3 / 2 - ‖z‖ ^ 2)]

theorem sq_norm_le_half {z : ℂ} (h1 : ‖z‖ ≤ 1) (h2 : ‖bMap z‖ ≤ 3 / 4) : ‖z‖ ^ 2 ≤ 1 / 2 := by
  have h4 := le_norm_bMap z
  have ha : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  by_contra h
  push_neg at h
  nlinarith [mul_pos (sub_pos.2 h) (by linarith : (0 : ℝ) < 3 / 2 - ‖z‖ ^ 2)]

theorem lt_three_quarters_of_sq_le {z : ℂ} (h : ‖z‖ ^ 2 ≤ 1 / 2) : ‖z‖ < 3 / 4 := by
  by_contra h'
  push_neg at h'
  nlinarith [norm_nonneg z]

theorem bDom_subset_ball : bDom ⊆ ball 0 (3 / 4) := by
  rintro z ⟨h1, h2⟩
  rw [mem_ball_zero_iff]
  exact lt_three_quarters_of_sq_le (sq_norm_lt_half h1.le h2).le

theorem isOpen_bDom : IsOpen bDom :=
  (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt (continuous_bMap.norm) continuous_const)

theorem zero_mem_bDom : (0 : ℂ) ∈ bDom := by simp [bDom, bMap]

theorem closure_bDom_subset : closure bDom ⊆ ball 0 (3 / 4) := by
  have hcl : closure bDom ⊆ {z | ‖z‖ ≤ 1 ∧ ‖bMap z‖ ≤ 3 / 4} :=
    closure_minimal (fun z hz => ⟨hz.1.le, hz.2.le⟩)
      ((isClosed_le continuous_norm continuous_const).inter
        (isClosed_le continuous_bMap.norm continuous_const))
  intro z hz
  obtain ⟨h1, h2⟩ := hcl hz
  rw [mem_ball_zero_iff]
  exact lt_three_quarters_of_sq_le (sq_norm_le_half h1 h2)

theorem isCompact_closure_bDom : IsCompact (closure bDom) :=
  (isBounded_ball.subset bDom_subset_ball).isCompact_closure

/-- The weighted estimate along a ray: if `z ∈ U` and `0 ≤ b ≤ 1` then `‖f²(b z)‖ < 3/4`. -/
theorem norm_bMap_smul_lt {z : ℂ} (hz : z ∈ bDom) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ‖bMap ((b : ℂ) * z)‖ < 3 / 4 := by
  obtain ⟨h1, h2⟩ := hz
  have hB := sq_norm_lt_half h1.le h2
  have hnb : ‖(b : ℂ)‖ = b := by rw [Complex.norm_real, Real.norm_of_nonneg hb0]
  have hsplit : ((b : ℂ) * z) ^ 2 - 2 = ((b ^ 2 : ℝ) : ℂ) * (z ^ 2 - 2) + ((2 * (b ^ 2 - 1) : ℝ) : ℂ) := by
    push_cast
    ring
  have h3 : ‖((b : ℂ) * z) ^ 2 - 2‖ ≤ b ^ 2 * ‖z ^ 2 - 2‖ + 2 * (1 - b ^ 2) := by
    rw [hsplit]
    calc ‖((b ^ 2 : ℝ) : ℂ) * (z ^ 2 - 2) + ((2 * (b ^ 2 - 1) : ℝ) : ℂ)‖
        ≤ ‖((b ^ 2 : ℝ) : ℂ) * (z ^ 2 - 2)‖ + ‖((2 * (b ^ 2 - 1) : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = b ^ 2 * ‖z ^ 2 - 2‖ + 2 * (1 - b ^ 2) := by
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            Real.norm_of_nonpos (by nlinarith)]
          ring
  have hbz : ‖(b : ℂ) * z‖ ^ 2 = b ^ 2 * ‖z‖ ^ 2 := by
    rw [norm_mul, hnb]
    ring
  rw [norm_bMap, hbz]
  have hA : ‖bMap z‖ = ‖z‖ ^ 2 * ‖z ^ 2 - 2‖ := norm_bMap z
  set a := b ^ 2 with ha
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by nlinarith
  set B := ‖z‖ ^ 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  set S := ‖z ^ 2 - 2‖ with hS
  have hS0 : 0 ≤ S := norm_nonneg _
  calc a * B * ‖((b : ℂ) * z) ^ 2 - 2‖ ≤ a * B * (a * S + 2 * (1 - a)) := by gcongr
    _ = a ^ 2 * (B * S) + 2 * a * (1 - a) * B := by ring
    _ < 3 / 4 := by
        rw [← hA]
        have hBS : B * S < 3 / 4 := hA ▸ h2
        rcases eq_or_lt_of_le ha1 with h | h
        · rw [h]; nlinarith
        · nlinarith [mul_nonneg ha0 (sub_nonneg.2 ha1), mul_nonneg ha0 hB0,
            mul_nonneg (mul_nonneg ha0 (sub_nonneg.2 ha1)) hB0, sq_nonneg a]

theorem starConvex_bDom : StarConvex ℝ (0 : ℂ) bDom := by
  intro y hy a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  rw [smul_zero, zero_add, Complex.real_smul]
  refine ⟨?_, norm_bMap_smul_lt hy hb hb1⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb]
  calc b * ‖y‖ ≤ 1 * ‖y‖ := by gcongr
    _ < 1 := by rw [one_mul]; exact hy.1

/-! ### Properness and degree -/

/-- The preimage of a compact subset of `B(0, 3/4)` under `f²` is a compact subset of `U`. -/
theorem proper_bMap {K : Set ℂ} (hK : K ⊆ ball 0 (3 / 4)) (hKc : IsCompact K) :
    IsCompact (bDom ∩ bMap ⁻¹' K) := by
  have heq : bDom ∩ bMap ⁻¹' K = closedBall 0 1 ∩ bMap ⁻¹' K := by
    ext z
    constructor
    · rintro ⟨hz, hzK⟩
      exact ⟨mem_closedBall_zero_iff.2 hz.1.le, hzK⟩
    · rintro ⟨hz, hzK⟩
      have h2 : ‖bMap z‖ < 3 / 4 := by simpa using hK hzK
      have h1 := mem_closedBall_zero_iff.1 hz
      have h3 := sq_norm_lt_half h1 h2
      refine ⟨⟨?_, h2⟩, hzK⟩
      by_contra hn
      push_neg at hn
      nlinarith [norm_nonneg z]
  rw [heq]
  exact (isCompact_closedBall 0 1).inter_right (hKc.isClosed.preimage continuous_bMap)

/-- The point `0` is a double preimage of `0`. -/
theorem fiberMult_bMap_zero : fiberMult bMap bDom 0 = 2 := by
  have hset : {z | z ∈ bDom ∧ bMap z = 0} = {0} := by
    ext z
    simp only [mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨hz, h0⟩
      have hprod : z ^ 2 * (z ^ 2 - 2) = 0 := by
        have : bMap z = z ^ 2 * (z ^ 2 - 2) := by unfold bMap; ring
        rw [← this, h0]
      rcases mul_eq_zero.1 hprod with h | h
      · exact pow_eq_zero_iff two_ne_zero |>.1 h
      · exfalso
        have h5 := sq_norm_lt_half hz.1.le hz.2
        have hz2 : z ^ 2 = 2 := by linear_combination h
        have h6 : ‖z‖ ^ 2 = 2 := by
          rw [← norm_pow, hz2]
          simp
        linarith
    · rintro rfl
      exact ⟨zero_mem_bDom, by simp [bMap]⟩
  unfold fiberMult
  rw [hset, finsum_mem_singleton]
  have hf : (fun x => bMap x - 0) = (fun x : ℂ => (x - 0) ^ 2) * (fun x : ℂ => x ^ 2 - 2) := by
    funext x
    simp only [bMap, sub_zero, Pi.mul_apply]
    ring
  have hpow : analyticOrderAt (fun x : ℂ => (x - 0) ^ 2) 0 = 2 := analyticOrderAt_centeredMonomial
  have hne : analyticOrderAt (fun x : ℂ => x ^ 2 - 2) 0 = 0 := by
    rw [AnalyticAt.analyticOrderAt_eq_zero (by fun_prop)]
    simp
  rw [hf, analyticOrderAt_mul (by fun_prop) (by fun_prop), hpow, hne]
  rfl

/-- A square root `t` of `1 + w` with `‖1 - t‖ ≤ ‖1 + t‖`. -/
theorem exists_good_root (w : ℂ) : ∃ t : ℂ, t ^ 2 = 1 + w ∧ ‖1 - t‖ ≤ ‖1 + t‖ := by
  obtain ⟨t₀, ht₀⟩ := IsAlgClosed.exists_pow_nat_eq (1 + w) (two_pos : 0 < 2)
  by_cases h : ‖1 - t₀‖ ≤ ‖1 + t₀‖
  · exact ⟨t₀, ht₀, h⟩
  · refine ⟨-t₀, by rw [neg_sq]; exact ht₀, ?_⟩
    push_neg at h
    have e1 : (1 : ℂ) - -t₀ = 1 + t₀ := by ring
    have e2 : (1 : ℂ) + -t₀ = 1 - t₀ := by ring
    rw [e1, e2]
    exact h.le

/-- A point `w ≠ 0` of `B(0, 3/4)` has two simple preimages in `U`. -/
theorem fiberMult_bMap_of_ne {w : ℂ} (hw : ‖w‖ < 3 / 4) (hw0 : w ≠ 0) :
    fiberMult bMap bDom w = 2 := by
  obtain ⟨t, ht, hgood⟩ := exists_good_root w
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h0 : (1 : ℂ) + w = 0 := by rw [← ht]; ring
    have h1 : ‖(1 : ℂ)‖ = ‖w‖ := by
      have e : (1 : ℂ) = -w := by linear_combination h0
      rw [e, norm_neg]
    rw [norm_one] at h1
    linarith
  have ht1 : t ≠ 1 := by
    rintro rfl
    apply hw0
    linear_combination -ht
  have hone : 1 ≤ ‖1 + t‖ := by
    have h2 : ‖(2 : ℂ)‖ ≤ ‖1 - t‖ + ‖1 + t‖ := by
      have := norm_add_le (1 - t) (1 + t)
      rwa [show (1 - t) + (1 + t) = (2 : ℂ) by ring] at this
    simp at h2
    linarith
  have hsmall : ‖1 - t‖ < 1 := by
    have hprod : ‖1 - t‖ * ‖1 + t‖ = ‖w‖ := by
      rw [← norm_mul, show (1 - t) * (1 + t) = -w by linear_combination -ht, norm_neg]
    have hle : ‖1 - t‖ * ‖1 - t‖ ≤ ‖1 - t‖ * ‖1 + t‖ :=
      mul_le_mul_of_nonneg_left hgood (norm_nonneg _)
    nlinarith [norm_nonneg (1 - t)]
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (1 - t) (two_pos : 0 < 2)
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply ht1
    have : (1 : ℂ) - t = 0 := by rw [← hu]; ring
    linear_combination -this
  have hbu : bMap u = w := by
    unfold bMap
    linear_combination (u ^ 2 - 1 - t) * hu + ht
  have hne : u ≠ -u := by
    intro h
    apply hu0
    have : (2 : ℂ) * u = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have hbneg : bMap (-u) = w := by
    rw [← hbu]
    unfold bMap
    ring
  have hnorm_u : ‖u‖ < 1 := by
    have h1 : ‖u‖ ^ 2 = ‖1 - t‖ := by rw [← norm_pow, hu]
    nlinarith [norm_nonneg u]
  have hmem : ∀ z : ℂ, z ^ 2 = 1 - t → z ∈ bDom ∧ bMap z = w := by
    intro z hz
    have hz1 : ‖z‖ ^ 2 = ‖1 - t‖ := by rw [← norm_pow, hz]
    have hzb : bMap z = w := by
      unfold bMap
      have hz4 : z ^ 4 = (z ^ 2) ^ 2 := by ring
      rw [hz4, hz]
      linear_combination ht
    refine ⟨⟨?_, by rw [hzb]; exact hw⟩, hzb⟩
    nlinarith [norm_nonneg z]
  have hset : {z | z ∈ bDom ∧ bMap z = w} = {u, -u} := by
    ext z
    simp only [mem_setOf_eq, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz, hzw⟩
      have hsq : (z ^ 2 - 1 - t) * (z ^ 2 - 1 + t) = 0 := by
        unfold bMap at hzw
        linear_combination hzw - ht
      rcases mul_eq_zero.1 hsq with h | h
      · exfalso
        have hz2 : z ^ 2 = 1 + t := by linear_combination h
        have h3 : ‖z‖ ^ 2 = ‖1 + t‖ := by rw [← norm_pow, hz2]
        nlinarith [norm_nonneg z, hz.1, hone]
      · have hz2 : z ^ 2 = u ^ 2 := by rw [hu]; linear_combination h
        exact sq_eq_sq_iff_eq_or_eq_neg.1 hz2
    · rintro (rfl | rfl)
      · exact hmem _ hu
      · exact hmem _ (by rw [neg_sq]; exact hu)
  unfold fiberMult
  rw [hset, finsum_mem_pair hne]
  have hdu : deriv bMap u ≠ 0 := by
    rw [(hasDerivAt_bMap u).deriv]
    have : 4 * u ^ 3 - 4 * u = 4 * u * (-t) := by linear_combination 4 * u * hu
    rw [this]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hu0) (neg_ne_zero.2 ht0)
  have hdn : deriv bMap (-u) ≠ 0 := by
    rw [(hasDerivAt_bMap (-u)).deriv]
    have : 4 * (-u) ^ 3 - 4 * (-u) = 4 * (-u) * (-t) := by linear_combination -4 * u * hu
    rw [this]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (neg_ne_zero.2 hu0)) (neg_ne_zero.2 ht0)
  have h1 : analyticOrderAt (fun x => bMap x - w) u = 1 := by
    rw [← hbu]
    exact (differentiable_bMap.analyticAt u).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hdu
  have h2 : analyticOrderAt (fun x => bMap x - w) (-u) = 1 := by
    rw [← hbneg]
    exact (differentiable_bMap.analyticAt (-u)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hdn
  rw [h1, h2]
  norm_num

/-! ### The quadratic-like map -/

/-- **The level `1` of the basilica**: `f_{-1}² : U → B(0, 3/4)`, a quadratic-like map. -/
def basilicaLevel : QuadraticLike where
  dom := bDom
  cod := ball 0 (3 / 4)
  toFun := bMap
  isOpen_dom := isOpen_bDom
  isOpen_cod := isOpen_ball
  simplyConnected_dom := by
    haveI := starConvex_bDom.contractibleSpace ⟨0, zero_mem_bDom⟩
    infer_instance
  simplyConnected_cod := by
    haveI := (convex_ball (0 : ℂ) (3 / 4)).contractibleSpace ⟨0, mem_ball_self (by norm_num)⟩
    infer_instance
  isCompact_closure_dom := isCompact_closure_bDom
  closure_dom_subset := closure_bDom_subset
  differentiableOn := differentiable_bMap.differentiableOn
  mapsTo := fun z hz => by rw [mem_ball_zero_iff]; exact hz.2
  proper := fun K hK hKc => proper_bMap hK hKc
  degree_pos := two_pos
  degree := fun w hw => by
    by_cases hw0 : w = 0
    · subst hw0
      exact fiberMult_bMap_zero
    · exact fiberMult_bMap_of_ne (by simpa using hw) hw0

/-! ### The chain of the basilica -/

theorem R_neg_one_lt : MLC.Quadratic.R (-1 : ℂ) < 3 := by
  unfold MLC.Quadratic.R
  simp only [norm_neg, norm_one]
  norm_num

theorem orbit_neg_one (n : ℕ) : orbit (-1) 0 n = 0 ∨ orbit (-1) 0 n = -1 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [orbit_succ]
    rcases ih with h | h
    · right
      rw [h]
      simp [fc]
    · left
      rw [h]
      simp [fc]

/-- **`-1` lies in the Mandelbrot set**: the critical orbit is the cycle `0 ↦ -1 ↦ 0`. -/
theorem neg_one_mem_mandelbrotSet : (-1 : ℂ) ∈ MandelbrotSet :=
  ⟨1, fun n => by rcases orbit_neg_one n with h | h <;> simp [h]⟩

/-- The levels of the basilica: `f_{-1}` as a quadratic-like map, then `f_{-1}²`. -/
def basilicaLevelFn : ℕ → QuadraticLike
  | 0 => quadraticLike (-1) 3 R_neg_one_lt
  | _ + 1 => basilicaLevel

theorem orbit_mem_bDom {z : ℂ} (hz : z ∈ bDom) :
    ∀ j < 2, (fc (-1))^[j] z ∈ qlDom (-1) 3 := by
  intro j hj
  have hz1 : ‖z‖ < 1 := hz.1
  have hz2 : ‖bMap z‖ < 3 / 4 := hz.2
  interval_cases j
  · show ‖(((fc (-1))^[0]) z) ^ 2 + -1‖ < 3
    simp only [Function.iterate_zero, id_eq]
    calc ‖z ^ 2 + -1‖ ≤ ‖z ^ 2‖ + ‖(-1 : ℂ)‖ := norm_add_le _ _
      _ < 3 := by
          rw [norm_pow, norm_neg, norm_one]
          nlinarith [norm_nonneg z]
  · show ‖(((fc (-1))^[1]) z) ^ 2 + -1‖ < 3
    have hb : ‖(((fc (-1))^[1]) z) ^ 2 + -1‖ = ‖bMap z‖ := by
      congr 1
      simp only [Function.iterate_one, fc, bMap]
      ring
    rw [hb]
    linarith

/-- **The chain of the basilica**: `f_{-1}` and its first renormalization `f_{-1}² : U → B(0, 3/4)` of
relative period `2`. -/
def basilicaChain : RenormalizationChain (-1) where
  len := 1
  level := basilicaLevelFn
  rel := fun _ => 2
  level_zero_eq := fun _ _ => rfl
  filled_zero := filled_quadraticLike R_neg_one_lt
  zero_mem_filled := by
    intro k hk
    have hk1 : k ≤ 1 := by exact_mod_cast hk
    rcases k with _ | k
    · show (0 : ℂ) ∈ (quadraticLike (-1) 3 R_neg_one_lt).filled
      rw [filled_quadraticLike]
      exact neg_one_mem_mandelbrotSet
    · show (0 : ℂ) ∈ basilicaLevel.filled
      refine (basilicaLevel.mem_filled_iff).2 fun n => ?_
      have h0 : basilicaLevel.toFun 0 = 0 := by
        show bMap 0 = 0
        simp [bMap]
      rw [Function.iterate_fixed h0 n]
      exact zero_mem_bDom
  two_le_rel := fun _ _ => le_refl 2
  step := by
    intro k hk
    have hk0 : k = 0 := by
      have : k < 1 := by exact_mod_cast hk
      omega
    subst hk0
    refine ⟨fun z hz j hj => orbit_mem_bDom hz j hj, fun z _ => ?_⟩
    exact congrFun bMap_eq_iterate z
  first := by
    intro k _ r h2 hr
    exact absurd hr (by omega)

theorem basilicaChain_len : basilicaChain.len = 1 := rfl

theorem basilicaChain_rel_zero : basilicaChain.rel 0 = 2 := rfl

theorem basilicaChain_absPeriod : basilicaChain.absPeriod 1 = 2 := by
  simp [RenormalizationChain.absPeriod, basilicaChain]

/-! ### The satellite fixed point -/

/-- The golden fixed point `α = (1 - √5)/2` of `f_{-1}`. -/
def goldenFixed : ℂ := (((1 - Real.sqrt 5) / 2 : ℝ) : ℂ)

theorem fc_goldenFixed : fc (-1) goldenFixed = goldenFixed := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr : ((1 - Real.sqrt 5) / 2) ^ 2 + (-1 : ℝ) = (1 - Real.sqrt 5) / 2 := by nlinarith [h5]
  unfold goldenFixed fc
  exact_mod_cast hr

theorem bMap_goldenFixed : bMap goldenFixed = goldenFixed := by
  rw [bMap_eq_iterate]
  exact Function.iterate_fixed fc_goldenFixed 2

theorem goldenFixed_mem_bDom : goldenFixed ∈ bDom := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs2 : 2 < Real.sqrt 5 := by nlinarith
  have hs3 : Real.sqrt 5 < 5 / 2 := by nlinarith
  have hnorm : ‖goldenFixed‖ = (Real.sqrt 5 - 1) / 2 := by
    unfold goldenFixed
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  refine ⟨?_, ?_⟩
  · rw [hnorm]
    linarith
  · rw [bMap_goldenFixed, hnorm]
    linarith

theorem goldenFixed_mem_filled : goldenFixed ∈ basilicaLevel.filled := by
  refine (basilicaLevel.mem_filled_iff).2 fun n => ?_
  have h0 : basilicaLevel.toFun goldenFixed = goldenFixed := bMap_goldenFixed
  rw [Function.iterate_fixed h0 n]
  exact goldenFixed_mem_bDom

/-- **The golden fixed point is repelling**, not a root of unity: its multiplier is `1 - √5`, of modulus
`√5 - 1 > 1`. A satellite step does not mean that the multiplier at the common fixed point is a root of
unity: that holds only at the root of the bulb (Milnor), not at its centre `c = -1`. -/
theorem one_lt_norm_deriv_fc_goldenFixed : 1 < ‖deriv (fc (-1)) goldenFixed‖ := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hs2 : 2 < Real.sqrt 5 := by nlinarith
  rw [deriv_fc]
  have : (2 : ℂ) * goldenFixed = (((1 - Real.sqrt 5 : ℝ)) : ℂ) := by
    unfold goldenFixed
    push_cast
    ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
  linarith

/-- **The first renormalization of the basilica is satellite.** The golden fixed point `α` of `f_{-1}`
lies in the filled Julia set of `f_{-1}² : U → V`, so it lies in `K_1` and in `f(K_1)`: the two little
Julia sets meet. -/
theorem basilica_isSatelliteStep : basilicaChain.IsSatelliteStep 0 :=
  RenormalizationChain.isSatelliteStep_of_fixed (C := basilicaChain) (k := 0)
    (by rw [basilicaChain_len]; exact_mod_cast zero_lt_one) (α := goldenFixed)
    fc_goldenFixed goldenFixed_mem_filled

theorem basilica_kindOf : basilicaChain.kindOf 0 = LevelKind.satellite :=
  (basilicaChain.kindOf_eq_satellite_iff 0).2 basilica_isSatelliteStep

end

end MLC.Research.WDY
