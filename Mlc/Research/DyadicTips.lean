import Mlc.Research.RayNestOpen

/-!
# Lemma T at the dyadic parameters of `(9/56, 15/56)`

A dyadic angle `θ₀ = t/2^k` falls on the ray `0`, so its parameter ray lands at a point `c₀` with `f^k(c₀) = β`, the landing point of the
ray `0` (a tip of `M`).

* `dyadic_apart`: the condition on the angles of `NestBase` holds for a dyadic `θ₀` and the sector `(-a, b)` around `0`, if
  `b < θ₀ < 1 - a`.
* `nestBase_dyadic`: in the `1/3`-limb (the wake `W_0` of the parameter rays `1/7`, `2/7`) the rays `-3/14`, `1/14` land together at `-α`,
  which gives the data of a nest around every dyadic `θ₀ ∈ (1/7, 2/7)`.
* **`locallyConnectedAt_dyadic`**: `M` is locally connected, in the weak sense, at the landing point of every dyadic parameter ray in
  `(1/7, 2/7)`.
* `nestInner_dyadic`: for `θ₀ ∈ (9/56, 15/56)` the pairs `-B_l` of the star at `α` (`StarData`) approximate the pair `(-3/14, 1/14)`.
* **`nonempty_parameterRealization_dyadic`**: **Lemma T holds at the landing point of every dyadic parameter ray in `(9/56, 15/56)`**, an
  infinite family of parameters.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c α r₀ : ℂ}

/-! ## The angles -/

/-- **The condition on the angles** for a dyadic `θ₀ = t/2^k` and the sector `(-a, b)` around the angle `0`. -/
theorem dyadic_apart {θ₀ a b : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t) (ha : 0 < a) (hb : 0 < b) (hab : a + b < 1)
    (h₁ : b < θ₀) (h₂ : θ₀ < 1 - a) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ i, 1 ≤ i → i ≤ k + 1 * j → ∃ m : ℤ,
      2 ^ i * (θ₀ + b / 2 ^ (k + 1 * j)) < θ₀ - a / 2 ^ (k + 1 * j) + m ∧
        θ₀ + b / 2 ^ (k + 1 * j) + m < 2 ^ i * (θ₀ - a / 2 ^ (k + 1 * j)) + 1 := by
  have hlim : Tendsto (fun j : ℕ => 1 / (2 : ℝ) ^ (k + 1 * j)) atTop (𝓝 0) := by
    have := tendsto_nestAngle 0 k le_rfl 1
    refine this.congr fun j => ?_
    simp [nestAngle]
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (lt_min (sub_pos.2 h₁) (sub_pos.2 h₂))))
  refine ⟨max J₁ k, fun j hj i hi1 hin => ?_⟩
  have hj1 := hJ₁ j ((le_max_left _ _).trans hj)
  have hjk : k ≤ j := (le_max_right _ _).trans hj
  rw [lt_min_iff] at hj1
  set n := k + 1 * j with hn
  set δ : ℝ := 1 / 2 ^ n with hδ
  have hδ0 : 0 < δ := by positivity
  have ea : a / 2 ^ n = a * δ := by rw [hδ]; ring
  have eb : b / 2 ^ n = b * δ := by rw [hδ]; ring
  have ha1 : a * δ < δ := by nlinarith
  have hb1 : b * δ < δ := by nlinarith
  rw [ea, eb]
  by_cases hik : k ≤ i
  · -- the pairs around `0`
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hik
    have e : (2 : ℝ) ^ (k + l) * θ₀ = ((2 ^ l * t : ℤ) : ℝ) := by
      rw [pow_add, mul_comm ((2 : ℝ) ^ k), mul_assoc, ht]; push_cast; ring
    have h2 : (2 : ℝ) ^ (k + l) * δ ≤ 1 := by
      rw [hδ, mul_one_div, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hin
    refine ⟨2 ^ l * t, ?_, ?_⟩
    · rw [mul_add, e]
      have : (2 : ℝ) ^ (k + l) * (b * δ) ≤ b := by nlinarith
      linarith [hj1.1]
    · rw [mul_sub, e]
      have : (2 : ℝ) ^ (k + l) * (a * δ) ≤ a := by nlinarith
      linarith [hj1.2]
  · -- the pairs around `2^i θ₀`, at distance at least `1/2^k` from `θ₀` modulo `1`
    push Not at hik
    set D : ℤ := 2 ^ k with hD
    have hDpos : 0 < D := by positivity
    have hDr : (D : ℝ) = 2 ^ k := by rw [hD]; push_cast; ring
    set A : ℤ := (2 ^ i - 1) * t with hA
    have hθ : θ₀ = t / D := by rw [hDr, eq_div_iff (by positivity), mul_comm]; exact ht
    have hmod : 0 < A % D := by
      refine lt_of_le_of_ne (Int.emod_nonneg _ hDpos.ne') fun h => ?_
      have h1 : D ∣ (2 ^ i - 1) * t := Int.dvd_of_emod_eq_zero h.symm
      have h2 : IsCoprime D (2 ^ i - 1) := by
        refine IsCoprime.pow_left ?_
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        exact ⟨2 ^ i', -1, by ring⟩
      obtain ⟨s, hs⟩ := h2.dvd_of_dvd_mul_left h1
      have h3 : θ₀ = s := by
        rw [hθ, hs]; push_cast; field_simp
      have h4 : (0 : ℝ) < s := by rw [← h3]; linarith
      have h5 : (s : ℝ) < 1 := by rw [← h3]; linarith
      have h4 : 0 < s := by exact_mod_cast h4
      have h5 : s < 1 := by exact_mod_cast h5
      omega
    have hmod' := Int.emod_lt_of_pos A hDpos
    have hdiv := Int.mul_ediv_add_emod A D
    set m : ℤ := A / D + 1 with hm
    have g1 : A + 1 ≤ D * m := by rw [hm, mul_add]; omega
    have g2 : D * m ≤ A + D - 1 := by rw [hm, mul_add]; omega
    have hDp : (0 : ℝ) < D := by exact_mod_cast hDpos
    have eA : (A : ℝ) / D = 2 ^ i * θ₀ - θ₀ := by rw [hθ, hA]; push_cast; ring
    have g1' : (A : ℝ) / D + 1 / D ≤ m := by
      rw [← add_div, div_le_iff₀ hDp, mul_comm]; exact_mod_cast g1
    have g2' : (m : ℝ) ≤ A / D + 1 - 1 / D := by
      rw [show (A : ℝ) / D + 1 - 1 / D = (A + D - 1) / D by field_simp, le_div_iff₀ hDp, mul_comm]; exact_mod_cast g2
    have hsmall : (2 : ℝ) ^ i * δ ≤ 1 / D := by
      rw [hDr, hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hi2 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hs : δ ≤ 2 ^ i * δ := by nlinarith
    have hP : 0 < (2 : ℝ) ^ i * δ := by positivity
    refine ⟨m, ?_, ?_⟩
    · have : (2 : ℝ) ^ i * (b * δ) + a * δ < 2 ^ i * δ := by nlinarith
      rw [mul_add]; linarith
    · have : (2 : ℝ) ^ i * (a * δ) + b * δ < 2 ^ i * δ := by nlinarith
      rw [mul_sub]; linarith

/-! ## The base in the `1/3`-limb -/

/-- The rays at `-w`. -/
lemma Lands.neg (hc : c ∈ MandelbrotSet) {φ : ℝ} {w : ℂ} (hφ : Lands c φ w) (t : ℤ) : Lands c (φ + 1 / 2 + t) (-w) :=
  tendsto_dynRay_add_int t rfl (tendsto_dynRay_of_extRay
    ((isInvBottcher_psiU hc).tendsto_extRay_add_half hc (tendsto_extRay_of_dynRay hφ)))

lemma SeventhsAt.ne_zero (h : SeventhsAt c α) : α ≠ 0 := by
  intro e
  have := h.repelling
  rw [e] at this
  norm_num at this

/-- The ray `0` lands at a repelling fixed point if `c ≠ 1/4`. -/
lemma exists_beta (hc : c ∈ MandelbrotSet) (h : c ≠ 1 / 4) : ∃ β : ℂ, Lands c 0 β ∧ 1 < ‖deriv ((fc c)^[1]) β‖ := by
  obtain ⟨β, hβ, -, hrep⟩ := landing_repelling_of_not_parabolic hc le_rfl (ϑ := 0) (m := 0) (by simp) (by
    rintro ⟨v, hv, hd⟩
    rw [Function.iterate_one] at hv hd
    have hd' : HasDerivAt (fc c) (2 * v) v := by
      have : HasDerivAt (fun z : ℂ => z ^ 2 + c) (2 * v) v := by simpa using (hasDerivAt_pow 2 v).add_const c
      exact this
    rw [hd'.deriv] at hd
    have hv2 : v = 1 / 2 := by linear_combination hd / 2
    rw [hv2, fc_eq] at hv
    exact h (by linear_combination hv))
  exact ⟨β, hβ, hrep⟩

/-- **The data of a nest around a dyadic angle** in a wake inside the `1/3`-limb. -/
theorem nestBase_dyadic (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀))
    (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r₀)) {φ₁ φ₂ : ℝ} {x₀ : ℂ} (hφ₁ : 1 / 7 ≤ φ₁) (hφ₂ : φ₂ ≤ 2 / 7)
    (g₁ : Tendsto (paraRay φ₁) (𝓝[>] 1) (𝓝 x₀)) (g₂ : Tendsto (paraRay φ₂) (𝓝[>] 1) (𝓝 x₀))
    (hsub : wake φ₁ φ₂ x₀ ⊆ wake (1 / 7) (2 / 7) r₀) {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t)
    (hθ₁ : φ₁ < θ₀) (hθ₂ : θ₀ < φ₂) : NestBase θ₀ (3 / 14) (1 / 14) φ₁ φ₂ x₀ k 1 1 3 := by
  refine ⟨le_rfl, by norm_num, by norm_num, by norm_num, by norm_num, ⟨t, by rw [ht]; ring⟩, ⟨14 * t - 3, ?_⟩, ⟨14 * t + 1, ?_⟩,
    hθ₁, hθ₂, by linarith, g₁, g₂, fun c hc hcW => ?_, dyadic_apart ht (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (by linarith)⟩
  · rw [ht]; push_cast; ring
  · rw [ht]; push_cast; ring
  have hcW := hsub hcW
  obtain ⟨⟨α, hα⟩, -⟩ := sideIn_sevenths_of_mem_wake hr h₁ h₂ hc hcW
  have hq : c ≠ 1 / 4 := by
    rintro rfl
    have h1 : Tendsto (paraRay 1) (𝓝[>] 1) (𝓝 (1 / 4)) := by
      refine paraRay_zero_lands.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have := paraRay_add_int 0 1 (show (1 : ℝ) < s from hs)
      simpa using this.symm
    exact not_mem_wake_of_tendsto_opposite h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ h1 hcW
  obtain ⟨β, hβ, hβrep⟩ := exists_beta hc hq
  refine ⟨β, -α, α, tendsto_dynRay_add_int t (by rw [ht]; ring) hβ, hβrep, ?_, ?_, ?_, ?_, hα.repelling₃, ?_⟩
  · exact tendsto_dynRay_add_int (t - 1) (by rw [ht]; push_cast; ring) (Lands.neg hc hα.land₂ 0)
  · exact tendsto_dynRay_add_int (t - 1) (by rw [ht]; push_cast; ring) (Lands.neg hc hα.land₄ 0)
  · exact tendsto_dynRay_add_int (2 * t - 1) (by rw [ht]; push_cast; ring) hα.land₄
  · exact tendsto_dynRay_add_int (2 * t) (by rw [ht]; push_cast; ring) hα.land₁
  · rw [Function.iterate_one, fc_neg, hα.fixed]
    exact fun e => hα.ne_zero (self_eq_neg.1 e)

/-- `f_c^{k+p}(c) = f_c^k(c)` is a monic equation with integer coefficients. -/
lemma isIntegral_of_iterate_eq {k p : ℕ} (hp : 1 ≤ p) (h : (fc c)^[k + p] c = (fc c)^[k] c) : IsIntegral ℤ c := by
  have hP : ∀ n, ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℂ) = critPoly n := by
    intro n
    induction n with
    | zero => exact ⟨Polynomial.X, by simp [critPoly]⟩
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      exact ⟨P ^ 2 + Polynomial.X, by simp [critPoly, hP]⟩
  obtain ⟨P, hP₁⟩ := hP (k + p)
  obtain ⟨Q, hQ⟩ := hP k
  have hmon : (critPoly (k + p) - critPoly k).Monic := by
    obtain ⟨m1, d1⟩ := critPoly_monic (k + p)
    obtain ⟨m2, d2⟩ := critPoly_monic k
    refine m1.sub_of_left ?_
    rw [Polynomial.degree_eq_natDegree m1.ne_zero, Polynomial.degree_eq_natDegree m2.ne_zero, d1, d2]
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (show k < k + p by omega)
  have e : (P - Q).map (Int.castRingHom ℂ) = critPoly (k + p) - critPoly k := by rw [Polynomial.map_sub, hP₁, hQ]
  refine ⟨P - Q, Polynomial.monic_of_injective (RingHom.injective_int (Int.castRingHom ℂ)) (e ▸ hmon), ?_⟩
  have e2 : (algebraMap ℤ ℂ) = Int.castRingHom ℂ := rfl
  rw [e2, ← Polynomial.eval_map, e, Polynomial.eval_sub, eval_critPoly, eval_critPoly, h, sub_self]

/-- If the parameter ray of a dyadic angle lands at `c₀`, the critical value falls on the landing point of the ray `0`. -/
lemma iterate_of_dyadic {c₀ : ℂ} (hq : c₀ ≠ 1 / 4) {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t)
    (h : Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀)) : ∃ β, Lands c₀ 0 β ∧ (fc c₀)^[k] c₀ = β ∧ fc c₀ β = β := by
  have hM := mem_mandelbrot_of_tendsto h
  obtain ⟨β, hβ, hrep⟩ := exists_beta hM hq
  have hβ' : Lands c₀ (2 ^ k * θ₀) β := tendsto_dynRay_add_int t (by rw [ht]; ring) hβ
  have hd := dynRay_lands_at_paraRay_landing (p := 1) (m := t) le_rfl (by rw [pow_add, mul_right_comm, ht]; ring) h hβ' hrep
  exact ⟨β, hβ, tendsto_nhds_unique (Lands.iterate hM hd k) hβ', iterate_fixed_of_landing hM (p := 1) (m := 0) (by simp) hβ⟩

/-- The root `r₀` of the `1/3`-limb is not a Misiurewicz parameter: it is not an algebraic integer. -/
lemma root_iterate_ne (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) {k p : ℕ} (hp : 1 ≤ p) : (fc r₀)^[k + p] r₀ ≠ (fc r₀)^[k] r₀ := by
  intro h
  have h1 : IsIntegral ℤ r₀ := isIntegral_of_iterate_eq hp h
  have h2 : IsIntegral ℤ (starRingEnd ℂ r₀) := h1.map (starRingEnd ℂ).toIntAlgHom
  have h3 := h1.add h2
  rw [conj_eq_of_root hr, show r₀ + (-1 / 4 - r₀) = algebraMap ℚ ℂ (-1 / 4) by simp] at h3
  have h4 := isIntegral_algebraMap_iff.1 h3
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h4
  have h5 : ((4 * n : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by
    have : (n : ℚ) = -1 / 4 := hn
    push_cast; rw [this]; norm_num
  have : 4 * n = -1 := by exact_mod_cast h5
  omega

/-- The root `r₀` of the `1/3`-limb is not the landing point of a dyadic parameter ray. -/
lemma ne_root_of_dyadic (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t) :
    ¬ Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 r₀) := by
  intro h
  obtain ⟨β, -, e₁, e₂⟩ := iterate_of_dyadic (by rintro rfl; norm_num at hr) ht h
  exact root_iterate_ne hr (k := k) le_rfl (by rw [Function.iterate_succ_apply', e₁, e₂])

/-- **`M` is locally connected**, in the weak sense, **at the landing point of every dyadic parameter ray in `(1/7, 2/7)`**. -/
theorem locallyConnectedAt_dyadic {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t) (h1 : 1 / 7 < θ₀) (h2 : θ₀ < 2 / 7) :
    ∃ (c₀ : ℂ) (hM : c₀ ∈ MandelbrotSet), Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀) ∧
      MLC.Research.LocallyConnectedAtSet MandelbrotSet ⟨c₀, hM⟩ := by
  obtain ⟨r₀, hr, l₁, l₂⟩ := sevenths_land_together
  have B := nestBase_dyadic hr l₁ l₂ le_rfl le_rfl l₁ l₂ Subset.rfl ht h1 h2
  obtain ⟨J, y, H⟩ := B.exists_nest
  obtain ⟨c₀, hc₀⟩ := exists_paraRay_landing_of_per le_rfl B.per
  have hM := mem_mandelbrot_of_tendsto hc₀
  exact ⟨c₀, hM, hc₀, H.locallyConnectedAt hM hc₀ fun e => ne_root_of_dyadic hr ht (e ▸ hc₀)⟩

/-! ## The wake of `9/56`, `15/56` -/

/-- **The parameter rays `9/56`, `15/56` land together**, and in their wake `c` is on the side `(9/56, 15/56)`, off a finite set. -/
theorem exists_wake_C0 (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀))
    (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r₀)) :
    ∃ x₁ : ℂ, Tendsto (paraRay (9 / 56)) (𝓝[>] 1) (𝓝 x₁) ∧ Tendsto (paraRay (15 / 56)) (𝓝[>] 1) (𝓝 x₁) ∧
      wake (9 / 56) (15 / 56) x₁ ⊆ wake (1 / 7) (2 / 7) r₀ ∧
      (∀ c ∈ MandelbrotSet, c ∈ wake (9 / 56) (15 / 56) x₁ → c ∉ tailP 3 3 → SideIn (9 / 56) (15 / 56) (9 / 56) (15 / 56) c) := by
  have A : ChainAngles (9 / 56) (15 / 56) 2 1 3 :=
    ⟨by norm_num, by norm_num, by norm_num, ⟨9, by norm_num⟩, ⟨15, by norm_num⟩⟩
  have hT : ∀ c ∈ MandelbrotSet, c ∈ wake (1 / 7) (2 / 7) r₀ → ChainTop c (9 / 56) (15 / 56) 2 1 3 := by
    intro c hc hcW
    obtain ⟨⟨α, hα⟩, -⟩ := sideIn_sevenths_of_mem_wake hr h₁ h₂ hc hcW
    exact ⟨-α, α, tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc hα.land₁ 0), tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc hα.land₄ 0),
      tendsto_dynRay_add_int 1 (by norm_num) hα.land₂, tendsto_dynRay_add_int 2 (by norm_num) hα.land₁, hα.repelling₃⟩
  have hap : ∀ i, 1 ≤ i → i ≤ 2 → (2 : ℝ) ^ i * (15 / 56) < 9 / 56 + ((1 : ℤ) : ℝ) ∧ 15 / 56 + ((1 : ℤ) : ℝ) < 2 ^ i * (9 / 56) + 1 := by
    intro i h1 h2
    interval_cases i <;> norm_num
  have key : ∃ x₁ : ℂ, Tendsto (paraRay (9 / 56)) (𝓝[>] 1) (𝓝 x₁) ∧ Tendsto (paraRay (15 / 56)) (𝓝[>] 1) (𝓝 x₁) := by
    obtain ⟨y₁, hy₁⟩ := exists_paraRay_landing_of_per A.hq A.per₁
    obtain ⟨y₂, hy₂⟩ := exists_paraRay_landing_of_per A.hq A.per₂
    by_cases e₁ : y₁ = r₀
    · by_cases e₂ : y₂ = r₀
      · exact ⟨r₀, e₁ ▸ hy₁, e₂ ▸ hy₂⟩
      · exact ⟨y₂, paraRays_land_of_chain A (hT y₂ (mem_mandelbrot_of_tendsto hy₂)
          (mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hy₂ e₂)) (Or.inr rfl) hy₂
          fun i a b => ⟨1, by linarith [(hap i a b).1], (hap i a b).2⟩⟩
    · exact ⟨y₁, paraRays_land_of_chain A (hT y₁ (mem_mandelbrot_of_tendsto hy₁)
        (mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hy₁ e₁)) (Or.inl rfl) hy₁
        fun i a b => ⟨1, (hap i a b).1, by linarith [(hap i a b).2]⟩⟩
  obtain ⟨x₁, l₁, l₂⟩ := key
  have hsub := wake_subset_wake h₁ h₂ l₁ l₂ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨x₁, l₁, l₂, hsub, fun c hc hcW hcZ => (chain_of_wake A l₁ l₂ (fun c hc hcW => hT c hc (hsub hcW))
    (fun i a b => ⟨1, (hap i a b).1.le, (hap i a b).2.le⟩) c hc hcW hcZ).2.2.1⟩

/-- The ray `0` does not land at `α`: the rays `1/2`, `1/14` of `-α` would be in two sectors at `α`. -/
lemma SeventhsAt.not_zero (hc : c ∈ MandelbrotSet) (h : SeventhsAt c α) : ¬ Lands c 0 α := by
  intro h0
  have hψ := isInvBottcher_psiU hc
  have hne : -α ≠ α := fun e => h.ne_zero (self_eq_neg.1 e.symm)
  have e2 := tendsto_extRay_of_dynRay h.land₂
  have e4 := tendsto_extRay_of_dynRay h.land₄
  exact hψ.not_ptSide_opposite (by norm_num) (by norm_num) e2 e4
    (hψ.ptSide_of_landing (φ := 1 / 2) (by norm_num) e2 (by norm_num) (by norm_num)
      (tendsto_extRay_of_dynRay (tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h0 0))) hne)
    (hψ.ptSide_of_landing (φ := 15 / 14) (by norm_num) e4 (by norm_num) (by norm_num)
      (tendsto_extRay_of_dynRay (tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h.land₄ 0))) hne)

/-- The landing point `x₁` of `9/56` is not the landing point of a dyadic parameter ray. -/
lemma ne_x1_of_dyadic (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀))
    (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r₀)) {x₁ : ℂ} (l₁ : Tendsto (paraRay (9 / 56)) (𝓝[>] 1) (𝓝 x₁)) {θ₀ : ℝ} {k : ℕ}
    {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t) : ¬ Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 x₁) := by
  intro h
  by_cases e : x₁ = r₀
  · exact ne_root_of_dyadic hr ht (e ▸ h)
  have hM := mem_mandelbrot_of_tendsto h
  obtain ⟨⟨α, hα⟩, -⟩ := sideIn_sevenths_of_mem_wake hr h₁ h₂ hM
    (mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ l₁ e)
  have hq : x₁ ≠ 1 / 4 := by
    rintro rfl
    have := hα.fixed
    rw [fc_eq] at this
    have h2 : (α - 1 / 2) ^ 2 = 0 := by linear_combination this
    have h3 : α = 1 / 2 := by linear_combination pow_eq_zero_iff (two_ne_zero) |>.1 h2
    have h4 := hα.repelling
    rw [h3] at h4
    norm_num at h4
  obtain ⟨β, hβ, e₁, e₂⟩ := iterate_of_dyadic hq ht h
  have t3 : Lands x₁ (2 ^ 3 * (9 / 56)) α := tendsto_dynRay_add_int 1 (by norm_num) hα.land₂
  have hd := dynRay_lands_at_paraRay_landing (k := 3) (p := 3) (m := 9) (by norm_num) (by norm_num) l₁ t3 hα.repelling₃
  have e₃ : (fc x₁)^[3] x₁ = α := tendsto_nhds_unique (Lands.iterate hM hd 3) t3
  have hαβ : α = β := by
    have a1 : (fc x₁)^[k + 3] x₁ = α := by
      rw [Function.iterate_add_apply, e₃]; exact Function.iterate_fixed hα.fixed k
    have a2 : (fc x₁)^[3 + k] x₁ = β := by
      rw [Function.iterate_add_apply, e₁]; exact Function.iterate_fixed e₂ 3
    rw [← a1, ← a2, add_comm]
  exact hα.not_zero hM (hαβ ▸ hβ)

/-! ## The inner pairs -/

lemma falls_B (l : ℕ) : Falls (1 / 2) (3 * l + 1) (2 / 7 + 2 * starE l) ∧ Falls (1 / 2) (3 * l + 1) (4 / 7 - 2 * starE l) := by
  obtain ⟨h1, h2⟩ := falls_star l
  exact ⟨h1.half 0 (by push_cast; ring), h2.half 0 (by push_cast; ring)⟩

/-- **The inner pairs around a dyadic angle** in the wake of `9/56`, `15/56`: the images under `-1` of the pairs `B_l` of the star. -/
theorem nestInner_dyadic (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀))
    (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r₀)) {x₁ : ℂ} (hsub : wake (9 / 56) (15 / 56) x₁ ⊆ wake (1 / 7) (2 / 7) r₀)
    (hside : ∀ c ∈ MandelbrotSet, c ∈ wake (9 / 56) (15 / 56) x₁ → c ∉ tailP 3 3 → SideIn (9 / 56) (15 / 56) (9 / 56) (15 / 56) c)
    {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t) :
    NestInner θ₀ (3 / 14) (1 / 14) (9 / 56) (15 / 56) x₁ k 3 (fun l => 3 / 14 - 2 * starE l) (fun l => 1 / 14 - 2 * starE l)
      (fun l => 3 * l + 2) (tailP 3 3) := by
  have hE := fun l => starE_pos l
  have hE' := fun l => starE_le l
  -- the angles of the pairs, from those of `B_l`
  have e₁ : ∀ l, (2 : ℝ) ^ k * θ₀ - (3 / 14 - 2 * starE l) = (2 / 7 + 2 * starE l) + 1 / 2 + ((t - 1 : ℤ) : ℝ) := fun l => by
    rw [ht]; push_cast; ring
  have e₂ : ∀ l, (2 : ℝ) ^ k * θ₀ + (1 / 14 - 2 * starE l) = (4 / 7 - 2 * starE l) + 1 / 2 + ((t - 1 : ℤ) : ℝ) := fun l => by
    rw [ht]; push_cast; ring
  have shift : ∀ (l : ℕ) (x : ℝ), (2 : ℝ) ^ (3 * l + 2) * (x + 1 / 2 + ((t - 1 : ℤ) : ℝ)) =
      2 ^ (3 * l + 2) * x + ((2 ^ (3 * l + 1) + 2 ^ (3 * l + 2) * (t - 1) : ℤ) : ℝ) := fun l x => by
    rw [show 3 * l + 2 = (3 * l + 1) + 1 by ring, pow_succ]; push_cast; ring
  have per : ∀ (l : ℕ) (x : ℝ), Falls (1 / 2) (3 * l + 1) x → ∃ m : ℤ, (2 : ℝ) ^ 3 * (2 ^ (3 * l + 2) * (x + 1 / 2 + ((t - 1 : ℤ) : ℝ))) =
      2 ^ (3 * l + 2) * (x + 1 / 2 + ((t - 1 : ℤ) : ℝ)) + m := by
    intro l x hx
    obtain ⟨m, hm⟩ := hx.of_half.period
    refine ⟨m + 7 * (2 ^ (3 * l + 1) + 2 ^ (3 * l + 2) * (t - 1)), ?_⟩
    rw [shift, mul_add, hm]; push_cast; ring
  have hdata : ∀ c ∈ MandelbrotSet, c ∈ wake (9 / 56) (15 / 56) x₁ → (∃ α, SeventhsAt c α) ∧ SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c :=
    fun c hc hcW => sideIn_sevenths_of_mem_wake hr h₁ h₂ hc (hsub hcW)
  refine ⟨finite_tailP _ (by norm_num), fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_,
    fun c hc hcW l => ?_, fun c hc hcW l v hv => ?_, fun c hc hcW hcZ l => ?_, fun c hc hcW hcZ v hv₁ hv₂ x hxK hx => ?_⟩
  · linarith [hE' l]
  · linarith [hE l]
  · linarith [hE' l]
  · linarith [hE l]
  · rw [e₁]; exact per l _ (falls_B l).1
  · rw [e₂]; exact per l _ (falls_B l).2
  · obtain ⟨⟨α, hα⟩, -⟩ := hdata c hc hcW
    refine ⟨α, ?_, ?_, hα.repelling₃⟩
    · rw [e₁]; exact tendsto_dynRay_add_int _ (shift l _) ((falls_B l).1.of_half.tendsto hα)
    · rw [e₂]; exact tendsto_dynRay_add_int _ (shift l _) ((falls_B l).2.of_half.tendsto hα)
  · -- the landing points are different
    obtain ⟨⟨α, hα⟩, -⟩ := hdata c hc hcW
    have hvα : v = -α := tendsto_nhds_unique hv
      (tendsto_dynRay_add_int (t - 1) (by rw [ht]; push_cast; ring) (Lands.neg hc hα.land₂ 0))
    have key : ∀ x : ℝ, Falls (1 / 2) (3 * l + 1) x → ¬ Lands c (x + 1 / 2 + ((t - 1 : ℤ) : ℝ)) v := by
      intro x hx hl
      have hl' : Lands c (x + 1 / 2) v := tendsto_dynRay_add_int (-(t - 1)) (by push_cast; ring) hl
      have a1 := Lands.iterate hc hl' (3 * l + 1)
      have a2 := hx.tendsto_neg hc hα
      have e : (2 : ℝ) ^ (3 * l + 1) * (x + 1 / 2) = 2 ^ (3 * l + 1) * x + ((2 ^ (3 * l) : ℤ) : ℝ) := by
        rw [pow_succ]; push_cast; ring
      have a3 := tendsto_nhds_unique a1 (tendsto_dynRay_add_int _ e a2)
      rw [hvα, Function.iterate_succ_apply, fc_neg, hα.fixed, Function.iterate_fixed hα.fixed] at a3
      exact hα.ne_zero (self_eq_neg.1 a3)
    rw [e₁, e₂]
    exact ⟨key _ (falls_B l).1, key _ (falls_B l).2⟩
  · obtain ⟨⟨α, hα⟩, hS⟩ := hdata c hc hcW
    obtain ⟨u, v, w, D⟩ := star_land_of_sideIn hc hα hS (hside c hc hcW hcZ)
    refine ⟨-v l, ?_, ?_⟩
    · rw [e₁]; exact Lands.neg hc (tendsto_dynRay_of_extRay (D.b₁ l)) _
    · rw [e₂]; exact Lands.neg hc (tendsto_dynRay_of_extRay (D.b₂ l)) _
  · obtain ⟨⟨α, hα⟩, hS⟩ := hdata c hc hcW
    obtain ⟨u, v', w, D⟩ := star_land_of_sideIn hc hα hS (hside c hc hcW hcZ)
    have hψ := isInvBottcher_psiU hc
    have hvα : v = -α := tendsto_nhds_unique hv₁
      (tendsto_dynRay_add_int (t - 1) (by rw [ht]; push_cast; ring) (Lands.neg hc hα.land₂ 0))
    subst hvα
    by_contra hcon
    push Not at hcon
    -- `-x` is in the sector `(2/7, 4/7)` at `α`
    have hy : PtSide (psiU c) (2 / 7) (4 / 7) α (-x) := by
      have := PtSide.add_int (PtSide.neg hψ hc hx) (-t)
      rwa [neg_neg, show (2 : ℝ) ^ k * θ₀ - 3 / 14 + 1 / 2 + ((-t : ℤ) : ℝ) = 2 / 7 by rw [ht]; push_cast; ring,
        show (2 : ℝ) ^ k * θ₀ + 1 / 14 + 1 / 2 + ((-t : ℤ) : ℝ) = 4 / 7 by rw [ht]; push_cast; ring] at this
    have hy1 := PtSide.add_int hy 1
    have hyK : -x ∈ K c := by rw [← fc_mem_K_iff, fc_neg]; exact fc_mem_K_iff.2 hxK
    have l₂' := tendsto_extRay_add_int 1 D.l₂
    have l₄' := tendsto_extRay_add_int 1 D.l₄
    have e : -x = α := D.eq_of_star hα.repelling ⟨hyK, fun j => ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩⟩
    · exact PtSide.not_mem hy (Or.inl e)
    · have h0 := hE j
      have h1 := hE' j
      exact D.not_bothA hi (PtSide.mono hψ hc (by push_cast; linarith) (by push_cast; linarith) (by linarith) l₂' l₄'
        (tendsto_extRay_add_one (D.a₁ j)) hy1)
    · refine hcon j (-v' j) (by rw [e₁]; exact Lands.neg hc (tendsto_dynRay_of_extRay (D.b₁ j)) _) ?_
      have := PtSide.add_int (PtSide.neg hψ hc hi) (t - 1)
      rwa [neg_neg, ← e₁, ← e₂] at this
    · have h0 := hE j
      have h1 := hE' j
      exact D.not_bothC hi (PtSide.mono hψ hc (by linarith) (by linarith) (by linarith) D.l₂ D.l₄
        (tendsto_extRay_add_one (D.c₁ j)) hy)

/-- **Lemma T at the dyadic parameters.** Let `θ₀ = t/2^k` be a dyadic angle in `(9/56, 15/56)`. The parameter ray `θ₀` lands at a point
`c₀`, and every return budget has a realization in the parameter plane at `c₀`. -/
theorem nonempty_parameterRealization_dyadic {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = t) (h1 : 9 / 56 < θ₀)
    (h2 : θ₀ < 15 / 56) : ∃ c₀ : ℂ, Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀) ∧
      ∀ B : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ B) := by
  obtain ⟨r₀, hr, l₁, l₂⟩ := sevenths_land_together
  obtain ⟨x₁, m₁, m₂, hsub, hside⟩ := exists_wake_C0 hr l₁ l₂
  have B := nestBase_dyadic hr l₁ l₂ (by norm_num) (by norm_num) m₁ m₂ hsub ht h1 h2
  obtain ⟨J, y, H⟩ := B.exists_nest
  obtain ⟨c₀, hc₀⟩ := exists_paraRay_landing_of_per le_rfl B.per
  exact ⟨c₀, hc₀, fun b => H.nonempty_parameterRealization (nestInner_dyadic hr l₁ l₂ hsub hside ht) hc₀
    (fun e => ne_x1_of_dyadic hr l₁ l₂ m₁ ht (e ▸ hc₀)) b⟩

/-- The landing point of a parameter ray is on the boundary of `M`. -/
lemma mem_frontier_of_tendsto {θ : ℝ} {c₀ : ℂ} (h : Tendsto (paraRay θ) (𝓝[>] 1) (𝓝 c₀)) : c₀ ∈ frontier MandelbrotSet := by
  rw [frontier_eq_closure_inter_closure]
  refine ⟨subset_closure (mem_mandelbrot_of_tendsto h), mem_closure_of_tendsto h ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact paraRay_mem hs

/-- **Lemma T holds at infinitely many parameters of `∂M`**: the landing points of the rays `1/4 + 1/2^k`, `k ≥ 7`, are different, since
the critical value falls on the ray `0` after exactly `k` steps. -/
theorem infinite_setOf_parameterRealization : {c₀ : ℂ | c₀ ∈ frontier MandelbrotSet ∧
    ∀ B : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ B)}.Infinite := by
  have ht : ∀ n : ℕ, (2 : ℝ) ^ (n + 7) * (1 / 4 + 1 / 2 ^ (n + 7)) = ((2 ^ (n + 5) + 1 : ℤ) : ℝ) := fun n => by
    have : (0 : ℝ) < 2 ^ (n + 7) := by positivity
    rw [mul_add, mul_one_div_cancel this.ne', show n + 7 = (n + 5) + 2 by ring, pow_add]; push_cast; ring
  have hsmall : ∀ n : ℕ, 0 < (1 : ℝ) / 2 ^ (n + 7) ∧ (1 : ℝ) / 2 ^ (n + 7) ≤ 1 / 128 := fun n =>
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by
      calc (128 : ℝ) = 2 ^ 7 := by norm_num
        _ ≤ 2 ^ (n + 7) := pow_le_pow_right₀ (by norm_num) (by omega))⟩
  choose x hx hT using fun n : ℕ => nonempty_parameterRealization_dyadic (ht n) (by linarith [(hsmall n).1])
    (by linarith [(hsmall n).2])
  have key : ∀ m n, m < n → x m ≠ x n := by
    intro m n hmn e
    have hM := mem_mandelbrot_of_tendsto (hx n)
    have hq : x n ≠ 1 / 4 := by
      intro e'
      obtain ⟨r₀, hr, l₁, l₂⟩ := sevenths_land_together
      have h1 : Tendsto (paraRay 1) (𝓝[>] 1) (𝓝 (1 / 4)) := paraRay_one_lands
      refine not_mem_wake_of_tendsto_opposite l₁ l₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ h1 ?_
      rw [← e']
      exact mem_wake_of_tendsto l₁ l₂ (by norm_num) (by norm_num) ⟨by linarith [(hsmall n).1], by linarith [(hsmall n).2]⟩ (hx n)
        fun h => ne_root_of_dyadic hr (ht n) (h ▸ hx n)
    obtain ⟨β, hβ, e₁, e₂⟩ := iterate_of_dyadic hq (ht m) (e ▸ hx m)
    obtain ⟨β', hβ', hrep⟩ := exists_beta hM hq
    have hββ : β' = β := tendsto_nhds_unique hβ' hβ
    subst hββ
    -- one step before `n + 7` the ray is `1/2`, which lands at `-β`
    have hβn : Lands (x n) (2 ^ (n + 7) * (1 / 4 + 1 / 2 ^ (n + 7))) β' := tendsto_dynRay_add_int _ (by rw [ht]; ring) hβ
    have hd := dynRay_lands_at_paraRay_landing (p := 1) (m := 2 ^ (n + 5) + 1) le_rfl
      (by rw [pow_add _ (n + 7), mul_right_comm, ht]; ring) (hx n) hβn hrep
    have h1 := Lands.iterate hM hd (n + 6)
    have h2 : Lands (x n) (2 ^ (n + 6) * (1 / 4 + 1 / 2 ^ (n + 7))) (-β') := by
      refine tendsto_dynRay_add_int (2 ^ (n + 4)) ?_ (Lands.neg hM hβ 0)
      have := ht n
      rw [show n + 7 = (n + 6) + 1 by ring, pow_succ] at this ⊢
      push_cast at this ⊢
      rw [show n + 5 = (n + 4) + 1 by ring, pow_succ] at this
      linear_combination this / 2
    have h3 : (fc (x n))^[n + 6] (x n) = β' := by
      rw [show n + 6 = (n - m - 1) + (m + 7) by omega, Function.iterate_add_apply, e₁]
      exact Function.iterate_fixed e₂ _
    have h4 : β' = 0 := self_eq_neg.1 (h3.symm.trans (tendsto_nhds_unique h1 h2))
    rw [h4, (MLC.Foundations.Form.deriv_iterate_fc_eq_zero_iff (x n) 0 1).2 ⟨0, by norm_num, rfl⟩, norm_zero] at hrep
    linarith
  have hinj : Function.Injective x := fun m n e => by
    rcases lt_trichotomy m n with h | h | h
    · exact (key m n h e).elim
    · exact h
    · exact (key n m h e.symm).elim
  exact (infinite_range_of_injective hinj).mono (by rintro _ ⟨n, rfl⟩; exact ⟨mem_frontier_of_tendsto (hx n), hT n⟩)

end

end MLC.Quadratic
