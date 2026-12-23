import Mlc.Research.DyadicTips

/-!
# Lemma T at the parameters of `(9/56, 15/56)` that fall on the angle `1/3`

Let `2^k θ₀ ≡ 1/3` modulo `1`, `θ₀ ∈ (9/56, 15/56)`: the critical value falls on the cycle of period `2` of the rays `1/3`, `2/3`. The nest of
`RayNest` is taken with `p = 2` and the pair `(9/28, 11/28)` around `1/3`, which is mapped to the pair `(9/14, 11/14)` at `-α`; the inner
pairs are pull-backs of the pairs `-C_l` of the star at `α`.

* **`nonempty_parameterRealization_third`**: Lemma T holds at the landing points of these parameter rays, an infinite family.
* For `θ₀ = 1/6` this is `±i` (`nonempty_parameterRealization_sixth`): a second proof of Lemma T at `i` and `-i`.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {c α r₀ : ℂ}

/-- **The condition on the angles** for `2^k θ₀ = 1/3 + t` and the sector `(1/3 - 1/84, 1/3 + 5/84)`. -/
theorem third_apart {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = 1 / 3 + t) (h₁ : 9 / 56 < θ₀) (h₂ : θ₀ < 15 / 56) :
    ∃ J : ℕ, ∀ j ≥ J, ∀ i, 1 ≤ i → i ≤ k + 2 * j → ∃ m : ℤ,
      2 ^ i * (θ₀ + 5 / 84 / 2 ^ (k + 2 * j)) < θ₀ - 1 / 84 / 2 ^ (k + 2 * j) + m ∧
        θ₀ + 5 / 84 / 2 ^ (k + 2 * j) + m < 2 ^ i * (θ₀ - 1 / 84 / 2 ^ (k + 2 * j)) + 1 := by
  refine ⟨k + 2, fun j hj i hi1 hin => ?_⟩
  set n := k + 2 * j with hn
  set δ : ℝ := 1 / 2 ^ n with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 / 4 := by
    rw [hδ]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
  have ea : 1 / 84 / 2 ^ n = 1 / 84 * δ := by rw [hδ]; ring
  have eb : 5 / 84 / 2 ^ n = 5 / 84 * δ := by rw [hδ]; ring
  rw [ea, eb]
  by_cases hik : k ≤ i
  · -- the pairs around `1/3` and `2/3`
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hik
    have e : ∃ s : ℤ, (2 : ℝ) ^ (k + l) * θ₀ = 1 / 3 + s ∨ (2 : ℝ) ^ (k + l) * θ₀ = 2 / 3 + s := by
      clear hik hi1 hin
      induction l with
      | zero => exact ⟨t, Or.inl (by simpa using ht)⟩
      | succ l ih =>
        obtain ⟨s, hs | hs⟩ := ih
        · exact ⟨2 * s, Or.inr (by rw [← add_assoc, pow_succ]; push_cast; linear_combination 2 * hs)⟩
        · exact ⟨2 * s + 1, Or.inl (by rw [← add_assoc, pow_succ]; push_cast; linear_combination 2 * hs)⟩
    have h2 : (2 : ℝ) ^ (k + l) * δ ≤ 1 := by
      rw [hδ, mul_one_div, div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) hin
    have h3 : 0 < (2 : ℝ) ^ (k + l) * δ := by positivity
    obtain ⟨s, hs⟩ := e
    refine ⟨s + 1, ?_, ?_⟩
    · push_cast
      rcases hs with hs | hs <;> rw [mul_add, hs] <;> nlinarith
    · push_cast
      rcases hs with hs | hs <;> rw [mul_sub, hs] <;> nlinarith
  · -- the pairs around `2^i θ₀`
    push Not at hik
    set D : ℤ := 3 * 2 ^ k with hD
    have hDpos : 0 < D := by positivity
    have hDr : (D : ℝ) = 3 * 2 ^ k := by rw [hD]; push_cast; ring
    set A : ℤ := (2 ^ i - 1) * (3 * t + 1) with hA
    have hθ : θ₀ = ((3 * t + 1 : ℤ) : ℝ) / D := by
      rw [hDr, eq_div_iff (by positivity)]; push_cast; linear_combination 3 * ht
    have hmod : 0 < A % D := by
      refine lt_of_le_of_ne (Int.emod_nonneg _ hDpos.ne') fun h => ?_
      have h1 : D ∣ (2 ^ i - 1) * (3 * t + 1) := Int.dvd_of_emod_eq_zero h.symm
      have h1' : (2 : ℤ) ^ k ∣ (2 ^ i - 1) * (3 * t + 1) := (Dvd.intro_left 3 rfl).trans h1
      have h2 : IsCoprime ((2 : ℤ) ^ k) (2 ^ i - 1) := by
        refine IsCoprime.pow_left ?_
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        exact ⟨2 ^ i', -1, by ring⟩
      obtain ⟨s, hs⟩ := h2.dvd_of_dvd_mul_left h1'
      have h3 : 3 * θ₀ = s := by
        rw [hθ, hs, hDr]; push_cast; field_simp
      have h4 : ((0 : ℤ) : ℝ) < s := by rw [← h3]; push_cast; linarith
      have h5 : (s : ℝ) < ((1 : ℤ) : ℝ) := by rw [← h3]; push_cast; linarith
      have h4 := Int.cast_lt.1 h4
      have h5 := Int.cast_lt.1 h5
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
      rw [hDr, hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      calc (2 : ℝ) ^ i * (3 * 2 ^ k) ≤ 2 ^ i * (2 ^ 2 * 2 ^ k) := by gcongr; norm_num
        _ = 2 ^ (i + (2 + k)) := by rw [pow_add, pow_add]
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hi2 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hs : δ ≤ 2 ^ i * δ := by nlinarith
    have hP : 0 < (2 : ℝ) ^ i * δ := by positivity
    refine ⟨m, ?_, ?_⟩
    · have : (2 : ℝ) ^ i * (5 / 84 * δ) + 1 / 84 * δ < 2 ^ i * δ := by nlinarith
      rw [mul_add]; linarith
    · have : (2 : ℝ) ^ i * (1 / 84 * δ) + 5 / 84 * δ < 2 ^ i * δ := by nlinarith
      rw [mul_sub]; linarith

/-- The pair `(9/28, 11/28)` lands together at `v` with `f(v) = -α`. -/
lemma land_pair_third (hc : c ∈ MandelbrotSet) (hα : SeventhsAt c α) (hS : SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c) :
    ∃ v, Lands c (9 / 28) v ∧ Lands c (11 / 28) v ∧ fc c v = -α := by
  obtain ⟨w, h1, h2⟩ := sixth_pairs_land hc hS 1
  have e1 : sixthL 1 = 9 / 56 := by unfold sixthL; norm_num
  have e2 : sixthR 1 = 11 / 56 := by unfold sixthR; norm_num
  rw [e1] at h1
  rw [e2] at h2
  have d1 := tendsto_dynRay_double hc h1
  have d2 := tendsto_dynRay_double hc h2
  rw [show 2 * (9 / 56 : ℝ) = 9 / 28 by norm_num] at d1
  rw [show 2 * (11 / 56 : ℝ) = 11 / 28 by norm_num] at d2
  exact ⟨_, d1, d2, tendsto_nhds_unique (tendsto_dynRay_double hc d1)
    (tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc hα.land₁ 0))⟩

/-- The rays `1/3`, `2/3` land at a cycle of period dividing `2`, repelling, off the parabolic parameters `1/4`, `-3/4`. -/
lemma exists_third (hc : c ∈ MandelbrotSet) (h1 : c ≠ 1 / 4) (h2 : c ≠ -3 / 4) :
    ∃ z, Lands c (1 / 3) z ∧ (fc c)^[2] z = z ∧ 1 < ‖deriv ((fc c)^[2]) z‖ :=
  landing_repelling_of_not_parabolic hc (by norm_num : 1 ≤ 2) third_periodic (by
    rintro ⟨v, hfix, hd⟩
    rcases parabolic_two_cases hfix hd with ⟨e, -⟩ | e
    · exact h1 e
    · exact h2 e)

/-- The data of a nest around `θ₀`. -/
theorem nestBase_third (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀))
    (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r₀)) {x₁ : ℂ} (l₁ : Tendsto (paraRay (9 / 56)) (𝓝[>] 1) (𝓝 x₁))
    (l₂ : Tendsto (paraRay (15 / 56)) (𝓝[>] 1) (𝓝 x₁)) (hsub : wake (9 / 56) (15 / 56) x₁ ⊆ wake (1 / 7) (2 / 7) r₀) {θ₀ : ℝ}
    {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = 1 / 3 + t) (hθ₁ : 9 / 56 < θ₀) (hθ₂ : θ₀ < 15 / 56) :
    NestBase θ₀ (1 / 84) (5 / 84) (9 / 56) (15 / 56) x₁ k 2 2 3 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨3 * t + 1, by rw [ht]; push_cast; ring⟩,
    ⟨28 * t + 9, ?_⟩, ⟨28 * t + 11, ?_⟩, hθ₁, hθ₂, by norm_num, l₁, l₂, fun c hc hcW => ?_, third_apart ht hθ₁ hθ₂⟩
  · rw [ht]; push_cast; ring
  · rw [ht]; push_cast; ring
  have hcW := hsub hcW
  obtain ⟨⟨α, hα⟩, hS⟩ := sideIn_sevenths_of_mem_wake hr h₁ h₂ hc hcW
  have hopp : ∀ {φ : ℝ} {y : ℂ}, 2 / 7 < φ ∧ φ < 1 / 7 + 1 → Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 y) → c ≠ y := by
    rintro φ y hφ hy rfl
    exact not_mem_wake_of_tendsto_opposite h₁ h₂ (by norm_num) (by norm_num) hφ hy hcW
  obtain ⟨z, hz, hfz, hrep⟩ := exists_third hc (hopp ⟨by norm_num, by norm_num⟩ paraRay_one_lands)
    (hopp ⟨by norm_num, by norm_num⟩ paraRay_one_third_lands)
  obtain ⟨v, hv₁, hv₂, hfv⟩ := land_pair_third hc hα hS
  refine ⟨z, v, α, tendsto_dynRay_add_int t ht hz, hrep, ?_, ?_, ?_, ?_, hα.repelling₃, ?_⟩
  · exact tendsto_dynRay_add_int t (by rw [ht]; ring) hv₁
  · exact tendsto_dynRay_add_int t (by rw [ht]; ring) hv₂
  · exact tendsto_dynRay_add_int (4 * t + 1) (by rw [ht]; push_cast; ring) hα.land₂
  · exact tendsto_dynRay_add_int (4 * t + 1) (by rw [ht]; push_cast; ring) hα.land₄
  · intro e
    have e1 : fc c (fc c v) = v := e
    rw [hfv, fc_neg, hα.fixed] at e1
    rw [← e1, hα.fixed] at hfv
    exact hα.ne_zero (self_eq_neg.1 hfv)

/-- The ray `1/3` does not land at `α`. -/
lemma SeventhsAt.not_third (hc : c ∈ MandelbrotSet) (h : SeventhsAt c α) : ¬ Lands c (1 / 3) α := by
  intro h0
  have hψ := isInvBottcher_psiU hc
  have hne : -α ≠ α := fun e => h.ne_zero (self_eq_neg.1 e.symm)
  have h2 : Lands c (2 / 3) α := by
    have := tendsto_dynRay_double hc h0
    rwa [h.fixed, show 2 * (1 / 3 : ℝ) = 2 / 3 by norm_num] at this
  have e1 := tendsto_extRay_of_dynRay h.land₁
  have e2 := tendsto_extRay_of_dynRay h.land₂
  exact hψ.not_ptSide_opposite (by norm_num) (by norm_num) e1 e2
    (hψ.ptSide_of_landing (φ := 1 / 6) (by norm_num) e1 (by norm_num) (by norm_num)
      (tendsto_extRay_of_dynRay (tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h2 (-1)))) hne)
    (hψ.ptSide_of_landing (φ := 9 / 14) (by norm_num) e2 (by norm_num) (by norm_num)
      (tendsto_extRay_of_dynRay (tendsto_dynRay_add_int 0 (by norm_num) (Lands.neg hc h.land₁ 0))) hne)

lemma falls_C (l : ℕ) : Falls (1 / 2) (3 * l + 2) (1 / 7 + starE l) ∧ Falls (1 / 2) (3 * l + 2) (2 / 7 - starE l) := by
  obtain ⟨h1, h2⟩ := falls_B l
  exact ⟨h1.half 0 (by push_cast; ring), h2.half 0 (by push_cast; ring)⟩

/-- A ray `y` with `2y ≡ x + 1/2`, `x` an angle of the star. -/
lemma falls_third {l : ℕ} {x : ℝ} (hx : Falls (1 / 2) (3 * l + 2) x) : Falls 0 (3 * l + 4) (x / 2 + 1 / 4) := by
  obtain ⟨i, hi⟩ := hx.of_half
  have h : Falls 0 (3 * l + 2 + 1) (x + 1 / 2) := by
    refine ⟨i + 2 ^ (3 * l + 2), ?_⟩
    have e : (2 : ℝ) ^ (3 * l + 2 + 1) * (x + 1 / 2) = 2 ^ (3 * l + 2 + 1) * x + 2 ^ (3 * l + 2) := by rw [pow_succ]; ring
    rw [e]; push_cast
    rcases hi with hi | hi | hi
    · exact Or.inl (by rw [hi]; ring)
    · exact Or.inr (Or.inl (by rw [hi]; ring))
    · exact Or.inr (Or.inr (by rw [hi]; ring))
  exact h.half 0 (by push_cast; ring)

lemma Falls.add_int {N : ℕ} {x : ℝ} (hx : Falls 0 N x) (t : ℤ) : Falls 0 N (x + t) := by
  obtain ⟨i, hi⟩ := hx
  refine ⟨i + 2 ^ N * t, ?_⟩
  rw [mul_add]; push_cast
  rcases hi with hi | hi | hi
  · exact Or.inl (by rw [hi]; ring)
  · exact Or.inr (Or.inl (by rw [hi]; ring))
  · exact Or.inr (Or.inr (by rw [hi]; ring))

/-- **The inner pairs**: the pull-backs `(9/28 + e_l/2, 11/28 - e_l/2)` of the pairs `-C_l`. -/
theorem nestInner_third (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀))
    (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r₀)) {x₁ : ℂ} (hsub : wake (9 / 56) (15 / 56) x₁ ⊆ wake (1 / 7) (2 / 7) r₀)
    (hside : ∀ c ∈ MandelbrotSet, c ∈ wake (9 / 56) (15 / 56) x₁ → c ∉ tailP 3 3 → SideIn (9 / 56) (15 / 56) (9 / 56) (15 / 56) c)
    {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = 1 / 3 + t) :
    NestInner θ₀ (1 / 84) (5 / 84) (9 / 56) (15 / 56) x₁ k 3 (fun l => 1 / 84 - starE l / 2) (fun l => 5 / 84 - starE l / 2)
      (fun l => 3 * l + 4) (tailP 3 3) := by
  have hE := starE_pos
  have hE' := starE_le
  have e₁ : ∀ l, (2 : ℝ) ^ k * θ₀ - (1 / 84 - starE l / 2) = (1 / 7 + starE l) / 2 + 1 / 4 + t := fun l => by rw [ht]; ring
  have e₂ : ∀ l, (2 : ℝ) ^ k * θ₀ + (5 / 84 - starE l / 2) = (2 / 7 - starE l) / 2 + 1 / 4 + t := fun l => by rw [ht]; ring
  have F₁ : ∀ l, Falls 0 (3 * l + 4) ((2 : ℝ) ^ k * θ₀ - (1 / 84 - starE l / 2)) := fun l => by
    rw [e₁]; exact (falls_third (falls_C l).1).add_int t
  have F₂ : ∀ l, Falls 0 (3 * l + 4) ((2 : ℝ) ^ k * θ₀ + (5 / 84 - starE l / 2)) := fun l => by
    rw [e₂]; exact (falls_third (falls_C l).2).add_int t
  have hdata : ∀ c ∈ MandelbrotSet, c ∈ wake (9 / 56) (15 / 56) x₁ → (∃ α, SeventhsAt c α) ∧ SideIn (1 / 7) (2 / 7) (1 / 7) (2 / 7) c :=
    fun c hc hcW => sideIn_sevenths_of_mem_wake hr h₁ h₂ hc (hsub hcW)
  -- the pull-backs land together, at a preimage of `-w_l`
  have hland : ∀ c ∈ MandelbrotSet, c ∈ wake (9 / 56) (15 / 56) x₁ → c ∉ tailP 3 3 → ∀ α (hα : SeventhsAt c α) (u v w : ℕ → ℂ)
      (D : StarData c (psiU c) u v w α), ∀ l, ∃ q, Lands c ((1 / 7 + starE l) / 2 + 1 / 4) q ∧
        Lands c ((2 / 7 - starE l) / 2 + 1 / 4) q ∧ fc c q = -w l := by
    intro c hc hcW hcZ α hα u v w D l
    have hS1 := (hdata c hc hcW).2.add_int 1
    have g1 := Lands.neg hc (tendsto_dynRay_of_extRay (D.c₁ l)) 0
    have g2 := Lands.neg hc (tendsto_dynRay_of_extRay (D.c₂ l)) 0
    have h0 := hE l
    have h1 := hE' l
    obtain ⟨q, q1, q2⟩ := land_of_double hc (by linarith) (falls_third (falls_C l).1) (falls_third (falls_C l).2)
      (hS1.mono hc (by push_cast; linarith) (by push_cast; linarith) (by linarith) (w' := -w l)
        (tendsto_dynRay_add_int 0 (by push_cast; ring) g2) (tendsto_dynRay_add_int 1 (by push_cast; ring) g1))
    exact ⟨q, q1, q2, tendsto_nhds_unique (tendsto_dynRay_double hc q1) (tendsto_dynRay_add_int 0 (by push_cast; ring) g1)⟩
  refine ⟨finite_tailP _ (by norm_num), fun l => ?_, fun l => ?_, fun l => ?_, fun l => ?_, fun l => (F₁ l).period,
    fun l => (F₂ l).period, fun c hc hcW l => ?_, fun c hc hcW l v hv => ?_, fun c hc hcW hcZ l => ?_,
    fun c hc hcW hcZ v hv₁ hv₂ x hxK hx => ?_⟩
  · linarith [hE' l]
  · linarith [hE l]
  · linarith [hE' l]
  · linarith [hE l]
  · obtain ⟨⟨α, hα⟩, -⟩ := hdata c hc hcW
    exact ⟨α, (F₁ l).tendsto hα, (F₂ l).tendsto hα, hα.repelling₃⟩
  · -- the landing points are different
    obtain ⟨⟨α, hα⟩, hS⟩ := hdata c hc hcW
    obtain ⟨v', hv₁', -, hfv⟩ := land_pair_third hc hα hS
    have hvv : v = v' := tendsto_nhds_unique hv (tendsto_dynRay_add_int t (by rw [ht]; ring) hv₁')
    subst hvv
    have key : ∀ x : ℝ, Falls (1 / 2) (3 * l + 2) x → ¬ Lands c (x / 2 + 1 / 4 + t) v := by
      intro x hx hl
      have a1 := tendsto_dynRay_double hc hl
      rw [hfv] at a1
      have a2 := Lands.neg hc a1 (-1 - 2 * t)
      rw [neg_neg] at a2
      have a3 : Lands c x α := tendsto_dynRay_add_int 0 (by push_cast; ring) a2
      have a4 := tendsto_nhds_unique (Lands.iterate hc a3 (3 * l + 2)) (hx.tendsto_neg hc hα)
      rw [Function.iterate_fixed hα.fixed] at a4
      exact hα.ne_zero (self_eq_neg.1 a4)
    rw [e₁, e₂]
    exact ⟨key _ (falls_C l).1, key _ (falls_C l).2⟩
  · obtain ⟨⟨α, hα⟩, hS⟩ := hdata c hc hcW
    obtain ⟨u, v, w, D⟩ := star_land_of_sideIn hc hα hS (hside c hc hcW hcZ)
    obtain ⟨q, q1, q2, -⟩ := hland c hc hcW hcZ α hα u v w D l
    exact ⟨q, tendsto_dynRay_add_int t (e₁ l) q1, tendsto_dynRay_add_int t (e₂ l) q2⟩
  · obtain ⟨⟨α, hα⟩, hS⟩ := hdata c hc hcW
    obtain ⟨u, v', w, D⟩ := star_land_of_sideIn hc hα hS (hside c hc hcW hcZ)
    obtain ⟨v₀, hv₁', hv₂', hfv⟩ := land_pair_third hc hα hS
    have hψ := isInvBottcher_psiU hc
    have hvv : v = v₀ := tendsto_nhds_unique hv₁ (tendsto_dynRay_add_int t (by rw [ht]; ring) hv₁')
    subst hvv
    have o₁ := tendsto_extRay_of_dynRay hv₁'
    have o₂ := tendsto_extRay_of_dynRay hv₂'
    -- `x` is inside the pair `(9/28, 11/28)`, and `-f(x)` is inside `(1/7, 2/7)`
    have hx0 : PtSide (psiU c) (9 / 28) (11 / 28) v x := by
      have := PtSide.add_int hx (-t)
      rwa [show (2 : ℝ) ^ k * θ₀ - 1 / 84 + ((-t : ℤ) : ℝ) = 9 / 28 by rw [ht]; push_cast; ring,
        show (2 : ℝ) ^ k * θ₀ + 5 / 84 + ((-t : ℤ) : ℝ) = 11 / 28 by rw [ht]; push_cast; ring] at this
    have hy : PtSide (psiU c) (1 / 7) (2 / 7) α (-fc c x) := by
      have := PtSide.add_int (PtSide.neg hψ hc (PtSide.map_fc hψ hc (by norm_num) o₁ o₂ hx0)) (-1)
      rwa [hfv, neg_neg, show 2 * (9 / 28 : ℝ) + 1 / 2 + ((-1 : ℤ) : ℝ) = 1 / 7 by norm_num,
        show 2 * (11 / 28 : ℝ) + 1 / 2 + ((-1 : ℤ) : ℝ) = 2 / 7 by norm_num] at this
    have hyK : -fc c x ∈ K c := by
      rw [← fc_mem_K_iff, fc_neg]; exact fc_mem_K_iff.2 (fc_mem_K_iff.2 hxK)
    have hy1 := PtSide.add_int hy 1
    have l₁' := tendsto_extRay_add_int 1 D.l₁
    have l₂' := tendsto_extRay_add_int 1 D.l₂
    by_contra hcon
    push Not at hcon
    have e : -fc c x = α := D.eq_of_star hα.repelling ⟨hyK, fun j => ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩⟩
    · exact PtSide.not_mem hy (Or.inl e)
    · have h0 := hE j
      have h1 := hE' j
      exact D.not_bothA hi (PtSide.mono hψ hc (by push_cast; linarith) (by push_cast; linarith) (by linarith) l₁' l₂'
        (tendsto_extRay_add_one (D.a₁ j)) hy1)
    · have h0 := hE j
      have h1 := hE' j
      exact D.not_bothB hi (PtSide.mono hψ hc (by push_cast; linarith) (by push_cast; linarith) (by linarith) l₁' l₂'
        (tendsto_extRay_add_one (D.b₁ j)) hy1)
    · -- pull back
      have h0 := hE j
      have h1 := hE' j
      obtain ⟨q, q1, q2, hfq⟩ := hland c hc hcW hcZ α hα u v' w D j
      have d1 := tendsto_extRay_of_dynRay q1
      have d2 := tendsto_extRay_of_dynRay q2
      have hi' : PtSide (psiU c) (1 / 7 + starE j) (2 / 7 - starE j) (w j) (-fc c x) := hi
      have hn := PtSide.neg hψ hc hi'
      rw [neg_neg, ← hfq, show 1 / 7 + starE j + 1 / 2 = 2 * ((1 / 7 + starE j) / 2 + 1 / 4) by ring,
        show 2 / 7 - starE j + 1 / 2 = 2 * ((2 / 7 - starE j) / 2 + 1 / 4) by ring] at hn
      obtain ⟨x', hx', hxx⟩ : fc c x ∈ fc c '' {p | PtSide (psiU c) ((1 / 7 + starE j) / 2 + 1 / 4) ((2 / 7 - starE j) / 2 + 1 / 4) q p} := by
        rw [image_fc_ptSide hψ hc (by linarith) (by linarith) d1 d2]; exact hn
      have hxo : PtSide (psiU c) (9 / 28) (11 / 28) v x' :=
        PtSide.mono hψ hc (by linarith) (by linarith) (by norm_num) d1 d2 o₂ hx'
      have exx : x' = x := injOn_fc_ptSide hψ hc (by norm_num) o₁ o₂ hxo hx0 hxx
      subst exx
      refine hcon j q (tendsto_dynRay_add_int t (e₁ j) q1) ?_
      have := PtSide.add_int hx' t
      rwa [← e₁, ← e₂] at this

/-- `c₀ ≠ x₁`: the critical value of `f_{x₁}` falls on `α`. -/
lemma ne_x1_of_third (hr : 16 * r₀ ^ 2 + 4 * r₀ + 7 = 0) (h₁ : Tendsto (paraRay (1 / 7)) (𝓝[>] 1) (𝓝 r₀))
    (h₂ : Tendsto (paraRay (2 / 7)) (𝓝[>] 1) (𝓝 r₀)) {x₁ : ℂ} (l₁ : Tendsto (paraRay (9 / 56)) (𝓝[>] 1) (𝓝 x₁))
    (hx : x₁ ≠ r₀) {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = 1 / 3 + t) : ¬ Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 x₁) := by
  intro h
  have hM := mem_mandelbrot_of_tendsto h
  have hW := mem_wake_of_tendsto h₁ h₂ (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ l₁ hx
  obtain ⟨⟨α, hα⟩, -⟩ := sideIn_sevenths_of_mem_wake hr h₁ h₂ hM hW
  have hopp : ∀ {φ : ℝ} {y : ℂ}, 2 / 7 < φ ∧ φ < 1 / 7 + 1 → Tendsto (paraRay φ) (𝓝[>] 1) (𝓝 y) → x₁ ≠ y := by
    rintro φ y hφ hy rfl
    exact not_mem_wake_of_tendsto_opposite h₁ h₂ (by norm_num) (by norm_num) hφ hy hW
  obtain ⟨z, hz, hfz, hrep⟩ := exists_third hM (hopp ⟨by norm_num, by norm_num⟩ paraRay_one_lands)
    (hopp ⟨by norm_num, by norm_num⟩ paraRay_one_third_lands)
  have hz' : Lands x₁ (2 ^ k * θ₀) z := tendsto_dynRay_add_int t ht hz
  have hd := dynRay_lands_at_paraRay_landing (p := 2) (m := 3 * t + 1) (by norm_num)
    (by rw [pow_add, mul_right_comm, ht]; push_cast; ring) h hz' hrep
  have e₁ : (fc x₁)^[k] x₁ = z := tendsto_nhds_unique (Lands.iterate hM hd k) hz'
  have t3 : Lands x₁ (2 ^ 3 * (9 / 56)) α := tendsto_dynRay_add_int 1 (by norm_num) hα.land₂
  have hd3 := dynRay_lands_at_paraRay_landing (k := 3) (p := 3) (m := 9) (by norm_num) (by norm_num) l₁ t3 hα.repelling₃
  have e₃ : (fc x₁)^[3] x₁ = α := tendsto_nhds_unique (Lands.iterate hM hd3 3) t3
  -- the cycle of `z` contains `α`, so `z = α`
  have a1 : (fc x₁)^[k + 4] x₁ = α := by
    rw [show k + 4 = (k + 1) + 3 by ring, Function.iterate_add_apply, e₃]; exact Function.iterate_fixed hα.fixed _
  have a2 : (fc x₁)^[4 + k] x₁ = z := by
    rw [Function.iterate_add_apply, e₁, show 4 = 2 * 2 by norm_num, Function.iterate_mul]; exact Function.iterate_fixed hfz 2
  have hαz : α = z := by rw [← a1, ← a2, add_comm]
  exact hα.not_third hM (hαz ▸ hz)

/-- **Lemma T at the parameters that fall on `1/3`.** Let `2^k θ₀ = 1/3 + t`, `θ₀ ∈ (9/56, 15/56)`. The parameter ray `θ₀` lands at a
point `c₀`, and every return budget has a realization in the parameter plane at `c₀`. -/
theorem nonempty_parameterRealization_third {θ₀ : ℝ} {k : ℕ} {t : ℤ} (ht : (2 : ℝ) ^ k * θ₀ = 1 / 3 + t) (h1 : 9 / 56 < θ₀)
    (h2 : θ₀ < 15 / 56) : ∃ c₀ : ℂ, Tendsto (paraRay θ₀) (𝓝[>] 1) (𝓝 c₀) ∧
      ∀ B : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet c₀ B) := by
  obtain ⟨r₀, hr, l₁, l₂⟩ := sevenths_land_together
  obtain ⟨x₁, m₁, m₂, hsub, hside⟩ := exists_wake_C0 hr l₁ l₂
  have B := nestBase_third hr l₁ l₂ m₁ m₂ hsub ht h1 h2
  obtain ⟨J, y, H⟩ := B.exists_nest
  obtain ⟨c₀, hc₀⟩ := exists_paraRay_landing_of_per B.hp B.per
  refine ⟨c₀, hc₀, fun b => H.nonempty_parameterRealization (nestInner_third hr l₁ l₂ hsub hside ht) hc₀ (fun e => ?_) b⟩
  by_cases hx : x₁ = r₀
  · rw [e, hx] at hc₀
    have hM := mem_mandelbrot_of_tendsto hc₀
    obtain ⟨z, hz, hfz, hrep⟩ := exists_third hM (by rintro rfl; norm_num at hr) (by rintro rfl; norm_num at hr)
    have hz' : Lands r₀ (2 ^ k * θ₀) z := tendsto_dynRay_add_int t ht hz
    have hd := dynRay_lands_at_paraRay_landing (p := 2) (m := 3 * t + 1) (by norm_num)
      (by rw [pow_add, mul_right_comm, ht]; push_cast; ring) hc₀ hz' hrep
    have e₁ : (fc r₀)^[k] r₀ = z := tendsto_nhds_unique (Lands.iterate hM hd k) hz'
    exact root_iterate_ne hr (k := k) (p := 2) (by norm_num) (by rw [add_comm, Function.iterate_add_apply, e₁, hfz])
  · exact ne_x1_of_third hr l₁ l₂ m₁ hx ht (e ▸ hc₀)

/-- Lemma T at the landing point `±i` of the ray `1/6` again, from the general theorem. -/
theorem nonempty_parameterRealization_sixth : ∃ s : ℂ, (s = I ∨ s = -I) ∧
    ∀ B : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet s B) := by
  obtain ⟨r₀, hr, l₁, l₂⟩ := sevenths_land_together
  obtain ⟨s, hs, hl, -⟩ := exists_sixth_landing hr l₁ l₂
  obtain ⟨c₀, hc₀, h⟩ := nonempty_parameterRealization_third (θ₀ := 1 / 6) (k := 1) (t := 0) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨s, hs, by rw [tendsto_nhds_unique hl hc₀]; exact h⟩

end

end MLC.Quadratic
