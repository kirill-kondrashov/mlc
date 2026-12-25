import Mlc.Research.RealRaySystem

/-!
# A renormalizable parameter that satisfies the hypotheses of the theorem for rays at repelling cycles

Let `x` be the real parameter near `-1.7903` with `f⁶(0) = -f³(0)`: the tip of the copy of `M` of period `3`. The interval `[-w, w]`, `w = f³(0)`, is
mapped into itself by `f³`, and it is disjoint from its first two images (`ThreeIntervals`, `ThreeTip.renormalization`); so `x` is renormalizable with the period `3`.

* **`ThreeCycle.lands`**: at a real repelling cycle `q₁ < 0 < q₂, q₃` of period `3` the rays `±4/9`, `±1/9`, `±2/9` land. If `u ∈ (0, 1/2)` is an angle at
  `q₃`, the signs of the cycle give the angle `2 - 8u ∈ (0, 1/2)` at `q₃`; so `u = 2/9`, since the map `u ↦ 2 - 8u` expands.
* `ThreeCycle.realSystem`: the system of the six rays `k/9`.
* `ThreeTip`, `exists_threeTip`, **`ThreeTip.parameterRealization`**: Lemma T at `x` from the puzzle of these rays, without straightening.
* **`ThreeIntervals.not_yoccozParam`**: such an `x` does not satisfy the hypotheses of the theorem of Yoccoz for the rays at a fixed point: `f³(0)` is in all the
  critical pieces. So the theorem for rays at repelling cycles says more.

Step R7 of `docs/plans/finitely_renormalizable.md`. That Lemma T holds at this `x` was known: it is a Misiurewicz parameter.
-/

open Complex Filter Topology Set Metric
open scoped Real ComplexConjugate

namespace MLC.Quadratic

noncomputable section

variable {x q₁ q₂ q₃ : ℝ}

/-! ## The rays at a real cycle of period `3` -/

/-- A real repelling cycle of period `3` with `q₁ < 0 < q₂, q₃`. -/
structure ThreeCycle (x q₁ q₂ q₃ : ℝ) : Prop where
  mem : (x : ℂ) ∈ MandelbrotSet
  e₁ : q₁ ^ 2 + x = q₂
  e₂ : q₂ ^ 2 + x = q₃
  e₃ : q₃ ^ 2 + x = q₁
  n₁ : q₁ < 0
  p₂ : 0 < q₂
  p₃ : 0 < q₃
  rep : 1 < 8 * (-q₁ * q₂ * q₃)

/-- The derivative of `f⁶` at a real point of a cycle of period `3`. -/
lemma norm_deriv_six {a b c : ℝ} (h1 : a ^ 2 + x = b) (h2 : b ^ 2 + x = c) (h3 : c ^ 2 + x = a) :
    ‖deriv ((fc (x : ℂ))^[6]) (a : ℂ)‖ = (8 * |a * b * c|) ^ 2 := by
  have g1 : fc (x : ℂ) (a : ℂ) = b := by rw [fc_eq, ← h1]; push_cast; ring
  have g2 : fc (x : ℂ) (b : ℂ) = c := by rw [fc_eq, ← h2]; push_cast; ring
  have g3 : fc (x : ℂ) (c : ℂ) = a := by rw [fc_eq, ← h3]; push_cast; ring
  have hd : ∀ (n : ℕ) (z : ℂ), deriv ((fc (x : ℂ))^[n + 1]) z = deriv ((fc (x : ℂ))^[n]) (fc (x : ℂ) z) * (2 * z) := fun n z => by
    have h4 : HasDerivAt (fc (x : ℂ)) (2 * z) z := by
      have : HasDerivAt (fun z : ℂ => z ^ 2 + (x : ℂ)) (2 * z) z := by simpa using (hasDerivAt_pow 2 z).add_const (x : ℂ)
      exact this
    have h5 : DifferentiableAt ℂ ((fc (x : ℂ))^[n]) (fc (x : ℂ) z) := (differentiable_fc (x : ℂ)).iterate n _
    rw [Function.iterate_succ]
    exact (h5.hasDerivAt.comp z h4).deriv
  have h0 : deriv ((fc (x : ℂ))^[6]) (a : ℂ) = (((8 * (a * b * c)) ^ 2 : ℝ) : ℂ) := by
    rw [hd 5, g1, hd 4, g2, hd 3, g3, hd 2, g1, hd 1, g2, hd 0, g3]
    simp only [Function.iterate_zero, deriv_id']
    push_cast; ring
  rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_mul]; norm_num

namespace ThreeCycle

lemma three (h : ThreeCycle x q₁ q₂ q₃) : (fc (x : ℂ))^[3] (q₃ : ℂ) = q₃ := by
  show fc (x : ℂ) (fc (x : ℂ) (fc (x : ℂ) q₃)) = _
  have e₁ : (q₁ : ℂ) ^ 2 + x = q₂ := by exact_mod_cast h.e₁
  have e₂ : (q₂ : ℂ) ^ 2 + x = q₃ := by exact_mod_cast h.e₂
  have e₃ : (q₃ : ℂ) ^ 2 + x = q₁ := by exact_mod_cast h.e₃
  rw [fc_eq, fc_eq, fc_eq, e₃, e₁, e₂]

lemma next {a b φ : ℝ} (hM : (x : ℂ) ∈ MandelbrotSet) (hb : a ^ 2 + x = b) (hl : Lands (x : ℂ) φ a) : Lands (x : ℂ) (2 * φ) b := by
  have := hl.iterate hM 1
  rwa [pow_one, Function.iterate_one, fc_eq, show (a : ℂ) ^ 2 + x = b by exact_mod_cast hb] at this

/-- The angle of a ray at a point whose image is not fixed is not in `½ℤ`. -/
lemma sin_ne {a b c φ : ℝ} (hM : (x : ℂ) ∈ MandelbrotSet) (hb : a ^ 2 + x = b) (hc : b ^ 2 + x = c) (hbc : b ≠ c) (hl : Lands (x : ℂ) φ a) :
    Real.sin (2 * π * φ) ≠ 0 := by
  intro h0
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 h0
  have e : 2 * φ = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have h1 := next hM hb hl
  have h2 := next hM hc h1
  rw [e] at h1 h2
  have h3 := h1.add_int (-k)
  have h4 := h2.add_int (-(2 * k))
  rw [show (k : ℝ) + ((-k : ℤ) : ℝ) = 0 by push_cast; ring] at h3
  rw [show 2 * (k : ℝ) + ((-(2 * k) : ℤ) : ℝ) = 0 by push_cast; ring] at h4
  exact hbc (Complex.ofReal_injective (tendsto_nhds_unique h3 h4))

lemma ne_12 (h : ThreeCycle x q₁ q₂ q₃) : q₁ ≠ q₂ := (h.n₁.trans h.p₂).ne

lemma ne_31 (h : ThreeCycle x q₁ q₂ q₃) : q₃ ≠ q₁ := (h.n₁.trans h.p₃).ne'

lemma ne_23 (h : ThreeCycle x q₁ q₂ q₃) : q₂ ≠ q₃ := fun e => h.ne_31 (by rw [← h.e₂, ← h.e₃, e])

/-- **One turn of the cycle.** -/
lemma turn (h : ThreeCycle x q₁ q₂ q₃) {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) (hl : Lands (x : ℂ) u q₃) :
    0 < 2 - 8 * u ∧ 2 - 8 * u < 1 / 2 ∧ Lands (x : ℂ) (2 - 8 * u) q₃ := by
  have hM := h.mem
  have l1 := next hM h.e₃ hl
  have l2 := next hM h.e₁ l1
  have l3 := next hM h.e₂ l2
  have s0 := sin_ne hM h.e₃ h.e₁ h.ne_12 hl
  have s1 := sin_ne hM h.e₁ h.e₂ h.ne_23 l1
  have s2 := sin_ne hM h.e₂ h.e₃ h.ne_31 l2
  have s3 := sin_ne hM h.e₃ h.e₁ h.ne_12 l3
  have t0 := pos_of_mul_pos_right (hl.im_sign hM h.p₃.ne' s0 s1) h.p₃.le
  have t1 : Real.sin (2 * π * (2 * u)) * Real.sin (2 * π * (2 * (2 * u))) < 0 := by
    have := l1.im_sign hM h.n₁.ne s1 s2
    by_contra hcon
    nlinarith [mul_nonneg (neg_nonneg.2 h.n₁.le) (not_lt.1 hcon)]
  have t2 := pos_of_mul_pos_right (l2.im_sign hM h.p₂.ne' s2 s3) h.p₂.le
  have hp := Real.pi_pos
  -- the signs of the sines
  have hpos : ∀ v : ℝ, 0 ≤ v → v ≤ 1 / 2 → 0 ≤ Real.sin (2 * π * v) := fun v a b =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have hneg : ∀ v : ℝ, 1 / 2 ≤ v → v ≤ 1 → Real.sin (2 * π * v) ≤ 0 := fun v a b => by
    have := hpos (v - 1 / 2) (by linarith) (by linarith)
    rw [show 2 * π * (v - 1 / 2) = 2 * π * v - π by ring, Real.sin_sub_pi] at this
    linarith
  have hshift : ∀ v : ℝ, Real.sin (2 * π * (v - 1)) = Real.sin (2 * π * v) := fun v => by
    rw [show 2 * π * (v - 1) = 2 * π * v - 2 * π by ring, Real.sin_sub_two_pi]
  have a0 := hpos u h0.le h1.le
  have b1 : 2 * u < 1 / 2 := by
    by_contra hcon
    exact absurd t0 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos a0 (hneg _ (not_lt.1 hcon) (by linarith))))
  have a1 := hpos (2 * u) (by linarith) b1.le
  have b2 : 1 / 2 < 2 * (2 * u) := by
    by_contra hcon
    exact absurd t1 (not_lt.2 (mul_nonneg a1 (hpos _ (by linarith) (not_lt.1 hcon))))
  have a2 := hneg (2 * (2 * u)) b2.le (by linarith)
  have b3 : 3 / 2 < 2 * (2 * (2 * u)) := by
    by_contra hcon
    have := hpos (2 * (2 * (2 * u)) - 1) (by linarith) (by linarith [not_lt.1 hcon])
    rw [hshift] at this
    exact absurd t2 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg a2 this))
  refine ⟨by linarith, by linarith, ?_⟩
  have := (l3.conj_real hM).add_int 2
  rwa [show -(2 * (2 * (2 * u))) + ((2 : ℤ) : ℝ) = 2 - 8 * u by push_cast; ring] at this

/-- **The ray `2/9` lands at `q₃`.** -/
theorem lands (h : ThreeCycle x q₁ q₂ q₃) : Lands (x : ℂ) (2 / 9) q₃ := by
  have hM := h.mem
  have hrep : 1 < ‖deriv ((fc (x : ℂ))^[6]) (q₃ : ℂ)‖ := by
    rw [norm_deriv_six h.e₃ h.e₁ h.e₂]
    refine one_lt_pow₀ (h.rep.trans_le ?_) two_ne_zero
    have := neg_abs_le (q₃ * q₁ * q₂)
    nlinarith
  have hper : (fc (x : ℂ))^[6] (q₃ : ℂ) = q₃ := by
    rw [show 6 = 3 + 3 from rfl, Function.iterate_add_apply, h.three, h.three]
  obtain ⟨φ, -, -, -, hφ⟩ := exists_ray_lands_of_repelling hM hper hrep
  -- an angle in `(0, 1/2)`
  obtain ⟨u, u0, u1, hu⟩ : ∃ u, 0 < u ∧ u < 1 / 2 ∧ Lands (x : ℂ) u q₃ := by
    have h1 := hφ.add_int (-⌊φ⌋)
    set v := φ + ((-⌊φ⌋ : ℤ) : ℝ) with hv
    have v0 : 0 ≤ v := by rw [hv]; push_cast; linarith [Int.floor_le φ]
    have v1 : v < 1 := by rw [hv]; push_cast; linarith [Int.lt_floor_add_one φ]
    have hs := sin_ne hM h.e₃ h.e₁ h.ne_12 h1
    have n0 : v ≠ 0 := fun e => hs (by rw [e, mul_zero, Real.sin_zero])
    have n1 : v ≠ 1 / 2 := fun e => hs (by rw [e, show 2 * π * (1 / 2) = π by ring, Real.sin_pi])
    rcases lt_or_gt_of_ne n1 with h2 | h2
    · exact ⟨v, lt_of_le_of_ne v0 n0.symm, h2, h1⟩
    · refine ⟨-v + ((1 : ℤ) : ℝ), by push_cast; linarith, by push_cast; linarith, (h1.conj_real hM).add_int 1⟩
  have key : ∀ n : ℕ, 0 < 2 / 9 + (-8) ^ n * (u - 2 / 9) ∧ 2 / 9 + (-8) ^ n * (u - 2 / 9) < 1 / 2 ∧
      Lands (x : ℂ) (2 / 9 + (-8) ^ n * (u - 2 / 9)) q₃ := fun n => by
    induction n with
    | zero => rw [pow_zero, one_mul, add_sub_cancel]; exact ⟨u0, u1, hu⟩
    | succ n ih =>
      have := h.turn ih.1 ih.2.1 ih.2.2
      rwa [show 2 - 8 * (2 / 9 + (-8 : ℝ) ^ n * (u - 2 / 9)) = 2 / 9 + (-8) ^ (n + 1) * (u - 2 / 9) by rw [pow_succ]; ring] at this
  have hu2 : u = 2 / 9 := by
    by_contra hne
    have hd : 0 < |u - 2 / 9| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |u - 2 / 9|) (show (1 : ℝ) < 8 by norm_num)
    rw [div_lt_iff₀ hd] at hn
    have h2 : |(-8 : ℝ) ^ n * (u - 2 / 9)| = 8 ^ n * |u - 2 / 9| := by rw [abs_mul, abs_pow]; norm_num
    have h3 : |(-8 : ℝ) ^ n * (u - 2 / 9)| < 1 := abs_lt.2 ⟨by linarith [(key n).1], by linarith [(key n).2.1]⟩
    linarith
  rwa [hu2] at hu

/-- **The system of the six rays `k/9`.** -/
theorem realSystem (h : ThreeCycle x q₁ q₂ q₃) :
    RealSystem x (fun i : Fin 6 => i + 1) ![1 / 9, 2 / 9, 4 / 9, 8 / 9, 7 / 9, 5 / 9] ![q₂, q₃, q₁, q₂, q₃, q₁] 6 := by
  have hM := h.mem
  have l2 := h.lands
  have l4 := next hM h.e₃ l2
  have l8 := next hM h.e₁ l4
  have l1 := (l8.conj_real hM).add_int 1
  have l7 := (l2.conj_real hM).add_int 1
  have l5 := (l4.conj_real hM).add_int 1
  have hr : ∀ {a b c : ℝ}, a ^ 2 + x = b → b ^ 2 + x = c → c ^ 2 + x = a → a * b * c = q₁ * q₂ * q₃ →
      1 < ‖deriv ((fc (x : ℂ))^[6]) (a : ℂ)‖ := fun h1 h2 h3 e => by
    rw [norm_deriv_six h1 h2 h3, e]
    refine one_lt_pow₀ (h.rep.trans_le ?_) two_ne_zero
    have := neg_abs_le (q₁ * q₂ * q₃)
    nlinarith
  refine ⟨hM, fun i => ?_, by norm_num, by decide, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · fin_cases i
    · exact ⟨0, by simp; norm_num⟩
    · exact ⟨0, by simp; norm_num⟩
    · exact ⟨0, by simp; norm_num⟩
    · exact ⟨-1, by simp; norm_num⟩
    · exact ⟨-1, by simp; norm_num⟩
    · exact ⟨-1, by simp; norm_num⟩
  · fin_cases i
    · show Lands (x : ℂ) (1 / 9) q₂; convert l1 using 1; push_cast; norm_num
    · exact l2
    · show Lands (x : ℂ) (4 / 9) q₁; convert l4 using 1; norm_num
    · show Lands (x : ℂ) (8 / 9) q₂; convert l8 using 1; norm_num
    · show Lands (x : ℂ) (7 / 9) q₃; convert l7 using 1; push_cast; norm_num
    · show Lands (x : ℂ) (5 / 9) q₁; convert l5 using 1; push_cast; norm_num
  · fin_cases i
    · exact hr h.e₂ h.e₃ h.e₁ (show q₂ * q₃ * q₁ = _ by ring)
    · exact hr h.e₃ h.e₁ h.e₂ (show q₃ * q₁ * q₂ = _ by ring)
    · exact hr h.e₁ h.e₂ h.e₃ (show q₁ * q₂ * q₃ = _ by ring)
    · exact hr h.e₂ h.e₃ h.e₁ (show q₂ * q₃ * q₁ = _ by ring)
    · exact hr h.e₃ h.e₁ h.e₂ (show q₃ * q₁ * q₂ = _ by ring)
    · exact hr h.e₁ h.e₂ h.e₃ (show q₁ * q₂ * q₃ = _ by ring)
  · fin_cases i
    · exact ⟨1 / 9, by norm_num, by norm_num, ⟨0, 0, by simp, rfl⟩, ⟨3, -1, by simp; norm_num, rfl⟩, 0, Or.inl (by simp)⟩
    · exact ⟨2 / 9, by norm_num, by norm_num, ⟨1, 0, by simp, rfl⟩, ⟨4, -1, by simp; norm_num, rfl⟩, 0, Or.inl (by simp)⟩
    · exact ⟨4 / 9, by norm_num, by norm_num, ⟨2, 0, by simp, rfl⟩, ⟨5, -1, by simp; norm_num, rfl⟩, 0, Or.inl (by simp)⟩
    · exact ⟨1 / 9, by norm_num, by norm_num, ⟨0, 0, by simp, rfl⟩, ⟨3, -1, by simp; norm_num, rfl⟩, 1, Or.inr (by simp; norm_num)⟩
    · exact ⟨2 / 9, by norm_num, by norm_num, ⟨1, 0, by simp, rfl⟩, ⟨4, -1, by simp; norm_num, rfl⟩, 1, Or.inr (by simp; norm_num)⟩
    · exact ⟨4 / 9, by norm_num, by norm_num, ⟨2, 0, by simp, rfl⟩, ⟨5, -1, by simp; norm_num, rfl⟩, 1, Or.inr (by simp; norm_num)⟩

end ThreeCycle

/-! ## The parameter -/

/-- Bounds of a square, for a positive number. -/
lemma sq_bounds {a b t : ℝ} (ha : 0 ≤ a) (h1 : a ≤ t) (h2 : t ≤ b) : a ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ b ^ 2 :=
  ⟨pow_le_pow_left₀ ha h1 2, pow_le_pow_left₀ (ha.trans h1) h2 2⟩

/-- Bounds of a square, for a negative number. -/
lemma sq_bounds_neg {a b t : ℝ} (ha : 0 ≤ a) (h1 : -b ≤ t) (h2 : t ≤ -a) : a ^ 2 ≤ t ^ 2 ∧ t ^ 2 ≤ b ^ 2 := by
  have := sq_bounds ha (show a ≤ -t by linarith) (show -t ≤ b by linarith)
  rwa [neg_sq] at this

/-- The intermediate value theorem for a zero. -/
lemma exists_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hf : Continuous f) (ha : f a ≤ 0 ∧ 0 ≤ f b ∨ f b ≤ 0 ∧ 0 ≤ f a) : ∃ t, a ≤ t ∧ t ≤ b ∧ f t = 0 := by
  rcases ha with h | h
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc hab hf.continuousOn h
    exact ⟨t, ht.1, ht.2, e⟩
  · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hab hf.continuousOn h
    exact ⟨t, ht.1, ht.2, e⟩

/-! ## Three intervals that are permuted -/

/-- **`x` is renormalizable with the period `3`** on the real line: with `w = f³(0)`, `f` maps `[-w, w]` into `[z₁, z₄]`, this into `[z₅, z₂]`, and this into
`[-w, w]`; the three intervals are disjoint. The quadratic-like map is not constructed. -/
structure ThreeIntervals (x : ℝ) : Prop where
  low : -2 ≤ x
  neg : x ≤ 0
  m₁ : MapsTo (fun t => t ^ 2 + x) (Icc (-rorb x 3) (rorb x 3)) (Icc x (rorb x 4))
  m₂ : MapsTo (fun t => t ^ 2 + x) (Icc x (rorb x 4)) (Icc (rorb x 5) (rorb x 2))
  m₃ : MapsTo (fun t => t ^ 2 + x) (Icc (rorb x 5) (rorb x 2)) (Icc (-rorb x 3) (rorb x 3))
  o₁ : rorb x 4 < -rorb x 3
  o₂ : 0 < rorb x 3
  o₃ : rorb x 3 < rorb x 5

namespace ThreeIntervals

/-- The order of the first points of the critical orbit suffices. -/
theorem of_rorb (low : -2 ≤ x) (neg : x ≤ 0) (h6 : -rorb x 3 ≤ rorb x 6) (o₁ : rorb x 4 < -rorb x 3) (o₂ : 0 < rorb x 3) (o₃ : rorb x 3 < rorb x 5) :
    ThreeIntervals x := by
  have e2 : rorb x 2 = x ^ 2 + x := by simp [rorb]
  have e3 : rorb x 3 = rorb x 2 ^ 2 + x := rfl
  have e4 : rorb x 4 = rorb x 3 ^ 2 + x := rfl
  have e5 : rorb x 5 = rorb x 4 ^ 2 + x := rfl
  have e6 : rorb x 6 = rorb x 5 ^ 2 + x := rfl
  refine ⟨low, neg, fun t ht => ⟨?_, ?_⟩, fun t ht => ?_, fun t ht => ?_, o₁, o₂, o₃⟩
  · exact le_add_of_nonneg_left (sq_nonneg t)
  · show t ^ 2 + x ≤ _
    rw [e4]; exact add_le_add_left (sq_le_sq' ht.1 ht.2) x
  · have := sq_bounds_neg (a := -rorb x 4) (b := -x) (t := t) (by linarith) (by linarith [ht.1]) (by linarith [ht.2])
    rw [neg_sq, neg_sq] at this
    show t ^ 2 + x ∈ _
    rw [e2, e5]; exact ⟨add_le_add_left this.1 x, add_le_add_left this.2 x⟩
  · have := sq_bounds (by linarith) ht.1 ht.2
    exact ⟨h6.trans (by rw [e6]; exact add_le_add_left this.1 x), by rw [e3]; exact add_le_add_left this.2 x⟩

/-- The orbit of a point of `[-w, w]` stays in the three intervals. -/
lemma orbit_mem (h : ThreeIntervals x) {t : ℝ} (ht : t ∈ Icc (-rorb x 3) (rorb x 3)) (n : ℕ) : ∃ r : ℝ, (fc (x : ℂ))^[n] (t : ℂ) = r ∧
    (r ∈ Icc (-rorb x 3) (rorb x 3) ∨ r ∈ Icc x (rorb x 4) ∨ r ∈ Icc (rorb x 5) (rorb x 2)) := by
  induction n with
  | zero => exact ⟨t, rfl, Or.inl ht⟩
  | succ n ih =>
    obtain ⟨r, e, hr⟩ := ih
    refine ⟨r ^ 2 + x, by rw [Function.iterate_succ_apply', e, fc_eq]; push_cast; ring, ?_⟩
    rcases hr with hr | hr | hr
    · exact Or.inr (Or.inl (h.m₁ hr))
    · exact Or.inr (Or.inr (h.m₂ hr))
    · exact Or.inl (h.m₃ hr)

/-- **The rays at a fixed point do not suffice**: `x` does not satisfy the hypotheses of the theorem of Yoccoz, since `f³(0)` is in all the critical pieces
of every puzzle of rays at a fixed point. -/
theorem not_yoccozParam (h : ThreeIntervals x) : ¬ YoccozParam (x : ℂ) := by
  rintro ⟨hc, d, q, m, p, ρ, hρ, -, -, -, -, -, -, hfin, -⟩
  obtain ⟨n, hn⟩ := hfin 3 (by norm_num)
  refine hn ?_
  obtain ⟨x1, x2, m1, m2, m3, o1, o2, o3⟩ := id h
  have z2 : rorb x 2 ≤ 2 := by
    have : rorb x 2 = x ^ 2 + x := by simp [rorb]
    nlinarith
  have z4 : x ≤ rorb x 4 := le_add_of_nonneg_left (sq_nonneg (rorb x 3))
  have z5 : rorb x 5 ≤ rorb x 2 := (m2 ⟨le_rfl, z4⟩).1.trans (m2 ⟨le_rfl, z4⟩).2
  rw [iterate_eq_rorb]
  refine (isPreconnected_Icc.image (fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
    (s := (fun t : ℝ => (t : ℂ)) '' Icc (-rorb x 3) (rorb x 3)) ⟨0, ⟨by linarith, o2.le⟩, Complex.ofReal_zero⟩ ?_ ⟨rorb x 3, ⟨by linarith, le_rfl⟩, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  have hK : ∀ k, (fc (x : ℂ))^[k] (t : ℂ) ∈ K (x : ℂ) := fun k => by
    refine iterate_mem_K (show (t : ℂ) ∈ K (x : ℂ) from ⟨2, fun n => ?_⟩)
    obtain ⟨r, e, hr⟩ := h.orbit_mem ht n
    show ‖(fc (x : ℂ))^[n] (t : ℂ)‖ ≤ 2
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    rcases hr with hr | hr | hr <;> constructor <;> linarith [hr.1, hr.2]
  refine PuzzleBase.mem_domain_of_mem_K _ (hK 0) fun hΓ => ?_
  have hα := d.Γ_inter_K (isInvBottcher_psiU hc) hΓ (hK n)
  obtain ⟨r, e, hr⟩ := h.orbit_mem ht n
  have hfix : r ^ 2 + x = r := by
    have := d.fixed
    rw [← hα, e, fc_eq] at this
    exact_mod_cast this
  rcases hr with hr | hr | hr
  · have := (m1 hr).2
    simp only [hfix] at this
    linarith [hr.1]
  · have := (m2 hr).1
    simp only [hfix] at this
    linarith [hr.2]
  · have := (m3 hr).2
    simp only [hfix] at this
    linarith [hr.1]

end ThreeIntervals

/-- The conditions on the parameter: the tip of the copy of period `3`. -/
structure ThreeTip (x : ℝ) : Prop where
  mem : x ∈ Icc (-1.7904 : ℝ) (-1.7902)
  tip : rorb x 6 = -rorb x 3

/-- **The tip of the copy of period `3` exists.** -/
theorem exists_threeTip : ∃ x, ThreeTip x := by
  have hc : Continuous (fun x : ℝ => rorb x 6 + rorb x 3) := by simp only [rorb]; fun_prop
  have h1 : rorb (-1.7904) 6 + rorb (-1.7904) 3 ≤ 0 := by norm_num [rorb]
  have h2 : 0 ≤ rorb (-1.7902) 6 + rorb (-1.7902) 3 := by norm_num [rorb]
  have hab : (-1.7904 : ℝ) ≤ -1.7902 := by norm_num
  obtain ⟨x, hx, hx', e⟩ := exists_zero hab hc (Or.inl ⟨h1, h2⟩)
  exact ⟨x, ⟨hx, hx'⟩, eq_neg_of_add_eq_zero_left e⟩

namespace ThreeTip

/-- The first points of the critical orbit. -/
lemma bounds (h : ThreeTip x) : rorb x 1 = x ∧ (1.414 < rorb x 2 ∧ rorb x 2 < 1.416) ∧ (0.209 < rorb x 3 ∧ rorb x 3 < 0.215) ∧
    (-1.748 < rorb x 4 ∧ rorb x 4 < -1.743) ∧ (1.247 < rorb x 5 ∧ rorb x 5 < 1.266) := by
  obtain ⟨h1, h2⟩ := h.mem
  have e1 : rorb x 1 = x := by simp [rorb]
  have e2 : rorb x 2 = rorb x 1 ^ 2 + x := rfl
  have e3 : rorb x 3 = rorb x 2 ^ 2 + x := rfl
  have e4 : rorb x 4 = rorb x 3 ^ 2 + x := rfl
  have e5 : rorb x 5 = rorb x 4 ^ 2 + x := rfl
  have b2 : 1.4144 < rorb x 2 ∧ rorb x 2 < 1.4154 := by
    have := sq_bounds_neg (a := 1.7902) (b := 1.7904) (t := x) (by norm_num) (by linarith) (by linarith)
    rw [e2, e1]; norm_num at this; constructor <;> linarith [this.1, this.2]
  have b3 : 0.2100 < rorb x 3 ∧ rorb x 3 < 0.2132 := by
    have := sq_bounds (a := 1.4144) (b := 1.4154) (by norm_num) b2.1.le b2.2.le
    rw [e3]; norm_num at this; constructor <;> linarith [this.1, this.2]
  have b4 : -1.7464 < rorb x 4 ∧ rorb x 4 < -1.7447 := by
    have := sq_bounds (a := 0.2100) (b := 0.2132) (by norm_num) b3.1.le b3.2.le
    rw [e4]; norm_num at this; constructor <;> linarith [this.1, this.2]
  have b5 : 1.2535 < rorb x 5 ∧ rorb x 5 < 1.2598 := by
    have := sq_bounds_neg (a := 1.7447) (b := 1.7464) (by norm_num) b4.1.le b4.2.le
    rw [e5]; norm_num at this; constructor <;> linarith [this.1, this.2]
  refine ⟨e1, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- From the time `4` on the critical orbit has the period `3`. -/
lemma tail (h : ThreeTip x) (n : ℕ) : rorb x (3 * n + 4) = rorb x 4 ∧ rorb x (3 * n + 5) = rorb x 5 ∧ rorb x (3 * n + 6) = -rorb x 3 := by
  have s : ∀ m, rorb x (m + 1) = rorb x m ^ 2 + x := fun _ => rfl
  induction n with
  | zero => exact ⟨rfl, rfl, h.tip⟩
  | succ n ih =>
    have h4 : rorb x (3 * (n + 1) + 4) = rorb x 4 := by
      rw [show 3 * (n + 1) + 4 = 3 * n + 6 + 1 by ring, s, ih.2.2, neg_sq]; rfl
    have h5 : rorb x (3 * (n + 1) + 5) = rorb x 5 := by
      rw [show 3 * (n + 1) + 5 = 3 * (n + 1) + 4 + 1 by ring, s, h4]; rfl
    exact ⟨h4, h5, by rw [show 3 * (n + 1) + 6 = 3 * (n + 1) + 5 + 1 by ring, s, h5]; exact h.tip⟩

/-- Every time is `0`, `1`, `2`, `3` or in the periodic part. -/
lemma cases (h : ThreeTip x) (n : ℕ) : rorb x n = 0 ∧ n = 0 ∨ rorb x n = x ∨ rorb x n = rorb x 2 ∨ rorb x n = rorb x 3 ∨ rorb x n = rorb x 4 ∨
    rorb x n = rorb x 5 ∨ rorb x n = -rorb x 3 := by
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl h.bounds.1)
    · tauto
    · tauto
  · obtain ⟨m, hm | hm | hm⟩ : ∃ m, n = 3 * m + 4 ∨ n = 3 * m + 5 ∨ n = 3 * m + 6 := ⟨(n - 4) / 3, by omega⟩ <;> rw [hm]
    · have := (h.tail m).1; tauto
    · have := (h.tail m).2.1; tauto
    · have := (h.tail m).2.2; tauto

lemma mem_M (h : ThreeTip x) : (x : ℂ) ∈ MandelbrotSet := real_mem_M ⟨by linarith [h.mem.1], by linarith [h.mem.2]⟩

/-- **The repelling cycle of period `3`.** -/
theorem exists_cycle (h : ThreeTip x) : ∃ q₁ q₂ q₃, ThreeCycle x q₁ q₂ q₃ ∧ (-1.7805 < q₁ ∧ q₁ < -1.7785) ∧ (1.372 < q₂ ∧ q₂ < 1.381) ∧
    (0.1 ≤ q₃ ∧ q₃ ≤ 0.108) := by
  obtain ⟨h1, h2⟩ := h.mem
  have step : ∀ t : ℝ, 0.1 ≤ t → t ≤ 0.108 → (-1.7805 < t ^ 2 + x ∧ t ^ 2 + x < -1.7785) := fun t a b => by
    have := sq_bounds (by norm_num) a b
    norm_num at this; constructor <;> linarith [this.1, this.2]
  have hc : Continuous (fun t : ℝ => ((t ^ 2 + x) ^ 2 + x) ^ 2 + x - t) := by fun_prop
  have hl : ((0.108 ^ 2 + x) ^ 2 + x) ^ 2 + x - 0.108 ≤ 0 := by
    have k1 := sq_bounds_neg (a := 1.778536) (b := 1.778736) (t := 0.108 ^ 2 + x) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    have k2 := sq_bounds (a := 1.3727) (b := 1.3738) (t := (0.108 ^ 2 + x) ^ 2 + x) (by norm_num) (by norm_num at k1 ⊢; linarith [k1.1])
      (by norm_num at k1 ⊢; linarith [k1.2])
    norm_num at k2 ⊢; linarith [k2.2]
  have hr : 0 ≤ ((0.1 ^ 2 + x) ^ 2 + x) ^ 2 + x - 0.1 := by
    have k1 := sq_bounds_neg (a := 1.7802) (b := 1.7804) (t := 0.1 ^ 2 + x) (by norm_num) (by norm_num; linarith) (by norm_num; linarith)
    have k2 := sq_bounds (a := 1.3787) (b := 1.3797) (t := (0.1 ^ 2 + x) ^ 2 + x) (by norm_num) (by norm_num at k1 ⊢; linarith [k1.1])
      (by norm_num at k1 ⊢; linarith [k1.2])
    norm_num at k2 ⊢; linarith [k2.1]
  have hab : (0.1 : ℝ) ≤ 0.108 := by norm_num
  obtain ⟨t, ht1, ht2, e⟩ := exists_zero hab hc (Or.inr ⟨hl, hr⟩)
  have ht : 0.1 ≤ t ∧ t ≤ 0.108 := ⟨ht1, ht2⟩
  have b1 := step t ht.1 ht.2
  set q := t ^ 2 + x with hq
  have b2 : 1.372 < q ^ 2 + x ∧ q ^ 2 + x < 1.381 := by
    have := sq_bounds_neg (a := 1.7785) (b := 1.7805) (t := q) (by norm_num) b1.1.le b1.2.le
    norm_num at this; constructor <;> linarith [this.1, this.2]
  have hrep : 1 < 8 * (-q * (q ^ 2 + x) * t) := by
    have c1 : 1.7785 * 1.372 ≤ -q * (q ^ 2 + x) := mul_le_mul (by linarith) b2.1.le (by norm_num) (by linarith)
    have c2 : 1.7785 * 1.372 * 0.1 ≤ -q * (q ^ 2 + x) * t := mul_le_mul c1 ht.1 (by norm_num) (le_trans (by norm_num) c1)
    norm_num at c2 ⊢; linarith
  exact ⟨q, q ^ 2 + x, t, ⟨h.mem_M, rfl, by linarith [show (q ^ 2 + x) ^ 2 + x - t = 0 from e], rfl, by linarith, by linarith, by linarith [ht.1], hrep⟩,
    b1, b2, ht⟩

/-- **Lemma T at the tip of the copy of period `3`, from the puzzle of the rays `k/9`.** -/
theorem parameterRealization (h : ThreeTip x) (bud : MLC.Research.ReturnBudget) :
    Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud) := by
  obtain ⟨q₁, q₂, q₃, hq, ⟨a1, a2⟩, ⟨b1, b2⟩, d1, d2⟩ := h.exists_cycle
  obtain ⟨-, ⟨z2, z2'⟩, ⟨z3, z3'⟩, ⟨z4, z4'⟩, z5, z5'⟩ := h.bounds
  obtain ⟨x1, x2⟩ := h.mem
  refine (hq.realSystem.parameterRealization_and_repelling (fun n i => ?_) (fun j hj => ⟨0, 1, ?_⟩) (fun X => ⟨3 * X + 6, by omega, fun i => ?_⟩)).1 bud
  · have key : ∀ a : ℝ, (a = q₁ ∨ a = q₂ ∨ a = q₃) → rorb x n ≠ a := by
      rintro a (rfl | rfl | rfl) e <;> rcases h.cases n with ⟨e', -⟩ | e' | e' | e' | e' | e' | e' <;> rw [e'] at e <;> linarith
    fin_cases i
    · exact key _ (Or.inr (Or.inl rfl))
    · exact key _ (Or.inr (Or.inr rfl))
    · exact key _ (Or.inl rfl)
    · exact key _ (Or.inr (Or.inl rfl))
    · exact key _ (Or.inr (Or.inr rfl))
    · exact key _ (Or.inl rfl)
  · rw [zero_add]
    show Btw q₃ 0 (rorb x j) ∨ Btw (-q₃) 0 (rorb x j)
    rcases h.cases j with ⟨-, e⟩ | e | e | e | e | e | e
    · omega
    · exact Or.inr (Or.inr ⟨by rw [e]; linarith, by linarith⟩)
    · exact Or.inl (Or.inl ⟨by linarith, by rw [e]; linarith⟩)
    · exact Or.inl (Or.inl ⟨by linarith, by rw [e]; linarith⟩)
    · exact Or.inr (Or.inr ⟨by rw [e]; linarith, by linarith⟩)
    · exact Or.inl (Or.inl ⟨by linarith, by rw [e]; linarith⟩)
    · exact Or.inr (Or.inr ⟨by rw [e]; linarith, by linarith⟩)
  · rw [(h.tail X).2.2, neg_neg]
    have k1 : Btw q₂ (rorb x 3) (-q₁) := Or.inl ⟨by linarith, by linarith⟩
    have k2 : Btw q₃ (rorb x 3) (-q₂) := Or.inr ⟨by linarith, by linarith⟩
    have k3 : Btw q₃ (rorb x 3) (-q₃) := Or.inr ⟨by linarith, by linarith⟩
    fin_cases i
    · exact ⟨1, k2⟩
    · exact ⟨1, k3⟩
    · exact ⟨0, k1⟩
    · exact ⟨1, k2⟩
    · exact ⟨1, k3⟩
    · exact ⟨0, k1⟩

/-! ## The renormalization -/

/-- **`x` is renormalizable with the period `3`.** -/
theorem renormalization (h : ThreeTip x) : ThreeIntervals x := by
  obtain ⟨-, -, ⟨z3, z3'⟩, ⟨-, z4'⟩, z5, -⟩ := h.bounds
  exact .of_rorb (by linarith [h.mem.1]) (by linarith [h.mem.2]) h.tip.ge (by linarith) (by linarith) (by linarith)

/-- **The rays at a fixed point do not suffice**: `x` does not satisfy the hypotheses of the theorem of Yoccoz. -/
theorem not_yoccozParam (h : ThreeTip x) : ¬ YoccozParam (x : ℂ) := h.renormalization.not_yoccozParam

end ThreeTip

/-- **A renormalizable parameter with the hypotheses of the theorem for rays at repelling cycles**, and not with those of the theorem of Yoccoz for the rays
at a fixed point. -/
theorem exists_threeTip_parameterRealization : ∃ x : ℝ, ThreeTip x ∧ ¬ YoccozParam (x : ℂ) ∧
    ∀ bud : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud) := by
  obtain ⟨x, h⟩ := exists_threeTip
  exact ⟨x, h, h.not_yoccozParam, h.parameterRealization⟩

end

end MLC.Quadratic
