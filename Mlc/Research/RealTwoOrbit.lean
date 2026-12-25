import Mlc.Research.BlockItinerary
import Mlc.Research.RealPreperiodicSystem
import Mlc.Research.RealThreeCycle

/-!
# Parameters in the satellite copy of period `2`, by a puzzle with preperiodic rays

For the real parameters `x ∈ [-1.5436, -1.5]`, near the tip of the copy of `M` of period `2`, the map `f²` maps `[-w, w]`, `w = f²(0)`, into itself, and it has the
repelling fixed point `b = twoFix x ≈ 0.38`. The points `-f^{2n}(0)` have the letters `A`, `C`, `B` with respect to `±b`, and
`BlockItinerary.lean` gives a parameter for every sequence of the blocks `C A` and `C A B`.

The puzzle: the rays `k/5` at the cycle `b, b₁` of period `2`, the rays `3/10`, `7/10` at `-b` (the preimage of `b₁`), and the rays `7/20`, `13/20` at `-d` (a preimage
of `-b`). The preimage `e` of `-d`, with the rays `7/40`, `33/40`, is not in the graph, but it is a cut of depth `1`. All landing points are on the left of `e`; so the piece
of depth `1` at a point `t > e` is inner. In the block `C A B` the point of the letter `A` is on the right of `e`.

* `TwoCycle.lands`: the ray `1/5` lands at `b`; **`TwoCycle.preSystem`**: the system of the eight rays.
* `TwoIntervals`, `TwoIntervals.not_yoccozParam`: such an `x` is renormalizable with the period `2`, and does not satisfy the hypotheses of the theorem of Yoccoz.
* `twoFamily`, `exists_twoStage`: the hypotheses of `BlockItinerary.lean`.
* `parameterRealization_of_twoItin`: Lemma T, and every cycle is repelling.
* **`not_countable_two_parameterRealization`**: there are uncountably many such parameters with an infinite critical orbit.

Step P8 of `docs/plans/preperiodic_rays.md`. It is the first use of the theorem for preperiodic rays. It is not claimed that periodic rays do not suffice here: by the
numerical test in the plan they do, with one more cycle.
-/

open Complex Filter Topology Set
open scoped Real

namespace MLC.Quadratic

noncomputable section

variable {x : ℝ}

/-! ## The rays at a real cycle of period `2` -/

/-- A real repelling cycle of period `2` with `q₁ < 0 < q₀`. -/
structure TwoCycle (x q₀ q₁ : ℝ) : Prop where
  mem : (x : ℂ) ∈ MandelbrotSet
  e₀ : q₀ ^ 2 + x = q₁
  e₁ : q₁ ^ 2 + x = q₀
  p₀ : 0 < q₀
  n₁ : q₁ < 0
  rep : 1 < 4 * (-q₀ * q₁)

/-- The derivative of `f⁴` at a real point of a cycle of period `2`. -/
lemma norm_deriv_four {a b : ℝ} (h1 : a ^ 2 + x = b) (h2 : b ^ 2 + x = a) :
    ‖deriv ((fc (x : ℂ))^[4]) (a : ℂ)‖ = (4 * |a * b|) ^ 2 := by
  have g1 : fc (x : ℂ) (a : ℂ) = b := by rw [fc_eq, ← h1]; push_cast; ring
  have g2 : fc (x : ℂ) (b : ℂ) = a := by rw [fc_eq, ← h2]; push_cast; ring
  have hd : ∀ (n : ℕ) (z : ℂ), deriv ((fc (x : ℂ))^[n + 1]) z = deriv ((fc (x : ℂ))^[n]) (fc (x : ℂ) z) * (2 * z) := fun n z => by
    have h4 : HasDerivAt (fc (x : ℂ)) (2 * z) z := by
      have : HasDerivAt (fun z : ℂ => z ^ 2 + (x : ℂ)) (2 * z) z := by simpa using (hasDerivAt_pow 2 z).add_const (x : ℂ)
      exact this
    have h5 : DifferentiableAt ℂ ((fc (x : ℂ))^[n]) (fc (x : ℂ) z) := (differentiable_fc (x : ℂ)).iterate n _
    rw [Function.iterate_succ]
    exact (h5.hasDerivAt.comp z h4).deriv
  have h0 : deriv ((fc (x : ℂ))^[4]) (a : ℂ) = (((4 * (a * b)) ^ 2 : ℝ) : ℂ) := by
    rw [hd 3, g1, hd 2, g2, hd 1, g1, hd 0, g2]
    simp only [Function.iterate_zero, deriv_id']
    push_cast; ring
  rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_mul]; norm_num

namespace TwoCycle

variable {q₀ q₁ : ℝ}

/-- **One turn of the cycle.** -/
lemma turn (h : TwoCycle x q₀ q₁) {u : ℝ} (h0 : 0 < u) (h1 : u < 1 / 2) (hl : Lands (x : ℂ) u q₀) :
    0 < 1 - 4 * u ∧ 1 - 4 * u < 1 / 2 ∧ Lands (x : ℂ) (1 - 4 * u) q₀ := by
  have hM := h.mem
  have hne : q₀ ≠ q₁ := (h.n₁.trans h.p₀).ne'
  have l1 := ThreeCycle.next hM h.e₀ hl
  have l2 := ThreeCycle.next hM h.e₁ l1
  have s0 := ThreeCycle.sin_ne hM h.e₀ h.e₁ hne.symm hl
  have s1 := ThreeCycle.sin_ne hM h.e₁ h.e₀ hne l1
  have s2 := ThreeCycle.sin_ne hM h.e₀ h.e₁ hne.symm l2
  have t0 := pos_of_mul_pos_right (hl.im_sign hM h.p₀.ne' s0 s1) h.p₀.le
  have t1 : Real.sin (2 * π * (2 * u)) * Real.sin (2 * π * (2 * (2 * u))) < 0 := by
    have := l1.im_sign hM h.n₁.ne s1 s2
    by_contra hcon
    nlinarith [mul_nonneg (neg_nonneg.2 h.n₁.le) (not_lt.1 hcon)]
  have a0 := sin_angle_pos h0 h1
  have a1 := pos_of_mul_pos_right t0 a0.le
  have n1 : 2 * u ≠ 1 / 2 := fun e => s1 (by rw [e, show 2 * π * (1 / 2) = π by ring, Real.sin_pi])
  have b1 : 2 * u < 1 / 2 := by
    by_contra hcon
    exact lt_asymm a1 (sin_angle_neg (lt_of_le_of_ne (not_lt.1 hcon) n1.symm) (by linarith))
  have n2 : 2 * (2 * u) ≠ 1 / 2 := fun e => s2 (by rw [e, show 2 * π * (1 / 2) = π by ring, Real.sin_pi])
  have b2 : 1 / 2 < 2 * (2 * u) := by
    by_contra hcon
    exact lt_asymm t1 (mul_pos a1 (sin_angle_pos (by linarith) (lt_of_le_of_ne (not_lt.1 hcon) n2)))
  refine ⟨by linarith, by linarith, ?_⟩
  have := (l2.conj_real hM).add_int 1
  rwa [show -(2 * (2 * u)) + ((1 : ℤ) : ℝ) = 1 - 4 * u by push_cast; ring] at this

/-- **The ray `1/5` lands at `q₀`.** -/
theorem lands (h : TwoCycle x q₀ q₁) : Lands (x : ℂ) (1 / 5) q₀ := by
  have hM := h.mem
  have hne : q₀ ≠ q₁ := (h.n₁.trans h.p₀).ne'
  have hrep : 1 < ‖deriv ((fc (x : ℂ))^[4]) (q₀ : ℂ)‖ := by
    rw [norm_deriv_four h.e₀ h.e₁]
    refine one_lt_pow₀ (h.rep.trans_le ?_) two_ne_zero
    linarith [neg_abs_le (q₀ * q₁)]
  have hper : (fc (x : ℂ))^[4] (q₀ : ℂ) = q₀ := by
    have e₀ : (q₀ : ℂ) ^ 2 + x = q₁ := by exact_mod_cast h.e₀
    have e₁ : (q₁ : ℂ) ^ 2 + x = q₀ := by exact_mod_cast h.e₁
    show fc (x : ℂ) (fc (x : ℂ) (fc (x : ℂ) (fc (x : ℂ) q₀))) = _
    rw [fc_eq _ (q₀ : ℂ), e₀, fc_eq _ (q₁ : ℂ), e₁, fc_eq _ (q₀ : ℂ), e₀, fc_eq, e₁]
  obtain ⟨φ, -, -, -, hφ⟩ := exists_ray_lands_of_repelling hM hper hrep
  -- an angle in `(0, 1/2)`
  obtain ⟨u, u0, u1, hu⟩ : ∃ u, 0 < u ∧ u < 1 / 2 ∧ Lands (x : ℂ) u q₀ := by
    have h1 := hφ.add_int (-⌊φ⌋)
    set v := φ + ((-⌊φ⌋ : ℤ) : ℝ) with hv
    have v0 : 0 ≤ v := by rw [hv]; push_cast; linarith [Int.floor_le φ]
    have v1 : v < 1 := by rw [hv]; push_cast; linarith [Int.lt_floor_add_one φ]
    have hs := ThreeCycle.sin_ne hM h.e₀ h.e₁ hne.symm h1
    have n0 : v ≠ 0 := fun e => hs (by rw [e, mul_zero, Real.sin_zero])
    have n1 : v ≠ 1 / 2 := fun e => hs (by rw [e, show 2 * π * (1 / 2) = π by ring, Real.sin_pi])
    rcases lt_or_gt_of_ne n1 with h2 | h2
    · exact ⟨v, lt_of_le_of_ne v0 n0.symm, h2, h1⟩
    · refine ⟨-v + ((1 : ℤ) : ℝ), by push_cast; linarith, by push_cast; linarith, (h1.conj_real hM).add_int 1⟩
  have key : ∀ n : ℕ, 0 < 1 / 5 + (-4) ^ n * (u - 1 / 5) ∧ 1 / 5 + (-4) ^ n * (u - 1 / 5) < 1 / 2 ∧
      Lands (x : ℂ) (1 / 5 + (-4) ^ n * (u - 1 / 5)) q₀ := fun n => by
    induction n with
    | zero => rw [pow_zero, one_mul, add_sub_cancel]; exact ⟨u0, u1, hu⟩
    | succ n ih =>
      have := h.turn ih.1 ih.2.1 ih.2.2
      rwa [show 1 - 4 * (1 / 5 + (-4 : ℝ) ^ n * (u - 1 / 5)) = 1 / 5 + (-4) ^ (n + 1) * (u - 1 / 5) by rw [pow_succ]; ring] at this
  have hu2 : u = 1 / 5 := by
    by_contra hne
    have hd : 0 < |u - 1 / 5| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / |u - 1 / 5|) (show (1 : ℝ) < 4 by norm_num)
    rw [div_lt_iff₀ hd] at hn
    have h2 : |(-4 : ℝ) ^ n * (u - 1 / 5)| = 4 ^ n * |u - 1 / 5| := by rw [abs_mul, abs_pow]; norm_num
    have h3 : |(-4 : ℝ) ^ n * (u - 1 / 5)| < 1 := abs_lt.2 ⟨by linarith [(key n).1], by linarith [(key n).2.1]⟩
    linarith
  rwa [hu2] at hu

/-! ## The eight rays -/

/-- The landing points `q₀`, `q₁`, `-q₀`, `-d` have the numbers `0` to `3`; the point of a ray. -/
def pt : Fin 8 → Fin 4 := ![0, 1, 0, 1, 2, 2, 3, 3]

/-- Twenty times the angle of a ray. -/
def num : Fin 8 → ℤ := ![4, 8, 16, 12, 6, 14, 7, 13]

/-- Doubling. -/
def dbl : Fin 8 → Fin 8 := ![1, 2, 3, 0, 3, 1, 5, 4]

/-- The landing points. -/
def pts (q₀ q₁ d : ℝ) : Fin 4 → ℝ := ![q₀, q₁, -q₀, -d]

variable {d : ℝ}

/-- The rays `3/10` and `7/20` land at `-q₀` and `-d`. -/
lemma lands_pre (h : TwoCycle x q₀ q₁) (hd : d ^ 2 + x = -q₀) (hd0 : 0 < d) : Lands (x : ℂ) (3 / 10) (-q₀ : ℝ) ∧ Lands (x : ℂ) (7 / 20) (-d : ℝ) := by
  have hM := h.mem
  have l2 := ThreeCycle.next hM h.e₀ h.lands
  have l3 := (l2.conj_real hM).add_int 1
  have m1 : Lands (x : ℂ) (3 / 10) (-q₀ : ℝ) := by
    refine Lands.half_real hM (a := q₁) ?_ (by rw [neg_sq]; exact h.e₀) ?_ (N := 1) (q := 4) (by norm_num) ⟨9, by norm_num⟩
    · convert l3 using 1; push_cast; norm_num
    · exact mul_pos_of_neg_of_neg (neg_neg_of_pos h.p₀) (mul_neg_of_pos_of_neg (sin_angle_pos (by norm_num) (by norm_num)) (sin_angle_neg (by norm_num) (by norm_num)))
  have m2 := (m1.conj_real hM).add_int 1
  refine ⟨m1, Lands.half_real hM (a := -q₀) ?_ (by rw [neg_sq]; exact hd) ?_ (N := 2) (q := 4) (by norm_num) ⟨21, by norm_num⟩⟩
  · convert m2 using 1; push_cast; norm_num
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos hd0) (mul_neg_of_pos_of_neg (sin_angle_pos (by norm_num) (by norm_num)) (sin_angle_neg (by norm_num) (by norm_num)))

/-- **The system of the eight rays.** -/
theorem preSystem (h : TwoCycle x q₀ q₁) (hd : d ^ 2 + x = -q₀) (hd0 : 0 < d) (hinj : Function.Injective (pts q₀ q₁ d)) :
    PreSystem x dbl (fun i => (num i : ℝ) / 20) (fun i => pts q₀ q₁ d (pt i)) 4 2 := by
  have hM := h.mem
  obtain ⟨m3, m7⟩ := h.lands_pre hd hd0
  have l1 := h.lands
  have l2 := ThreeCycle.next hM h.e₀ l1
  have hang : ∀ i, ∃ k : ℤ, num (dbl i) = 2 * num i + 20 * k := fun i => by
    have : (20 : ℤ) ∣ num (dbl i) - 2 * num i := by revert i; decide
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by linarith⟩
  have hflip : ∀ i, ∃ j, pt j = pt i ∧ num j = 20 - num i ∧ (dbl^[4] i = i → dbl^[4] j = j) := by decide
  have hnum : ∀ i, num i ≠ 0 ∧ num i ≠ 10 ∧ 0 < num i ∧ num i < 20 := by decide
  have hsat : ∀ i j, pt j = pt (dbl i) → ∃ i', pt i' = pt i ∧ dbl i' = j := by decide
  refine ⟨hM, fun i => ?_, by norm_num, by decide, fun i => ?_, fun i hi => ?_, fun i => ?_, fun i hi => ?_, fun i => ?_, fun i j e => ?_⟩
  · obtain ⟨k, hk⟩ := hang i
    refine ⟨k, ?_⟩
    rw [hk]; push_cast; ring
  · have hc : ∀ {φ q : ℝ}, Lands (x : ℂ) φ q → Lands (x : ℂ) (1 - φ) q := fun h => by
      have := (h.conj_real hM).add_int 1
      rwa [show -_ + ((1 : ℤ) : ℝ) = 1 - _ by push_cast; ring] at this
    fin_cases i
    · show Lands (x : ℂ) (((4 : ℤ) : ℝ) / 20) q₀; convert l1 using 1; norm_num
    · show Lands (x : ℂ) (((8 : ℤ) : ℝ) / 20) q₁; convert l2 using 1; norm_num
    · show Lands (x : ℂ) (((16 : ℤ) : ℝ) / 20) q₀; convert hc l1 using 1; norm_num
    · show Lands (x : ℂ) (((12 : ℤ) : ℝ) / 20) q₁; convert hc l2 using 1; norm_num
    · show Lands (x : ℂ) (((6 : ℤ) : ℝ) / 20) (-q₀ : ℝ); convert m3 using 1; norm_num
    · show Lands (x : ℂ) (((14 : ℤ) : ℝ) / 20) (-q₀ : ℝ); convert hc m3 using 1; norm_num
    · show Lands (x : ℂ) (((7 : ℤ) : ℝ) / 20) (-d : ℝ); exact m7
    · show Lands (x : ℂ) (((13 : ℤ) : ℝ) / 20) (-d : ℝ); convert hc m7 using 1; norm_num
  · have h01 : pt i = 0 ∨ pt i = 1 := by revert i; decide
    have hr : (1 : ℝ) < (4 * |q₀ * q₁|) ^ 2 := one_lt_pow₀ (h.rep.trans_le (by linarith [neg_abs_le (q₀ * q₁)])) two_ne_zero
    rcases h01 with e | e <;> simp only [e]
    · show 1 < ‖deriv ((fc (x : ℂ))^[4]) (q₀ : ℂ)‖
      rwa [norm_deriv_four h.e₀ h.e₁]
    · show 1 < ‖deriv ((fc (x : ℂ))^[4]) (q₁ : ℂ)‖
      rwa [norm_deriv_four h.e₁ h.e₀, mul_comm q₁]
  · have : ∀ k, pts q₀ q₁ d k ≠ 0 := fun k => by
      fin_cases k
      · exact h.p₀.ne'
      · exact h.n₁.ne
      · exact neg_ne_zero.2 h.p₀.ne'
      · exact neg_ne_zero.2 hd0.ne'
    exact this _
  · obtain ⟨-, n1, n2, n3⟩ := hnum i
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.1 hi
    have e : (k : ℝ) * 10 = num i := by
      have : (k : ℝ) * 10 * π = num i * π := by linear_combination 10 * hk
      exact mul_right_cancel₀ Real.pi_ne_zero this
    have e' : k * 10 = num i := by exact_mod_cast e
    omega
  · obtain ⟨j, h1, h2, h3⟩ := hflip i
    exact ⟨j, congrArg _ h1, ⟨1, by rw [h2]; push_cast; ring⟩, h3⟩
  · obtain ⟨i', h1, h2⟩ := hsat i j (hinj (Complex.ofReal_injective e))
    exact ⟨i', by simp only [h1], 0, by simp only [h2]; push_cast; ring⟩

/-- **The cut `e`**: a preimage of `-d` with the ray `7/40`. -/
lemma isCut_e (h : TwoCycle x q₀ q₁) (hd : d ^ 2 + x = -q₀) (hd0 : 0 < d) {e : ℝ} (he : e ^ 2 + x = -d) (he0 : 0 < e) :
    PreSystem.IsCut x (fun i => (num i : ℝ) / 20) (fun i => pts q₀ q₁ d (pt i)) (7 / 40) e := by
  refine ⟨by norm_num, by norm_num, ?_, 6, he.symm, 0, by show 2 * (7 / 40 : ℝ) = ((7 : ℤ) : ℝ) / 20 + _; push_cast; norm_num⟩
  refine Lands.half_real h.mem (a := -d) ?_ he ?_ (N := 3) (q := 4) (by norm_num) ⟨21, by norm_num⟩
  · convert (h.lands_pre hd hd0).2 using 1; norm_num
  · exact mul_pos he0 (mul_pos (sin_angle_pos (by norm_num) (by norm_num)) (sin_angle_pos (by norm_num) (by norm_num)))

end TwoCycle

/-! ## Two intervals that are exchanged -/

/-- **`x` is renormalizable with the period `2`** on the real line: with `w = f²(0)`, `f` maps `[-w, w]` into `[z₁, z₃]`, and this into `[-w, w]`; the two intervals
are disjoint. The quadratic-like map is not constructed. -/
structure TwoIntervals (x : ℝ) : Prop where
  low : -2 ≤ x
  m₁ : MapsTo (fun t => t ^ 2 + x) (Icc (-rorb x 2) (rorb x 2)) (Icc x (rorb x 3))
  m₂ : MapsTo (fun t => t ^ 2 + x) (Icc x (rorb x 3)) (Icc (-rorb x 2) (rorb x 2))
  o₁ : rorb x 3 < -rorb x 2
  o₂ : 0 < rorb x 2

namespace TwoIntervals

/-- The order of the first points of the critical orbit suffices. -/
theorem of_rorb (low : -2 ≤ x) (h4 : -rorb x 2 ≤ rorb x 4) (o₁ : rorb x 3 < -rorb x 2) (o₂ : 0 < rorb x 2) : TwoIntervals x := by
  have e2 : rorb x 2 = x ^ 2 + x := by simp [rorb]
  have e3 : rorb x 3 = rorb x 2 ^ 2 + x := rfl
  have e4 : rorb x 4 = rorb x 3 ^ 2 + x := rfl
  refine ⟨low, fun t ht => ⟨le_add_of_nonneg_left (sq_nonneg t), ?_⟩, fun t ht => ?_, o₁, o₂⟩
  · show t ^ 2 + x ≤ _
    rw [e3]; exact add_le_add_left (sq_le_sq' ht.1 ht.2) x
  · have := sq_bounds_neg (a := -rorb x 3) (b := -x) (t := t) (by linarith) (by linarith [ht.1]) (by linarith [ht.2])
    rw [neg_sq, neg_sq] at this
    show -rorb x 2 ≤ t ^ 2 + x ∧ t ^ 2 + x ≤ rorb x 2
    constructor <;> linarith [this.1, this.2]

/-- The orbit of a point of `[-w, w]` stays in the two intervals. -/
lemma orbit_mem (h : TwoIntervals x) {t : ℝ} (ht : t ∈ Icc (-rorb x 2) (rorb x 2)) (n : ℕ) : ∃ r : ℝ, (fc (x : ℂ))^[n] (t : ℂ) = r ∧
    (r ∈ Icc (-rorb x 2) (rorb x 2) ∨ r ∈ Icc x (rorb x 3)) := by
  induction n with
  | zero => exact ⟨t, rfl, Or.inl ht⟩
  | succ n ih =>
    obtain ⟨r, e, hr⟩ := ih
    refine ⟨r ^ 2 + x, by rw [Function.iterate_succ_apply', e, fc_eq]; push_cast; ring, ?_⟩
    rcases hr with hr | hr
    · exact Or.inr (h.m₁ hr)
    · exact Or.inl (h.m₂ hr)

/-- The points of the critical orbit with an even time are in `[-w, w]`. -/
lemma even_mem (h : TwoIntervals x) (k : ℕ) : rorb x (2 * k) ∈ Icc (-rorb x 2) (rorb x 2) := by
  induction k with
  | zero => exact ⟨neg_nonpos.2 h.o₂.le, h.o₂.le⟩
  | succ k ih => exact h.m₂ (h.m₁ ih)

/-- The points of the critical orbit with an odd time are in `[z₁, z₃]`. -/
lemma odd_mem (h : TwoIntervals x) (k : ℕ) : rorb x (2 * k + 1) ∈ Icc x (rorb x 3) := h.m₁ (h.even_mem k)

/-- **The rays at a fixed point do not suffice**: `x` does not satisfy the hypotheses of the theorem of Yoccoz, since `f²(0)` is in all the critical pieces
of every puzzle of rays at a fixed point. -/
theorem not_yoccozParam (h : TwoIntervals x) : ¬ YoccozParam (x : ℂ) := by
  rintro ⟨hc, d, q, m, p, ρ, hρ, -, -, -, -, -, -, hfin, -⟩
  obtain ⟨n, hn⟩ := hfin 2 (by norm_num)
  refine hn ?_
  obtain ⟨x1, m1, m2, o1, o2⟩ := id h
  have z3 : x ≤ rorb x 3 := le_add_of_nonneg_left (sq_nonneg (rorb x 2))
  rw [iterate_eq_rorb]
  refine (isPreconnected_Icc.image (fun t : ℝ => (t : ℂ)) Complex.continuous_ofReal.continuousOn).subset_connectedComponentIn
    (s := (fun t : ℝ => (t : ℂ)) '' Icc (-rorb x 2) (rorb x 2)) ⟨0, ⟨by linarith, o2.le⟩, Complex.ofReal_zero⟩ ?_ ⟨rorb x 2, ⟨by linarith, le_rfl⟩, rfl⟩
  rintro _ ⟨t, ht, rfl⟩
  have hK : ∀ k, (fc (x : ℂ))^[k] (t : ℂ) ∈ K (x : ℂ) := fun k => by
    refine iterate_mem_K (show (t : ℂ) ∈ K (x : ℂ) from ⟨2, fun n => ?_⟩)
    obtain ⟨r, e, hr⟩ := h.orbit_mem ht n
    show ‖(fc (x : ℂ))^[n] (t : ℂ)‖ ≤ 2
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_le]
    rcases hr with hr | hr <;> constructor <;> linarith [hr.1, hr.2]
  refine PuzzleBase.mem_domain_of_mem_K _ (hK 0) fun hΓ => ?_
  have hα := d.Γ_inter_K (isInvBottcher_psiU hc) hΓ (hK n)
  obtain ⟨r, e, hr⟩ := h.orbit_mem ht n
  have hfix : r ^ 2 + x = r := by
    have := d.fixed
    rw [← hα, e, fc_eq] at this
    exact_mod_cast this
  rcases hr with hr | hr
  · have := (m1 hr).2
    simp only [hfix] at this
    linarith [hr.1]
  · have := (m2 hr).1
    simp only [hfix] at this
    linarith [hr.2]

end TwoIntervals

/-! ## The parameters -/

/-- The interval of the parameters. -/
abbrev Wt : Set ℝ := Icc (-1.5436) (-1.5)

/-- The map `f²` on the real line. -/
def dup (x t : ℝ) : ℝ := (t ^ 2 + x) ^ 2 + x

lemma dup_neg (x t : ℝ) : dup x (-t) = dup x t := by simp only [dup, neg_sq]

lemma rorb_dup (x : ℝ) (n : ℕ) : rorb x (2 * (n + 1)) = dup x (rorb x (2 * n)) := rfl

/-- The fixed point of `f²` near `0.38`: `b² + b + x + 1 = 0`. -/
def twoFix (x : ℝ) : ℝ := (-1 + Real.sqrt (-3 - 4 * x)) / 2

lemma continuous_twoFix : Continuous twoFix := by unfold twoFix; fun_prop

lemma twoFix_spec (hx : x ∈ Wt) : (0.366 ≤ twoFix x ∧ twoFix x ≤ 0.391) ∧ twoFix x ^ 2 + x = -1 - twoFix x ∧ dup x (twoFix x) = twoFix x := by
  obtain ⟨x1, x2⟩ := hx
  have h1 : (1.732 : ℝ) ≤ Real.sqrt (-3 - 4 * x) := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have h2 : Real.sqrt (-3 - 4 * x) ≤ 1.782 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num; linarith⟩
  have h3 : Real.sqrt (-3 - 4 * x) ^ 2 = -3 - 4 * x := Real.sq_sqrt (by linarith)
  have h4 : twoFix x ^ 2 + x = -1 - twoFix x := by unfold twoFix; linear_combination h3 / 4
  refine ⟨⟨by unfold twoFix; linarith, by unfold twoFix; linarith⟩, h4, ?_⟩
  unfold dup; rw [h4]; linear_combination h4

/-- **`f²` decreases on `[0, 0.4]`.** -/
lemma dup_anti (hx : x ∈ Wt) {t u : ℝ} (h0 : 0 ≤ t) (htu : t < u) (h1 : u ≤ 0.4) : dup x u < dup x t := by
  have e1 : t ^ 2 + x < u ^ 2 + x := by nlinarith
  have e2 : u ^ 2 + x < 0 := by nlinarith [hx.2]
  unfold dup; nlinarith

/-- Bounds that are linear in the parameter. -/
lemma two_bounds (hx : x ∈ Wt) : TwoIntervals x ∧ rorb x 4 ≤ -0.4 := by
  obtain ⟨s, hs⟩ : ∃ s, x = -1.5436 + s := ⟨x + 1.5436, by ring⟩
  have s0 : 0 ≤ s := by linarith [hx.1]
  have s1 : s ≤ 0.0436 := by linarith [hx.2]
  have ss : s ^ 2 ≤ 0.0436 * s := by nlinarith
  have ss0 := sq_nonneg s
  have sx : x ^ 2 = 1.5436 ^ 2 - 2 * 1.5436 * s + s ^ 2 := by rw [hs]; ring
  have e2 : rorb x 2 = x ^ 2 + x := by simp [rorb]
  have e3 : rorb x 3 = rorb x 2 ^ 2 + x := rfl
  have e4 : rorb x 4 = rorb x 3 ^ 2 + x := rfl
  have b2 : 0.8391 - 2.0872 * s ≤ rorb x 2 ∧ rorb x 2 ≤ 0.83911 - 2.0436 * s := by
    rw [e2, sx]; constructor <;> linarith
  have b3 : -0.83952 - 2.503 * s ≤ rorb x 3 ∧ rorb x 3 ≤ -0.83949 - 2.24 * s := by
    have := sq_bounds (by linarith) b2.1 b2.2
    rw [e3]; constructor <;> linarith [this.1, this.2]
  have b4 : -0.83886 + 4.7 * s ≤ rorb x 4 ∧ rorb x 4 ≤ -0.8388 + 5.6 * s := by
    have := sq_bounds_neg (a := 0.83949 + 2.24 * s) (b := 0.83952 + 2.503 * s) (t := rorb x 3) (by linarith) (by linarith [b3.1]) (by linarith [b3.2])
    rw [e4]; constructor <;> linarith [this.1, this.2]
  exact ⟨.of_rorb (by linarith) (by linarith [b4.1, b2.1]) (by linarith [b3.2, b2.2]) (by linarith [b2.1]), by linarith [b4.2]⟩

/-! ## The itineraries -/

/-- The parameters at which `-f⁶(0)` has the letter `B`. -/
def Vt : Set ℝ := {x | x ∈ Wt ∧ twoFix x ≤ -rorb x 6}

/-- **The points `-f^{2n}(0)`.** -/
theorem twoFamily : BlockFamily Vt (fun x n => -rorb x (2 * n)) twoFix where
  cont n := (continuous_rorb _).neg
  contb := continuous_twoFix.continuousOn
  pos hx := by linarith [(twoFix_spec hx.1).1.1]
  zero _ := neg_zero
  next _ m n e := by simp only [rorb_dup, neg_injective e]
  fix {x} hx n e := by
    have h := (twoFix_spec hx.1).2.2
    have e' : dup x (rorb x (2 * n)) = twoFix x := by
      rcases e with e | e
      · rw [← dup_neg, e, h]
      · rw [neg_injective e, h]
    simp only [rorb_dup, e']
  left {x} hx n h0 h1 := by
    obtain ⟨⟨-, c2⟩, -, h⟩ := twoFix_spec hx.1
    have := dup_anti hx.1 h0 h1 (by linarith)
    simp only [rorb_dup]
    rw [dup_neg] at this
    linarith
  two {x} hx := by
    show twoFix x ≤ -rorb x 4
    linarith [(twoFix_spec hx.1).1.2, (two_bounds hx.1).2]
  three hx := hx.2

/-- The start: the letters `A B B`, then `C`. -/
lemma exists_twoStage : ∃ q, BlockFamily.Stage Vt (fun x n => -rorb x (2 * n)) twoFix 4 q := by
  have hW : uIcc (-1.5436 : ℝ) (-1.5) = Wt := uIcc_of_le (by norm_num)
  have hu : (-1.5436 : ℝ) ∈ Wt := ⟨le_rfl, by norm_num⟩
  have hv : (-1.5 : ℝ) ∈ Wt := ⟨by norm_num, le_rfl⟩
  have hc : ContinuousOn (fun c => -rorb c 6 - twoFix c) (uIcc (-1.5436) (-1.5)) :=
    ((continuous_rorb 6).neg.sub continuous_twoFix).continuousOn
  have n1 : 0.391 ≤ -rorb (-1.5436) 6 := by norm_num [rorb]
  have n2 : -rorb (-1.5) 6 ≤ 0.366 := by norm_num [rorb]
  have n3 : 0.391 ≤ -rorb (-1.5436) 8 := by norm_num [rorb]
  obtain ⟨w, hw, e, h1⟩ := exists_first_hit (a := 0) hc (by linarith [(twoFix_spec hu).1.2]) (by linarith [(twoFix_spec hv).1.1])
  have hJ : uIcc (-1.5436) w ⊆ Vt := fun c hc => ⟨by rw [← hW]; exact uIcc_subset_uIcc left_mem_uIcc hw hc, by linarith [h1 c hc]⟩
  have hwV := hJ right_mem_uIcc
  obtain ⟨q, hq, -⟩ := twoFamily.exists_stage (k := 4) hJ ((twoFix_spec hu).1.2.trans n3) (by
    have : -rorb w (2 * 3) = twoFix w := sub_eq_zero.1 e
    rw [twoFamily.fix hwV (n := 3) (Or.inl this)]
    linarith [twoFamily.pos hwV])
  exact ⟨q, hq⟩

/-- The itinerary of the points `-f^{2n}(0)`. -/
abbrev TwoItin (s : ℕ → Bool) (x : ℝ) : Prop := BlockFamily.Itin Vt (fun x n => -rorb x (2 * n)) twoFix s x

variable {s : ℕ → Bool}

/-- **Lemma T**, and every cycle is repelling, if the block `C A B` occurs infinitely often. -/
theorem parameterRealization_of_twoItin (h : TwoItin s x) (hs : ∀ X, ∃ n, X ≤ n ∧ s n = true) :
    (∀ bud : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud)) ∧ AllCyclesRepelling (x : ℂ) := by
  have hx := h.mem.1
  obtain ⟨x1, x2⟩ := id hx
  obtain ⟨⟨c1, c2⟩, hq, hfix⟩ := twoFix_spec hx
  obtain ⟨hT, -⟩ := two_bounds hx
  have hne : ∀ k, rorb x (2 * k) ≠ twoFix x := fun k e => h.ne_neg twoFamily k (show -rorb x (2 * k) = _ by rw [e])
  have hne' : ∀ k, rorb x (2 * k) ≠ -twoFix x := fun k e => h.ne_pos twoFamily k (show -rorb x (2 * k) = _ by rw [e, neg_neg])
  set b := twoFix x
  have w1 : rorb x 2 ≤ 0.84 := by
    have : rorb x 2 = x ^ 2 + x := by simp [rorb]
    nlinarith
  have w2 : 0.75 ≤ rorb x 2 := by
    have : rorb x 2 = x ^ 2 + x := by simp [rorb]
    nlinarith
  -- the points `d` and `e`
  obtain ⟨d, hd0, hd⟩ : ∃ d, 0 < d ∧ d ^ 2 + x = -b :=
    ⟨√(-b - x), Real.sqrt_pos.2 (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  have d1 : 1 < d := by nlinarith
  have d2 : d < 1.09 := by nlinarith
  obtain ⟨e, he0, he⟩ : ∃ e, 0 < e ∧ e ^ 2 + x = -d :=
    ⟨√(-d - x), Real.sqrt_pos.2 (by linarith), by rw [Real.sq_sqrt (by linarith)]; ring⟩
  have e1 : 0.6 < e := by nlinarith
  have hC : TwoCycle x b (-1 - b) :=
    ⟨real_mem_M ⟨by linarith, by linarith⟩, hq, by linear_combination hq, by linarith, by linarith, by nlinarith⟩
  have hinj : Function.Injective (TwoCycle.pts b (-1 - b) d) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; simp [TwoCycle.pts] at hij; done) | (exfalso; simp [TwoCycle.pts] at hij; linarith)
  have hS := hC.preSystem hd hd0 hinj
  -- the cuts
  have k1 := hS.isCut (i := 0) (by show (0 : ℝ) < ((4 : ℤ) : ℝ) / 20; norm_num) (by show ((4 : ℤ) : ℝ) / 20 < 1 / 2; norm_num)
  have k2 := hS.isCut (i := 4) (by show (0 : ℝ) < ((6 : ℤ) : ℝ) / 20; norm_num) (by show ((6 : ℤ) : ℝ) / 20 < 1 / 2; norm_num)
  have k3 := hC.isCut_e hd hd0 he he0
  refine hS.parameterRealization_and_repelling (fun n i => ?_) (fun j hj => ?_) (fun X => ?_)
  · have hmod : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
    have key : ∀ k, rorb x n ≠ TwoCycle.pts b (-1 - b) d k := by
      intro k e'
      obtain ⟨m, rfl | rfl⟩ := hmod
      · obtain ⟨r1, r2⟩ := hT.even_mem m
        fin_cases k
        · exact hne m e'
        · have : rorb x (2 * m) = -1 - b := e'
          linarith
        · exact hne' m e'
        · have : rorb x (2 * m) = -d := e'
          linarith
      · obtain ⟨r1, r2⟩ := hT.odd_mem m
        have r3 := hT.o₁
        fin_cases k
        · have : rorb x (2 * m + 1) = b := e'
          linarith
        · refine hne (m + 1) ?_
          have : rorb x (2 * m + 1) = -1 - b := e'
          show rorb x (2 * m + 1) ^ 2 + x = _
          rw [this]; linear_combination hq
        · have : rorb x (2 * m + 1) = -b := e'
          linarith
        · refine hne' (m + 1) ?_
          have : rorb x (2 * m + 1) = -d := e'
          show rorb x (2 * m + 1) ^ 2 + x = _
          rw [this, neg_sq, hd]
    exact key _
  · obtain ⟨k, rfl | rfl⟩ : ∃ k, j = 2 * k ∨ j = 2 * k + 1 := ⟨j / 2, by omega⟩
    · obtain ⟨i, hi⟩ := h.separated twoFamily (show 1 ≤ k by omega)
      have hi' : ¬ ((-rorb x (2 * i) < -b ↔ -rorb x (2 * (i + k)) < -b) ∧ (b < -rorb x (2 * i) ↔ b < -rorb x (2 * (i + k)))) := hi
      rw [neg_lt_neg_iff, neg_lt_neg_iff, lt_neg (a := b) (b := rorb x (2 * i)), lt_neg (a := b) (b := rorb x (2 * (i + k)))] at hi'
      refine ⟨2 * i, ?_⟩
      rw [← mul_add]
      by_cases g : b < rorb x (2 * i) ↔ b < rorb x (2 * (i + k))
      · refine ⟨_, _, k2, ?_⟩
        show Btw (-b) _ _
        have g' : ¬ (rorb x (2 * i) < -b ↔ rorb x (2 * (i + k)) < -b) := fun g' => hi' ⟨g, g'⟩
        rcases lt_or_gt_of_ne (hne' i) with g3 | g3 <;> rcases lt_or_gt_of_ne (hne' (i + k)) with g4 | g4
        · exact absurd (iff_of_true g3 g4) g'
        · exact Or.inl ⟨g3, g4⟩
        · exact Or.inr ⟨g4, g3⟩
        · exact absurd (iff_of_false g3.not_gt g4.not_gt) g'
      · refine ⟨_, _, k1, ?_⟩
        show Btw b _ _
        rcases lt_or_gt_of_ne (hne i) with g3 | g3 <;> rcases lt_or_gt_of_ne (hne (i + k)) with g4 | g4
        · exact absurd (iff_of_false g3.not_gt g4.not_gt) g
        · exact Or.inl ⟨g3, g4⟩
        · exact Or.inr ⟨g4, g3⟩
        · exact absurd (iff_of_true g3 g4) g
    · refine ⟨0, _, _, k2, ?_⟩
      rw [zero_add]
      show Btw (-b) 0 _
      exact Or.inr ⟨by linarith [(hT.odd_mem k).2, hT.o₁], by linarith⟩
  · -- the letter `A` in the block `C A B`
    obtain ⟨n, hn, hn'⟩ := hs X
    refine ⟨2 * (blockTime s n + 1), by have := le_blockTime s n; omega, fun i => ⟨_, _, k3, Or.inr ⟨?_, ?_⟩⟩⟩
    · have : ∀ k, TwoCycle.pts b (-1 - b) d k < e := fun k => by
        fin_cases k
        · show b < e; linarith
        · show -1 - b < e; linarith
        · show -b < e; linarith
        · show -d < e; linarith
      exact this _
    · have g1 : -rorb x (2 * (blockTime s n + 1)) < -b := h.lt_A twoFamily n
      have g2 : b < -rorb x (2 * (blockTime s n + 1 + 1)) := h.lt_B twoFamily hn'
      set t := rorb x (2 * (blockTime s n + 1))
      rw [rorb_dup] at g2
      have g3 : (t ^ 2 + x) ^ 2 < d ^ 2 := by
        have : dup x t = (t ^ 2 + x) ^ 2 + x := rfl
        linarith
      have g4 := (abs_lt.1 (abs_lt_of_sq_lt_sq g3 hd0.le)).1
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (by linarith)

/-- **Uncountably many real parameters in the satellite copy of period `2`, with an infinite critical orbit, satisfy the hypotheses of the theorem for
preperiodic rays**, so Lemma T holds at them. All their cycles are repelling. They do not satisfy the hypotheses of the theorem of Yoccoz for the rays at a
fixed point. -/
theorem not_countable_two_parameterRealization :
    ¬ {x : ℝ | TwoIntervals x ∧ ¬ YoccozParam (x : ℂ) ∧ (range fun n => (fc (x : ℂ))^[n] 0).Infinite ∧ AllCyclesRepelling (x : ℂ) ∧
      ∀ bud : MLC.Research.ReturnBudget, Nonempty (MLC.Research.ParameterRealization MandelbrotSet (x : ℂ) bud)}.Countable := by
  refine twoFamily.not_countable exists_twoStage fun s x hs hrun h => ?_
  have h3 := (two_bounds h.mem.1).1
  obtain ⟨h4, h5⟩ := parameterRealization_of_twoItin h hs
  refine ⟨h3, h3.not_yoccozParam, ?_, h5, h4⟩
  refine infinite_of_injective_forall_mem (f := fun n => (fc (x : ℂ))^[2 * n] 0) (fun m n e => ?_) fun n => ⟨2 * n, rfl⟩
  have e' : (fc (x : ℂ))^[2 * m] 0 = (fc (x : ℂ))^[2 * n] 0 := e
  rw [iterate_eq_rorb, iterate_eq_rorb] at e'
  exact h.injective twoFamily hs hrun (congrArg Neg.neg (Complex.ofReal_injective e'))

end

end MLC.Quadratic
